module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Perron–Frobenius Simplicity, Mercer Heat Trace, and Eigenvalue Asymptotics

Perron–Frobenius strict sign constancy, simplicity, uniform $L^\infty$ boundedness, and uniform
local lower bounds for ground states of strictly positive integral kernels, Mercer's diagonal
heat-trace identity $\int_E p(t, x, x)\,\mathrm{d}\mu(x) = \sum_{n=0}^\infty e^{-\lambda_n t}$,
and elementary two-sided Cheng–Li / Metafune–Spina eigenvalue asymptotics relating small-time
heat-trace asymptotics $t^{-\gamma}$ to power-law eigenvalue growth $(n + 1)^{1 / \gamma}$.

## Main declarations

* `ProbabilityTheory.groundState_pos_or_neg_of_pos_kernel`,
  `ProbabilityTheory.abs_groundState_eigenfunction_of_pos_kernel`,
  `ProbabilityTheory.groundState_simple_of_pos_kernel`,
  `ProbabilityTheory.abs_groundState_le_of_kernel_l2_bound`,
  `ProbabilityTheory.exists_pos_lower_bound_groundState_on`.
* `ProbabilityTheory.integral_diag_heatKernel_eq_tsum_exp`,
  `ProbabilityTheory.eigenvalue_lower_bound_of_heatTrace_le`,
  `ProbabilityTheory.eigenvalue_asymptotics_of_heatTrace_bounds`,
  `ProbabilityTheory.eigenvalue_asymptotics_of_diag_heatKernel_bounds`,
  `ProbabilityTheory.heatTrace_asymptotics_of_eigenvalue_bounds`.
* `ProbabilityTheory.exists_groundState_bool_witness`,
  `ProbabilityTheory.exists_heatTrace_asymptotics_rpow_witness`,
  `ProbabilityTheory.not_summable_heatTrace_const_eigenvalues`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace ProbabilityTheory

private lemma abs_integral_mul_le_sqrt_mul_sqrt {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {u v : E → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have h_mem : ∀ {f : E → ℝ}, Integrable (fun x ↦ f x ^ 2) μ → MemLp (fun x ↦ |f x|) 2 μ :=
    fun {f} hf2 ↦ (memLp_two_iff_integrable_sq <|
      (show (fun x ↦ |f x|) = fun x ↦ Real.sqrt (f x ^ 2) from
        funext fun x ↦ (Real.sqrt_sq_eq_abs (f x)).symm) ▸
      Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hf2)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (h_mem hu2) (h_mem hv2)
  simp only [sq_abs] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  exact (abs_integral_le_integral_abs.trans_eq (by simp_rw [abs_mul])).trans h1

section PerronFrobenius
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {k : E → E → ℝ} {φ : E → ℝ} {μ₁ : ℝ}

private lemma groundState_pos_of_nonneg_at {x₀ : E} (hμ₁ : 0 < μ₁) (hk_pos : ∀ x y, 0 < k x y)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x) (hnot_ae_zero : ¬ ∀ᵐ x ∂μ, φ x = 0)
    (hk_int : ∀ x, Integrable (fun y ↦ k x y * φ y) μ)
    (hT_eq : ∫ y, k x₀ y * |φ y| ∂μ = ∫ y, k x₀ y * φ y ∂μ) : ∀ x, 0 < φ x := by
  have hk_abs_int : Integrable (fun y ↦ k x₀ y * |φ y|) μ := (hk_int x₀).norm.congr <|
    ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hk_pos x₀ y)]
  have hsub_eq : (fun y ↦ k x₀ y * (|φ y| - φ y)) = fun y ↦ k x₀ y * |φ y| - k x₀ y * φ y := by
    ext y; ring
  have hφ_nn_ae : ∀ᵐ y ∂μ, 0 ≤ φ y := by
    have hdiff_zero : ∫ y, k x₀ y * (|φ y| - φ y) ∂μ = 0 := by
      rw [hsub_eq, integral_sub hk_abs_int (hk_int x₀), hT_eq, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun y ↦ mul_nonneg (hk_pos x₀ y).le (sub_nonneg.mpr (le_abs_self _)))
      (by rw [hsub_eq]; exact hk_abs_int.sub (hk_int x₀))).mp hdiff_zero] with y hy
    linarith [abs_nonneg (φ y), (mul_eq_zero.mp hy).resolve_left (hk_pos x₀ y).ne']
  intro x
  have hkx_nn : ∀ᵐ y ∂μ, 0 ≤ k x y * φ y := by
    filter_upwards [hφ_nn_ae] with y hy; exact mul_nonneg (hk_pos x y).le hy
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hkx_nn) with h0 | hpos
  · exfalso; apply hnot_ae_zero
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hkx_nn (hk_int x)).mp h0.symm] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (hk_pos x y).ne'
  · rw [hφ_eig x] at hpos; exact pos_of_mul_pos_right hpos hμ₁.le

/-- Perron–Frobenius strict sign constancy for a ground state of a strictly positive integral
kernel: either $\varphi(x) > 0$ for every $x \in E$ or $\varphi(x) < 0$ for every $x \in E$. -/
theorem groundState_pos_or_neg_of_pos_kernel (hμ₁ : 0 < μ₁) (hk_pos : ∀ x y, 0 < k x y)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x) (hφ_nz : 0 < ∫ x, φ x ^ 2 ∂μ)
    (hφ_sq : Integrable (fun x ↦ φ x ^ 2) μ) (hk_int : ∀ x, Integrable (fun y ↦ k x y * φ y) μ)
    (habs_int : Integrable (fun x ↦ |φ x| * ∫ y, k x y * |φ y| ∂μ) μ)
    (hvar : ∫ x, |φ x| * (∫ y, k x y * |φ y| ∂μ) ∂μ ≤ μ₁ * ∫ x, |φ x| ^ 2 ∂μ) :
    (∀ x, 0 < φ x) ∨ (∀ x, φ x < 0) := by
  have hT_abs_ge : ∀ x, μ₁ * |φ x| ≤ ∫ y, k x y * |φ y| ∂μ := fun x ↦
    (show μ₁ * |φ x| = |∫ y, k x y * φ y ∂μ| by rw [hφ_eig x, abs_mul, abs_of_pos hμ₁]).trans_le <|
      abs_integral_le_integral_abs.trans_eq <| integral_congr_ae <| ae_of_all _ fun y ↦ by
        dsimp only; rw [abs_mul, abs_of_pos (hk_pos x y)]
  let g : E → ℝ := fun x ↦ |φ x| * ((∫ y, k x y * |φ y| ∂μ) - μ₁ * |φ x|)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hT_abs_ge x))
  have hg_eq : g = fun x ↦ |φ x| * (∫ y, k x y * |φ y| ∂μ) - μ₁ * φ x ^ 2 := by
    ext x; dsimp only [g]; rw [mul_sub]; congr 1
    rw [← mul_assoc, mul_comm |φ x| μ₁, mul_assoc, ← sq, sq_abs]
  have hg_ae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn
    (by rw [hg_eq]; exact habs_int.sub (hφ_sq.const_mul μ₁))).mp <| le_antisymm
    (by rw [hg_eq, integral_sub habs_int (hφ_sq.const_mul μ₁), integral_const_mul]
        simp only [sq_abs] at hvar; linarith) (integral_nonneg hg_nn)
  have hnot_ae_zero : ¬ ∀ᵐ x ∂μ, φ x = 0 := fun hae ↦ by
    have hsq_ae : (fun x ↦ φ x ^ 2) =ᵐ[μ] 0 := by filter_upwards [hae] with x hx; simp [hx]
    linarith [integral_eq_zero_of_ae hsq_ae]
  have hex : ∃ x₀, φ x₀ ≠ 0 ∧ g x₀ = 0 := by
    by_contra hno; push Not at hno; apply hnot_ae_zero
    filter_upwards [hg_ae] with x hx; by_contra hne; exact hno x hne hx
  obtain ⟨x₀, hφx₀_ne, hgx₀⟩ := hex
  have hT_eq : ∫ y, k x₀ y * |φ y| ∂μ = |∫ y, k x₀ y * φ y ∂μ| := by
    have h0 := (mul_eq_zero.mp hgx₀).resolve_left (abs_pos.mpr hφx₀_ne).ne'
    rw [hφ_eig x₀, abs_mul, abs_of_pos hμ₁]; linarith
  rcases le_total 0 (∫ y, k x₀ y * φ y ∂μ) with hnn | hnp
  · exact Or.inl <| groundState_pos_of_nonneg_at hμ₁ hk_pos hφ_eig hnot_ae_zero hk_int
      (by rwa [abs_of_nonneg hnn] at hT_eq)
  · right
    have hpos := groundState_pos_of_nonneg_at (φ := fun x ↦ -φ x) hμ₁ hk_pos
      (fun x ↦ by simp only [mul_neg, integral_neg, hφ_eig x])
      (fun hae ↦ hnot_ae_zero <| by filter_upwards [hae] with x hx; exact neg_eq_zero.mp hx)
      (fun x ↦ (hk_int x).neg.congr <| ae_of_all _ fun y ↦ by simp [mul_neg])
      (by simp only [abs_neg, mul_neg, integral_neg]; rwa [abs_of_nonpos hnp] at hT_eq)
    exact fun x ↦ neg_pos.mp (hpos x)

/-- Under the hypotheses of `ProbabilityTheory.groundState_pos_or_neg_of_pos_kernel`, $|\varphi|$
is a strictly positive eigenfunction for $\mu_1$ everywhere on $E$. -/
theorem abs_groundState_eigenfunction_of_pos_kernel (hμ₁ : 0 < μ₁) (hk_pos : ∀ x y, 0 < k x y)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x) (hφ_nz : 0 < ∫ x, φ x ^ 2 ∂μ)
    (hφ_sq : Integrable (fun x ↦ φ x ^ 2) μ) (hk_int : ∀ x, Integrable (fun y ↦ k x y * φ y) μ)
    (habs_int : Integrable (fun x ↦ |φ x| * ∫ y, k x y * |φ y| ∂μ) μ)
    (hvar : ∫ x, |φ x| * (∫ y, k x y * |φ y| ∂μ) ∂μ ≤ μ₁ * ∫ x, |φ x| ^ 2 ∂μ) :
    (∀ x, 0 < |φ x|) ∧ ∀ x, ∫ y, k x y * |φ y| ∂μ = μ₁ * |φ x| := by
  rcases groundState_pos_or_neg_of_pos_kernel hμ₁ hk_pos hφ_eig hφ_nz hφ_sq hk_int habs_int hvar
    with hpos | hneg
  · exact ⟨fun x ↦ abs_pos.mpr (hpos x).ne',
      fun x ↦ by simp_rw [abs_of_pos (hpos _)]; exact hφ_eig x⟩
  · exact ⟨fun x ↦ abs_pos.mpr (hneg x).ne,
      fun x ↦ by simp_rw [abs_of_neg (hneg _), mul_neg, integral_neg, hφ_eig x]⟩

/-- Perron–Frobenius simplicity (one-dimensionality) of the top eigenspace for a strictly positive
integral kernel: any eigenfunction $\psi$ for $\mu_1$ is a pointwise scalar multiple of $\varphi$.
-/
theorem groundState_simple_of_pos_kernel {ψ : E → ℝ} (hμ₁ : 0 < μ₁) (hk_pos : ∀ x y, 0 < k x y)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x) (hψ_eig : ∀ x, ∫ y, k x y * ψ y ∂μ = μ₁ * ψ x)
    (hφ_nz : 0 < ∫ x, φ x ^ 2 ∂μ) (hφ_sq : Integrable (fun x ↦ φ x ^ 2) μ)
    (hψ_sq : Integrable (fun x ↦ ψ x ^ 2) μ) (hφψ_int : Integrable (fun x ↦ φ x * ψ x) μ)
    (hk_φ : ∀ x, Integrable (fun y ↦ k x y * φ y) μ)
    (hk_ψ : ∀ x, Integrable (fun y ↦ k x y * ψ y) μ)
    (habs_int : ∀ c : ℝ,
      Integrable (fun x ↦ |ψ x + c * φ x| * ∫ y, k x y * |ψ y + c * φ y| ∂μ) μ)
    (habs_φ : Integrable (fun x ↦ |φ x| * ∫ y, k x y * |φ y| ∂μ) μ)
    (hvar : ∀ g : E → ℝ, (∀ x, ∫ y, k x y * g y ∂μ = μ₁ * g x) →
      Integrable (fun x ↦ g x ^ 2) μ →
      ∫ x, |g x| * (∫ y, k x y * |g y| ∂μ) ∂μ ≤ μ₁ * ∫ x, |g x| ^ 2 ∂μ) :
    ∃ c : ℝ, ∀ x, ψ x = c * φ x := by
  let a : ℝ := (∫ x, φ x * ψ x ∂μ) / (∫ x, φ x ^ 2 ∂μ)
  let h : E → ℝ := fun x ↦ ψ x + (-a) * φ x
  have hkh_eq : ∀ x, (fun y ↦ k x y * h y) = fun y ↦ k x y * ψ y + (-a) * (k x y * φ y) :=
    fun x ↦ by ext y; dsimp only [h]; ring
  have hh_eig : ∀ x, ∫ y, k x y * h y ∂μ = μ₁ * h x := fun x ↦ by
    rw [hkh_eq x, integral_add (hk_ψ x) ((hk_φ x).const_mul (-a)), integral_const_mul,
      hψ_eig x, hφ_eig x]; dsimp only [h]; ring
  have hh_sq : Integrable (fun x ↦ h x ^ 2) μ := by
    rw [show (fun x ↦ h x ^ 2) = fun x ↦ ψ x ^ 2 + (2 * (-a)) * (φ x * ψ x) + (-a) ^ 2 * φ x ^ 2
      by ext x; dsimp only [h]; ring]
    exact (hψ_sq.add (hφψ_int.const_mul _)).add (hφ_sq.const_mul _)
  have hφh_eq : (fun x ↦ φ x * h x) = fun x ↦ φ x * ψ x + (-a) * φ x ^ 2 := by
    ext x; dsimp only [h]; ring
  have hφh_int : Integrable (fun x ↦ φ x * h x) μ := by
    rw [hφh_eq]; exact hφψ_int.add (hφ_sq.const_mul _)
  have hh_orth : ∫ x, φ x * h x ∂μ = 0 := by
    rw [hφh_eq, integral_add hφψ_int (hφ_sq.const_mul _), integral_const_mul]
    dsimp only [a]; field_simp [hφ_nz.ne']; ring
  have hφ_sign := groundState_pos_or_neg_of_pos_kernel hμ₁ hk_pos hφ_eig hφ_nz hφ_sq hk_φ habs_φ
    (hvar φ hφ_eig hφ_sq)
  have hh_sq_zero : ∫ x, h x ^ 2 ∂μ = 0 := by
    rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun x ↦ sq_nonneg (h x)) with h0 | hh_nz
    · exact h0.symm
    · exfalso
      have hh_sign := groundState_pos_or_neg_of_pos_kernel hμ₁ hk_pos hh_eig hh_nz hh_sq
        (fun x ↦ by rw [hkh_eq x]; exact (hk_ψ x).add ((hk_φ x).const_mul _))
        (habs_int (-a)) (hvar h hh_eig hh_sq)
      have hcontra : ∀ {u : E → ℝ}, (∀ x, 0 < u x) → Integrable u μ → ∫ x, u x ∂μ = 0 → False :=
        fun hu_pos hu_int hu_zero ↦ by
          have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hu_pos x).le) hu_int).mp hu_zero
          have h0 : (fun x ↦ φ x ^ 2) =ᵐ[μ] 0 := by
            filter_upwards [hae] with x hx; exact absurd hx (hu_pos x).ne'
          linarith [integral_eq_zero_of_ae h0]
      rcases hφ_sign with hφp | hφn <;> rcases hh_sign with hhp | hhn
      · exact hcontra (fun x ↦ mul_pos (hφp x) (hhp x)) hφh_int hh_orth
      · exact hcontra (fun x ↦ show 0 < -(φ x * h x) by nlinarith [hφp x, hhn x])
          hφh_int.neg (by rw [integral_neg, hh_orth, neg_zero])
      · exact hcontra (fun x ↦ show 0 < -(φ x * h x) by nlinarith [hφn x, hhp x])
          hφh_int.neg (by rw [integral_neg, hh_orth, neg_zero])
      · exact hcontra (fun x ↦ mul_pos_of_neg_of_neg (hφn x) (hhn x)) hφh_int hh_orth
  have hh_ae : h =ᵐ[μ] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hh_sq).mp hh_sq_zero]
      with x hx; exact sq_eq_zero_iff.mp hx
  refine ⟨a, fun x ↦ ?_⟩
  have hzero_x : μ₁ * h x = 0 := by
    rw [← hh_eig x]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hh_ae] with y hy; simp [hy]
  have hhx : h x = 0 := (mul_eq_zero.mp hzero_x).resolve_left hμ₁.ne'
  dsimp only [h] at hhx; linarith

/-- Uniform $L^\infty$ boundedness of an $L^2(\mu)$ eigenfunction from a uniform $L^2$ row bound
$\int k(x, y)^2\,\mathrm{d}\mu(y) \le M$ via Cauchy–Schwarz. -/
theorem abs_groundState_le_of_kernel_l2_bound {M : ℝ} (hμ₁ : 0 < μ₁)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x) (hφ_sq : Integrable (fun x ↦ φ x ^ 2) μ)
    (hk_sq : ∀ x, Integrable (fun y ↦ k x y ^ 2) μ) (hM : ∀ x, ∫ y, k x y ^ 2 ∂μ ≤ M) (x : E) :
    |φ x| ≤ μ₁⁻¹ * Real.sqrt M * Real.sqrt (∫ y, φ y ^ 2 ∂μ) := by
  have h1 : μ₁ * |φ x| ≤ Real.sqrt M * Real.sqrt (∫ y, φ y ^ 2 ∂μ) :=
    (show μ₁ * |φ x| = |∫ y, k x y * φ y ∂μ| by rw [hφ_eig x, abs_mul, abs_of_pos hμ₁]).trans_le <|
      (abs_integral_mul_le_sqrt_mul_sqrt (hk_sq x) hφ_sq).trans <|
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM x)) (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hμ₁.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hμ₁.ne', one_mul, ← mul_assoc] at h2

/-- Strict uniform lower bound $\inf_{x \in K} \varphi(x) > 0$ for a strictly positive eigenfunction
$\varphi$ when $k(x, y) \ge c_K > 0$ on $K \times U$ with $\mu(U) > 0$ and
$\varphi \in L^1(U, \mu)$. -/
theorem exists_pos_lower_bound_groundState_on {K U : Set E} {c_K : ℝ} (hμ₁ : 0 < μ₁)
    (hcK : 0 < c_K) (hφ_pos : ∀ x, 0 < φ x) (hk_nn : ∀ x y, 0 ≤ k x y)
    (hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = μ₁ * φ x)
    (hk_int : ∀ x, Integrable (fun y ↦ k x y * φ y) μ)
    (hK : ∀ x ∈ K, ∀ y ∈ U, c_K ≤ k x y) (hU_meas : MeasurableSet U) (hU_pos : 0 < μ U)
    (hφ_U_int : IntegrableOn φ U μ) : ∃ δ > 0, ∀ x ∈ K, δ ≤ φ x := by
  have hI_pos : 0 < ∫ y in U, φ y ∂μ := by
    rcases eq_or_lt_of_le (integral_nonneg (μ := μ.restrict U) fun y ↦ (hφ_pos y).le) with h0 | hp
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ (hφ_pos y).le) hφ_U_int).mp h0.symm
      have hfalse : ∀ᵐ y ∂(μ.restrict U), False := by
        filter_upwards [hae] with y hy; exact (hφ_pos y).ne' hy
      rw [ae_iff, show ({y : E | ¬ False} : Set E) = univ by ext; simp,
        Measure.restrict_apply_univ] at hfalse
      exact hU_pos.ne' hfalse
    · exact hp
  refine ⟨μ₁⁻¹ * c_K * ∫ y in U, φ y ∂μ, by positivity, fun x hx ↦ ?_⟩
  have hlow : c_K * ∫ y in U, φ y ∂μ ≤ μ₁ * φ x := by
    rw [← hφ_eig x, ← integral_const_mul]
    exact (setIntegral_mono_on (hφ_U_int.const_mul c_K) (hk_int x).integrableOn hU_meas
      fun y hy ↦ mul_le_mul_of_nonneg_right (hK x hx y hy) (hφ_pos y).le).trans <|
      setIntegral_le_integral (hk_int x) (ae_of_all _ fun y ↦ mul_nonneg (hk_nn x y) (hφ_pos y).le)
  have h2 := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hμ₁.le)
  have hcancel : μ₁⁻¹ * (μ₁ * φ x) = φ x := by field_simp [hμ₁.ne']
  linarith [show μ₁⁻¹ * (c_K * ∫ y in U, φ y ∂μ) = μ₁⁻¹ * c_K * ∫ y in U, φ y ∂μ by ring]
end PerronFrobenius

section MercerAndEigenvalueAsymptotics

/-- Mercer diagonal heat-trace identity: $\int_E p(t, x, x)\,\mathrm{d}\mu(x) =
\sum_{n=0}^\infty e^{-\lambda_n t}$. -/
theorem integral_diag_heatKernel_eq_tsum_exp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : ℝ → E → E → ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℝ} {t : ℝ}
    (hmercer : ∀ x, p t x x = ∑' n, Real.exp (-lam n * t) * φ n x ^ 2)
    (hnorm : ∀ n, ∫ x, φ n x ^ 2 ∂μ = 1) (hφ_sq : ∀ n, Integrable (fun x ↦ φ n x ^ 2) μ)
    (hsumm : Summable (fun n ↦ Real.exp (-lam n * t))) :
    ∫ x, p t x x ∂μ = ∑' n, Real.exp (-lam n * t) := by
  let F : ℕ → E → ℝ := fun n x ↦ Real.exp (-lam n * t) * φ n x ^ 2
  have hnorm_eq : ∀ n, ∫ x, ‖F n x‖ ∂μ = Real.exp (-lam n * t) := fun n ↦ by
    have hpt : (fun x ↦ ‖F n x‖) = F n := by
      ext x; exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    rw [hpt]; dsimp only [F]; rw [integral_const_mul, hnorm n, mul_one]
  have htsum := integral_tsum_of_summable_integral_norm (F := F)
    (fun n ↦ (hφ_sq n).const_mul _) (by simpa only [hnorm_eq] using hsumm)
  rw [integral_congr_ae (ae_of_all _ hmercer), ← htsum]
  congr 1; ext n; dsimp only [F]; rw [integral_const_mul, hnorm n, mul_one]

/-- Elementary Cheng–Li eigenvalue lower bound from a small-time heat-trace upper bound on
$(0, t_0]$. -/
theorem eigenvalue_lower_bound_of_heatTrace_le {lam : ℕ → ℝ} {γ c₂ t₀ : ℝ}
    (hmono : Monotone lam) (hlam0 : 0 < lam 0) (hγ : 0 < γ) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hsum : ∀ t ∈ Ioc 0 t₀, Summable (fun n ↦ Real.exp (-lam n * t)))
    (hub : ∀ t ∈ Ioc 0 t₀, ∑' n, Real.exp (-lam n * t) ≤ c₂ * t ^ (-γ)) :
    ∃ C₁ > 0, ∀ n : ℕ, C₁ * ((n : ℝ) + 1) ^ (1 / γ) ≤ lam n := by
  have hec2_pos : 0 < Real.exp 1 * c₂ := mul_pos (Real.exp_pos 1) hc₂
  let K : ℝ := (Real.exp 1 * c₂) ^ (-1 / γ)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hec2_pos _
  have hK1 : K * (Real.exp 1 * c₂) ^ (1 / γ) = 1 := by
    dsimp only [K]; rw [← Real.rpow_add hec2_pos, show -1 / γ + 1 / γ = 0 by ring, Real.rpow_zero]
  refine ⟨min K (lam 0 * t₀ * K), lt_min hK_pos (by positivity), fun n ↦ ?_⟩
  have hlam_pos : 0 < lam n := hlam0.trans_le (hmono (Nat.zero_le n))
  have hstep : ∀ s ∈ Ioc 0 t₀, lam n * s ≤ 1 → K * ((n : ℝ) + 1) ^ (1 / γ) ≤ s⁻¹ := by
    intro s hs hle
    have hfin : ((n : ℝ) + 1) * Real.exp (-1) ≤ c₂ * s ^ (-γ) := by
      calc ((n : ℝ) + 1) * Real.exp (-1)
          ≤ ((n : ℝ) + 1) * Real.exp (-lam n * s) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = ∑ _k ∈ Finset.range (n + 1), Real.exp (-lam n * s) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ k ∈ Finset.range (n + 1), Real.exp (-lam k * s) :=
            Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr <| by
              nlinarith [hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), hs.1]
        _ ≤ c₂ * s ^ (-γ) := (Summable.sum_le_tsum (Finset.range (n + 1))
            (fun _ _ ↦ (Real.exp_pos _).le) (hsum s hs)).trans (hub s hs)
    rw [Real.exp_neg] at hfin
    have h2 : ((n : ℝ) + 1) ≤ (Real.exp 1 * c₂) * s ^ (-γ) := by
      have := mul_le_mul_of_nonneg_left hfin (Real.exp_pos 1).le
      linarith [show Real.exp 1 * (((n : ℝ) + 1) * (Real.exp 1)⁻¹) = (n : ℝ) + 1 by
        field_simp [(Real.exp_pos 1).ne']]
    have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) h2
      (show (0 : ℝ) ≤ 1 / γ by positivity)
    rw [Real.mul_rpow hec2_pos.le (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul hs.1.le,
      show -γ * (1 / γ) = -1 by field_simp [hγ.ne'], Real.rpow_neg_one] at hr
    have hmul := mul_le_mul_of_nonneg_left hr hK_pos.le
    rwa [← mul_assoc, hK1, one_mul] at hmul
  by_cases hcase : (lam n)⁻¹ ≤ t₀
  · have h := hstep (lam n)⁻¹ ⟨inv_pos.mpr hlam_pos, hcase⟩ (by rw [mul_inv_cancel₀ hlam_pos.ne'])
    rw [inv_inv] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h
  · push Not at hcase
    have hlt : lam n * t₀ ≤ 1 := by
      have := mul_lt_mul_of_pos_left hcase hlam_pos; rw [mul_inv_cancel₀ hlam_pos.ne'] at this
      exact this.le
    have h := mul_le_mul_of_nonneg_left (hstep t₀ ⟨ht₀, le_rfl⟩ hlt)
      (show 0 ≤ lam 0 * t₀ by positivity)
    rw [mul_assoc (lam 0) t₀ t₀⁻¹, mul_inv_cancel₀ ht₀.ne', mul_one, ← mul_assoc] at h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (h.trans (hmono (Nat.zero_le n)))

/-- Elementary two-sided Cheng–Li / Metafune–Spina eigenvalue asymptotics from two-sided
heat-trace bounds on $(0, t_0]$. -/
theorem eigenvalue_asymptotics_of_heatTrace_bounds {lam : ℕ → ℝ} {γ c₁ c₂ t₀ : ℝ}
    (hmono : Monotone lam) (hlam0 : 0 < lam 0) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hsum : ∀ t ∈ Ioc 0 t₀, Summable (fun n ↦ Real.exp (-lam n * t)))
    (hlb : ∀ t ∈ Ioc 0 t₀, c₁ * t ^ (-γ) ≤ ∑' n, Real.exp (-lam n * t))
    (hub : ∀ t ∈ Ioc 0 t₀, ∑' n, Real.exp (-lam n * t) ≤ c₂ * t ^ (-γ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ,
      C₁ * ((n : ℝ) + 1) ^ (1 / γ) ≤ lam n ∧ lam n ≤ C₂ * ((n : ℝ) + 1) ^ (1 / γ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    eigenvalue_lower_bound_of_heatTrace_le hmono hlam0 hγ hc₂ ht₀ hsum hub
  have hc₁_le_c₂ : c₁ ≤ c₂ :=
    le_of_mul_le_mul_right ((hlb t₀ ⟨ht₀, le_rfl⟩).trans (hub t₀ ⟨ht₀, le_rfl⟩))
      (Real.rpow_pos_of_pos ht₀ _)
  let α : ℝ := min t₀ ((c₁ / 2) ^ (1 / γ))
  have hα_pos : 0 < α := lt_min ht₀ (Real.rpow_pos_of_pos (half_pos hc₁) _)
  let R : ℝ := 2 ^ (γ + 1) * c₂ / c₁
  have hR_gt_one : 1 < R := by
    dsimp only [R]; rw [one_lt_div hc₁]
    nlinarith [Real.one_lt_rpow one_lt_two (by linarith : (0 : ℝ) < γ + 1)]
  refine ⟨C₁, hC₁_pos, (2 / α) * Real.log R,
    mul_pos (div_pos two_pos hα_pos) (Real.log_pos hR_gt_one), fun n ↦ ⟨hC₁ n, ?_⟩⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let t : ℝ := α * ((n : ℝ) + 1) ^ (-1 / γ)
  have ht_pos : 0 < t := mul_pos hα_pos (Real.rpow_pos_of_pos hn1_pos _)
  have ht_le : t ≤ t₀ := (mul_le_of_le_one_right hα_pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ.le))).trans (min_le_left _ _)
  have ht_mem : t ∈ Ioc 0 t₀ := ⟨ht_pos, ht_le⟩
  have hth_mem : t / 2 ∈ Ioc 0 t₀ := ⟨half_pos ht_pos, (half_le_self ht_pos.le).trans ht_le⟩
  have hhead : ∑ k ∈ Finset.range n, Real.exp (-lam k * t) ≤ (n : ℝ) + 1 := by
    have h1 : ∑ k ∈ Finset.range n, Real.exp (-lam k * t) ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ Real.exp_le_one_iff.mpr <| by
        nlinarith [hlam0.trans_le (hmono (Nat.zero_le k)), ht_pos]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1; linarith
  have htail : ∑' m, Real.exp (-lam (m + n) * t) ≤
      Real.exp (-lam n * (t / 2)) * (c₂ * (2 ^ γ * t ^ (-γ))) := by
    have hpt : ∀ m, Real.exp (-lam (m + n) * t) ≤
        Real.exp (-lam n * (t / 2)) * Real.exp (-lam (m + n) * (t / 2)) := fun m ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr <| by
        nlinarith [hmono (Nat.le_add_left n m), ht_pos]
    have hts1 : ∑' m, Real.exp (-lam (m + n) * t) ≤
        Real.exp (-lam n * (t / 2)) * ∑' m, Real.exp (-lam (m + n) * (t / 2)) := by
      rw [← tsum_mul_left]
      exact ((summable_nat_add_iff n).mpr (hsum t ht_mem)).tsum_le_tsum hpt
        (((summable_nat_add_iff n).mpr (hsum (t / 2) hth_mem)).mul_left _)
    have hts2 : ∑' m, Real.exp (-lam (m + n) * (t / 2)) ≤ ∑' k, Real.exp (-lam k * (t / 2)) := by
      linarith [Summable.sum_add_tsum_nat_add n (hsum (t / 2) hth_mem),
        Finset.sum_nonneg (s := Finset.range n) fun k _ ↦ (Real.exp_pos (-lam k * (t / 2))).le]
    have hhalf_pow : (t / 2) ^ (-γ) = 2 ^ γ * t ^ (-γ) := by
      rw [Real.div_rpow ht_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    exact hts1.trans <| mul_le_mul_of_nonneg_left
      (hts2.trans ((hub (t / 2) hth_mem).trans_eq (by rw [hhalf_pow]))) (Real.exp_pos _).le
  have ht_pow : t ^ (-γ) = α ^ (-γ) * ((n : ℝ) + 1) := by
    dsimp only [t]; rw [Real.mul_rpow hα_pos.le (Real.rpow_nonneg hn1_pos.le _),
      ← Real.rpow_mul hn1_pos.le, show (-1 / γ) * (-γ) = 1 by field_simp [hγ.ne'], Real.rpow_one]
  have hn1_le : (n : ℝ) + 1 ≤ (c₁ / 2) * t ^ (-γ) := by
    have hr := Real.rpow_le_rpow_of_nonpos hα_pos (min_le_right _ _) (neg_nonpos.mpr hγ.le)
    rw [← Real.rpow_mul (half_pos hc₁).le, show (1 / γ) * (-γ) = -1 by field_simp [hγ.ne'],
      Real.rpow_neg_one, inv_div] at hr
    rw [ht_pow]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hn1_pos.le) (half_pos hc₁).le
    nlinarith [show (c₁ / 2) * (2 / c₁) = 1 by field_simp [hc₁.ne']]
  have hdiv : c₁ / 2 ≤ Real.exp (-lam n * (t / 2)) * (c₂ * 2 ^ γ) := by
    have h1 := hlb t ht_mem
    rw [← Summable.sum_add_tsum_nat_add n (hsum t ht_mem)] at h1
    exact le_of_mul_le_mul_right (show (c₁ / 2) * t ^ (-γ) ≤
      (Real.exp (-lam n * (t / 2)) * (c₂ * 2 ^ γ)) * t ^ (-γ) by linarith)
      (Real.rpow_pos_of_pos ht_pos (-γ))
  have hexp_le : Real.exp (lam n * (t / 2)) ≤ R := by
    rw [show Real.exp (-lam n * (t / 2)) = (Real.exp (lam n * (t / 2)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (lam n * (t / 2))).le
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at hmul
    dsimp only [R]; rw [le_div_iff₀ hc₁, Real.rpow_add two_pos, Real.rpow_one]; linarith
  have hlog : lam n * (t / 2) ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul_inv : lam n ≤ (2 / t) * Real.log R := by
    have h := mul_le_mul_of_nonneg_left hlog (div_pos two_pos ht_pos).le
    rwa [show (2 / t) * (lam n * (t / 2)) = lam n by field_simp [ht_pos.ne']] at h
  refine hmul_inv.trans_eq ?_
  dsimp only [t]
  rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le,
    show -(-1 / γ) = 1 / γ by ring]; ring

/-- Combined Mercer and heat-trace eigenvalue asymptotics from two-sided small-time bounds on
$\int_E p(t, x, x)\,\mathrm{d}\mu(x)$. -/
theorem eigenvalue_asymptotics_of_diag_heatKernel_bounds {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {p : ℝ → E → E → ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℝ} {γ c₁ c₂ t₀ : ℝ}
    (hmono : Monotone lam) (hlam0 : 0 < lam 0) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hmercer : ∀ t ∈ Ioc 0 t₀, ∀ x, p t x x = ∑' n, Real.exp (-lam n * t) * φ n x ^ 2)
    (hnorm : ∀ n, ∫ x, φ n x ^ 2 ∂μ = 1) (hφ_sq : ∀ n, Integrable (fun x ↦ φ n x ^ 2) μ)
    (hsum : ∀ t ∈ Ioc 0 t₀, Summable (fun n ↦ Real.exp (-lam n * t)))
    (hlb : ∀ t ∈ Ioc 0 t₀, c₁ * t ^ (-γ) ≤ ∫ x, p t x x ∂μ)
    (hub : ∀ t ∈ Ioc 0 t₀, ∫ x, p t x x ∂μ ≤ c₂ * t ^ (-γ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ,
      C₁ * ((n : ℝ) + 1) ^ (1 / γ) ≤ lam n ∧ lam n ≤ C₂ * ((n : ℝ) + 1) ^ (1 / γ) :=
  eigenvalue_asymptotics_of_heatTrace_bounds hmono hlam0 hγ hc₁ hc₂ ht₀ hsum
    (fun t ht ↦ (hlb t ht).trans_eq (integral_diag_heatKernel_eq_tsum_exp (hmercer t ht) hnorm
      hφ_sq (hsum t ht)))
    (fun t ht ↦ (integral_diag_heatKernel_eq_tsum_exp (hmercer t ht) hnorm hφ_sq
      (hsum t ht)).symm.trans_le (hub t ht))

private lemma tsum_rpow_tail_le {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1))) ∧
    ∑' n : ℕ, (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1)) ≤ (N : ℝ) ^ (-q) / q := by
  have hsum_shift : Summable (fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1))) :=
    ((summable_nat_add_iff (N + 1)).mpr <|
      (Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < q + 1)).congr fun k ↦
        (Real.rpow_neg (Nat.cast_nonneg k) _).symm).congr fun n ↦ by congr 1; push_cast; ring
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1) ^ (-(q + 1)) ≤ ((k : ℝ) ^ (-q) - ((k : ℝ) + 1) ^ (-q)) / q := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let f : ℝ → ℝ := fun x ↦ -(x ^ (-q)) / q
    have hcont : ContinuousOn f (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (ContinuousOn.rpow_const (continuousOn_id (s := Icc (k : ℝ) ((k : ℝ) + 1))) fun x hx ↦
        Or.inl (hk_pos.trans_le hx.1).ne').neg.div_const q
    have hderiv : ∀ x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (x ^ (-(q + 1))) x := fun x hx ↦ by
      refine (((hasDerivAt_id' x).rpow_const (Or.inl (hk_pos.trans hx.1).ne')).neg.div_const
        q).congr_deriv ?_
      rw [show -q - 1 = -(q + 1) by ring]; field_simp [hq.ne']
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-(q + 1)))
      (lt_add_one (k : ℝ)) hcont hderiv
    rw [show f ((k : ℝ) + 1) - f (k : ℝ) = ((k : ℝ) ^ (-q) - ((k : ℝ) + 1) ^ (-q)) / q by
      dsimp only [f]; ring, add_sub_cancel_left, div_one] at hslope
    rw [← hslope]; exact Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      ((((n + N : ℕ) : ℝ) ^ (-q)) - (((n + 1 + N : ℕ) : ℝ) ^ (-q))) =
      ((N : ℝ) ^ (-q)) - (((M + N : ℕ) : ℝ) ^ (-q)) := fun M ↦ by
    induction M with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  refine ⟨hsum_shift, hsum_shift.tsum_le_of_sum_le fun s ↦ ?_⟩
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  calc ∑ n ∈ s, (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1))
      ≤ ∑ n ∈ Finset.range M, (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
    _ ≤ ∑ n ∈ Finset.range M,
          ((((n + N : ℕ) : ℝ) ^ (-q) - (((n + 1 + N : ℕ) : ℝ) ^ (-q))) / q) :=
        Finset.sum_le_sum fun n _ ↦ by
          simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using
            hstep (n + N) (hN.trans (Nat.le_add_left N n))
    _ = (((N : ℝ) ^ (-q)) - (((M + N : ℕ) : ℝ) ^ (-q))) / q := by rw [← Finset.sum_div, htel M]
    _ ≤ (N : ℝ) ^ (-q) / q := div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (M + N)) (-q)]) hq.le

private lemma heatTrace_lower_of_le_rpow {lam : ℕ → ℝ} {γ C₂ t₀ t : ℝ} (hγ : 0 < γ)
    (hC₂ : 0 < C₂) (ht : t ∈ Ioc 0 t₀) (hlam : ∀ n : ℕ, lam n ≤ C₂ * ((n : ℝ) + 1) ^ (1 / γ))
    (hsumm : Summable (fun n ↦ Real.exp (-lam n * t))) :
    min (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀)) * C₂ ^ (-γ) * t ^ (-γ) ≤
      ∑' n, Real.exp (-lam n * t) := by
  let b : ℝ := (C₂ * t) ^ (-γ)
  have hb_eq : b = C₂ ^ (-γ) * t ^ (-γ) := Real.mul_rpow hC₂.le ht.1.le
  have hb_nn : 0 ≤ C₂ ^ (-γ) * t ^ (-γ) :=
    mul_nonneg (Real.rpow_nonneg hC₂.le (-γ)) (Real.rpow_nonneg ht.1.le (-γ))
  by_cases hb1 : 1 ≤ b
  · let N : ℕ := Nat.floor b
    have hN_ge : b / 2 ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hb1)
      linarith [Nat.lt_floor_add_one b]
    have hterm : ∀ k ∈ Finset.range N, Real.exp (-1) ≤ Real.exp (-lam k * t) := fun k hk ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hk1_le : (k : ℝ) + 1 ≤ b :=
        (Nat.cast_le.mpr (Finset.mem_range.mp hk) |>.trans
          (Nat.floor_le (Real.rpow_nonneg (mul_pos hC₂ ht.1).le _))).trans_eq' (by push_cast; rfl)
      have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hk1_le
        (show (0 : ℝ) ≤ 1 / γ by positivity)
      have hb_pow : b ^ (1 / γ) = (C₂ * t)⁻¹ := by
        dsimp only [b]; rw [← Real.rpow_mul (mul_pos hC₂ ht.1).le,
          show -γ * (1 / γ) = -1 by field_simp [hγ.ne'], Real.rpow_neg_one]
      rw [hb_pow] at hrpow
      have hC2t := mul_le_mul_of_nonneg_left hrpow (mul_pos hC₂ ht.1).le
      rw [mul_inv_cancel₀ (mul_pos hC₂ ht.1).ne'] at hC2t; nlinarith [hlam k, ht.1]
    have hsum_ge : (N : ℝ) * Real.exp (-1) ≤ ∑' n, Real.exp (-lam n * t) :=
      ((show (N : ℝ) * Real.exp (-1) = ∑ _k ∈ Finset.range N, Real.exp (-1) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]).trans_le
        (Finset.sum_le_sum hterm)).trans <|
        Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ (Real.exp_pos _).le) hsumm
    have hstep1 : min (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀)) * C₂ ^ (-γ) * t ^ (-γ) ≤
        (Real.exp (-1) / 2) * b := by
      rw [hb_eq]; linarith [mul_le_mul_of_nonneg_right
        (min_le_left (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀))) hb_nn]
    exact hstep1.trans <| (show (Real.exp (-1) / 2) * b ≤ (N : ℝ) * Real.exp (-1) by
      nlinarith [Real.exp_pos (-1)]).trans hsum_ge
  · push Not at hb1
    have h0_le : Real.exp (-C₂ * t₀) ≤ Real.exp (-lam 0 * t) := Real.exp_le_exp.mpr <| by
      have hlam0_le : lam 0 ≤ C₂ := by simpa using hlam 0
      nlinarith [ht.1, ht.2, hC₂]
    have hstep1 : min (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀)) * C₂ ^ (-γ) * t ^ (-γ) ≤
        Real.exp (-C₂ * t₀) * b := by
      rw [hb_eq]; linarith [mul_le_mul_of_nonneg_right
        (min_le_right (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀))) hb_nn]
    exact hstep1.trans <| (show Real.exp (-C₂ * t₀) * b ≤ Real.exp (-C₂ * t₀) by
      nlinarith [Real.exp_pos (-C₂ * t₀)]).trans <|
      h0_le.trans (hsumm.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)

private lemma heatTrace_upper_of_rpow_le {lam : ℕ → ℝ} {γ C₁ : ℝ} (hγ : 0 < γ) (hC₁ : 0 < C₁)
    (hlam : ∀ n : ℕ, C₁ * ((n : ℝ) + 1) ^ (1 / γ) ≤ lam n) :
    (∀ t, 0 < t → Summable (fun n ↦ Real.exp (-lam n * t))) ∧
    ∃ c₂ > 0, ∀ t, 0 < t → ∑' n, Real.exp (-lam n * t) ≤ c₂ * t ^ (-γ) := by
  let m : ℕ := Nat.floor γ + 1
  have hm_gt : γ < (m : ℝ) := by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one γ
  let q : ℝ := (m : ℝ) / γ - 1
  have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, one_lt_div hγ]; exact hm_gt
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_bound : ∀ t : ℝ, 0 < t → ∀ n : ℕ, Real.exp (-lam n * t) ≤
      (m.factorial : ℝ) * (C₁ * t) ^ (-(m : ℝ)) * ((n : ℝ) + 1) ^ (-(q + 1)) := fun t ht n ↦ by
    have ha_pos : 0 < C₁ * t := mul_pos hC₁ ht
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let u : ℝ := C₁ * t * ((n : ℝ) + 1) ^ (1 / γ)
    have hu_pos : 0 < u := mul_pos ha_pos (Real.rpow_pos_of_pos hn1_pos _)
    have h1 : Real.exp (-lam n * t) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by dsimp only [u]; nlinarith [hlam n, ht])
    have h3 : Real.exp (-u) ≤ (m.factorial : ℝ) * u ^ (-(m : ℝ)) := by
      rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
      have hmul := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp u hu_pos.le m)
        (inv_nonneg.mpr (Real.exp_pos u).le)
      rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hmul
      have h4 := mul_le_mul_of_nonneg_left hmul hfact_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hfact_pos.ne', mul_one] at h4
      exact (show (Real.exp u)⁻¹ = (u ^ m * (Real.exp u)⁻¹) * (u ^ m)⁻¹ by
        field_simp [(pow_pos hu_pos m).ne']).trans_le <|
        mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (pow_pos hu_pos m).le)
    refine h1.trans (h3.trans_eq ?_)
    dsimp only [u]
    rw [Real.mul_rpow ha_pos.le (Real.rpow_nonneg hn1_pos.le _), ← Real.rpow_mul hn1_pos.le,
      show (1 / γ) * (-(m : ℝ)) = -(q + 1) by dsimp only [q]; field_simp [hγ.ne']; ring, mul_assoc]
  have hsumm_all : ∀ t, 0 < t → Summable (fun n ↦ Real.exp (-lam n * t)) := fun t ht ↦ by
    have hshift : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(q + 1))) := by
      rw [← summable_nat_add_iff 1]; exact (tsum_rpow_tail_le hq_pos (N := 1) le_rfl).1
    exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (hexp_bound t ht)
      (hshift.mul_left _)
  let K_up : ℝ := max (1 + (m.factorial : ℝ) * 2 ^ q / q) ((m.factorial : ℝ) * (1 + 1 / q))
  refine ⟨hsumm_all, K_up * C₁ ^ (-γ),
    mul_pos (lt_max_of_lt_left (by positivity)) (Real.rpow_pos_of_pos hC₁ _), fun t ht ↦ ?_⟩
  let a : ℝ := C₁ * t; have ha_pos : 0 < a := mul_pos hC₁ ht
  have ha_eq : a ^ (-γ) = C₁ ^ (-γ) * t ^ (-γ) := Real.mul_rpow hC₁.le ht.le
  have htail_N : ∀ N : ℕ, 1 ≤ N → ∑' n, Real.exp (-lam (n + N) * t) ≤
      ((m.factorial : ℝ) * a ^ (-(m : ℝ))) * ((N : ℝ) ^ (-q) / q) := fun N hN ↦ by
    obtain ⟨htail_s, htail_le⟩ := tsum_rpow_tail_le hq_pos hN
    have h1 : ∑' n, Real.exp (-lam (n + N) * t) ≤
        ((m.factorial : ℝ) * a ^ (-(m : ℝ))) * ∑' n, (((n + N : ℕ) : ℝ) + 1) ^ (-(q + 1)) := by
      rw [← tsum_mul_left]
      exact ((summable_nat_add_iff N).mpr (hsumm_all t ht)).tsum_le_tsum
        (fun n ↦ hexp_bound t ht (n + N)) (htail_s.mul_left _)
    exact h1.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
  by_cases ha1 : 1 ≤ a ^ (-γ)
  · let N : ℕ := Nat.floor (a ^ (-γ))
    have hN_ge1 : 1 ≤ N := Nat.le_floor (by simpa using ha1)
    have hN_half : a ^ (-γ) / 2 ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith [Nat.lt_floor_add_one (a ^ (-γ))]
    have hhead : ∑ k ∈ Finset.range N, Real.exp (-lam k * t) ≤ a ^ (-γ) := by
      have h1 : ∑ k ∈ Finset.range N, Real.exp (-lam k * t) ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Real.exp_le_one_iff.mpr <| by
          nlinarith [(mul_pos hC₁ (by positivity)).trans_le (hlam k), ht]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (Nat.floor_le (Real.rpow_nonneg ha_pos.le _))
    have hN_rpow := Real.rpow_le_rpow_of_nonpos
      (half_pos (Real.rpow_pos_of_pos ha_pos _)) hN_half (neg_nonpos.mpr hq_pos.le)
    rw [Real.div_rpow (Real.rpow_nonneg ha_pos.le _) zero_le_two, ← Real.rpow_mul ha_pos.le,
      Real.rpow_neg zero_le_two, div_inv_eq_mul, show (-γ) * (-q) = q * γ by ring,
      mul_comm] at hN_rpow
    have hcomb : a ^ (-(m : ℝ)) * a ^ (q * γ) = a ^ (-γ) := by
      rw [← Real.rpow_add ha_pos]; congr 1; dsimp only [q]; field_simp [hγ.ne']; ring
    have htail_exp : ∑' n, Real.exp (-lam (n + N) * t) ≤
        ((m.factorial : ℝ) * 2 ^ q / q) * a ^ (-γ) :=
      ((htail_N N hN_ge1).trans <| mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hN_rpow hq_pos.le) (by positivity)).trans_eq
        (by rw [← hcomb]; ring)
    have hmax := le_max_left (1 + (m.factorial : ℝ) * 2 ^ q / q) ((m.factorial : ℝ) * (1 + 1 / q))
    calc ∑' n, Real.exp (-lam n * t)
        = (∑ k ∈ Finset.range N, Real.exp (-lam k * t)) + ∑' n, Real.exp (-lam (n + N) * t) :=
          (Summable.sum_add_tsum_nat_add N (hsumm_all t ht)).symm
      _ ≤ K_up * a ^ (-γ) := by nlinarith [Real.rpow_nonneg ha_pos.le (-γ)]
      _ = K_up * C₁ ^ (-γ) * t ^ (-γ) := by rw [ha_eq]; ring
  · push Not at ha1
    have ha_gt1 : 1 < a := by
      by_contra hle; push Not at hle
      linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha_pos hle (neg_nonpos.mpr hγ.le)]
    have ham_le : a ^ (-(m : ℝ)) ≤ a ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le ha_gt1.le (by linarith)
    have h0_le : Real.exp (-lam 0 * t) ≤ (m.factorial : ℝ) * a ^ (-γ) := by
      have h := hexp_bound t ht 0
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left ham_le hfact_pos.le)
    have htail_exp : ∑' n, Real.exp (-lam (n + 1) * t) ≤ ((m.factorial : ℝ) / q) * a ^ (-γ) := by
      have h1 := htail_N 1 le_rfl; simp only [Nat.cast_one, Real.one_rpow] at h1
      exact h1.trans <| (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ham_le hfact_pos.le) (by positivity)).trans_eq (by ring)
    calc ∑' n, Real.exp (-lam n * t)
        = Real.exp (-lam 0 * t) + ∑' n, Real.exp (-lam (n + 1) * t) := by
          simpa [Finset.sum_range_one] using (Summable.sum_add_tsum_nat_add 1 (hsumm_all t ht)).symm
      _ ≤ ((m.factorial : ℝ) * (1 + 1 / q)) * a ^ (-γ) := by
          have : (m.factorial : ℝ) * a ^ (-γ) + (m.factorial : ℝ) / q * a ^ (-γ) =
              (m.factorial : ℝ) * (1 + 1 / q) * a ^ (-γ) := by ring
          linarith
      _ ≤ K_up * a ^ (-γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_pos.le _)
      _ = K_up * C₁ ^ (-γ) * t ^ (-γ) := by rw [ha_eq]; ring

/-- Converse heat-trace asymptotics: two-sided power-law eigenvalue asymptotics imply heat-trace
summability and two-sided bounds $c_1 t^{-\gamma} \le \sum_{n=0}^\infty e^{-\lambda_n t} \le
c_2 t^{-\gamma}$ on $(0, t_0]$. -/
theorem heatTrace_asymptotics_of_eigenvalue_bounds {lam : ℕ → ℝ} {γ C₁ C₂ t₀ : ℝ}
    (hγ : 0 < γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlam : ∀ n : ℕ, C₁ * ((n : ℝ) + 1) ^ (1 / γ) ≤ lam n ∧ lam n ≤ C₂ * ((n : ℝ) + 1) ^ (1 / γ)) :
    (∀ t, 0 < t → Summable (fun n ↦ Real.exp (-lam n * t))) ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ∈ Ioc 0 t₀,
      c₁ * t ^ (-γ) ≤ ∑' n, Real.exp (-lam n * t) ∧
      ∑' n, Real.exp (-lam n * t) ≤ c₂ * t ^ (-γ) := by
  obtain ⟨hsumm, c₂, hc₂_pos, hub⟩ := heatTrace_upper_of_rpow_le hγ hC₁ fun n ↦ (hlam n).1
  refine ⟨hsumm, min (Real.exp (-1) / 2) (Real.exp (-C₂ * t₀)) * C₂ ^ (-γ),
    mul_pos (lt_min (div_pos (Real.exp_pos _) two_pos) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hC₂ _), c₂, hc₂_pos, fun t ht ↦
    ⟨heatTrace_lower_of_le_rpow hγ hC₂ ht (fun n ↦ (hlam n).2) (hsumm t ht.1), hub t ht.1⟩⟩
end MercerAndEigenvalueAsymptotics

section Witnesses
private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f false + f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [add_comm]

/-- Active Perron–Frobenius witness on `Bool` with symmetric strictly positive kernel
$k(x, y) = 2$ if $x = y$ else $1$, showing simplicity of $\mu_1 = 3$ with $\varphi \equiv 1$. -/
theorem exists_groundState_bool_witness :
    let μ : Measure Bool := Measure.count
    let k : Bool → Bool → ℝ := fun x y ↦ if x = y then 2 else 1
    let φ : Bool → ℝ := fun _ ↦ 1
    (∀ x y, 0 < k x y) ∧ (∀ x, ∫ y, k x y * φ y ∂μ = 3 * φ x) ∧
    (∀ ψ : Bool → ℝ, (∀ x, ∫ y, k x y * ψ y ∂μ = 3 * ψ x) → ∃ c : ℝ, ∀ x, ψ x = c * φ x) := by
  intro μ k φ
  have hk_pos : ∀ x y, 0 < k x y := fun x y ↦ by dsimp only [k]; split_ifs <;> norm_num
  have hT_eval : ∀ (g : Bool → ℝ) (x : Bool), ∫ y, k x y * g y ∂μ = 2 * g x + g (!x) := by
    intro g x; rw [integral_count_bool]
    cases x
    · simp only [k, reduceCtorEq, ↓reduceIte, Bool.not_false, one_mul]
    · simp only [k, reduceCtorEq, ↓reduceIte, Bool.not_true, one_mul]; ring
  have hφ_eig : ∀ x, ∫ y, k x y * φ y ∂μ = 3 * φ x := fun x ↦ by
    rw [hT_eval]; dsimp only [φ]; ring
  have hvar : ∀ g : Bool → ℝ,
      ∫ x, |g x| * (∫ y, k x y * |g y| ∂μ) ∂μ ≤ 3 * ∫ x, |g x| ^ 2 ∂μ := fun g ↦ by
    simp_rw [hT_eval]; rw [integral_count_bool, integral_count_bool]
    simp only [Bool.not_false, Bool.not_true, sq_abs]
    nlinarith [sq_nonneg (|g false| - |g true|), sq_abs (g false), sq_abs (g true)]
  refine ⟨hk_pos, hφ_eig, fun ψ hψ_eig ↦ groundState_simple_of_pos_kernel (by norm_num) hk_pos
    hφ_eig hψ_eig (by rw [integral_count_bool]; dsimp only [φ]; norm_num)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) Integrable.of_finite (fun g _ _ ↦ hvar g)⟩

/-- Positive witness for heat-trace and eigenvalue asymptotics: $\lambda_n = (n + 1)^{1 / \gamma}$
yields $\sum_{n=0}^\infty e^{-\lambda_n t} \asymp t^{-\gamma}$ on $(0, t_0]$. -/
theorem exists_heatTrace_asymptotics_rpow_witness {γ t₀ : ℝ} (hγ : 0 < γ) :
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 / γ)
    (∀ t, 0 < t → Summable (fun n ↦ Real.exp (-lam n * t))) ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ∈ Ioc 0 t₀,
      c₁ * t ^ (-γ) ≤ ∑' n, Real.exp (-lam n * t) ∧
      ∑' n, Real.exp (-lam n * t) ≤ c₂ * t ^ (-γ) :=
  heatTrace_asymptotics_of_eigenvalue_bounds hγ zero_lt_one zero_lt_one
    (fun n ↦ ⟨by simp, by simp⟩)

/-- Sharpness witness for heat-trace summability: the constant spectrum $\lambda_n = 1$ fails to
be heat-trace summable at every $t \in \mathbb{R}$. -/
theorem not_summable_heatTrace_const_eigenvalues {t : ℝ} :
    ¬ Summable (fun _ : ℕ ↦ Real.exp (-(1 : ℝ) * t)) :=
  fun h ↦ (Real.exp_pos (-(1 : ℝ) * t)).ne'
    (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
end Witnesses

end ProbabilityTheory
