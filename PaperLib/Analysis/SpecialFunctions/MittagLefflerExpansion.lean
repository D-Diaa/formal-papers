module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SectorBounds

/-!
# Exponential Sectorial Asymptotics of Mittag-Leffler Functions

Develops the exponential leading term $\Phi_{\alpha, \beta}(z) = \alpha^{-1} z^{(1 - \beta)/\alpha}
\exp(z^{1/\alpha})$, the contour-shifted Hankel integral representation with Cauchy residue
extraction, and Podlubny's arbitrary-order exponential sectorial asymptotic expansion of the
two-parameter Mittag-Leffler function $E_{\alpha, \beta}(z)$ in the interior/boundary sector
$|\arg z| \le \mu$ for $0 < \alpha < 2$, $\beta \in \mathbb{C}$, and
$\frac{\alpha\pi}{2} < \mu < \min(\pi, \pi\alpha)$, together with critical-ray modulus limits and
unstable-sector exponential growth corollaries for $E_\alpha(z)$.

## Main declarations

- `Complex.mittagLefflerExpLead`, `Complex.mittagLefflerExpLead_def`,
  `Complex.mittagLefflerExpLead_one_right`, `Complex.mittagLefflerExpLead_one_one`,
  `Complex.mittagLefflerExpLead_eq_of_ne_zero`, `Complex.inv_mul_mittagLefflerExpLead_sub`,
  `Complex.norm_mittagLefflerExpLead_ofReal`,
  `Complex.norm_mittagLefflerExpLead_of_abs_arg_eq`: exponential leading term
  $\Phi_{\alpha, \beta}(z)$, parameter-shift invariance, and modulus formulas.
- `Complex.mittagLeffler_sub_mittagLefflerExpLead_eq_sum_add`: exact $p$-term parameter-shift
  identity for $E_{\alpha, \beta}(z) - \Phi_{\alpha, \beta}(z)$.
- `Complex.mittagLeffler_eq_mittagLefflerExpLead_add_hankel`: contour-shifted Hankel integral
  representation of $E_{\alpha, \beta}(z)$ in the interior sector $|\arg z| < \alpha\varphi$.
- `Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le`,
  `Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_add_sum_le`,
  `Complex.exists_norm_mittagLefflerOne_sub_exp_sub_inv_Gamma_le`: Podlubny's $p = 0$, general-$p$,
  and $p = 1, \beta = 1$ exponential sectorial asymptotic remainder bounds.
- `Complex.norm_polar_ray`, `Complex.arg_polar_ray`, `Complex.cpow_inv_polar_ray`,
  `Complex.cpow_inv_boundary_ray`, `Complex.tendsto_norm_mittagLefflerOne_boundary_ray`,
  `Complex.tendsto_norm_sq_mittagLefflerOne_boundary_ray`,
  `Complex.tendsto_norm_mittagLefflerOne_unstable_ray_atTop`: polar-ray norm/argument/fractional
  power identities, critical boundary-ray modulus limit
  $\lim_{t \to \infty} \|E_\alpha(r \mathrm{e}^{\mathrm{i}\alpha\pi/2} t^\alpha)\| = \alpha^{-1}$,
  and unstable-sector divergence.
- `Complex.mittagLeffler_one_one_sub_mittagLefflerExpLead`,
  `Complex.tendsto_norm_mittagLefflerOne_half_boundary_ray`: concrete $\alpha = 1$ exact-vanishing
  and $\alpha = 1/2$ boundary-ray limit witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Complex

/-! ### 1. Exponential Leading Term and Parameter-Shift Invariance -/

/-- Exponential leading term
$\Phi_{\alpha, \beta}(z) = \alpha^{-1} z^{(1 - \beta)/\alpha} \exp(z^{1/\alpha})$ in the interior
sectorial asymptotic expansion of $E_{\alpha, \beta}(z)$. -/
noncomputable def mittagLefflerExpLead (α β z : ℂ) : ℂ :=
  α⁻¹ * z ^ ((1 - β) / α) * Complex.exp (z ^ α⁻¹)

/-- Definitional unfolding of `Complex.mittagLefflerExpLead`. -/
lemma mittagLefflerExpLead_def (α β z : ℂ) :
    mittagLefflerExpLead α β z = α⁻¹ * z ^ ((1 - β) / α) * Complex.exp (z ^ α⁻¹) := by rfl

/-- At $\beta = 1$, the power factor $z^{(1 - \beta)/\alpha}$ simplifies to $1$, giving
$\Phi_{\alpha, 1}(z) = \alpha^{-1} \exp(z^{1/\alpha})$. -/
@[simp] theorem mittagLefflerExpLead_one_right (α z : ℂ) :
    mittagLefflerExpLead α 1 z = α⁻¹ * Complex.exp (z ^ α⁻¹) := by
  simp [mittagLefflerExpLead_def]

/-- At $\alpha = 1, \beta = 1$, the exponential leading term reduces to $\exp(z)$. -/
theorem mittagLefflerExpLead_one_one (z : ℂ) :
    mittagLefflerExpLead 1 1 z = Complex.exp z := by
  simp [mittagLefflerExpLead_def]

/-- Log-polar form of `Complex.mittagLefflerExpLead` for $z \neq 0$:
$\Phi_{\alpha, \beta}(z) = \alpha^{-1} \exp\bigl(\exp(\log z / \alpha) + (1 - \beta)(\log z /
\alpha)\bigr)$. -/
theorem mittagLefflerExpLead_eq_of_ne_zero (α β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    mittagLefflerExpLead α β z =
      α⁻¹ * Complex.exp (Complex.exp (Complex.log z / α) + (1 - β) * (Complex.log z / α)) := by
  rw [mittagLefflerExpLead_def, mul_assoc, Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 2
  simp only [div_eq_mul_inv]
  ring

/-- Parameter-shift invariance of the exponential leading term: for $\alpha \neq 0$ and $z \neq 0$,
$z^{-1} \Phi_{\alpha, \beta - \alpha}(z) = \Phi_{\alpha, \beta}(z)$. -/
theorem inv_mul_mittagLefflerExpLead_sub {α : ℂ} (hα : α ≠ 0) (β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * mittagLefflerExpLead α (β - α) z = mittagLefflerExpLead α β z := by
  have hz_inv : z⁻¹ = Complex.exp (-Complex.log z) := by
    rw [Complex.exp_neg, Complex.exp_log hz]
  rw [mittagLefflerExpLead_eq_of_ne_zero α (β - α) hz,
    mittagLefflerExpLead_eq_of_ne_zero α β hz, hz_inv,
    mul_left_comm (Complex.exp (-Complex.log z)), ← Complex.exp_add]
  congr 2
  have h1 : 1 - (β - α) = (1 - β) + α := by ring
  rw [h1, add_mul, mul_div_cancel₀ _ hα]
  ring

/-- Modulus of the exponential leading term for real parameters $\alpha > 0$, $\beta \in
\mathbb{R}$, and $z \neq 0$:
$\|\Phi_{\alpha, \beta}(z)\| = \alpha^{-1} \|z\|^{(1 - \beta)/\alpha}
\exp\bigl(\|z\|^{1/\alpha}\cos(\arg z / \alpha)\bigr)$. -/
theorem norm_mittagLefflerExpLead_ofReal {α : ℝ} (hα : 0 < α) (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖mittagLefflerExpLead (α : ℂ) (β : ℂ) z‖ =
      α⁻¹ * ‖z‖ ^ ((1 - β) / α) * Real.exp (‖z‖ ^ α⁻¹ * Real.cos (z.arg / α)) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [mittagLefflerExpLead_eq_of_ne_zero (α : ℂ) (β : ℂ) hz, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.norm_exp]
  let w₀ : ℂ := Complex.log z / (α : ℂ)
  change α⁻¹ * Real.exp (Complex.exp w₀ + (1 - (β : ℂ)) * w₀).re = _
  have hw₀_re : w₀.re = Real.log ‖z‖ / α := by
    dsimp only [w₀]; rw [Complex.div_ofReal_re, Complex.log_re]
  have hw₀_im : w₀.im = z.arg / α := by
    dsimp only [w₀]; rw [Complex.div_ofReal_im, Complex.log_im]
  have hexp_re : (Complex.exp w₀).re = ‖z‖ ^ α⁻¹ * Real.cos (z.arg / α) := by
    rw [Complex.exp_re, hw₀_re, hw₀_im, Real.rpow_def_of_pos hpos, div_eq_mul_inv]
  have hmul_re : ((1 - (β : ℂ)) * w₀).re = Real.log ‖z‖ * ((1 - β) / α) := by
    rw [Complex.mul_re, hw₀_re, hw₀_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im, Complex.one_im,
      Complex.ofReal_im, sub_self, zero_mul, sub_zero]
    ring
  rw [Complex.add_re, hexp_re, hmul_re, Real.exp_add, ← Real.rpow_def_of_pos hpos]
  ring

/-- Along the critical Stokes rays $|\arg z| = \alpha \pi / 2$ ($\alpha > 0$, $\beta \in
\mathbb{R}$, $z \neq 0$), the exponential factor in $\Phi_{\alpha, \beta}(z)$ has unit modulus and
$\|\Phi_{\alpha, \beta}(z)\| = \alpha^{-1} \|z\|^{(1 - \beta)/\alpha}$. -/
theorem norm_mittagLefflerExpLead_of_abs_arg_eq {α : ℝ} (hα : 0 < α) (β : ℝ) {z : ℂ}
    (hz : z ≠ 0) (harg : |z.arg| = α * π / 2) :
    ‖mittagLefflerExpLead (α : ℂ) (β : ℂ) z‖ = α⁻¹ * ‖z‖ ^ ((1 - β) / α) := by
  have hdiv : α * π / 2 / α = π / 2 := by
    have hne : α ≠ 0 := hα.ne'
    field_simp [hne]
  rw [norm_mittagLefflerExpLead_ofReal hα β hz, ← Real.cos_abs (z.arg / α), abs_div,
    abs_of_pos hα, harg, hdiv, Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one]

/-! ### 2. Exact $p$-Term Parameter-Shift Recurrence -/

/-- Exact $p$-term parameter-shift recurrence for $E_{\alpha, \beta}(z) - \Phi_{\alpha, \beta}(z)$:
for $\mathrm{Re}(\alpha) > 0$, $\beta \in \mathbb{C}$, $p \in \mathbb{N}$, and $z \neq 0$,
$$E_{\alpha, \beta}(z) - \Phi_{\alpha, \beta}(z) =
  -\sum_{k=1}^p \frac{z^{-k}}{\Gamma(\beta - \alpha k)} +
  z^{-p}\bigl(E_{\alpha, \beta - \alpha p}(z) - \Phi_{\alpha, \beta - \alpha p}(z)\bigr).$$ -/
theorem mittagLeffler_sub_mittagLefflerExpLead_eq_sum_add {α : ℂ} (hα : 0 < α.re) (β : ℂ) (p : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    mittagLeffler α β z - mittagLefflerExpLead α β z =
      -(∑ k ∈ Finset.Icc 1 p, z ^ (-(k : ℤ)) / Complex.Gamma (β - α * (k : ℂ))) +
        z ^ (-(p : ℤ)) *
          (mittagLeffler α (β - α * (p : ℂ)) z - mittagLefflerExpLead α (β - α * (p : ℂ)) z) := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  induction p with
  | zero => simp
  | succ p ih =>
    let β' : ℂ := β - α * ((p + 1 : ℕ) : ℂ)
    have hparam : α + β' = β - α * (p : ℂ) := by dsimp only [β']; push_cast; ring
    have hml_shift := mul_mittagLeffler_add_left hα β' z
    rw [hparam] at hml_shift
    have hml_step : mittagLeffler α (β - α * (p : ℂ)) z =
        z⁻¹ * mittagLeffler α β' z - z⁻¹ / Complex.Gamma β' := by
      have hmul := congrArg (fun w : ℂ ↦ z⁻¹ * w) hml_shift
      change z⁻¹ * (z * mittagLeffler α (β - α * (p : ℂ)) z) =
        z⁻¹ * (mittagLeffler α β' z - (Complex.Gamma β')⁻¹) at hmul
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_sub, ← div_eq_mul_inv] at hmul
      exact hmul
    have hexp_step : mittagLefflerExpLead α (β - α * (p : ℂ)) z =
        z⁻¹ * mittagLefflerExpLead α β' z := by
      have hsub : (β - α * (p : ℂ)) - α = β' := by dsimp only [β']; push_cast; ring
      rw [← hsub, inv_mul_mittagLefflerExpLead_sub hα_ne (β - α * (p : ℂ)) hz]
    have hzpow : z ^ (-((p + 1 : ℕ) : ℤ)) = z ^ (-(p : ℤ)) * z⁻¹ := by
      rw [show (-((p + 1 : ℕ) : ℤ)) = -(p : ℤ) + (-1 : ℤ) by push_cast; ring,
        zpow_add₀ hz, zpow_neg_one]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), ih, hml_step, hexp_step, hzpow]
    dsimp only [β']
    ring

/-! ### 3. Contour-Shifted Hankel Integral and Cauchy Residue Extraction -/

private lemma re_exp_add_mul_I (u θ : ℝ) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_exp_exp_add_mul (c : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) + c * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c.re * u - c.im * θ) := by
  rw [Complex.norm_exp, Complex.add_re, re_exp_add_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring_nf

private lemma tendsto_mul_exp_add_mul_atBot {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + M * u) atTop atBot := by
  have hzero : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ κ + M * (u / Real.exp u)) atTop (𝓝 κ) := by
    simpa using tendsto_const_nhds.add hzero
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hexp]

private lemma integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  have hdom : ∀ᶠ u : ℝ in atTop, Real.exp (κ * Real.exp u + M * u) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_mul_exp_add_mul_atBot hκ (M + 1)).eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a R
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
  exact h1.union h2

private lemma integrableOn_hankelGamma_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + c * ((u : ℂ) + (σ : ℂ) * I)))
      (Set.Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hdom := (integrableOn_exp_superexp_Ioi hκ c.re a).const_mul (Real.exp (-c.im * σ))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_exp_exp_add_mul, hcos, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma integrableOn_hankelGamma_neg_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c * ((u : ℂ) - (φ : ℂ) * I)))
      (Set.Ioi a) := by
  have h := integrableOn_hankelGamma_ray hφ₁ hφ₂ a c (-φ) (Or.inr rfl)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [sub_eq_add_neg]

private lemma ml_term_tsum_eq_of_norm_lt_exp {α : ℝ} (hα : 0 < α) {a : ℝ} (β z w : ℂ)
    (hw : a ≤ w.re) (hz : ‖z‖ < Real.exp (α * a)) :
    (∑' n : ℕ, z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z) := by
  let q : ℂ := z * Complex.exp (-((α : ℂ) * w))
  have hq : ‖q‖ < 1 := by
    calc ‖q‖ = ‖z‖ * Real.exp (-(α * w.re)) := by
          dsimp only [q]
          rw [norm_mul, Complex.norm_exp]
          simp [Complex.mul_re]
      _ ≤ ‖z‖ * Real.exp (-(α * a)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg z)
      _ < Real.exp (α * a) * Real.exp (-(α * a)) :=
          mul_lt_mul_of_pos_right hz (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hterm : ∀ n : ℕ,
      z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
        Complex.exp (Complex.exp w + (1 - β) * w) * q ^ n := by
    intro n; dsimp only [q]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hr : Complex.exp (Complex.exp w + (1 - β) * w) *
        (z ^ n * Complex.exp (n * -((α : ℂ) * w))) =
        z ^ n * (Complex.exp (Complex.exp w + (1 - β) * w) *
          Complex.exp (n * -((α : ℂ) * w))) := by ring
    rw [hr, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have h1q : 1 - q = (Complex.exp ((α : ℂ) * w) - z) * Complex.exp (-((α : ℂ) * w)) := by
    dsimp only [q]; rw [sub_mul, ← Complex.exp_add]; simp
  have hnum : Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) =
      Complex.exp (Complex.exp w + (1 - β) * w) * Complex.exp ((α : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]
  ring

private lemma tsum_integral_ml_piece_of_norm_lt_exp {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 ≤ a)
    (hγ_re : ∀ t ∈ s, a ≤ (γ t).re) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * a))
    (hbase : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s) :
    (Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) ∧
    (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z) := by
  let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)
  let g : ℕ → ℝ → ℂ := fun n t ↦ z ^ n *
    Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)
  let r : ℝ := ‖z‖ * Real.exp (-(α * a))
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    calc ‖z‖ * Real.exp (-(α * a)) < Real.exp (α * a) * Real.exp (-(α * a)) :=
          mul_lt_mul_of_pos_right hz (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hterm_norm : ∀ n : ℕ, ∀ t ∈ s,
      ‖Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖ ≤
        (Real.exp (-(α * a))) ^ n * ‖base t‖ := by
    intro n t ht
    have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        base t * Complex.exp (-((α : ℂ) * n * γ t)) := by
      dsimp only [base]; rw [← Complex.exp_add]; congr 1; ring
    rw [hfac, norm_mul, Complex.norm_exp (-((α : ℂ) * n * γ t)), mul_comm]
    have hre : (-((α : ℂ) * (n : ℂ) * γ t)).re = -(α * (n : ℝ) * (γ t).re) := by
      simp [Complex.mul_re]
    rw [hre, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h1 : α * (n : ℝ) * a ≤ α * (n : ℝ) * (γ t).re :=
      mul_le_mul_of_nonneg_left (hγ_re t ht) (mul_nonneg hα.le (Nat.cast_nonneg n))
    linarith
  have hterm_le_base : ∀ n : ℕ, ∀ t ∈ s,
      ‖Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖ ≤ ‖base t‖ := by
    intro n t ht
    refine (hterm_norm n t ht).trans ?_
    have hexp_le : (Real.exp (-(α * a))) ^ n ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ha)))
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  have hgn_le : ∀ n : ℕ, ∀ t ∈ s, ‖g n t‖ ≤ r ^ n * ‖base t‖ := by
    intro n t ht
    dsimp only [g, r]
    rw [norm_mul, norm_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hterm_norm n t ht) (by positivity)
  have hpiece_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) s := fun n ↦
    hbase.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (by filter_upwards [ae_restrict_mem hs] with t ht; exact hterm_le_base n t ht)
  have hsum_nn : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr_nn hr_lt
  have hsum : Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ r ^ n * ∫ t in s, ‖base t‖)
      (hsum_nn.mul_right _) fun n ↦ ?_
    calc ‖z ^ n * ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖
        = ‖∫ t in s, g n t‖ := by dsimp only [g]; rw [integral_const_mul]
      _ ≤ ∫ t in s, ‖g n t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in s, r ^ n * ‖base t‖ :=
          setIntegral_mono_on ((hpiece_int n).const_mul _).norm (hbase.norm.const_mul _) hs
            fun t ht ↦ hgn_le n t ht
      _ = r ^ n * ∫ t in s, ‖base t‖ := integral_const_mul _ _
  refine ⟨hsum, ?_⟩
  have hlintegral_sum : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≠ ⊤ := by
    have hle : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, r ^ n) * ∫⁻ t in s, ‖base t‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hgn_le n t ht)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict s) (f := g)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)) hlintegral_sum
  have hlhs : (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∑' n : ℕ, ∫ t in s, g n t := by
    congr 1; ext n; rw [← integral_const_mul]
  rw [hlhs, ← htsum]
  exact setIntegral_congr_fun hs fun t ht ↦
    ml_term_tsum_eq_of_norm_lt_exp hα β z (γ t) (hγ_re t ht) hz

private lemma mittagLeffler_eq_hankel_of_norm_lt_exp {α φ : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) {a : ℝ} (ha : 0 ≤ a) (β z : ℂ)
    (hz : ‖z‖ < Real.exp (α * a)) :
    mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral a φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hml : mittagLeffler (α : ℂ) β z =
      (2 * (π : ℂ) * I)⁻¹ * ∑' n : ℕ,
        z ^ n * hankelLogPolarIntegral a φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) := by
    rw [mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv, inv_Gamma_eq_hankelLogPolarIntegral a hφ₁ hφ₂ ((α : ℂ) * n + β)]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_ml_piece_of_norm_lt_exp (s := Set.Ioi a) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) hα ha
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelGamma_ray hφ₁ hφ₂ a (1 - β) φ (Or.inl rfl))
  have hneg := tsum_integral_ml_piece_of_norm_lt_exp (s := Set.Ioi a) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) hα ha
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ a (1 - β))
  have harc := tsum_integral_ml_piece_of_norm_lt_exp (s := Set.Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (a : ℂ) + (θ : ℂ) * I) (by fun_prop) hα ha
    (fun _ _ ↦ by simp) β z hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hterm_split : ∀ n : ℕ,
      z ^ n * hankelLogPolarIntegral a φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      (z ^ n * ∫ u in Set.Ioi a,
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) + (φ : ℂ) * I))) -
      (z ^ n * ∫ u in Set.Ioi a,
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) - (φ : ℂ) * I))) +
      I * (z ^ n * ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((a : ℂ) + (θ : ℂ) * I))) := by
    intro n; rw [hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]; ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left I), hpos.1.tsum_sub hneg.1, tsum_mul_left,
    hpos.2, hneg.2, harc.2, hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

private lemma cos_sub_le_cos_of_abs_le_of_abs_ge {ψ r γ θ : ℝ}
    (hψr : ψ < r) (hr : r ≤ π) (hγ : |γ| ≤ ψ) (hθ_lo : r ≤ |θ|) (hθ_hi : |θ| ≤ π) :
    Real.cos (γ - θ) ≤ Real.cos (r - ψ) := by
  rw [← Real.cos_abs (γ - θ), abs_sub_comm]
  rcases le_or_gt |θ - γ| π with hle | hgt
  · refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle ?_
    linarith [abs_sub_abs_le_abs_sub θ γ]
  · have hsum : |θ - γ| ≤ π + ψ := (abs_sub θ γ).trans (add_le_add hθ_hi hγ)
    rw [← Real.cos_two_pi_sub |θ - γ|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma mul_add_le_norm_exp_mul_I_sub_of_abs_arg_le {ψ r t θ : ℝ} {z : ℂ}
    (hψr : ψ < r) (hr : r ≤ π) (ht : 0 ≤ t) (hθ_lo : r ≤ |θ|) (hθ_hi : |θ| ≤ π)
    (hz : |z.arg| ≤ ψ) :
    ((1 - Real.cos (r - ψ)) / 2) * (‖z‖ + t) ≤ ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ := by
  let c : ℝ := (1 - Real.cos (r - ψ)) / 2
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ = ‖s + (t : ℂ)‖ := by
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = _ := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    rw [hnorm_s]
    have hre_s : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      dsimp only [s]
      rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
        Real.cos_sub]
      ring
    rw [hre_s, show 2 * c - 1 = -Real.cos (r - ψ) by dsimp only [c]; ring]
    have hcos := cos_sub_le_cos_of_abs_le_of_abs_ge hψr hr hz hθ_lo hθ_hi
    nlinarith [norm_nonneg z]
  rw [hnorm_eq, ← hnorm_s]
  exact Complex.mul_norm_add_le_norm_add_ofReal
    (by linarith [Real.cos_le_one (r - ψ)])
    (by linarith [Real.neg_one_le_cos (r - ψ)]) ht hs_re

private lemma norm_exp_alpha_ray_sub_ge {α φ ψ : ℝ} {z : ℂ}
    (hα : 0 < α) (hφ_pos : 0 < φ) (hψ : ψ < α * φ) (hαφ : α * φ ≤ π) (hz : |z.arg| ≤ ψ)
    {u σ : ℝ} (hu : 0 ≤ u) (hσ : σ = φ ∨ σ = -φ) :
    ((1 - Real.cos (α * φ - ψ)) / 2) * (1 + ‖z‖) ≤
      ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ := by
  have hexp : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) =
      ((Real.exp (α * u) : ℝ) : ℂ) * Complex.exp (((α * σ : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hexp]
  have hθ_abs : |α * σ| = α * φ := by
    rw [abs_mul, abs_of_pos hα]
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hφ_pos]
  have hbd := mul_add_le_norm_exp_mul_I_sub_of_abs_arg_le hψ hαφ (Real.exp_pos (α * u)).le
    (by rw [hθ_abs]) (by rw [hθ_abs]; exact hαφ) hz
  have hexp_ge : 1 ≤ Real.exp (α * u) := Real.one_le_exp (mul_nonneg hα.le hu)
  have hc_nn : 0 ≤ (1 - Real.cos (α * φ - ψ)) / 2 := by
    linarith [Real.cos_le_one (α * φ - ψ)]
  calc ((1 - Real.cos (α * φ - ψ)) / 2) * (1 + ‖z‖)
      ≤ ((1 - Real.cos (α * φ - ψ)) / 2) * (‖z‖ + Real.exp (α * u)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ ≤ _ := hbd

private lemma integrableOn_hankelML_ray {α φ : ℝ} (hα : 0 < α) (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (hαφ : α * φ < π) {a : ℝ} (ha : 0 ≤ a) (β : ℂ) {z : ℂ} (hz : |z.arg| < α * φ)
    (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((u : ℂ) + (σ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ioi a) := by
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos (α * φ - |z.arg|) < 1 := by
    have hpos : 0 < α * φ - |z.arg| := sub_pos.mpr hz
    have hlt : α * φ - |z.arg| < π := by linarith [abs_nonneg z.arg]
    calc Real.cos (α * φ - |z.arg|) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
      _ = 1 := Real.cos_zero
  let m : ℝ := ((1 - Real.cos (α * φ - |z.arg|)) / 2) * (1 + ‖z‖)
  have hm : 0 < m := mul_pos (by linarith) (by positivity)
  have hlb : ∀ u ≥ a, m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ := fun u hu ↦
    norm_exp_alpha_ray_sub_ge hα hφ_pos hz hαφ.le le_rfl (ha.trans hu) hσ
  have hnum_int := (integrableOn_hankelGamma_ray hφ₁ hφ₂ a (1 + (α : ℂ) - β) σ hσ).norm
  let num : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + (1 + (α : ℂ) - β) * ((u : ℂ) + (σ : ℂ) * I))
  let den : ℝ → ℂ := fun u ↦ Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I))
  have hnum_cont : Continuous num := by dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hcont : ContinuousOn (fun u : ℝ ↦ num u / (den u - z)) (Set.Ioi a) := fun u hu ↦
    ((hnum_cont.continuousAt).div ((hden_cont.continuousAt).sub continuousAt_const)
      (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb u (le_of_lt hu))))).continuousWithinAt
  refine (hnum_int.div_const m).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb u (le_of_lt hu))

/-- **Contour-shifted Hankel integral representation of $E_{\alpha, \beta}(z)$ in the interior
sector**: for $\alpha > 0$, $\varphi \in (\pi / 2, \pi)$ with $\alpha\varphi < \pi$,
$\beta \in \mathbb{C}$, and every $z \in \mathbb{C}$ with $\|z\| > 1$ and
$|\arg z| < \alpha\varphi$,
$$E_{\alpha, \beta}(z) = \Phi_{\alpha, \beta}(z) + \frac{1}{2\pi\mathrm{i}} \int_{H(0, \varphi)}
  \frac{\exp\bigl(\mathrm{e}^w + (1 + \alpha - \beta) w\bigr)}{\mathrm{e}^{\alpha w} - z}\,
  \mathrm{d}w.$$ -/
theorem mittagLeffler_eq_mittagLefflerExpLead_add_hankel {α φ : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hαφ : α * φ < π) (β : ℂ) {z : ℂ}
    (hz₁ : 1 < ‖z‖) (hz₂ : |z.arg| < α * φ) :
    mittagLeffler (α : ℂ) β z =
      mittagLefflerExpLead (α : ℂ) β z +
        (2 * (π : ℂ) * I)⁻¹ *
          hankelLogPolarIntegral 0 φ (fun w ↦
            Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
              (Complex.exp ((α : ℂ) * w) - z)) := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz₁)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  let a : ℝ := Real.log ‖z‖ / α + 1
  let w₀ : ℂ := Complex.log z / (α : ℂ)
  have hw₀_re : w₀.re = Real.log ‖z‖ / α := by
    dsimp only [w₀]; rw [Complex.div_ofReal_re, Complex.log_re]
  have hw₀_im : w₀.im = z.arg / α := by
    dsimp only [w₀]; rw [Complex.div_ofReal_im, Complex.log_im]
  have hw₀_re_pos : 0 < w₀.re := by rw [hw₀_re]; exact div_pos (Real.log_pos hz₁) hα
  have hw₀_re_lt : w₀.re < a := by dsimp only [a]; linarith
  have ha_pos : 0 < a := hw₀_re_pos.trans hw₀_re_lt
  have hw₀_im_abs : |w₀.im| < φ := by
    rw [hw₀_im, abs_div, abs_of_pos hα, div_lt_iff₀ hα, mul_comm]; exact hz₂
  have hw₀_im_gt : -φ < w₀.im := (abs_lt.mp hw₀_im_abs).1
  have hw₀_im_lt : w₀.im < φ := (abs_lt.mp hw₀_im_abs).2
  have hz_lt_exp : ‖z‖ < Real.exp (α * a) := by
    have hlog : ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log (zero_lt_one.trans hz₁)).symm
    have hmul : α * a = Real.log ‖z‖ + α := by
      dsimp only [a]; rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one]
    rw [hlog, hmul]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hexp_w₀ : Complex.exp ((α : ℂ) * w₀) = z := by
    dsimp only [w₀]; rw [mul_div_cancel₀ _ hα_ne, Complex.exp_log hz_ne]
  have hroot_unique : ∀ w : ℂ, |w.im| ≤ φ → Complex.exp ((α : ℂ) * w) = z → w = w₀ := by
    intro w hw hexp
    have him : |((α : ℂ) * w).im| < π := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos hα]
      exact (mul_le_mul_of_nonneg_left hw hα.le).trans_lt hαφ
    have hlog := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
    rw [hexp] at hlog
    dsimp only [w₀]
    rw [hlog, mul_div_cancel_left₀ _ hα_ne]
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w)
  have hhw₀ : h w₀ = z := hexp_w₀
  let num : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w)
  let F : ℂ → ℂ := fun w ↦ num w / dslope h w₀ w
  let K : ℂ → ℂ := fun w ↦ num w / (h w - z)
  have hh_deriv : ∀ w : ℂ, HasDerivAt h ((α : ℂ) * h w) w := fun w ↦ by
    simpa [h, mul_comm] using ((hasDerivAt_id w).const_mul (α : ℂ)).cexp
  have hh_diff : Differentiable ℂ h := fun w ↦ (hh_deriv w).differentiableAt
  have hdslope_diff : Differentiable ℂ (dslope h w₀) := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope univ_mem).mpr hh_diff.differentiableOn
  have hdslope_ne : ∀ w : ℂ, |w.im| ≤ φ → dslope h w₀ w ≠ 0 := by
    intro w hw
    by_cases hww₀ : w = w₀
    · subst hww₀
      rw [dslope_same, (hh_deriv w₀).deriv, hhw₀]
      exact mul_ne_zero hα_ne hz_ne
    · rw [dslope_of_ne h hww₀, slope_def_field, hhw₀]
      exact div_ne_zero (sub_ne_zero.mpr fun h0 ↦ hww₀ (hroot_unique w hw h0))
        (sub_ne_zero.mpr hww₀)
  have hF_diff : ∀ w ∈ Icc 0 a ×ℂ Icc (-φ) φ, DifferentiableAt ℂ F w := by
    intro w hw
    have hnum_d : DifferentiableAt ℂ num w := by dsimp only [num]; fun_prop
    exact hnum_d.div (hdslope_diff w) (hdslope_ne w (abs_le.mpr hw.2))
  have hF_smul_eq : ∀ w : ℂ, w ≠ w₀ → (w - w₀)⁻¹ • F w = K w := by
    intro w hne
    dsimp only [F, K]
    rw [smul_eq_mul, dslope_of_ne h hne, slope_def_field, hhw₀]
    have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
    rw [div_div_eq_mul_div, mul_comm (w - w₀)⁻¹, div_mul_eq_mul_div,
      mul_inv_cancel_right₀ hsub]
  have hF_w₀ : F w₀ = mittagLefflerExpLead (α : ℂ) β z := by
    dsimp only [F, num]
    rw [dslope_same, (hh_deriv w₀).deriv, hhw₀,
      mittagLefflerExpLead_eq_of_ne_zero (α : ℂ) β hz_ne]
    change Complex.exp (Complex.exp w₀ + (1 + (α : ℂ) - β) * w₀) / ((α : ℂ) * z) =
      (α : ℂ)⁻¹ * Complex.exp (Complex.exp w₀ + (1 - β) * w₀)
    have hsplit : Complex.exp w₀ + (1 + (α : ℂ) - β) * w₀ =
        (Complex.exp w₀ + (1 - β) * w₀) + (α : ℂ) * w₀ := by ring
    rw [hsplit, Complex.exp_add, hexp_w₀, mul_div_mul_right _ _ hz_ne, div_eq_inv_mul]
  have hrect := Complex.integral_boundary_rect_sub_inv_smul
    hw₀_re_pos hw₀_re_lt hw₀_im_gt hw₀_im_lt hF_diff
  simp only [smul_eq_mul] at hrect
  have hbot : (∫ u : ℝ in (0 : ℝ)..a, ((u : ℂ) + ((-φ : ℝ) : ℂ) * I - w₀)⁻¹ *
      F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) = ∫ u : ℝ in (0 : ℝ)..a, K ((u : ℂ) - (φ : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hne : (u : ℂ) + ((-φ : ℝ) : ℂ) * I ≠ w₀ := fun h0 ↦
      hw₀_im_gt.ne (by simpa using congrArg Complex.im h0)
    simpa [sub_eq_add_neg] using hF_smul_eq ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) hne
  have htop : (∫ u : ℝ in (0 : ℝ)..a, ((u : ℂ) + (φ : ℂ) * I - w₀)⁻¹ *
      F ((u : ℂ) + (φ : ℂ) * I)) = ∫ u : ℝ in (0 : ℝ)..a, K ((u : ℂ) + (φ : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hne : (u : ℂ) + (φ : ℂ) * I ≠ w₀ := fun h0 ↦
      hw₀_im_lt.ne' (by simpa using congrArg Complex.im h0)
    exact hF_smul_eq ((u : ℂ) + (φ : ℂ) * I) hne
  have hright : (∫ θ : ℝ in -φ..φ, ((a : ℂ) + (θ : ℂ) * I - w₀)⁻¹ *
      F ((a : ℂ) + (θ : ℂ) * I)) = ∫ θ : ℝ in -φ..φ, K ((a : ℂ) + (θ : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hne : (a : ℂ) + (θ : ℂ) * I ≠ w₀ := fun h0 ↦
      hw₀_re_lt.ne' (by simpa using congrArg Complex.re h0)
    exact hF_smul_eq ((a : ℂ) + (θ : ℂ) * I) hne
  have hleft : (∫ θ : ℝ in -φ..φ, (((0 : ℝ) : ℂ) + (θ : ℂ) * I - w₀)⁻¹ *
      F (((0 : ℝ) : ℂ) + (θ : ℂ) * I)) = ∫ θ : ℝ in -φ..φ, K (((0 : ℝ) : ℂ) + (θ : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hne : ((0 : ℝ) : ℂ) + (θ : ℂ) * I ≠ w₀ := fun h0 ↦
      hw₀_re_pos.ne (by simpa using congrArg Complex.re h0)
    exact hF_smul_eq (((0 : ℝ) : ℂ) + (θ : ℂ) * I) hne
  rw [hbot, htop, hright, hleft, hF_w₀] at hrect
  have hray_pos : (∫ u in Set.Ioi (0 : ℝ), K ((u : ℂ) + (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..a, K ((u : ℂ) + (φ : ℂ) * I)) +
        (∫ u in Set.Ioi a, K ((u : ℂ) + (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_hankelML_ray hα hφ₁ hφ₂ hαφ le_rfl β hz₂ φ (Or.inl rfl))
      (integrableOn_hankelML_ray hα hφ₁ hφ₂ hαφ ha_pos.le β hz₂ φ (Or.inl rfl))).symm
  have hneg_eq : (fun u : ℝ ↦ K ((u : ℂ) - (φ : ℂ) * I)) =
      fun u : ℝ ↦ K ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) := by
    ext u; simp [sub_eq_add_neg]
  have hray_neg : (∫ u in Set.Ioi (0 : ℝ), K ((u : ℂ) - (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..a, K ((u : ℂ) - (φ : ℂ) * I)) +
        (∫ u in Set.Ioi a, K ((u : ℂ) - (φ : ℂ) * I)) := by
    rw [hneg_eq]
    exact (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_hankelML_ray hα hφ₁ hφ₂ hαφ le_rfl β hz₂ (-φ) (Or.inr rfl))
      (integrableOn_hankelML_ray hα hφ₁ hφ₂ hαφ ha_pos.le β hz₂ (-φ) (Or.inr rfl))).symm
  have hhankel_shift : hankelLogPolarIntegral a φ K =
      (2 * (π : ℂ) * I) * mittagLefflerExpLead (α : ℂ) β z + hankelLogPolarIntegral 0 φ K := by
    rw [hankelLogPolarIntegral_def, hankelLogPolarIntegral_def, hray_pos, hray_neg]
    linear_combination hrect
  rw [mittagLeffler_eq_hankel_of_norm_lt_exp hα hφ₁ hφ₂ ha_pos.le β z hz_lt_exp]
  change (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral a φ K = _
  have h2pi : 2 * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hhankel_shift, mul_add, inv_mul_cancel_left₀ h2pi]

/-! ### 4. Podlubny's Sectorial Asymptotic Expansion in $|\arg z| \le \mu$ -/

private lemma norm_integral_div_sub_le {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (β z : ℂ) {m : ℝ} (hm : 0 < m)
    (hlb : ∀ t ∈ s, m ≤ ‖Complex.exp ((α : ℂ) * γ t) - z‖)
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) s) :
    ‖∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z)‖ ≤
      (∫ t in s, ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) / m := by
  let num : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)
  let den : ℝ → ℂ := fun t ↦ Complex.exp ((α : ℂ) * γ t)
  have hnum_cont : Continuous num := by dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hcont : ContinuousOn (fun t ↦ num t / (den t - z)) s := fun t ht ↦
    ((hnum_cont.continuousAt).div ((hden_cont.continuousAt).sub continuousAt_const)
      (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb t ht)))).continuousWithinAt
  have hint : IntegrableOn (fun t ↦ num t / (den t - z)) s := by
    refine (hnum_int.div_const m).mono' (hcont.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
  calc ‖∫ t in s, num t / (den t - z)‖
      ≤ ∫ t in s, ‖num t / (den t - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, ‖num t‖ / m := by
        refine setIntegral_mono_on hint.norm (hnum_int.div_const m) hs fun t ht ↦ ?_
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
    _ = (∫ t in s, ‖num t‖) / m := integral_div _ _

private lemma norm_mittagLefflerExpLead_le_on_annulus {α : ℝ} (hα : 0 < α) (β : ℂ)
    {z : ℂ} (hz₁ : 1 ≤ ‖z‖) (hz₂ : ‖z‖ ≤ 2) :
    ‖mittagLefflerExpLead (α : ℂ) β z‖ ≤
      α⁻¹ * Real.exp (Real.exp ((Real.log 2 + π) / α) + ‖1 - β‖ * ((Real.log 2 + π) / α)) := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ( zero_lt_one.trans_le hz₁ )
  rw [mittagLefflerExpLead_eq_of_ne_zero (α : ℂ) β hz_ne, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  let w₀ : ℂ := Complex.log z / (α : ℂ)
  have hw₀_norm : ‖w₀‖ ≤ (Real.log 2 + π) / α := by
    dsimp only [w₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le]
    refine div_le_div_of_nonneg_right ?_ hα.le
    calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖z‖| + |z.arg| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ Real.log 2 + π := by
          rw [abs_of_nonneg (Real.log_nonneg hz₁)]
          exact add_le_add (Real.log_le_log (zero_lt_one.trans_le hz₁) hz₂)
            (Complex.abs_arg_le_pi z)
  calc (Complex.exp w₀ + (1 - β) * w₀).re
      ≤ ‖Complex.exp w₀ + (1 - β) * w₀‖ := Complex.re_le_norm _
    _ ≤ ‖Complex.exp w₀‖ + ‖(1 - β) * w₀‖ := norm_add_le _ _
    _ = Real.exp w₀.re + ‖1 - β‖ * ‖w₀‖ := by rw [Complex.norm_exp, norm_mul]
    _ ≤ Real.exp ((Real.log 2 + π) / α) + ‖1 - β‖ * ((Real.log 2 + π) / α) :=
        add_le_add (Real.exp_le_exp.mpr ((Complex.re_le_norm w₀).trans hw₀_norm))
          (mul_le_mul_of_nonneg_left hw₀_norm (norm_nonneg _))

/-- **$p = 0$ exponential sectorial bound for $E_{\alpha, \beta}(z)$**: for $\alpha > 0$,
$\beta \in \mathbb{C}$, and any angle $\mu$ satisfying $\pi\alpha / 2 < \mu < \min(\pi, \pi\alpha)$,
there exists $C > 0$ such that
$\|E_{\alpha, \beta}(z) - \Phi_{\alpha, \beta}(z)\| \le C / \|z\|$ for all $z \in \mathbb{C}$ with
$\|z\| \ge 1$ and $|\arg z| \le \mu$. -/
theorem exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le {α : ℝ} (hα : 0 < α) (β : ℂ)
    {μ : ℝ} (hμ₁ : π * α / 2 < μ) (hμ₂ : μ < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ μ →
      ‖mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z‖ ≤ C / ‖z‖ := by
  let φ : ℝ := (μ / α + min (π / α) π) / 2
  have hlt_min : μ / α < min (π / α) π :=
    lt_min ((div_lt_div_iff_of_pos_right hα).mpr (lt_of_lt_of_le hμ₂ (min_le_left _ _)))
      ((div_lt_iff₀ hα).mpr (lt_of_lt_of_le hμ₂ (min_le_right _ _)))
  have hφ₁ : π / 2 < φ := by
    have h1 : π / 2 < μ / α := (lt_div_iff₀ hα).mpr (by linarith)
    dsimp only [φ]; linarith
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [min_le_right (π / α) π]
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hμ_lt_αφ : μ < α * φ := by
    have h1 : μ / α < φ := by dsimp only [φ]; linarith
    rwa [div_lt_iff₀ hα, mul_comm] at h1
  have hαφ_lt_pi : α * φ < π := by
    have h1 : φ < π / α := by dsimp only [φ]; linarith [min_le_left (π / α) π]
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  have hcos_lt : Real.cos (α * φ - μ) < 1 := by
    have hpos : 0 < α * φ - μ := sub_pos.mpr hμ_lt_αφ
    have hlt : α * φ - μ < π := by linarith [lt_trans (by positivity : 0 < π * α / 2) hμ₁]
    calc Real.cos (α * φ - μ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
      _ = 1 := Real.cos_zero
  let c : ℝ := min ((1 - Real.cos (α * φ - μ)) / 2) (1 / 2)
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  let Ipos : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I))‖
  let Ineg : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I))‖
  let Iarc : ℝ := ∫ θ in Set.Ioc (-φ) φ,
    ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I))‖
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (differentiable_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β).continuous.continuousOn
  let M₁ : ℝ :=
    α⁻¹ * Real.exp (Real.exp ((Real.log 2 + π) / α) + ‖1 - β‖ * ((Real.log 2 + π) / α))
  let C₁ : ℝ := 2 * (max M₀ 0 + M₁)
  let C₂ : ℝ := (2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)
  let C : ℝ := max 1 (max C₁ C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz₁ hz_arg ↦ ?_⟩
  rcases le_or_gt ‖z‖ 2 with hz₂ | hz₂
  · have hml_le : ‖mittagLeffler (α : ℂ) β z‖ ≤ max M₀ 0 := by
      have hmem : z ∈ Metric.closedBall (0 : ℂ) 2 := by simpa using hz₂
      exact (hM₀ z hmem).trans (le_max_left _ _)
    have hexp_le : ‖mittagLefflerExpLead (α : ℂ) β z‖ ≤ M₁ :=
      norm_mittagLefflerExpLead_le_on_annulus hα β hz₁ hz₂
    have hsub_le : ‖mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z‖ ≤
        max M₀ 0 + M₁ :=
      (norm_sub_le _ _).trans (add_le_add hml_le hexp_le)
    have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
    rw [le_div_iff₀ (zero_lt_one.trans_le hz₁)]
    have hnn : 0 ≤ max M₀ 0 + M₁ := add_nonneg (le_max_right _ _) (by dsimp only [M₁]; positivity)
    calc ‖mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z‖ * ‖z‖
        ≤ (max M₀ 0 + M₁) * 2 :=
          mul_le_mul hsub_le hz₂ (norm_nonneg _) hnn
      _ = C₁ := by dsimp only [C₁]; ring
      _ ≤ C := hC₁_le
  · have h1_lt : 1 < ‖z‖ := by linarith
    have harg_lt : |z.arg| < α * φ := lt_of_le_of_lt hz_arg hμ_lt_αφ
    have hrep := mittagLeffler_eq_mittagLefflerExpLead_add_hankel
      hα hφ₁ hφ₂ hαφ_lt_pi β h1_lt harg_lt
    have hsub_eq : mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z =
        (2 * (π : ℂ) * I)⁻¹ *
          hankelLogPolarIntegral 0 φ (fun w ↦
            Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
              (Complex.exp ((α : ℂ) * w) - z)) := by
      rw [hrep, add_sub_cancel_left]
    rw [hsub_eq, hankelLogPolarIntegral_def, norm_mul, norm_inv]
    have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h2pi_norm]
    have hcz_pos : 0 < c * ‖z‖ := mul_pos hc (zero_lt_one.trans h1_lt)
    have hray_lb : ∀ u : ℝ, 0 ≤ u → ∀ σ : ℝ, σ = φ ∨ σ = -φ →
        c * ‖z‖ ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ := by
      intro u hu σ hσ
      calc c * ‖z‖ ≤ ((1 - Real.cos (α * φ - μ)) / 2) * (1 + ‖z‖) :=
            mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg z)
              (by linarith [Real.cos_le_one (α * φ - μ)])
        _ ≤ _ := norm_exp_alpha_ray_sub_ge hα hφ_pos hμ_lt_αφ hαφ_lt_pi.le hz_arg hu hσ
    have hbd_pos := norm_integral_div_sub_le measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
      (fun u hu ↦ hray_lb u (le_of_lt hu) φ (Or.inl rfl))
      (integrableOn_hankelGamma_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β) φ (Or.inl rfl)).norm
    have hbd_neg := norm_integral_div_sub_le measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
      (fun u hu ↦ by
        simpa [sub_eq_add_neg] using hray_lb u (le_of_lt hu) (-φ) (Or.inr rfl))
      (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β)).norm
    have hle : -φ ≤ φ := by linarith
    have harc_lb : ∀ θ ∈ Set.Ioc (-φ) φ,
        c * ‖z‖ ≤ ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z‖ := by
      intro θ _
      have hexp_norm : ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      have hrev := norm_sub_norm_le z (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)))
      rw [norm_sub_rev, hexp_norm] at hrev
      calc c * ‖z‖ ≤ (1 / 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)
        _ ≤ ‖z‖ - 1 := by linarith
        _ ≤ _ := hrev
    have hbd_arc : ‖I * ∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤ Iarc / (c * ‖z‖) := by
      rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle]
      exact norm_integral_div_sub_le measurableSet_Ioc
        (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
        harc_lb
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
    have htri : ‖(∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) -
        (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)) +
        I * ∫ θ in -φ..φ,
          Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤
        (Ipos + Ineg + Iarc) / (c * ‖z‖) := by
      have h1 := norm_add_le
        ((∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) -
         (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)))
        (I * ∫ θ in -φ..φ,
          Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z))
      have h2 := norm_sub_le
        (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z))
        (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
            (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z))
      linarith [add_div Ipos Ineg (c * ‖z‖), add_div (Ipos + Ineg) Iarc (c * ‖z‖)]
    have hfinal : (2 * π)⁻¹ * ((Ipos + Ineg + Iarc) / (c * ‖z‖)) = C₂ / ‖z‖ := by
      dsimp only [C₂]
      have h1 : 2 * π ≠ 0 := by positivity
      have h2 : c ≠ 0 := hc.ne'
      have h3 : ‖z‖ ≠ 0 := (zero_lt_one.trans h1_lt).ne'
      field_simp [h1, h2, h3]
    have hstep1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * π)⁻¹)
    have hstep2 : C₂ / ‖z‖ ≤ C / ‖z‖ :=
      div_le_div_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right 1 _)) (norm_nonneg z)
    linarith [hfinal ▸ hstep1]

/-- **Podlubny's $p$-term exponential sectorial asymptotic expansion of $E_{\alpha, \beta}(z)$**:
for $\alpha > 0$, $\beta \in \mathbb{C}$, $\pi\alpha / 2 < \mu < \min(\pi, \pi\alpha)$, and
$p \in \mathbb{N}$, there exists $C > 0$ such that for all $z \in \mathbb{C}$ with $\|z\| \ge 1$
and $|\arg z| \le \mu$,
$$\left\|E_{\alpha, \beta}(z) - \Phi_{\alpha, \beta}(z) +
  \sum_{k=1}^p \frac{z^{-k}}{\Gamma(\beta - \alpha k)}\right\| \le \frac{C}{\|z\|^{p + 1}}.$$ -/
theorem exists_norm_mittagLeffler_sub_mittagLefflerExpLead_add_sum_le {α : ℝ} (hα : 0 < α)
    (β : ℂ) {μ : ℝ} (hμ₁ : π * α / 2 < μ) (hμ₂ : μ < min π (π * α)) (p : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ μ →
      ‖mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z +
        ∑ k ∈ Finset.Icc 1 p, z ^ (-(k : ℤ)) / Complex.Gamma (β - (α : ℂ) * (k : ℂ))‖ ≤
        C / ‖z‖ ^ (p + 1) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le hα (β - (α : ℂ) * (p : ℂ)) hμ₁ hμ₂
  refine ⟨C, hC, fun z hz₁ hz_arg ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz₁
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hrec := mittagLeffler_sub_mittagLefflerExpLead_eq_sum_add
    (α := (α : ℂ)) (by simpa using hα) β p hz_ne
  have hsum_eq : mittagLeffler (α : ℂ) β z - mittagLefflerExpLead (α : ℂ) β z +
      ∑ k ∈ Finset.Icc 1 p, z ^ (-(k : ℤ)) / Complex.Gamma (β - (α : ℂ) * (k : ℂ)) =
      z ^ (-(p : ℤ)) *
        (mittagLeffler (α : ℂ) (β - (α : ℂ) * (p : ℂ)) z -
          mittagLefflerExpLead (α : ℂ) (β - (α : ℂ) * (p : ℂ)) z) := by
    rw [hrec]; ring
  rw [hsum_eq, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
  calc (‖z‖ ^ p)⁻¹ *
        ‖mittagLeffler (α : ℂ) (β - (α : ℂ) * (p : ℂ)) z -
          mittagLefflerExpLead (α : ℂ) (β - (α : ℂ) * (p : ℂ)) z‖
      ≤ (‖z‖ ^ p)⁻¹ * (C / ‖z‖) :=
        mul_le_mul_of_nonneg_left (hbd z hz₁ hz_arg) (by positivity)
    _ = C / ‖z‖ ^ (p + 1) := by
        rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring

/-- One-term ($p = 1, \beta = 1$) exponential sectorial asymptotic expansion of
$E_\alpha(z) = E_{\alpha, 1}(z)$: for $\alpha > 0$ and $\pi\alpha / 2 < \mu < \min(\pi, \pi\alpha)$,
there exists $C > 0$ such that for all $z \in \mathbb{C}$ with $\|z\| \ge 1$ and $|\arg z| \le \mu$,
$$\left\|E_\alpha(z) - \alpha^{-1} \exp(z^{1/\alpha}) +
  \frac{z^{-1}}{\Gamma(1 - \alpha)}\right\| \le \frac{C}{\|z\|^2}.$$ -/
theorem exists_norm_mittagLefflerOne_sub_exp_sub_inv_Gamma_le {α : ℝ} (hα : 0 < α)
    {μ : ℝ} (hμ₁ : π * α / 2 < μ) (hμ₂ : μ < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ μ →
      ‖mittagLefflerOne (α : ℂ) z - (α : ℂ)⁻¹ * Complex.exp (z ^ (α : ℂ)⁻¹) +
        z⁻¹ / Complex.Gamma (1 - (α : ℂ))‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_norm_mittagLeffler_sub_mittagLefflerExpLead_add_sum_le hα 1 hμ₁ hμ₂ 1
  refine ⟨C, hC, fun z hz₁ hz_arg ↦ ?_⟩
  simpa [mittagLefflerOne_def, mittagLefflerExpLead_one_right] using hbd z hz₁ hz_arg

/-! ### 5. Polar-Ray Fractional Powers, Boundary-Ray Modulus Limit, and Unstable Growth -/

private lemma log_polar_ray {α r θ t : ℝ} (hr : 0 < r) (hθ : |θ| < π) (ht : 0 < t) :
    Complex.log ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)) =
      ((Real.log (r * t ^ α) : ℝ) : ℂ) + (θ : ℂ) * I := by
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hrt : 0 < r * t ^ α := mul_pos hr htα
  have hexp : (r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ) =
      Complex.exp (((Real.log (r * t ^ α) : ℝ) : ℂ) + (θ : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrt]
    push_cast; ring
  rw [hexp]
  refine Complex.log_exp ?_ ?_
  · simpa using (abs_lt.mp hθ).1
  · simpa using (abs_lt.mp hθ).2.le

/-- Norm of a polar ray point $z = r \mathrm{e}^{\mathrm{i}\theta} t^\alpha$ for $r > 0$ and
$t > 0$: $\|r \mathrm{e}^{\mathrm{i}\theta} t^\alpha\| = r t^\alpha$. -/
theorem norm_polar_ray {α r θ t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)‖ = r * t ^ α := by
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg htα.le, mul_one]

/-- Principal argument of a polar ray point $z = r \mathrm{e}^{\mathrm{i}\theta} t^\alpha$ for
$r > 0$, $t > 0$, and $|\theta| < \pi$:
$\arg(r \mathrm{e}^{\mathrm{i}\theta} t^\alpha) = \theta$. -/
theorem arg_polar_ray {α r θ t : ℝ} (hr : 0 < r) (hθ : |θ| < π) (ht : 0 < t) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)).arg = θ := by
  rw [← Complex.log_im, log_polar_ray hr hθ ht]
  simp

/-- Fractional power $z^{1/\alpha}$ along a polar ray $z = r \mathrm{e}^{\mathrm{i}\theta} t^\alpha$
for $\alpha > 0$, $r > 0$, $t > 0$, and $|\theta| < \pi$:
$\bigl(r \mathrm{e}^{\mathrm{i}\theta} t^\alpha\bigr)^{1/\alpha} =
r^{1/\alpha} t\,\mathrm{e}^{\mathrm{i}\theta/\alpha}$. -/
theorem cpow_inv_polar_ray {α r θ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hθ : |θ| < π) (ht : 0 < t) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)) ^ (α : ℂ)⁻¹ =
      ((r ^ α⁻¹ * t : ℝ) : ℂ) * Complex.exp (((θ / α : ℝ) : ℂ) * I) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hrt : 0 < r * t ^ α := mul_pos hr htα
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by dsimp only [z]; rw [norm_polar_ray hr ht]; exact hrt)
  change z ^ (α : ℂ)⁻¹ = _
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have hlog : Complex.log z * (α : ℂ)⁻¹ =
      ((Real.log (r ^ α⁻¹ * t) : ℝ) : ℂ) + ((θ / α : ℝ) : ℂ) * I := by
    dsimp only [z]
    rw [log_polar_ray hr hθ ht]
    have hlog_rt : Real.log (r * t ^ α) / α = Real.log (r ^ α⁻¹ * t) := by
      have hrα : 0 < r ^ α⁻¹ := Real.rpow_pos_of_pos hr α⁻¹
      rw [Real.log_mul hr.ne' htα.ne', Real.log_rpow ht, Real.log_mul hrα.ne' ht.ne',
        Real.log_rpow hr, add_div, mul_div_cancel_left₀ _ hα.ne', div_eq_inv_mul]
    rw [← hlog_rt, div_eq_mul_inv, div_eq_mul_inv]
    push_cast
    ring
  have hrαt : 0 < r ^ α⁻¹ * t := mul_pos (Real.rpow_pos_of_pos hr α⁻¹) ht
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrαt]

/-- Along the critical boundary ray $\theta = \alpha\pi / 2$ ($0 < \alpha < 2$, $r > 0$, $t > 0$),
$\bigl(r \mathrm{e}^{\mathrm{i}\alpha\pi/2} t^\alpha\bigr)^{1/\alpha} =
\mathrm{i}\,r^{1/\alpha} t$. -/
theorem cpow_inv_boundary_ray {α r t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (ht : 0 < t) :
    ((r : ℂ) * Complex.exp (((α * π / 2 : ℝ) : ℂ) * I) * ((t ^ α : ℝ) : ℂ)) ^ (α : ℂ)⁻¹ =
      ((r ^ α⁻¹ * t : ℝ) : ℂ) * I := by
  have hθ : |α * π / 2| < π := by
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
  rw [cpow_inv_polar_ray hα₀ hr hθ ht]
  have hdiv : α * π / 2 / α = π / 2 := by
    have hne : α ≠ 0 := hα₀.ne'
    field_simp [hne]
  rw [hdiv, show ((π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- **Critical boundary-ray modulus limit of $E_\alpha$**: for $0 < \alpha < 1$ and $r > 0$,
$$\lim_{t \to \infty}
  \bigl\|E_\alpha\bigl(r \mathrm{e}^{\mathrm{i}\alpha\pi/2} t^\alpha\bigr)\bigr\|
  = \frac{1}{\alpha}.$$ -/
theorem tendsto_norm_mittagLefflerOne_boundary_ray {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦
      ‖mittagLefflerOne (α : ℂ)
        ((r : ℂ) * Complex.exp (((α * π / 2 : ℝ) : ℂ) * I) * ((t ^ α : ℝ) : ℂ))‖)
      atTop (𝓝 α⁻¹) := by
  let μ : ℝ := 3 * π * α / 4
  have hμ₁ : π * α / 2 < μ := by dsimp only [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min π (π * α) :=
    lt_min (by dsimp only [μ]; nlinarith [Real.pi_pos])
      (by dsimp only [μ]; nlinarith [Real.pi_pos])
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le hα₀ 1 hμ₁ hμ₂
  let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (((α * π / 2 : ℝ) : ℂ) * I) * ((t ^ α : ℝ) : ℂ)
  have hrt_top : Tendsto (fun t : ℝ ↦ r * t ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hr (tendsto_rpow_atTop hα₀)
  have hzero : Tendsto (fun t : ℝ ↦ C / (r * t ^ α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrt_top
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrt_top.eventually_ge_atTop 1] with t ht hz₁
  have hzn : ‖z t‖ = r * t ^ α := norm_polar_ray hr ht
  have hz_ne : z t ≠ 0 := norm_pos_iff.mp (by rw [hzn]; linarith)
  have hθ_lt : |α * π / 2| < π := by
    rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos]
  have hz_arg : (z t).arg = α * π / 2 := arg_polar_ray hr hθ_lt ht
  have hz_arg_abs : |(z t).arg| = α * π / 2 := by
    rw [hz_arg, abs_of_pos (by positivity)]
  have hlead_norm : ‖mittagLefflerExpLead (α : ℂ) ((1 : ℝ) : ℂ) (z t)‖ = α⁻¹ := by
    rw [norm_mittagLefflerExpLead_of_abs_arg_eq hα₀ 1 hz_ne hz_arg_abs]
    simp
  rw [Complex.ofReal_one] at hlead_norm
  rw [Real.norm_eq_abs, ← hlead_norm, mittagLefflerOne_def, ← hzn]
  exact (abs_norm_sub_norm_le _ _).trans
    (hbd (z t) (by rwa [hzn]) (by rw [hz_arg_abs]; linarith))

/-- **Critical boundary-ray squared-modulus limit of $E_\alpha$**: for $0 < \alpha < 1$ and $r > 0$,
$$\lim_{t \to \infty}
  \bigl\|E_\alpha\bigl(r \mathrm{e}^{\mathrm{i}\alpha\pi/2} t^\alpha\bigr)\bigr\|^2
  = \frac{1}{\alpha^2}.$$ -/
theorem tendsto_norm_sq_mittagLefflerOne_boundary_ray {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦
      ‖mittagLefflerOne (α : ℂ)
        ((r : ℂ) * Complex.exp (((α * π / 2 : ℝ) : ℂ) * I) * ((t ^ α : ℝ) : ℂ))‖ ^ 2)
      atTop (𝓝 (α ^ 2)⁻¹) := by
  simpa [inv_pow] using (tendsto_norm_mittagLefflerOne_boundary_ray hα₀ hα₁ hr).pow 2

/-- **Unstable-sector exponential divergence of $E_\alpha$**: for $0 < \alpha < 1$, $r > 0$, and
$|\theta| < \alpha\pi / 2$,
$$\lim_{t \to \infty} \bigl\|E_\alpha\bigl(r \mathrm{e}^{\mathrm{i}\theta} t^\alpha\bigr)\bigr\|
  = \infty.$$ -/
theorem tendsto_norm_mittagLefflerOne_unstable_ray_atTop {α r θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hr : 0 < r) (hθ : |θ| < α * π / 2) :
    Tendsto (fun t : ℝ ↦
      ‖mittagLefflerOne (α : ℂ)
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ))‖)
      atTop atTop := by
  let μ : ℝ := 3 * π * α / 4
  have hμ₁ : π * α / 2 < μ := by dsimp only [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min π (π * α) :=
    lt_min (by dsimp only [μ]; nlinarith [Real.pi_pos])
      (by dsimp only [μ]; nlinarith [Real.pi_pos])
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le hα₀ 1 hμ₁ hμ₂
  let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((t ^ α : ℝ) : ℂ)
  have hθ_div : |θ / α| < π / 2 := by
    rw [abs_div, abs_of_pos hα₀, div_lt_iff₀ hα₀]
    linarith
  have hcos_pos : 0 < Real.cos (θ / α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hθ_div).1], (abs_lt.mp hθ_div).2⟩
  let κ : ℝ := r ^ α⁻¹ * Real.cos (θ / α)
  have hκ_pos : 0 < κ := mul_pos (Real.rpow_pos_of_pos hr α⁻¹) hcos_pos
  have hexp_top : Tendsto (fun t : ℝ ↦ α⁻¹ * Real.exp (κ * t) - C) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ_pos tendsto_id)).const_mul_atTop
      (inv_pos.mpr hα₀)).atTop_add tendsto_const_nhds
  have hrt_top : Tendsto (fun t : ℝ ↦ r * t ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hr (tendsto_rpow_atTop hα₀)
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrt_top.eventually_ge_atTop 1] with t ht hz₁
  have hzn : ‖z t‖ = r * t ^ α := norm_polar_ray hr ht
  have hz_ne : z t ≠ 0 := norm_pos_iff.mp (by rw [hzn]; linarith)
  have hθ_pi : |θ| < π := hθ.trans (by nlinarith [Real.pi_pos])
  have hz_arg : (z t).arg = θ := arg_polar_ray hr hθ_pi ht
  have hlead_norm : ‖mittagLefflerExpLead (α : ℂ) ((1 : ℝ) : ℂ) (z t)‖ =
      α⁻¹ * Real.exp (κ * t) := by
    rw [norm_mittagLefflerExpLead_ofReal hα₀ 1 hz_ne, hzn, hz_arg]
    have hrpow : (r * t ^ α) ^ α⁻¹ = r ^ α⁻¹ * t := by
      rw [Real.mul_rpow hr.le (Real.rpow_pos_of_pos ht α).le, ← Real.rpow_mul ht.le,
        mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
    simp only [sub_self, zero_div, Real.rpow_zero, mul_one, hrpow]
    congr 1; congr 1; dsimp only [κ]; ring
  rw [Complex.ofReal_one] at hlead_norm
  have hrem_le : ‖mittagLeffler (α : ℂ) 1 (z t) - mittagLefflerExpLead (α : ℂ) 1 (z t)‖ ≤ C := by
    refine (hbd (z t) (by rwa [hzn]) (by rw [hz_arg]; linarith)).trans ?_
    rw [hzn, div_le_iff₀ (by linarith)]
    nlinarith
  have hrev := norm_sub_norm_le (mittagLefflerExpLead (α : ℂ) 1 (z t))
    (mittagLefflerExpLead (α : ℂ) 1 (z t) - mittagLeffler (α : ℂ) 1 (z t))
  rw [sub_sub_cancel, norm_sub_rev, hlead_norm] at hrev
  rw [mittagLefflerOne_def]
  exact (sub_le_sub_left hrem_le _).trans hrev

/-! ### 6. Concrete Evaluation Witnesses -/

/-- Exact vanishing witness at $\alpha = 1, \beta = 1$: $E_{1, 1}(z) - \Phi_{1, 1}(z) = 0$ for all
$z \in \mathbb{C}$. -/
theorem mittagLeffler_one_one_sub_mittagLefflerExpLead (z : ℂ) :
    mittagLeffler 1 1 z - mittagLefflerExpLead 1 1 z = 0 := by
  rw [mittagLeffler_one_one, mittagLefflerExpLead_one_one, sub_self]

/-- Concrete critical boundary-ray limit witness at $\alpha = 1 / 2$ and $r = 1$:
$$\lim_{t \to \infty} \bigl\|E_{1/2}\bigl(\mathrm{e}^{\mathrm{i}\pi/4} t^{1/2}\bigr)\bigr\|
  = 2.$$ -/
theorem tendsto_norm_mittagLefflerOne_half_boundary_ray :
    Tendsto (fun t : ℝ ↦
      ‖mittagLefflerOne ((1 / 2 : ℝ) : ℂ)
        (Complex.exp (((1 / 2 * π / 2 : ℝ) : ℂ) * I) * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ))‖)
      atTop (𝓝 2) := by
  have h := tendsto_norm_mittagLefflerOne_boundary_ray (α := 1 / 2) (r := 1)
    (by norm_num) (by norm_num) zero_lt_one
  simpa [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] using h

end Complex
