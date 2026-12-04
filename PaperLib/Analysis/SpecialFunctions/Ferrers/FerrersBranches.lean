module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP

/-!
# Auxiliary Ferrers Radical Branches and Associated Legendre ODE Solutions

This module establishes slit-plane membership and complex analyticity of the auxiliary radicals
$u(x) = x + i(1 - x^2)^{1/2}$ and $v(x) = x - i(1 - x^2)^{1/2}$ on
`PaperLib.Complex.ferrersDomain` ($\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$),
and proves that both cut-plane Gaussian hypergeometric branches
$$w_\sigma(x) = (1 - x^2)^{\mu / 2}\,\bigl(x + \sigma i (1 - x^2)^{1/2}\bigr)^{\nu + \mu + 1}\,
  \mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2}, \nu + \mu + 1;\, \nu + \frac{3}{2};\,
    \bigl(x + \sigma i (1 - x^2)^{1/2}\bigr)^2\right) \qquad (\sigma \in \{1, -1\})$$
are holomorphic on `PaperLib.Complex.ferrersDomain` and satisfy the associated Legendre
differential equation
$$(1 - x^2)\,\frac{d^2 w}{dx^2} - 2x\,\frac{dw}{dx} +
  \left(\nu(\nu + 1) - \frac{\mu^2}{1 - x^2}\right) w = 0.$$

## Main declarations

* `PaperLib.Complex.ferrersU_mem_slitPlane`, `PaperLib.Complex.ferrersV_mem_slitPlane`,
  `PaperLib.Complex.analyticOnNhd_ferrersU`, `PaperLib.Complex.analyticOnNhd_ferrersV`:
  slit-plane membership and complex analyticity of the auxiliary radicals $u(x)$ and $v(x)$ on
  `PaperLib.Complex.ferrersDomain`.
* `PaperLib.Complex.ferrersRad`, `PaperLib.Complex.ferrersRad_def`,
  `PaperLib.Complex.ferrersRad_one`, `PaperLib.Complex.ferrersRad_neg_one`,
  `PaperLib.Complex.ferrersRad_ne_zero`, `PaperLib.Complex.ferrersRad_mem_slitPlane`,
  `PaperLib.Complex.hasDerivAt_ferrersRad`: signed radical
  $r_\sigma(x) = x + \sigma i (1 - x^2)^{1/2}$ for $\sigma^2 = 1$.
* `PaperLib.Complex.ferrersHypergeomBranch`, `PaperLib.Complex.ferrersHypergeomBranch_def`,
  `PaperLib.Complex.analyticOnNhd_ferrersHypergeomBranch`,
  `PaperLib.Complex.ferrersHypergeomBranch_ode`: analyticity and associated Legendre ODE for both
  hypergeometric branches on `PaperLib.Complex.ferrersDomain`.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.),
  *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, §14.13.
* R. C. Thorne, "The asymptotic expansion of Legendre functions of large degree and order",
  *Philos. Trans. Roy. Soc. London Ser. A* 249 (1957), no. 971, 597–620.
* F. W. J. Olver and J. M. Smith, "Associated Legendre functions on the cut",
  *J. Comput. Phys.* 51 (1983), no. 3, 502–518.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Slit-Plane Membership and Holomorphicity of `ferrersU`, `ferrersV`, and `ferrersRad` -/

private lemma notMem_Iic_zero_of_add_inv_mem_ferrersDomain {w x : ℂ} (hw : w ≠ 0)
    (hx : x ∈ ferrersDomain) (hsum : w + w⁻¹ = 2 * x) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    by_contra hre
    simp only [not_lt] at hre
    have hw_ne : w.re ≠ 0 := fun hr0 ↦ hw (_root_.Complex.ext hr0 him)
    set r : ℝ := -w.re
    have hr_pos : 0 < r := by dsimp only [r]; linarith [lt_of_le_of_ne hre hw_ne]
    have hwr : w = -((r : ℝ) : ℂ) := _root_.Complex.ext (by simp [r]) (by simp [him])
    have hx_eq : x = ((-((r + r⁻¹) / 2) : ℝ) : ℂ) := by
      have h2x : 2 * x = ((-((r + r⁻¹)) : ℝ) : ℂ) := by
        rw [← hsum, hwr]; push_cast; ring
      calc x = (2 * x) / 2 := by ring
        _ = ((-((r + r⁻¹)) : ℝ) : ℂ) / 2 := by rw [h2x]
        _ = ((-((r + r⁻¹) / 2) : ℝ) : ℂ) := by push_cast; ring
    have hle1 : -((r + r⁻¹) / 2) ≤ -1 := by
      have hsub : 0 ≤ r + r⁻¹ - 2 := by
        have : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp [hr_pos.ne']; ring
        rw [this]
        positivity
      linarith
    exact (mem_ferrersDomain_iff_notMem.mp hx).1 ⟨-((r + r⁻¹) / 2), hle1, hx_eq.symm⟩
  · exact Or.inr him

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the auxiliary radical `ferrersU x` lies in
`Complex.slitPlane`. -/
theorem ferrersU_mem_slitPlane {x : ℂ} (hx : x ∈ ferrersDomain) : ferrersU x ∈ slitPlane := by
  refine notMem_Iic_zero_of_add_inv_mem_ferrersDomain (ferrersU_ne_zero x) hx ?_
  rw [← ferrersV_eq_inv_ferrersU, ferrersU_def, ferrersV_def]
  ring

/-- For `x ∈ PaperLib.Complex.ferrersDomain`, the auxiliary radical `ferrersV x` lies in
`Complex.slitPlane`. -/
theorem ferrersV_mem_slitPlane {x : ℂ} (hx : x ∈ ferrersDomain) : ferrersV x ∈ slitPlane := by
  refine notMem_Iic_zero_of_add_inv_mem_ferrersDomain (ferrersV_ne_zero x) hx ?_
  rw [← ferrersU_eq_inv_ferrersV, ferrersU_def, ferrersV_def]
  ring

/-- Signed radical $r_\sigma(x) = x + \sigma i (1 - x^2)^{1/2}$ unifying
`PaperLib.Complex.ferrersU` ($\sigma = 1$) and `PaperLib.Complex.ferrersV` ($\sigma = -1$). -/
def ferrersRad (σ x : ℂ) : ℂ :=
  x + σ * _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2)

/-- Definitional unfolding of `PaperLib.Complex.ferrersRad`. -/
theorem ferrersRad_def (σ x : ℂ) :
    ferrersRad σ x = x + σ * _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2) := by rfl

/-- For $\sigma = 1$, `ferrersRad 1 x` equals `PaperLib.Complex.ferrersU x`. -/
theorem ferrersRad_one (x : ℂ) : ferrersRad 1 x = ferrersU x := by
  rw [ferrersRad, ferrersU_def]; ring

/-- For $\sigma = -1$, `ferrersRad (-1) x` equals `PaperLib.Complex.ferrersV x`. -/
theorem ferrersRad_neg_one (x : ℂ) : ferrersRad (-1) x = ferrersV x := by
  rw [ferrersRad, ferrersV_def]; ring

private lemma ferrersRad_mul_neg {σ : ℂ} (hσ : σ ^ 2 = 1) (x : ℂ) :
    ferrersRad σ x * ferrersRad (-σ) x = 1 := by
  have h1 : ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) =
      (1 - x ^ 2) ^ (((1 : ℂ) / 2) * (2 : ℕ)) :=
    (cpow_mul_nat (x := 1 - x ^ 2) ((1 : ℂ) / 2) 2).symm
  have hsq : ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - x ^ 2 := by
    rw [h1]; norm_num
  dsimp only [ferrersRad]
  calc
    (x + σ * _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2)) *
        (x + -σ * _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2))
      = x ^ 2 - σ ^ 2 * _root_.Complex.I ^ 2 * ((1 - x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
    _ = x ^ 2 - 1 * (-1) * (1 - x ^ 2) := by rw [hσ, I_sq, hsq]
    _ = 1 := by ring

/-- For $\sigma^2 = 1$ and any $x \in \mathbb{C}$, `PaperLib.Complex.ferrersRad σ x ≠ 0`. -/
theorem ferrersRad_ne_zero {σ : ℂ} (hσ : σ ^ 2 = 1) (x : ℂ) : ferrersRad σ x ≠ 0 := by
  intro h0
  have h := ferrersRad_mul_neg hσ x
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- For $\sigma^2 = 1$ and $x \in \mathrm{PaperLib.Complex.ferrersDomain}$,
`PaperLib.Complex.ferrersRad σ x ∈ Complex.slitPlane`. -/
theorem ferrersRad_mem_slitPlane {σ : ℂ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersRad σ x ∈ slitPlane := by
  refine notMem_Iic_zero_of_add_inv_mem_ferrersDomain (ferrersRad_ne_zero hσ x) hx ?_
  have hinv : (ferrersRad σ x)⁻¹ = ferrersRad (-σ) x :=
    (eq_inv_of_mul_eq_one_right (ferrersRad_mul_neg hσ x)).symm
  rw [hinv]
  dsimp only [ferrersRad]
  ring

private lemma ferrersRad_sq_mem_cutPlane {σ : ℂ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersRad σ x ^ 2 ∈ cutPlane := by
  have hcases : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hcases with rfl | rfl
  · rw [ferrersRad_one, ← ferrersU_div_ferrersV_eq_sq]
    exact ferrersU_div_ferrersV_mem_cutPlane hx
  · rw [ferrersRad_neg_one, ← ferrersV_div_ferrersU_eq_sq]
    exact ferrersV_div_ferrersU_mem_cutPlane hx

private lemma one_sub_sq_cpow_half_ne_zero {x : ℂ} (hx : x ∈ ferrersDomain) :
    (1 - x ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := by
  rw [cpow_def_of_ne_zero (slitPlane_ne_zero (one_sub_sq_mem_slitPlane hx))]
  exact exp_ne_zero _

private lemma hasDerivAt_one_sub_sq_cpow_half {x : ℂ} (hx : x ∈ ferrersDomain) :
    HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ ((1 : ℂ) / 2))
      (-x / (1 - x ^ 2) ^ ((1 : ℂ) / 2)) x := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  have hd := h1.cpow_const (c := (1 : ℂ) / 2) (one_sub_sq_mem_slitPlane hx)
  refine hd.congr_deriv ?_
  have hs_ne : (1 - x ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := one_sub_sq_cpow_half_ne_zero hx
  have hcp : (1 - x ^ 2) ^ ((1 : ℂ) / 2 - 1) = ((1 - x ^ 2) ^ ((1 : ℂ) / 2))⁻¹ := by
    rw [show (1 : ℂ) / 2 - 1 = -((1 : ℂ) / 2) by ring, cpow_neg]
  rw [hcp]
  field_simp [hs_ne]

/-- Complex derivative of `PaperLib.Complex.ferrersRad σ` at
`x ∈ PaperLib.Complex.ferrersDomain` for $\sigma^2 = 1$. -/
theorem hasDerivAt_ferrersRad {σ : ℂ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : x ∈ ferrersDomain) :
    HasDerivAt (ferrersRad σ)
      (-σ * _root_.Complex.I * ferrersRad σ x / (1 - x ^ 2) ^ ((1 : ℂ) / 2)) x := by
  have hd := (hasDerivAt_id x).add
    ((hasDerivAt_one_sub_sq_cpow_half hx).const_mul (σ * _root_.Complex.I))
  refine hd.congr_deriv ?_
  have hs_ne : (1 - x ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := one_sub_sq_cpow_half_ne_zero hx
  dsimp only [ferrersRad]
  field_simp [hs_ne]
  calc
    (1 - x ^ 2) ^ ((1 : ℂ) / 2) + -(σ * _root_.Complex.I * x)
      = -σ * _root_.Complex.I * x - (σ ^ 2 * _root_.Complex.I ^ 2) * (1 -
        x ^ 2) ^ ((1 : ℂ) / 2) := by
          rw [hσ, I_sq]; ring
    _ = -(σ * _root_.Complex.I * (x + σ * _root_.Complex.I * (1 - x ^ 2) ^ ((1 : ℂ) / 2))) := by
      ring

/-- `PaperLib.Complex.ferrersU` is complex-analytic on `PaperLib.Complex.ferrersDomain`. -/
theorem analyticOnNhd_ferrersU : AnalyticOnNhd ℂ ferrersU ferrersDomain := by
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_) isOpen_ferrersDomain
  have hd := hasDerivAt_ferrersRad (σ := 1) (by norm_num) hx
  rw [show ferrersRad 1 = ferrersU from funext ferrersRad_one] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- `PaperLib.Complex.ferrersV` is complex-analytic on `PaperLib.Complex.ferrersDomain`. -/
theorem analyticOnNhd_ferrersV : AnalyticOnNhd ℂ ferrersV ferrersDomain := by
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_) isOpen_ferrersDomain
  have hd := hasDerivAt_ferrersRad (σ := -1) (by norm_num) hx
  rw [show ferrersRad (-1) = ferrersV from funext ferrersRad_neg_one] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-! ### 2. Associated Legendre ODE for Both Hypergeometric Branches -/

/-- The $\sigma$-branch ($\sigma^2 = 1$) in the cut-plane hypergeometric representation of
$\mathsf{P}_\nu^\mu(x)$. -/
def ferrersHypergeomBranch (σ ν μ x : ℂ) : ℂ :=
  (1 - x ^ 2) ^ (μ / 2) * (ferrersRad σ x) ^ (ν + μ + 1) *
    regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2) ((ferrersRad σ x) ^ 2)

/-- Definitional unfolding of `PaperLib.Complex.ferrersHypergeomBranch`. -/
theorem ferrersHypergeomBranch_def (σ ν μ x : ℂ) :
    ferrersHypergeomBranch σ ν μ x =
      (1 - x ^ 2) ^ (μ / 2) * (ferrersRad σ x) ^ (ν + μ + 1) *
        regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
          ((ferrersRad σ x) ^ 2) := by rfl

/-- For $\sigma^2 = 1$ and all $\nu, \mu \in \mathbb{C}$,
`PaperLib.Complex.ferrersHypergeomBranch σ ν μ` is complex-analytic on
`PaperLib.Complex.ferrersDomain`. -/
theorem analyticOnNhd_ferrersHypergeomBranch {σ : ℂ} (hσ : σ ^ 2 = 1) (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersHypergeomBranch σ ν μ) ferrersDomain := by
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_) isOpen_ferrersDomain
  have hrad : DifferentiableAt ℂ (ferrersRad σ) x :=
    (hasDerivAt_ferrersRad hσ hx).differentiableAt
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w ^ 2) ^ (μ / 2)) x :=
    (((differentiableAt_pow 2).const_sub 1).cpow_const (one_sub_sq_mem_slitPlane hx))
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (ferrersRad σ w) ^ (ν + μ + 1)) x :=
    hrad.cpow_const (ferrersRad_mem_slitPlane hσ hx)
  have h3 : DifferentiableAt ℂ
      (fun w : ℂ ↦ regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
        ((ferrersRad σ w) ^ 2)) x :=
    ((analyticOnNhd_regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
      ((ferrersRad σ x) ^ 2) (ferrersRad_sq_mem_cutPlane hσ hx)).differentiableAt).comp x
      (hrad.pow 2)
  exact ((h1.mul h2).mul h3).differentiableWithinAt

/-- **Associated Legendre ODE for each hypergeometric branch**: for $\sigma^2 = 1$, all
$\nu, \mu \in \mathbb{C}$, and all $x \in \mathrm{PaperLib.Complex.ferrersDomain}$,
$w = \mathrm{PaperLib.Complex.ferrersHypergeomBranch}\;\sigma\;\nu\;\mu$ satisfies
$(1 - x^2) w''(x) - 2 x w'(x) + (\nu(\nu + 1) - \mu^2 / (1 - x^2)) w(x) = 0$. -/
theorem ferrersHypergeomBranch_ode {σ : ℂ} (hσ : σ ^ 2 = 1) (ν μ : ℂ) {x : ℂ}
    (hx : x ∈ ferrersDomain) :
    (1 - x ^ 2) * deriv (deriv (ferrersHypergeomBranch σ ν μ)) x -
      2 * x * deriv (ferrersHypergeomBranch σ ν μ) x +
      (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * ferrersHypergeomBranch σ ν μ x = 0 := by
  let a : ℂ := μ + 1 / 2
  let b : ℂ := ν + μ + 1
  let c : ℂ := ν + 3 / 2
  let s : ℂ → ℂ := fun w ↦ (1 - w ^ 2) ^ ((1 : ℂ) / 2)
  let r : ℂ → ℂ := ferrersRad σ
  let P : ℂ → ℂ := fun w ↦ (1 - w ^ 2) ^ (μ / 2)
  let Q : ℂ → ℂ := fun w ↦ (r w) ^ b
  let F : ℂ → ℂ := regularizedGaussHGFunCut a b c
  let H : ℂ → ℂ := fun w ↦ F ((r w) ^ 2)
  have hs_sq : ∀ w : ℂ, s w ^ 2 = 1 - w ^ 2 := fun w ↦ by
    have h1 : ((1 - w ^ 2) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) =
        (1 - w ^ 2) ^ (((1 : ℂ) / 2) * (2 : ℕ)) :=
      (cpow_mul_nat (x := 1 - w ^ 2) ((1 : ℂ) / 2) 2).symm
    dsimp only [s]; rw [h1]; norm_num
  have hs_ne : ∀ w ∈ ferrersDomain, s w ≠ 0 := fun _ hw ↦ one_sub_sq_cpow_half_ne_zero hw
  have h1w2_ne : ∀ w ∈ ferrersDomain, 1 - w ^ 2 ≠ 0 := fun _ hw ↦
    slitPlane_ne_zero (one_sub_sq_mem_slitPlane hw)
  have hr_ne : ∀ w : ℂ, r w ≠ 0 := fun w ↦ ferrersRad_ne_zero hσ w
  have hs_deriv : ∀ w ∈ ferrersDomain, HasDerivAt s (-w / s w) w := fun w hw ↦
    hasDerivAt_one_sub_sq_cpow_half hw
  have hr_deriv : ∀ w ∈ ferrersDomain, HasDerivAt r (-σ * _root_.Complex.I * r w / s w) w :=
    fun w hw ↦
    hasDerivAt_ferrersRad hσ hw
  have hP_deriv : ∀ w ∈ ferrersDomain, HasDerivAt P ((-μ * w / s w ^ 2) * P w) w := by
    intro w hw
    have h1 : HasDerivAt (fun t : ℂ ↦ 1 - t ^ 2) (-(2 * w)) w := by
      simpa using ((hasDerivAt_pow 2 w).const_sub 1)
    have hd := h1.cpow_const (c := μ / 2) (one_sub_sq_mem_slitPlane hw)
    refine hd.congr_deriv ?_
    have hcp : (1 - w ^ 2) ^ (μ / 2 - 1) = P w * (1 - w ^ 2)⁻¹ := by
      dsimp only [P]
      rw [show μ / 2 - 1 = μ / 2 + (-1 : ℂ) by ring, cpow_add _ _ (h1w2_ne w hw), cpow_neg_one]
    rw [hcp, hs_sq w]
    field_simp [h1w2_ne w hw]
  have hQ_deriv : ∀ w ∈ ferrersDomain,
    HasDerivAt Q ((-σ * _root_.Complex.I * b / s w) * Q w) w := by
    intro w hw
    have hd := (hr_deriv w hw).cpow_const (c := b) (ferrersRad_mem_slitPlane hσ hw)
    refine hd.congr_deriv ?_
    have hcp : (r w) ^ (b - 1) = Q w * (r w)⁻¹ := by
      dsimp only [Q]
      rw [show b - 1 = b + (-1 : ℂ) by ring, cpow_add _ _ (hr_ne w), cpow_neg_one]
    rw [hcp]
    field_simp [hr_ne w, hs_ne w hw]
  have hH_deriv : ∀ w ∈ ferrersDomain,
      HasDerivAt H ((-2 * σ * _root_.Complex.I * (r w) ^ 2 / s w) * deriv F ((r w) ^ 2)) w := by
    intro w hw
    have hz : HasDerivAt (fun t : ℂ ↦ (r t) ^ 2)
        ((2 : ℕ) * (r w) ^ (2 - 1) * (-σ * _root_.Complex.I * r w / s w)) w :=
      (hr_deriv w hw).pow 2
    have hF : HasDerivAt F (deriv F ((r w) ^ 2)) ((r w) ^ 2) :=
      ((analyticOnNhd_regularizedGaussHGFunCut a b c ((r w) ^ 2)
        (ferrersRad_sq_mem_cutPlane hσ hw)).differentiableAt).hasDerivAt
    refine (hF.comp w hz).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp [hs_ne w hw]
    ring
  let A : ℂ → ℂ := fun w ↦ (-μ * w / s w ^ 2 - σ * _root_.Complex.I * b / s w) * (P w * Q w * H w)
  let B : ℂ → ℂ := fun w ↦
      (-2 * σ * _root_.Complex.I * (r w) ^ 2 / s w) * (P w * Q w * deriv F ((r w) ^ 2))
  have hW_deriv : ∀ w ∈ ferrersDomain, HasDerivAt (ferrersHypergeomBranch σ ν μ) (A w + B w) w := by
    intro w hw
    have hd := ((hP_deriv w hw).mul (hQ_deriv w hw)).mul (hH_deriv w hw)
    change HasDerivAt (ferrersHypergeomBranch σ ν μ) _ w at hd
    refine hd.congr_deriv ?_
    dsimp only [A, B, H, Pi.mul_apply]
    ring
  have hA_deriv : HasDerivAt A
      (((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4 -
          σ * _root_.Complex.I * b * x / s x ^ 3) * (P x * Q x * H x) +
        (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * (A x + B x)) x := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -μ * w / s w ^ 2)
        ((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4) x := by
      have hnum : HasDerivAt (fun w : ℂ ↦ -μ * w) (-μ) x := by
        simpa using (hasDerivAt_id x).const_mul (-μ)
      have hden : HasDerivAt (fun w : ℂ ↦ s w ^ 2) ((2 : ℕ) * s x ^ (2 - 1) * (-x / s x)) x :=
        (hs_deriv x hx).pow 2
      have hd := hnum.div hden (pow_ne_zero 2 (hs_ne x hx))
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      have hs4 : (s x ^ 2) ^ 2 = s x ^ 4 := by ring
      rw [hs4]
      field_simp [hs_ne x hx]
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ σ * _root_.Complex.I * b / s w)
        (σ * _root_.Complex.I * b * x / s x ^ 3) x := by
      have hd : HasDerivAt (fun w : ℂ ↦ (σ * _root_.Complex.I * b) * (s w)⁻¹)
          ((σ * _root_.Complex.I * b) * (-(-x / s x) / s x ^ 2)) x :=
        ((hs_deriv x hx).inv (hs_ne x hx)).const_mul (σ * _root_.Complex.I * b)
      have heq : (fun w : ℂ ↦ (σ * _root_.Complex.I * b) * (s w)⁻¹) =
          fun w : ℂ ↦ σ * _root_.Complex.I * b / s w := funext fun w ↦ (div_eq_mul_inv _ _).symm
      rw [heq] at hd
      refine hd.congr_deriv ?_
      field_simp [hs_ne x hx]
    have hW : HasDerivAt (fun w : ℂ ↦ P w * Q w * H w) (A x + B x) x := hW_deriv x hx
    have hd := (h1.sub h2).mul hW
    refine hd.congr_deriv ?_
    dsimp only [A, Pi.sub_apply]
  have hB_deriv : HasDerivAt B
      (((4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
            2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) +
          (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) *
            (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x)) *
          (P x * Q x * deriv F ((r x) ^ 2)) +
        (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 4 / s x ^ 2) *
          (P x * Q x * deriv (deriv F) ((r x) ^ 2))) x := by
    have hpref : HasDerivAt (fun w : ℂ ↦ -2 * σ * _root_.Complex.I * (r w) ^ 2 / s w)
        (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
          2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) x := by
      have hnum : HasDerivAt (fun w : ℂ ↦ -2 * σ * _root_.Complex.I * (r w) ^ 2)
          (-2 * σ * _root_.Complex.I * ((2 : ℕ) * (r x) ^ (2 -
            1) * (-σ * _root_.Complex.I * r x / s x))) x :=
        ((hr_deriv x hx).pow 2).const_mul (-2 * σ * _root_.Complex.I)
      have hd := hnum.div (hs_deriv x hx) (hs_ne x hx)
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      field_simp [hs_ne x hx]
      ring
    have hPQ : HasDerivAt (fun w : ℂ ↦ P w * Q w)
        ((-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * (P x * Q x)) x := by
      refine ((hP_deriv x hx).mul (hQ_deriv x hx)).congr_deriv ?_
      ring
    have hdF : HasDerivAt (fun w : ℂ ↦ deriv F ((r w) ^ 2))
        ((-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) * deriv (deriv F) ((r x) ^ 2)) x := by
      have hz : HasDerivAt (fun t : ℂ ↦ (r t) ^ 2)
          ((2 : ℕ) * (r x) ^ (2 - 1) * (-σ * _root_.Complex.I * r x / s x)) x :=
        (hr_deriv x hx).pow 2
      have hF' : HasDerivAt (deriv F) (deriv (deriv F) ((r x) ^ 2)) ((r x) ^ 2) :=
        (((analyticOnNhd_regularizedGaussHGFunCut a b c).deriv ((r x) ^ 2)
          (ferrersRad_sq_mem_cutPlane hσ hx)).differentiableAt).hasDerivAt
      refine (hF'.comp x hz).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      field_simp [hs_ne x hx]
      ring
    have hd := (hpref.mul hPQ).mul hdF
    have heqB :
        (((fun w : ℂ ↦ -2 * σ * _root_.Complex.I * (r w) ^ 2 / s w) * fun w : ℂ ↦ P w * Q w) *
          fun w : ℂ ↦ deriv F ((r w) ^ 2)) = B :=
      funext fun w ↦ mul_assoc _ _ _
    rw [heqB] at hd
    refine hd.congr_deriv ?_
    dsimp only [B, Pi.mul_apply]
    ring
  have hd1_eq : deriv (ferrersHypergeomBranch σ ν μ) x = A x + B x := (hW_deriv x hx).deriv
  have hd2_eq : deriv (deriv (ferrersHypergeomBranch σ ν μ)) x =
      (((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4 -
          σ * _root_.Complex.I * b * x / s x ^ 3) * (P x * Q x * H x) +
        (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * (A x + B x)) +
      (((4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
            2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) +
          (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) *
            (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x)) *
          (P x * Q x * deriv F ((r x) ^ 2)) +
        (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 4 / s x ^ 2) *
          (P x * Q x * deriv (deriv F) ((r x) ^ 2))) := by
    have hev : deriv (ferrersHypergeomBranch σ ν μ) =ᶠ[𝓝 x] fun w ↦ A w + B w := by
      filter_upwards [isOpen_ferrersDomain.mem_nhds hx] with w hw
      exact (hW_deriv w hw).deriv
    rw [Filter.EventuallyEq.deriv_eq hev]
    change deriv (A + B) x = _
    rw [(hA_deriv.add hB_deriv).deriv]
  have hode_F :
      (r x) ^ 2 * (1 - (r x) ^ 2) * deriv (deriv F) ((r x) ^ 2) +
        (c - (a + b + 1) * (r x) ^ 2) * deriv F ((r x) ^ 2) -
        a * b * F ((r x) ^ 2) = 0 :=
    regularizedGaussHGFunCut_ode a b c (ferrersRad_sq_mem_cutPlane hσ hx)
  have h1_sub_r2 : 1 - (r x) ^ 2 = -2 * σ * _root_.Complex.I * s x * r x := by
    dsimp only [r]
    calc
      1 - (x + σ * _root_.Complex.I * s x) ^ 2
        = (1 - x ^ 2 - s x ^ 2) + (1 - σ ^ 2 * _root_.Complex.I ^ 2) * s x ^ 2 -
            2 * σ * _root_.Complex.I * s x * x := by ring
      _ = 0 + (1 - 1 * (-1)) * s x ^ 2 - 2 * σ * _root_.Complex.I * s x * x := by
          rw [hs_sq x, hσ, I_sq]; ring
      _ = -2 * σ * _root_.Complex.I * s x * (x + σ * _root_.Complex.I * s x) +
            2 * (σ ^ 2 * _root_.Complex.I ^ 2 + 1) * s x ^ 2 := by ring
      _ = -2 * σ * _root_.Complex.I * s x * (x + σ * _root_.Complex.I * s x) := by
        rw [hσ, I_sq]; ring
  rw [hd1_eq, hd2_eq]
  change (1 - x ^ 2) * _ - 2 * x * (A x + B x) +
    (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (P x * Q x * H x) = 0
  have hPQ_fac :
      (1 - x ^ 2) *
          ((((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4 -
              σ * _root_.Complex.I * b * x / s x ^ 3) * (P x * Q x * H x) +
            (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * (A x + B x)) +
          (((4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
                2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) +
              (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) *
                (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x)) *
              (P x * Q x * deriv F ((r x) ^ 2)) +
            (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 4 / s x ^ 2) *
              (P x * Q x * deriv (deriv F) ((r x) ^ 2)))) -
        2 * x * (A x + B x) +
        (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (P x * Q x * H x) =
      (P x * Q x) *
        ((1 - x ^ 2) *
            (((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4 -
                σ * _root_.Complex.I * b * x / s x ^ 3) * H x +
              (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) *
                ((-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * H x +
                  (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) * deriv F ((r x) ^ 2)) +
              (((4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
                    2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) +
                  (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) *
                    (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x)) *
                  deriv F ((r x) ^ 2) +
                (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 4 / s x ^ 2) *
                  deriv (deriv F) ((r x) ^ 2))) -
          2 * x *
            ((-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * H x +
              (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) * deriv F ((r x) ^ 2)) +
          (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * H x) := by
    dsimp only [A, B]; ring
  have halg :
      (1 - x ^ 2) *
          ((((-μ * s x ^ 2 - 2 * μ * x ^ 2) / s x ^ 4 -
              σ * _root_.Complex.I * b * x / s x ^ 3) * (P x * Q x * H x) +
            (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x) * (A x + B x)) +
          (((4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 2 / s x ^ 2 -
                2 * σ * _root_.Complex.I * (r x) ^ 2 * x / s x ^ 3) +
              (-2 * σ * _root_.Complex.I * (r x) ^ 2 / s x) *
                (-μ * x / s x ^ 2 - σ * _root_.Complex.I * b / s x)) *
              (P x * Q x * deriv F ((r x) ^ 2)) +
            (4 * (σ * _root_.Complex.I) ^ 2 * (r x) ^ 4 / s x ^ 2) *
              (P x * Q x * deriv (deriv F) ((r x) ^ 2)))) -
        2 * x * (A x + B x) +
        (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (P x * Q x * H x) =
      (P x * Q x) *
        ((-2 * σ * _root_.Complex.I * r x / s x) *
          ((r x) ^ 2 * (1 - (r x) ^ 2) * deriv (deriv F) ((r x) ^ 2) +
            (c - (a + b + 1) * (r x) ^ 2) * deriv F ((r x) ^ 2) -
            a * b * F ((r x) ^ 2))) := by
    rw [hPQ_fac]
    refine congrArg ((P x * Q x) * ·) ?_
    rw [← hs_sq x, h1_sub_r2]
    dsimp only [H, r, ferrersRad, a, c]
    field_simp [hs_ne x hx]
    have hfold : (1 - x ^ 2) ^ ((1 : ℂ) / 2) = s x := rfl
    simp only [hfold]
    have hs2x : s x ^ 2 = 1 - x ^ 2 := hs_sq x
    have hσ2 : σ ^ 2 = 1 := hσ
    have hI2 : _root_.Complex.I ^ 2 = -1 := I_sq
    refine sub_eq_zero.mp ?_
    dsimp only [b]
    ring_nf
    have hI3 : _root_.Complex.I ^ 3 = -_root_.Complex.I := by
      linear_combination _root_.Complex.I * hI2
    have hI4 : _root_.Complex.I ^ 4 = 1 := by linear_combination (_root_.Complex.I ^ 2 - 1) * hI2
    have hσ3 : σ ^ 3 = σ := by linear_combination σ * hσ2
    have hσ4 : σ ^ 4 = 1 := by linear_combination (σ ^ 2 + 1) * hσ2
    have hs3 : s x ^ 3 = (1 - x ^ 2) * s x := by linear_combination s x * hs2x
    have hs4 : s x ^ 4 = (1 - x ^ 2) ^ 2 := by linear_combination (s x ^ 2 + (1 - x ^ 2)) * hs2x
    simp only [hI4, hI3, hI2, hσ4, hσ3, hσ2, hs4, hs3, hs2x]
    ring
  rw [halg, hode_F, mul_zero, mul_zero]

end PaperLib.Complex

end
