module

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import PaperLib.Probability.Diffusion.ScaleSpeed

/-!
# Dirichlet Exit-Time Moment Hierarchy, Symmetric Potential Diffusions, and Boundary Laplace Method

This module develops Dirichlet Poisson uniqueness, the recursive exit-time moment hierarchy and
variance potential identity, symmetric gradient-potential diffusions with Gardiner's exact
double-integral mean-exit formula, and one-sided stationary boundary Laplace asymptotics:

1. **Dirichlet boundary-value uniqueness** (`eq_greenPotential_of_diffusionGenerator`): any
   function continuous on $[l, r]$ and twice differentiable on $(l, r)$ solving
   $(\mathcal{L}_{b,a} u)(x) = -\psi(x)$ on $(l, r)$ with $u(l) = u(r) = 0$ coincides with
   `ProbabilityTheory.diffusionGreenPotential` on $[l, r]$.
2. **Recursive exit-time moment hierarchy and variance potential** (`exitMomentPotential`,
   `exitMomentPotential_two_sub_sq_eq_greenPotential`,
   `meanExitPotential_sq_lt_exitMomentPotential_two`): recursive hierarchy $T_0 \equiv 1$,
   $T_{n+1} = (n + 1)\,R_{l,r} T_n$, global continuity, boundary vanishing, strict interior
   positivity, $(\mathcal{L}_{b,a} T_{n+1})(x) = -(n + 1) T_n(x)$, and
   $T_2(x) - v_{l,r}(x)^2 = R_{l,r}(a\,(v'_{l,r})^2)(x) > 0$ on $(l, r)$.
3. **Symmetric potential diffusions and Gardiner's double-integral formula**
   (`scaleDeriv_neg_deriv_potential`, `scaleFunction_neg_deriv_potential_neg`,
   `speedDensity_neg_deriv_potential`, `greenKernel_even_neg`, `exitMomentPotential_even_neg`,
   `deriv_exitMomentPotential_even_zero`, `meanExitPotential_even_potential_eq`,
   `meanExitPotential_even_potential_zero`): parity of scale, speed, Green kernel, and exit-time
   moments for even $C^1$ potentials $V$ on $[-R, R]$, plus Gardiner's double integral
   $v_{-R,R}(x) = 2 \int_{|x|}^R \mathrm{e}^{2 V(z)}
   \bigl(\int_0^z \mathrm{e}^{-2 V(y)}\,\mathrm{d}y\bigr)\,\mathrm{d}z$.
4. **One-sided stationary boundary Laplace's method and concrete benchmarks**
   (`Asymptotics.tendsto_laplace_left_stationary_min`,
   `Asymptotics.isEquivalent_laplace_left_stationary_min`,
   `Asymptotics.tendsto_laplace_right_stationary_min`,
   `Asymptotics.isEquivalent_laplace_right_stationary_min`,
   `meanExitPotential_zero_drift_symm`, `exitMomentPotential_two_zero_drift_symm_zero`,
   `Asymptotics.isEquivalent_intervalIntegral_exp_neg_mul_sq`): Banach-space limits and scalar
   asymptotic equivalences at stationary boundary minima, plus Brownian and half-Gaussian witnesses.

## Main declarations

* `ProbabilityTheory.eq_greenPotential_of_diffusionGenerator`: Dirichlet boundary-value uniqueness
  for `ProbabilityTheory.diffusionGenerator` on $[l, r]$.
* `ProbabilityTheory.exitMomentPotential`,
  `ProbabilityTheory.diffusionGenerator_exitMomentPotential`,
  `ProbabilityTheory.exitMomentPotential_two_sub_sq_eq_greenPotential`,
  `ProbabilityTheory.meanExitPotential_sq_lt_exitMomentPotential_two`: recursive exit-time moment
  hierarchy, Poisson recursion, exact variance Green potential, and strict variance positivity.
* `ProbabilityTheory.scaleDeriv_neg_deriv_potential`,
  `ProbabilityTheory.scaleFunction_neg_deriv_potential_neg`,
  `ProbabilityTheory.speedDensity_neg_deriv_potential`, `ProbabilityTheory.greenKernel_even_neg`,
  `ProbabilityTheory.exitMomentPotential_even_neg`,
  `ProbabilityTheory.deriv_exitMomentPotential_even_zero`,
  `ProbabilityTheory.meanExitPotential_even_potential_eq`,
  `ProbabilityTheory.meanExitPotential_even_potential_zero`: symmetric gradient-potential diffusions
  and Gardiner's double-integral formula on $[-R, R]$.
* `Asymptotics.tendsto_laplace_left_stationary_min`,
  `Asymptotics.isEquivalent_laplace_left_stationary_min`,
  `Asymptotics.tendsto_laplace_right_stationary_min`,
  `Asymptotics.isEquivalent_laplace_right_stationary_min`: one-sided stationary boundary Laplace's
  method at left and right endpoints.
* `ProbabilityTheory.meanExitPotential_zero_drift_symm`,
  `ProbabilityTheory.exitMomentPotential_two_zero_drift_symm_zero`,
  `Asymptotics.isEquivalent_intervalIntegral_exp_neg_mul_sq`: Brownian exit-moment and half-Gaussian
  asymptotic witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ProbabilityTheory

/-! ### 1. Continuity of Green Potentials and Dirichlet Boundary-Value Uniqueness -/

section DirichletUniqueness

/-- Global continuity of `ProbabilityTheory.diffusionGreenPotential` on $\mathbb{R}$ for continuous
coefficients $b, a$ with $a > 0$ and continuous source $\psi$. -/
theorem continuous_greenPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (diffusionGreenPotential b a x₀ l r ψ) := by
  have hS : Continuous (scaleFunction b a x₀) := (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  have hunc : Continuous (Function.uncurry
      (fun x y ↦ greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y)) := by
    change Continuous (fun p : ℝ × ℝ ↦
      greenKernel b a x₀ l r p.1 p.2 * ψ p.2 * speedDensity b a x₀ p.2)
    simp only [greenKernel_apply]; fun_prop
  simpa [diffusionGreenPotential_def] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc l r

/-- Global continuity of `ProbabilityTheory.meanExitPotential` on $\mathbb{R}$ under continuous
coefficients $b, a$ with $a > 0$. -/
theorem continuous_meanExitPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) :
    Continuous (meanExitPotential b a x₀ l r) :=
  meanExitPotential_def b a x₀ l r ▸ continuous_greenPotential hb ha ha_pos x₀ l r continuous_const

private lemma eq_const_on_Icc_of_deriv_eq_zero {f : ℝ → ℝ} {l r : ℝ}
    (hf_cont : ContinuousOn f (Icc l r)) (hf_diff : ∀ x ∈ Ioo l r, DifferentiableAt ℝ f x)
    (hf_deriv : ∀ x ∈ Ioo l r, deriv f x = 0) :
    ∀ x ∈ Icc l r, f x = f l := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hlx
  · rfl
  · obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope f hlx
      (hf_cont.mono (Icc_subset_Icc_right hx.2))
      (fun z hz ↦ (hf_diff z ⟨hz.1, hz.2.trans_le hx.2⟩).differentiableWithinAt)
    rw [hf_deriv c ⟨hc_mem.1, hc_mem.2.trans_le hx.2⟩, eq_comm, div_eq_zero_iff] at hc_slope
    exact sub_eq_zero.mp (hc_slope.resolve_right (sub_ne_zero.mpr hlx.ne'))

/-- **Dirichlet Boundary-Value Uniqueness for `ProbabilityTheory.diffusionGenerator`.** Let $b, a$
be continuous with $a > 0$, let $l < r$, and let $\psi$ be continuous. If $u : \mathbb{R} \to
\mathbb{R}$ is continuous on $[l, r]$, is twice differentiable on $(l, r)$, satisfies
$(\mathcal{L}_{b,a} u)(x) = -\psi(x)$ for all $x \in (l, r)$, and vanishes at $l$ and $r$, then
$u(x) = (R_{l,r}\psi)(x)$ for all $x \in [l, r]$. -/
theorem eq_greenPotential_of_diffusionGenerator {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (hlr : l < r)
    {ψ u : ℝ → ℝ} (hψ : Continuous ψ) (hu_cont : ContinuousOn u (Icc l r))
    (hu_diff : ∀ x ∈ Ioo l r, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x)
    (hu_pde : ∀ x ∈ Ioo l r, diffusionGenerator b a u x = -ψ x)
    (hul : u l = 0) (hur : u r = 0) :
    ∀ x ∈ Icc l r, u x = diffusionGreenPotential b a x₀ l r ψ x := by
  let g := diffusionGreenPotential b a x₀ l r ψ
  let w : ℝ → ℝ := fun z ↦ u z - g z
  have hw_cont : ContinuousOn w (Icc l r) :=
    hu_cont.sub (continuous_greenPotential hb ha ha_pos x₀ l r hψ).continuousOn
  have hwl : w l = 0 := by simp [w, g, hul, greenPotential_left b a x₀ hlr.le ψ]
  have hwr : w r = 0 := by simp [w, g, hur, greenPotential_right b a x₀ hlr.le ψ]
  have hw_d1_eq : ∀ z ∈ Ioo l r, deriv w z = deriv u z - deriv g z := fun z hz ↦
    deriv_sub (hu_diff z hz).1 (differentiableAt_greenPotential hb ha ha_pos x₀ hψ hz)
  have hw_ev : ∀ {z : ℝ}, z ∈ Ioo l r → deriv w =ᶠ[𝓝 z] fun y ↦ deriv u y - deriv g y :=
    fun hz ↦ by filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using hw_d1_eq y hy
  have hw_diff : ∀ z ∈ Ioo l r, DifferentiableAt ℝ w z ∧ DifferentiableAt ℝ (deriv w) z :=
    fun z hz ↦ ⟨(hu_diff z hz).1.sub (differentiableAt_greenPotential hb ha ha_pos x₀ hψ hz),
      (hw_ev hz).differentiableAt_iff.mpr
        ((hu_diff z hz).2.sub (differentiableAt_deriv_greenPotential hb ha ha_pos x₀ hψ hz))⟩
  have hw_gen : ∀ z ∈ Ioo l r, diffusionGenerator b a w z = 0 := fun z hz ↦ by
    have hd2_eq : deriv (deriv w) z = deriv (deriv u) z - deriv (deriv g) z :=
      (hw_ev hz).deriv_eq.trans
        (deriv_sub (hu_diff z hz).2 (differentiableAt_deriv_greenPotential hb ha ha_pos x₀ hψ hz))
    have hgpde : diffusionGenerator b a g z = -ψ z := by
      have h := neg_diffusionGenerator_greenPotential hb ha ha_pos x₀ hψ hz
      dsimp only [g]; linarith
    have hupde := hu_pde z hz
    rw [diffusionGenerator_apply] at hupde hgpde ⊢
    rw [hw_d1_eq z hz, hd2_eq]; linarith
  let q : ℝ → ℝ := fun z ↦ deriv w z / scaleDeriv b a x₀ z
  have hq_diff : ∀ z ∈ Ioo l r, DifferentiableAt ℝ q z := fun z hz ↦
    (hw_diff z hz).2.div (hasDerivAt_scaleDeriv hb ha ha_pos x₀ z).differentiableAt
      (scaleDeriv_ne_zero b a x₀ z)
  have hq_deriv : ∀ z ∈ Ioo l r, deriv q z = 0 := fun z hz ↦ by
    have hdiv := diffusionGenerator_eq_divergence_form_of_differentiableAt hb ha ha_pos x₀
      (hw_diff z hz).2
    rw [hw_gen z hz] at hdiv
    exact (mul_eq_zero.mp hdiv.symm).resolve_left
      (one_div_ne_zero (speedDensity_ne_zero b x₀ (ha_pos z)))
  let m₀ : ℝ := (l + r) / 2
  have hm₀ : m₀ ∈ Ioo l r := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
  let c : ℝ := q m₀
  have hdw_eq : ∀ z ∈ Ioo l r, deriv w z = c * scaleDeriv b a x₀ z := fun z hz ↦
    (div_eq_iff (scaleDeriv_ne_zero b a x₀ z)).mp
      (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hq_diff y hy).differentiableWithinAt) hq_deriv hz hm₀)
  let φ : ℝ → ℝ := fun z ↦ w z - c * scaleFunction b a x₀ z
  have hφ_cont : ContinuousOn φ (Icc l r) :=
    hw_cont.sub
      (continuous_const.mul (contDiff_scaleFunction hb ha ha_pos x₀).continuous).continuousOn
  have hφ_diff : ∀ z ∈ Ioo l r, DifferentiableAt ℝ φ z := fun z hz ↦
    (hw_diff z hz).1.sub ((hasDerivAt_scaleFunction hb ha ha_pos x₀ z).const_mul c).differentiableAt
  have hφ_deriv : ∀ z ∈ Ioo l r, deriv φ z = 0 := fun z hz ↦ by
    have hd : HasDerivAt φ (deriv w z - c * scaleDeriv b a x₀ z) z :=
      (hw_diff z hz).1.hasDerivAt.sub ((hasDerivAt_scaleFunction hb ha ha_pos x₀ z).const_mul c)
    rw [hd.deriv, hdw_eq z hz, sub_self]
  have hφ_const := eq_const_on_Icc_of_deriv_eq_zero hφ_cont hφ_diff hφ_deriv
  have hr_eq := hφ_const r (right_mem_Icc.mpr hlr.le)
  dsimp only [φ] at hr_eq
  rw [hwl, hwr, zero_sub, zero_sub, neg_inj] at hr_eq
  have hc0 : c = 0 := (mul_eq_zero.mp (by linarith :
      c * (scaleFunction b a x₀ r - scaleFunction b a x₀ l) = 0)).resolve_right
      (sub_ne_zero.mpr (strictMono_scaleFunction hb ha ha_pos x₀ hlr).ne')
  intro x hx
  have hx_eq := hφ_const x hx
  dsimp only [φ, w, g] at hx_eq
  rw [hc0, zero_mul, sub_zero, zero_mul, sub_zero] at hx_eq
  linarith [hx_eq, hwl]

end DirichletUniqueness

/-! ### 2. Recursive Exit-Time Moment Hierarchy and Variance Potential Identity -/

section ExitMomentHierarchy

/-- Recursive exit-time moment potential hierarchy $T_n$ on $[l, r]$ associated with
`ProbabilityTheory.diffusionGenerator`: $T_0 \equiv 1$ and
$T_{n+1}(x) = (n + 1)\,(R_{l,r} T_n)(x)$. -/
noncomputable def exitMomentPotential (b a : ℝ → ℝ) (x₀ l r : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun x ↦
      ((n + 1 : ℕ) : ℝ) * diffusionGreenPotential b a x₀ l r (exitMomentPotential b a x₀ l r n) x

/-- Definitional function equality for `ProbabilityTheory.exitMomentPotential` at order $0$. -/
lemma exitMomentPotential_zero_def (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    exitMomentPotential b a x₀ l r 0 = fun _ ↦ 1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.exitMomentPotential` at order $0$. -/
@[simp, grind =] theorem exitMomentPotential_zero (b a : ℝ → ℝ) (x₀ l r x : ℝ) :
    exitMomentPotential b a x₀ l r 0 x = 1 := rfl

/-- Definitional recursion for `ProbabilityTheory.exitMomentPotential` at order $n + 1$. -/
lemma exitMomentPotential_succ_def (b a : ℝ → ℝ) (x₀ l r : ℝ) (n : ℕ) :
    exitMomentPotential b a x₀ l r (n + 1) =
      fun x ↦ ((n + 1 : ℕ) : ℝ) *
        diffusionGreenPotential b a x₀ l r (exitMomentPotential b a x₀ l r n) x := rfl

/-- Pointwise recursive formula $T_{n+1}(x) = (n + 1)\,(R_{l,r} T_n)(x)$ for
`ProbabilityTheory.exitMomentPotential`. -/
@[grind =] theorem exitMomentPotential_succ (b a : ℝ → ℝ) (x₀ l r : ℝ) (n : ℕ) (x : ℝ) :
    exitMomentPotential b a x₀ l r (n + 1) x = ((n + 1 : ℕ) : ℝ) *
      diffusionGreenPotential b a x₀ l r (exitMomentPotential b a x₀ l r n) x := rfl

/-- First exit-time moment potential $T_1$ coincides with `ProbabilityTheory.meanExitPotential`. -/
@[simp] theorem exitMomentPotential_one (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    exitMomentPotential b a x₀ l r 1 = meanExitPotential b a x₀ l r := by
  ext x
  rw [exitMomentPotential_succ, exitMomentPotential_zero_def, meanExitPotential_def]; norm_num

/-- Global continuity of `ProbabilityTheory.exitMomentPotential` on $\mathbb{R}$ for every
$n \in \mathbb{N}$ under continuous coefficients $b, a$ with $a > 0$. -/
theorem continuous_exitMomentPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) :
    ∀ n : ℕ, Continuous (exitMomentPotential b a x₀ l r n)
  | 0 => continuous_const
  | n + 1 => continuous_const.mul (continuous_greenPotential hb ha ha_pos x₀ l r
      (continuous_exitMomentPotential hb ha ha_pos x₀ l r n))

/-- Left Dirichlet boundary condition $T_n(l) = 0$ for all $n \ge 1$ when $l \le r$. -/
theorem exitMomentPotential_left (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) {n : ℕ}
    (hn : 1 ≤ n) : exitMomentPotential b a x₀ l r n l = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [exitMomentPotential_succ, greenPotential_left b a x₀ hlr, mul_zero]

/-- Right Dirichlet boundary condition $T_n(r) = 0$ for all $n \ge 1$ when $l \le r$. -/
theorem exitMomentPotential_right (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) {n : ℕ}
    (hn : 1 ≤ n) : exitMomentPotential b a x₀ l r n r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [exitMomentPotential_succ, greenPotential_right b a x₀ hlr, mul_zero]

private lemma greenPotential_pos_of_nonneg_of_pos_at {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_nn : ∀ y ∈ Icc l r, 0 ≤ ψ y) {x c : ℝ} (hx : x ∈ Ioo l r) (hc : c ∈ Ioo l r)
    (hψc : 0 < ψ c) : 0 < diffusionGreenPotential b a x₀ l r ψ x := by
  have hlr : l < r := hx.1.trans hx.2
  have hS_cont : Continuous (scaleFunction b a x₀) :=
    (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  have hcont : Continuous (fun y ↦ greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y) := by
    simp only [greenKernel_apply]; fun_prop
  rw [greenPotential_apply]
  refine intervalIntegral.integral_pos hlr hcont.continuousOn (fun y hy ↦ mul_nonneg
    (mul_nonneg (greenKernel_nonneg hb ha ha_pos x₀ hlr ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2⟩)
      (hψ_nn y ⟨hy.1.le, hy.2⟩)) (speedDensity_pos b x₀ (ha_pos y)).le)
    ⟨c, ⟨hc.1.le, hc.2.le⟩, mul_pos (mul_pos (greenKernel_pos hb ha ha_pos x₀ hx hc) hψc)
      (speedDensity_pos b x₀ (ha_pos c))⟩

/-- Strict interior positivity $T_n(x) > 0$ on $(l, r)$ for every $n \in \mathbb{N}$. -/
theorem exitMomentPotential_pos {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Ioo l r → 0 < exitMomentPotential b a x₀ l r n x
  | 0, _, _ => zero_lt_one
  | n + 1, x, hx => by
      have hlr : l < r := hx.1.trans hx.2
      have hTn_cont := continuous_exitMomentPotential hb ha ha_pos x₀ l r n
      have hTn_nn : ∀ y ∈ Icc l r, 0 ≤ exitMomentPotential b a x₀ l r n y := fun y hy ↦
        closure_minimal (fun z hz ↦ (exitMomentPotential_pos hb ha ha_pos x₀ n hz).le)
          (isClosed_le continuous_const hTn_cont) (closure_Ioo hlr.ne ▸ hy)
      rw [exitMomentPotential_succ]
      exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
        (greenPotential_pos_of_nonneg_of_pos_at hb ha ha_pos x₀ hTn_cont hTn_nn hx hx
          (exitMomentPotential_pos hb ha ha_pos x₀ n hx))

/-- First-order interior differentiability of `ProbabilityTheory.exitMomentPotential` at order
$n + 1$ on $(l, r)$. -/
theorem differentiableAt_exitMomentPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (n : ℕ) {x : ℝ} (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (exitMomentPotential b a x₀ l r (n + 1)) x := by
  rw [exitMomentPotential_succ_def]
  exact (differentiableAt_greenPotential hb ha ha_pos x₀
    (continuous_exitMomentPotential hb ha ha_pos x₀ l r n) hx).const_mul _

/-- Second-order interior differentiability of `ProbabilityTheory.exitMomentPotential` at order
$n + 1$ on $(l, r)$. -/
theorem differentiableAt_deriv_exitMomentPotential {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (deriv (exitMomentPotential b a x₀ l r (n + 1))) x := by
  rw [exitMomentPotential_succ_def]
  have hd : deriv (fun y ↦ ((n + 1 : ℕ) : ℝ) *
      diffusionGreenPotential b a x₀ l r (exitMomentPotential b a x₀ l r n) y) =
        fun y ↦ ((n + 1 : ℕ) : ℝ) *
          deriv (diffusionGreenPotential b a x₀ l r (exitMomentPotential b a x₀ l r n)) y :=
    funext fun _ ↦ deriv_const_mul_field _
  rw [hd]
  exact (differentiableAt_deriv_greenPotential hb ha ha_pos x₀
    (continuous_exitMomentPotential hb ha ha_pos x₀ l r n) hx).const_mul _

/-- Recursive Dirichlet Poisson hierarchy $(\mathcal{L}_{b,a} T_{n+1})(x) = -(n + 1)\,T_n(x)$ on
$(l, r)$ for all $n \in \mathbb{N}$. -/
theorem diffusionGenerator_exitMomentPotential {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo l r) :
    diffusionGenerator b a (exitMomentPotential b a x₀ l r (n + 1)) x =
      -((n + 1 : ℕ) : ℝ) * exitMomentPotential b a x₀ l r n x := by
  rw [exitMomentPotential_succ_def, diffusionGenerator_const_mul]
  have h := neg_diffusionGenerator_greenPotential hb ha ha_pos x₀
    (continuous_exitMomentPotential hb ha ha_pos x₀ l r n) hx
  rw [← h]; ring

private noncomputable def smoothWronskianDeriv (b a : ℝ → ℝ) (x₀ l r : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (scaleDeriv b a x₀ y / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
    ((∫ z in y..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ z) *
        ψ z * speedDensity b a x₀ z) -
      ∫ z in l..y, (scaleFunction b a x₀ z - scaleFunction b a x₀ l) * ψ z * speedDensity b a x₀ z)

private lemma continuous_smoothWronskianDeriv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (smoothWronskianDeriv b a x₀ l r ψ) := by
  have hs' : Continuous (scaleDeriv b a x₀) := continuous_scaleDeriv hb ha ha_pos x₀
  have hS : Continuous (scaleFunction b a x₀) := (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  let g₁ : ℝ → ℝ := fun z ↦ (scaleFunction b a x₀ z - scaleFunction b a x₀ l) * ψ z *
    speedDensity b a x₀ z
  let g₂ : ℝ → ℝ := fun z ↦ (scaleFunction b a x₀ r - scaleFunction b a x₀ z) * ψ z *
    speedDensity b a x₀ z
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hI₁ : Continuous (fun y ↦ ∫ z in l..y, g₁ z) :=
    intervalIntegral.continuous_primitive hg₁.intervalIntegrable l
  have hI₂ : Continuous (fun y ↦ ∫ z in y..r, g₂ z) := by
    have hsym : (fun y ↦ ∫ z in y..r, g₂ z) = fun y ↦ -∫ z in r..y, g₂ z :=
      funext fun y ↦ intervalIntegral.integral_symm r y
    rw [hsym]; exact (intervalIntegral.continuous_primitive hg₂.intervalIntegrable r).neg
  exact (hs'.div_const _).mul (hI₂.sub hI₁)

private lemma deriv_greenPotential_eq_smoothWronskianDeriv {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {x : ℝ} (hx : x ∈ Ioo l r) :
    deriv (diffusionGreenPotential b a x₀ l r ψ) x = smoothWronskianDeriv b a x₀ l r ψ x := by
  let S := scaleFunction b a x₀; let s' := scaleDeriv b a x₀; let m := speedDensity b a x₀
  let Δ : ℝ := S r - S l
  have hS_cont : Continuous S := (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous m := continuous_speedDensity hb ha ha_pos x₀
  let g₁ : ℝ → ℝ := fun y ↦ (S y - S l) * ψ y * m y
  let g₂ : ℝ → ℝ := fun y ↦ (S r - S y) * ψ y * m y
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  let W : ℝ → ℝ := fun z ↦ ((S r - S z) / Δ) * (∫ y in l..z, g₁ y) +
    ((S z - S l) / Δ) * (∫ y in z..r, g₂ y)
  have hev : diffusionGreenPotential b a x₀ l r ψ =ᶠ[𝓝 x] W := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact greenPotential_eq_wronskian_split hb ha ha_pos x₀ l r hψ ⟨hz.1.le, hz.2.le⟩
  have hI₂ : HasDerivAt (fun w ↦ ∫ y in w..r, g₂ y) (-g₂ x) x := by
    have hsym : (fun w ↦ ∫ y in w..r, g₂ y) = fun w ↦ -∫ y in r..w, g₂ y :=
      funext fun w ↦ intervalIntegral.integral_symm r w
    rw [hsym]; exact (hg₂.integral_hasStrictDerivAt r x).hasDerivAt.neg
  have hSd : HasDerivAt S (s' x) x := hasDerivAt_scaleFunction hb ha ha_pos x₀ x
  have hc₁ : HasDerivAt (fun w ↦ (S r - S w) / Δ) (-s' x / Δ) x := by
    simpa [zero_sub] using ((hasDerivAt_const x (S r)).sub hSd).div_const Δ
  have hc₂ : HasDerivAt (fun w ↦ (S w - S l) / Δ) (s' x / Δ) x := by
    simpa using (hSd.sub_const (S l)).div_const Δ
  have hWd : HasDerivAt W (smoothWronskianDeriv b a x₀ l r ψ x) x :=
    ((hc₁.mul (hg₁.integral_hasStrictDerivAt l x).hasDerivAt).add (hc₂.mul hI₂)).congr_deriv
      (by dsimp only [smoothWronskianDeriv, g₁, g₂, S, s', m, Δ]; ring)
  rw [hev.deriv_eq, hWd.deriv]

private lemma greenPotential_smoothWronskianDeriv_sq_eq {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (hlr : l < r) (x : ℝ) :
    diffusionGreenPotential b a x₀ l r
        (fun y ↦ a y * (smoothWronskianDeriv b a x₀ l r (fun _ ↦ 1) y) ^ 2) x =
      diffusionGreenPotential b a x₀ l r
        (fun y ↦ a y * (deriv (meanExitPotential b a x₀ l r) y) ^ 2) x := by
  rw [greenPotential_apply, greenPotential_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) r)] with y hy hy_mem
  rw [uIoc_of_le hlr.le] at hy_mem; dsimp only [meanExitPotential_def]
  rw [deriv_greenPotential_eq_smoothWronskianDeriv hb ha ha_pos x₀ continuous_const
    ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩]

/-- **Exact Variance Potential Identity.** For every $x \in [l, r]$, the exit-time variance
potential $T_2(x) - v_{l,r}(x)^2$ equals the Green potential of the squared-gradient carré du champ
density $y \mapsto a(y)\,(v'_{l,r}(y))^2$:
$T_2(x) - v_{l,r}(x)^2 = (R_{l,r}(a\,(v'_{l,r})^2))(x)$. -/
theorem exitMomentPotential_two_sub_sq_eq_greenPotential {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (hlr : l < r) {x : ℝ}
    (hx : x ∈ Icc l r) :
    exitMomentPotential b a x₀ l r 2 x - (meanExitPotential b a x₀ l r x) ^ 2 =
      diffusionGreenPotential b a x₀ l r
        (fun y ↦ a y * (deriv (meanExitPotential b a x₀ l r) y) ^ 2) x := by
  let v := meanExitPotential b a x₀ l r
  let v' := smoothWronskianDeriv b a x₀ l r (fun _ ↦ 1)
  let ψ : ℝ → ℝ := fun y ↦ a y * v' y ^ 2
  have hψ_cont : Continuous ψ :=
    ha.mul ((continuous_smoothWronskianDeriv hb ha ha_pos x₀ l r continuous_const).pow 2)
  have hv'_eq : ∀ z ∈ Ioo l r, deriv v z = v' z := fun z hz ↦
    deriv_greenPotential_eq_smoothWronskianDeriv hb ha ha_pos x₀ continuous_const hz
  have hv_diff : ∀ z ∈ Ioo l r, DifferentiableAt ℝ v z ∧ DifferentiableAt ℝ (deriv v) z :=
    fun z hz ↦ ⟨differentiableAt_greenPotential hb ha ha_pos x₀ continuous_const hz,
      differentiableAt_deriv_greenPotential hb ha ha_pos x₀ continuous_const hz⟩
  let u : ℝ → ℝ := fun z ↦ exitMomentPotential b a x₀ l r 2 z - v z ^ 2
  have hu_cont : Continuous u := (continuous_exitMomentPotential hb ha ha_pos x₀ l r 2).sub
    ((continuous_meanExitPotential hb ha ha_pos x₀ l r).pow 2)
  have hul : u l = 0 := by
    simp [u, v, exitMomentPotential_left b a x₀ hlr.le (by decide : 1 ≤ 2),
      meanExitPotential_left b a x₀ hlr.le]
  have hur : u r = 0 := by
    simp [u, v, exitMomentPotential_right b a x₀ hlr.le (by decide : 1 ≤ 2),
      meanExitPotential_right b a x₀ hlr.le]
  have hu_d1 : ∀ z ∈ Ioo l r,
      deriv u z = deriv (exitMomentPotential b a x₀ l r 2) z - 2 * v z * deriv v z := fun z hz ↦ by
    have hv_sq : deriv (fun y ↦ v y ^ 2) z = 2 * v z * deriv v z :=
      (((hv_diff z hz).1.hasDerivAt.pow 2).congr_deriv (by ring)).deriv
    have hd_sq : DifferentiableAt ℝ (fun y ↦ v y ^ 2) z := (hv_diff z hz).1.pow 2
    change deriv (exitMomentPotential b a x₀ l r 2 - fun y ↦ v y ^ 2) z = _
    rw [deriv_sub (differentiableAt_exitMomentPotential hb ha ha_pos x₀ 1 hz) hd_sq, hv_sq]
  have hu_diff_pde : ∀ z ∈ Ioo l r,
      (DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z) ∧
        diffusionGenerator b a u z = -ψ z := fun z hz ↦ by
    have hd1 : DifferentiableAt ℝ u z :=
      (differentiableAt_exitMomentPotential hb ha ha_pos x₀ 1 hz).sub ((hv_diff z hz).1.pow 2)
    have hev : deriv u =ᶠ[𝓝 z]
        fun y ↦ deriv (exitMomentPotential b a x₀ l r 2) y - 2 * v y * deriv v y := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using hu_d1 y hy
    have hd_prod : HasDerivAt (fun y ↦ 2 * v y * deriv v y)
        (2 * deriv v z ^ 2 + 2 * v z * deriv (deriv v) z) z :=
      (((hv_diff z hz).1.hasDerivAt.const_mul 2).mul (hv_diff z hz).2.hasDerivAt).congr_deriv
        (by ring)
    have hd2 : DifferentiableAt ℝ (deriv u) z := hev.differentiableAt_iff.mpr
      ((differentiableAt_deriv_exitMomentPotential hb ha ha_pos x₀ 1 hz).sub
        hd_prod.differentiableAt)
    refine ⟨⟨hd1, hd2⟩, ?_⟩
    have hd2_eq : deriv (deriv u) z = deriv (deriv (exitMomentPotential b a x₀ l r 2)) z -
        (2 * deriv v z ^ 2 + 2 * v z * deriv (deriv v) z) :=
      hev.deriv_eq.trans (deriv_sub
        (differentiableAt_deriv_exitMomentPotential hb ha ha_pos x₀ 1 hz)
        hd_prod.differentiableAt |>.trans (by rw [hd_prod.deriv]))
    have hT2 : diffusionGenerator b a (exitMomentPotential b a x₀ l r 2) z = -2 * v z := by
      have h := diffusionGenerator_exitMomentPotential hb ha ha_pos x₀ 1 hz
      rw [show (1 + 1 : ℕ) = 2 from rfl, exitMomentPotential_one] at h
      dsimp only [v]; rw [h]; push_cast; ring
    have hv_pde := diffusionGenerator_meanExitPotential hb ha ha_pos x₀ hz
    rw [diffusionGenerator_apply] at hT2 hv_pde ⊢
    rw [hu_d1 z hz, hd2_eq]; dsimp only [ψ]; rw [← hv'_eq z hz]
    linear_combination hT2 - 2 * v z * hv_pde
  exact (eq_greenPotential_of_diffusionGenerator hb ha ha_pos x₀ hlr hψ_cont hu_cont.continuousOn
      (fun z hz ↦ (hu_diff_pde z hz).1) (fun z hz ↦ (hu_diff_pde z hz).2) hul hur x hx).trans
    (greenPotential_smoothWronskianDeriv_sq_eq hb ha ha_pos x₀ hlr x)

/-- **Strict Variance Positivity.** At every interior point $x \in (l, r)$, the second exit-time
moment potential strictly exceeds the square of the mean-exit-time potential:
$v_{l,r}(x)^2 < T_2(x)$. -/
theorem meanExitPotential_sq_lt_exitMomentPotential_two {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r x : ℝ} (hx : x ∈ Ioo l r) :
    (meanExitPotential b a x₀ l r x) ^ 2 < exitMomentPotential b a x₀ l r 2 x := by
  have hlr : l < r := hx.1.trans hx.2
  let v := meanExitPotential b a x₀ l r
  let v' := smoothWronskianDeriv b a x₀ l r (fun _ ↦ 1)
  let ψ : ℝ → ℝ := fun y ↦ a y * v' y ^ 2
  have hψ_cont : Continuous ψ :=
    ha.mul ((continuous_smoothWronskianDeriv hb ha ha_pos x₀ l r continuous_const).pow 2)
  have hsub_eq :
      exitMomentPotential b a x₀ l r 2 x - v x ^ 2 = diffusionGreenPotential b a x₀ l r ψ x :=
    (exitMomentPotential_two_sub_sq_eq_greenPotential hb ha ha_pos x₀ hlr ⟨hx.1.le, hx.2.le⟩).trans
      (greenPotential_smoothWronskianDeriv_sq_eq hb ha ha_pos x₀ hlr x).symm
  suffices hpos : 0 < diffusionGreenPotential b a x₀ l r ψ x by linarith
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope v hx.1
    (continuous_meanExitPotential hb ha ha_pos x₀ l r).continuousOn
    (fun z hz ↦ (differentiableAt_greenPotential hb ha ha_pos x₀ continuous_const
      ⟨hz.1, hz.2.trans hx.2⟩).differentiableWithinAt)
  have hc_Ioo : c ∈ Ioo l r := ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
  have hc_ne : v' c ≠ 0 := by
    dsimp only [v']
    rw [← deriv_greenPotential_eq_smoothWronskianDeriv hb ha ha_pos x₀
      (ψ := fun _ ↦ 1) continuous_const hc_Ioo]
    change deriv v c ≠ 0; rw [hc_slope]; dsimp only [v]
    rw [meanExitPotential_left b a x₀ hlr.le, sub_zero]
    exact div_ne_zero (meanExitPotential_pos hb ha ha_pos x₀ hx).ne' (sub_ne_zero.mpr hx.1.ne')
  exact greenPotential_pos_of_nonneg_of_pos_at hb ha ha_pos x₀ hψ_cont
    (fun y _ ↦ mul_nonneg (ha_pos y).le (sq_nonneg _)) hx hc_Ioo
    (mul_pos (ha_pos c) (sq_pos_of_ne_zero hc_ne))

/-- Closed-form Brownian mean-exit-time potential on a symmetric interval $[-R, R]$: for
$x \in [-R, R]$ with $R > 0$, $v_{-R,R}(x) = R^2 - x^2$. -/
theorem meanExitPotential_zero_drift_symm {R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc (-R) R) :
    meanExitPotential 0 (fun _ ↦ 1) 0 (-R) R x = R ^ 2 - x ^ 2 := by
  rw [meanExitPotential_zero_drift_unit_var 0 (by linarith : -R < R) hx]; ring

/-- Closed-form Brownian second exit-time moment potential at the origin on $[-R, R]$ ($R > 0$):
$T_2(0) = \frac{5}{3} R^4$. -/
theorem exitMomentPotential_two_zero_drift_symm_zero {R : ℝ} (hR : 0 < R) :
    exitMomentPotential 0 (fun _ ↦ 1) 0 (-R) R 2 0 = (5 / 3 : ℝ) * R ^ 4 := by
  have hb : Continuous (0 : ℝ → ℝ) := continuous_const
  have ha : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
  have ha_pos : ∀ z : ℝ, 0 < (fun _ : ℝ ↦ (1 : ℝ)) z := fun _ ↦ zero_lt_one
  let u : ℝ → ℝ := fun x ↦ (5 * R ^ 4 - 6 * R ^ 2 * x ^ 2 + x ^ 4) / 6
  have hu_d1_has : ∀ x : ℝ, HasDerivAt u ((-12 * R ^ 2 * x + 4 * x ^ 3) / 6) x := fun x ↦ by
    have hd1 := ((hasDerivAt_id x).pow 2).congr_deriv (by dsimp; ring : 2 * id x ^ 1 * 1 = 2 * x)
    have hd2 := ((hasDerivAt_id x).pow 4).congr_deriv
      (by dsimp; ring : 4 * id x ^ 3 * 1 = 4 * x ^ 3)
    exact ((((hasDerivAt_const x (5 * R ^ 4)).sub (hd1.const_mul (6 * R ^ 2))).add hd2).div_const
      6).congr_deriv (by ring)
  have hu_d1 : deriv u = fun x ↦ (-12 * R ^ 2 * x + 4 * x ^ 3) / 6 :=
    funext fun x ↦ (hu_d1_has x).deriv
  have hu_d2_has : ∀ x : ℝ, HasDerivAt (deriv u) (-2 * R ^ 2 + 2 * x ^ 2) x := fun x ↦ by
    rw [hu_d1]
    have hd1 : HasDerivAt (fun z : ℝ ↦ -12 * R ^ 2 * z) (-12 * R ^ 2) x :=
      ((hasDerivAt_id x).const_mul (-12 * R ^ 2)).congr_deriv (by ring)
    have hd2 := (((hasDerivAt_id x).pow 3).const_mul 4).congr_deriv
      (by dsimp; ring : 4 * (3 * id x ^ 2 * 1) = 12 * x ^ 2)
    exact ((hd1.add hd2).div_const 6).congr_deriv (by ring)
  have hu_cont : ContinuousOn u (Icc (-R) R) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hu_d1_has x).continuousAt).continuousOn
  have hu_pde : ∀ x ∈ Ioo (-R) R,
      diffusionGenerator 0 (fun _ ↦ 1) u x = -meanExitPotential 0 (fun _ ↦ 1) 0 (-R) R x :=
    fun x hx ↦ by
      rw [diffusionGenerator_zero_drift, (hu_d2_has x).deriv,
        meanExitPotential_zero_drift_symm hR ⟨hx.1.le, hx.2.le⟩]; ring
  have huniq := eq_greenPotential_of_diffusionGenerator hb ha ha_pos 0 (by linarith : -R < R)
    (continuous_meanExitPotential hb ha ha_pos 0 (-R) R) hu_cont
    (fun x _ ↦ ⟨(hu_d1_has x).differentiableAt, (hu_d2_has x).differentiableAt⟩)
    hu_pde (by dsimp [u]; ring) (by dsimp [u]; ring) 0 ⟨by linarith, by linarith⟩
  rw [exitMomentPotential_succ, exitMomentPotential_one, ← huniq]; dsimp [u]; ring

end ExitMomentHierarchy

/-! ### 3. Symmetric Potential Diffusions and Gardiner's Double-Integral Formula -/

section SymmetricPotentialDiffusions

/-- For a $C^1$ potential $V : \mathbb{R} \to \mathbb{R}$ with gradient drift $b = -V'$ and unit
diffusion variance $a \equiv 1$, the Feller scale derivative anchored at $0$ is
$s'(x) = \exp\bigl(2\,(V(x) - V(0))\bigr)$. -/
theorem scaleDeriv_neg_deriv_potential {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (x : ℝ) :
    scaleDeriv (-deriv V) (fun _ ↦ 1) 0 x = Real.exp (2 * (V x - V 0)) := by
  have hdV : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hdiffV : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hint : (∫ u in (0 : ℝ)..x, 2 * (-deriv V) u / (1 : ℝ)) = -2 * (V x - V 0) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun z ↦ -2 * V z) (2 * (-deriv V) u / (1 : ℝ)) u := fun u _ ↦
      ((hdiffV u).hasDerivAt.const_mul (-2)).congr_deriv (by simp)
    have hcont : Continuous (fun u ↦ 2 * (-deriv V) u / (1 : ℝ)) := by
      simp only [Pi.neg_apply, div_one]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable (μ := volume) 0 x)]; ring
  rw [scaleDeriv_apply, hint]; congr 1; ring

/-- Evenness of `ProbabilityTheory.scaleDeriv` for an even $C^1$ potential $V$. -/
theorem scaleDeriv_neg_deriv_potential_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) (x : ℝ) :
    scaleDeriv (-deriv V) (fun _ ↦ 1) 0 (-x) = scaleDeriv (-deriv V) (fun _ ↦ 1) 0 x := by
  rw [scaleDeriv_neg_deriv_potential hV (-x), scaleDeriv_neg_deriv_potential hV x, heven x]

/-- Oddness $S(-x) = -S(x)$ of `ProbabilityTheory.scaleFunction` for an even $C^1$ potential $V$. -/
theorem scaleFunction_neg_deriv_potential_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) (x : ℝ) :
    scaleFunction (-deriv V) (fun _ ↦ 1) 0 (-x) =
      -scaleFunction (-deriv V) (fun _ ↦ 1) 0 x := by
  rw [scaleFunction_apply, scaleFunction_apply]
  have hcomp := intervalIntegral.integral_comp_neg (scaleDeriv (-deriv V) (fun _ ↦ 1) 0)
    (a := 0) (b := x)
  rw [neg_zero] at hcomp
  calc (∫ y in (0 : ℝ)..(-x), scaleDeriv (-deriv V) (fun _ ↦ 1) 0 y)
      = -∫ y in (-x)..(0 : ℝ), scaleDeriv (-deriv V) (fun _ ↦ 1) 0 y :=
        intervalIntegral.integral_symm (-x) 0
    _ = -∫ y in (0 : ℝ)..x, scaleDeriv (-deriv V) (fun _ ↦ 1) 0 (-y) := by rw [← hcomp]
    _ = -∫ y in (0 : ℝ)..x, scaleDeriv (-deriv V) (fun _ ↦ 1) 0 y := by
        simp_rw [scaleDeriv_neg_deriv_potential_neg hV heven]

/-- For a $C^1$ potential $V$ with gradient drift $b = -V'$ and unit variance $a \equiv 1$, the
Feller speed density anchored at $0$ is $m(x) = 2\,\exp\bigl(-2\,(V(x) - V(0))\bigr)$. -/
theorem speedDensity_neg_deriv_potential {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (x : ℝ) :
    speedDensity (-deriv V) (fun _ ↦ 1) 0 x = 2 * Real.exp (-2 * (V x - V 0)) := by
  rw [speedDensity_apply, one_mul, scaleDeriv_neg_deriv_potential hV x, div_eq_mul_inv,
    ← Real.exp_neg, neg_mul]

/-- Evenness of `ProbabilityTheory.speedDensity` for an even $C^1$ potential $V$. -/
theorem speedDensity_neg_deriv_potential_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) (x : ℝ) :
    speedDensity (-deriv V) (fun _ ↦ 1) 0 (-x) = speedDensity (-deriv V) (fun _ ↦ 1) 0 x := by
  rw [speedDensity_neg_deriv_potential hV (-x), speedDensity_neg_deriv_potential hV x, heven x]

/-- Diagonal reflection invariance $G_{-R,R}(-x, -y) = G_{-R,R}(x, y)$ of
`ProbabilityTheory.greenKernel` for an even $C^1$ potential $V$ on $[-R, R]$. -/
theorem greenKernel_even_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (heven : ∀ x, V (-x) = V x)
    (R x y : ℝ) :
    greenKernel (-deriv V) (fun _ ↦ 1) 0 (-R) R (-x) (-y) =
      greenKernel (-deriv V) (fun _ ↦ 1) 0 (-R) R x y := by
  let S := scaleFunction (-deriv V) (fun _ ↦ 1) 0
  have hodd : ∀ z, S (-z) = -S z := scaleFunction_neg_deriv_potential_neg hV heven
  rw [greenKernel_apply, greenKernel_apply, min_neg_neg, max_neg_neg]
  change ((S (-max x y) - S (-R)) * (S R - S (-min x y))) / (S R - S (-R)) =
    ((S (min x y) - S (-R)) * (S R - S (max x y))) / (S R - S (-R))
  rw [hodd (max x y), hodd (min x y), hodd R]; congr 1; ring

/-- Evenness $T_n(-x) = T_n(x)$ of `ProbabilityTheory.exitMomentPotential` on $[-R, R]$ for every
$n \in \mathbb{N}$ under an even $C^1$ potential $V$. -/
theorem exitMomentPotential_even_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) (R : ℝ) :
    ∀ (n : ℕ) (x : ℝ),
      exitMomentPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R n (-x) =
        exitMomentPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R n x
  | 0, _ => rfl
  | n + 1, x => by
      rw [exitMomentPotential_succ, exitMomentPotential_succ, greenPotential_apply,
        greenPotential_apply]; congr 1
      let f : ℝ → ℝ := fun y ↦ greenKernel (-deriv V) (fun _ ↦ 1) 0 (-R) R (-x) y *
        exitMomentPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R n y *
        speedDensity (-deriv V) (fun _ ↦ 1) 0 y
      have hcomp := intervalIntegral.integral_comp_neg f (a := -R) (b := R)
      rw [neg_neg] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [f]
      rw [greenKernel_even_neg hV heven R x y, exitMomentPotential_even_neg hV heven R n y,
        speedDensity_neg_deriv_potential_neg hV heven y]

/-- Vanishing derivative $T'_{n+1}(0) = 0$ at the origin for every symmetric exit-time moment
potential on $[-R, R]$ ($R > 0$) with even $C^1$ potential $V$. -/
theorem deriv_exitMomentPotential_even_zero {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    deriv (exitMomentPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R (n + 1)) 0 = 0 := by
  let g := exitMomentPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R (n + 1)
  have hg_diff : DifferentiableAt ℝ g 0 :=
    differentiableAt_exitMomentPotential (hV.continuous_deriv le_rfl).neg continuous_const
      (fun _ ↦ zero_lt_one) 0 n ⟨by linarith, hR⟩
  have hg_even : g ∘ Neg.neg = g := funext fun x ↦ exitMomentPotential_even_neg hV heven R (n + 1) x
  have hg_hd : HasDerivAt g (deriv g 0) (-0) := by simpa only [neg_zero] using hg_diff.hasDerivAt
  have h := (hg_hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
  rw [hg_even] at h; linarith

/-- **Exact Gardiner Double-Integral Formula.** Let $V \in C^1(\mathbb{R})$ be even and let $R > 0$.
For every $x \in [-R, R]$, the mean-exit-time potential of the symmetric gradient diffusion with
drift $-V'$ and unit variance $a \equiv 1$ on $[-R, R]$ is given by
$v_{-R,R}(x) = 2 \int_{|x|}^R \mathrm{e}^{2 V(z)} \bigl(\int_0^z \mathrm{e}^{-2 V(y)}\,
\mathrm{d}y\bigr)\,\mathrm{d}z$. -/
theorem meanExitPotential_even_potential_eq {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    meanExitPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R x =
      2 * ∫ z in |x|..R, Real.exp (2 * V z) * ∫ y in (0 : ℝ)..z, Real.exp (-2 * V y) := by
  have hb : Continuous (-deriv V) := (hV.continuous_deriv le_rfl).neg
  have hV_cont : Continuous V := hV.continuous
  have hV_diff : Differentiable ℝ V := hV.differentiable one_ne_zero
  let h : ℝ → ℝ := fun y ↦ Real.exp (-2 * V y)
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  let J : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, h y
  have hJ_deriv : ∀ z, HasDerivAt J (h z) z := fun z ↦
    (hh_cont.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun z ↦ (hJ_deriv z).continuousAt
  have hJ_odd : ∀ z, J (-z) = -J z := fun z ↦ by
    dsimp only [J]
    have hcomp := intervalIntegral.integral_comp_neg h (a := 0) (b := z)
    rw [neg_zero] at hcomp
    calc (∫ y in (0 : ℝ)..(-z), h y)
        = -∫ y in (-z)..(0 : ℝ), h y := intervalIntegral.integral_symm (-z) 0
      _ = -∫ y in (0 : ℝ)..z, h (-y) := by rw [← hcomp]
      _ = -∫ y in (0 : ℝ)..z, h y := by simp_rw [h, heven]
  let F : ℝ → ℝ := fun z ↦ Real.exp (2 * V z) * J z
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF_odd : ∀ z, F (-z) = -F z := fun z ↦ by dsimp only [F]; rw [heven z, hJ_odd z, mul_neg]
  have hF_deriv : ∀ z, HasDerivAt F (2 * deriv V z * F z + 1) z := fun z ↦ by
    have hexp_d : HasDerivAt (fun w ↦ Real.exp (2 * V w))
        (2 * deriv V z * Real.exp (2 * V z)) z :=
      (((hV_diff z).hasDerivAt.const_mul 2).exp).congr_deriv (by ring)
    refine (hexp_d.mul (hJ_deriv z)).congr_deriv ?_
    have hcancel : Real.exp (2 * V z) * h z = 1 := by
      dsimp only [h]; rw [← Real.exp_add, show 2 * V z + -2 * V z = 0 by ring, Real.exp_zero]
    dsimp only [F]; linear_combination hcancel
  let u : ℝ → ℝ := fun w ↦ 2 * ∫ z in w..R, F z
  have hu_d1_has : ∀ w, HasDerivAt u (-2 * F w) w := fun w ↦ by
    have hsym : u = fun y ↦ -2 * ∫ z in R..y, F z := by
      ext y; dsimp only [u]; rw [intervalIntegral.integral_symm R y]; ring
    rw [hsym]
    exact ((hF_cont.integral_hasStrictDerivAt R w).hasDerivAt.const_mul (-2)).congr_deriv (by ring)
  have hu_d1 : deriv u = fun w ↦ -2 * F w := funext fun w ↦ (hu_d1_has w).deriv
  have hu_d2_has : ∀ w, HasDerivAt (deriv u) (-4 * deriv V w * F w - 2) w := fun w ↦ by
    rw [hu_d1]; exact ((hF_deriv w).const_mul (-2)).congr_deriv (by ring)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun w ↦ (hu_d1_has w).continuousAt
  have hu_even : ∀ w, u (-w) = u w := fun w ↦ by
    dsimp only [u]
    have hcomp := intervalIntegral.integral_comp_neg F (a := -R) (b := w)
    rw [neg_neg] at hcomp
    have h1 : (∫ z in (-w)..R, F z) = -∫ z in (-R)..w, F z := by
      rw [← hcomp]; simp_rw [hF_odd, intervalIntegral.integral_neg]
    have hzero : ∫ z in (-R)..R, F z = 0 := by
      have hc := intervalIntegral.integral_comp_neg F (a := -R) (b := R)
      rw [neg_neg] at hc
      have hneg : ∫ z in (-R)..R, F (-z) = -∫ z in (-R)..R, F z := by
        simp_rw [hF_odd, intervalIntegral.integral_neg]
      linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-R) w)
      (hF_cont.intervalIntegrable (μ := volume) w R)
    linarith
  have hu_abs : ∀ w, u w = 2 * ∫ z in |w|..R, F z := fun w ↦ by
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw]
    · rw [abs_of_neg hw, ← hu_even w]
  have hur : u R = 0 := by simp [u]
  have hu_pde : ∀ w ∈ Ioo (-R) R, diffusionGenerator (-deriv V) (fun _ ↦ 1) u w = -1 := fun w _ ↦ by
    rw [diffusionGenerator_apply, (hu_d2_has w).deriv, hu_d1]; simp only [Pi.neg_apply]; ring
  have huniq := eq_greenPotential_of_diffusionGenerator hb continuous_const (fun _ ↦ zero_lt_one)
    0 (by linarith : -R < R) continuous_const hu_cont.continuousOn
    (fun w _ ↦ ⟨(hu_d1_has w).differentiableAt, (hu_d2_has w).differentiableAt⟩)
    hu_pde (by rw [hu_even R, hur]) hur x hx
  rw [meanExitPotential_def, ← huniq, hu_abs x]

/-- Specialization of Gardiner's double-integral formula at the origin $x = 0$: for an even
$V \in C^1(\mathbb{R})$ and $R > 0$,
$v_{-R,R}(0) = 2 \int_0^R \mathrm{e}^{2 V(z)} \bigl(\int_0^z \mathrm{e}^{-2 V(y)}\,
\mathrm{d}y\bigr)\,\mathrm{d}z$. -/
theorem meanExitPotential_even_potential_zero {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (heven : ∀ x, V (-x) = V x) {R : ℝ} (hR : 0 < R) :
    meanExitPotential (-deriv V) (fun _ ↦ 1) 0 (-R) R 0 =
      2 * ∫ z in (0 : ℝ)..R, Real.exp (2 * V z) * ∫ y in (0 : ℝ)..z, Real.exp (-2 * V y) := by
  simpa using meanExitPotential_even_potential_eq hV heven hR ⟨by linarith, hR.le⟩

end SymmetricPotentialDiffusions

end ProbabilityTheory

/-! ### 4. One-Sided Stationary Boundary Minimum Laplace's Method -/

namespace Asymptotics

section LaplaceStationaryBoundary

private lemma intervalIntegrable_comp_reflect_left {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ f (a + |x - a|)) volume (2 * a - b) b := by
  have h1 : IntervalIntegrable (fun x ↦ f (2 * a - x)) volume (2 * a - b) a := by
    have hcomp := hf.comp_sub_left (2 * a)
    rw [show 2 * a - a = a by ring] at hcomp; exact hcomp.symm
  have h1' : IntervalIntegrable (fun x ↦ f (a + |x - a|)) volume (2 * a - b) a := by
    refine h1.congr fun x hx ↦ ?_
    rw [uIoc_of_le (by linarith : 2 * a - b ≤ a)] at hx
    rw [abs_of_nonpos (by linarith [hx.2] : x - a ≤ 0)]; congr 1; ring
  have h2' : IntervalIntegrable (fun x ↦ f (a + |x - a|)) volume a b := by
    refine hf.congr fun x hx ↦ ?_
    rw [uIoc_of_le hab] at hx; rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - a)]; congr 1; ring
  exact h1'.trans h2'

private lemma isEquivalent_of_tendsto_sqrt_stationary {a b h x₀ : ℝ} {ϕ g : ℝ → ℝ} (hh : 0 < h)
    (hgx₀ : g x₀ ≠ 0)
    (hlim : Tendsto (fun lam : ℝ ↦ (Real.sqrt lam * Real.exp (lam * ϕ x₀)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop
      (𝓝 (Real.sqrt (Real.pi / (2 * h)) • g x₀))) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ g x₀ * Real.sqrt (Real.pi / (2 * lam * h)) * Real.exp (-lam * ϕ x₀)) := by
  simp only [smul_eq_mul] at hlim
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / (2 * h)) :=
    Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos zero_lt_two hh))
  have hne : ∀ᶠ lam : ℝ in atTop,
      g x₀ * Real.sqrt (Real.pi / (2 * lam * h)) * Real.exp (-lam * ϕ x₀) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ mul_ne_zero (mul_ne_zero hgx₀
      (Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos (mul_pos zero_lt_two hlam) hh))).ne')
      (Real.exp_pos _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := hlim.div_const (Real.sqrt (Real.pi / (2 * h)) * g x₀)
  rw [div_self (mul_ne_zero hsqrt_pos.ne' hgx₀)] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Pi.div_apply]
  have hsqrt_div : Real.sqrt (Real.pi / (2 * lam * h)) =
      Real.sqrt (Real.pi / (2 * h)) / Real.sqrt lam := by
    rw [show Real.pi / (2 * lam * h) = (Real.pi / (2 * h)) / lam by ring,
      Real.sqrt_div (div_nonneg Real.pi_pos.le (mul_nonneg zero_le_two hh.le))]
  rw [hsqrt_div, show -lam * ϕ x₀ = -(lam * ϕ x₀) by ring, Real.exp_neg]
  field_simp [hgx₀, hsqrt_pos.ne', (Real.sqrt_pos.mpr hlam).ne', (Real.exp_pos (lam * ϕ x₀)).ne']

/-- **Laplace's Method at a Stationary Left Boundary Minimum (Banach-space-valued form).** Let
$a < b$, let $\phi$ be continuous on $[a, b]$ with strict global minimum at $a$ and one-sided
Peano expansion $\phi(x) - \phi(a) - \frac{h}{2}(x - a)^2 = o((x - a)^2)$ ($h > 0$) as
$x \to a^+$, and let $g : \mathbb{R} \to E$ be Bochner integrable on $[a, b]$ and right-continuous
at $a$. Then $\sqrt{\lambda}\,\mathrm{e}^{\lambda \phi(a)} \int_a^b \mathrm{e}^{-\lambda \phi(x)}
g(x)\,\mathrm{d}x \to \sqrt{\frac{\pi}{2 h}}\,g(a)$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_left_stationary_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b h : ℝ} (hab : a < b) {ϕ : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Icc a b, x ≠ a → ϕ a < ϕ x) (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ a - (h / 2) * (x - a) ^ 2) =o[𝓝[≥] a] (fun x ↦ (x - a) ^ 2))
    {g : ℝ → E} (hg_int : IntervalIntegrable g volume a b)
    (hg_cont : ContinuousWithinAt g (Ici a) a) :
    Tendsto (fun lam : ℝ ↦ (Real.sqrt lam * Real.exp (lam * ϕ a)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop
      (𝓝 (Real.sqrt (Real.pi / (2 * h)) • g a)) := by
  let ρ : ℝ → ℝ := fun x ↦ a + |x - a|
  have hρ_cont : Continuous ρ := continuous_const.add (continuous_id.sub continuous_const).abs
  have hρ_self : ρ a = a := by simp [ρ]
  have hρ_ge : ∀ x, a ≤ ρ x := fun x ↦ by dsimp [ρ]; linarith [abs_nonneg (x - a)]
  have hρ_maps : MapsTo ρ (Icc (2 * a - b) b) (Icc a b) := fun x hx ↦ by
    dsimp [ρ]; refine ⟨by linarith [abs_nonneg (x - a)], ?_⟩
    have habs : |x - a| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩; linarith
  let Φ : ℝ → ℝ := ϕ ∘ ρ; let G : ℝ → E := g ∘ ρ
  have hΦ_cont : ContinuousOn Φ (Icc (2 * a - b) b) := hϕ_cont.comp hρ_cont.continuousOn hρ_maps
  have hΦ_min : ∀ x ∈ Icc (2 * a - b) b, x ≠ a → Φ a < Φ x := fun x hx hne ↦ by
    dsimp [Φ]; rw [hρ_self]
    refine hϕ_min (ρ x) (hρ_maps hx) fun heq ↦ ?_
    dsimp [ρ] at heq; exact hne (sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |x - a| = 0)))
  have hρ_tendsto : Tendsto ρ (𝓝 a) (𝓝[≥] a) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [hρ_self] using (hρ_cont.continuousAt (x := a)).tendsto,
      Eventually.of_forall hρ_ge⟩
  have hΦ_taylor : (fun x ↦ Φ x - Φ a - (h / 2) * (x - a) ^ 2) =o[𝓝 a] (fun x ↦ (x - a) ^ 2) := by
    refine (hϕ_taylor.comp_tendsto hρ_tendsto).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [Function.comp_apply, Φ]; rw [hρ_self]; dsimp only [ρ]
      rw [add_sub_cancel_left, sq_abs]
    · dsimp [ρ]; rw [add_sub_cancel_left, sq_abs]
  have hG_int : IntervalIntegrable G volume (2 * a - b) b :=
    intervalIntegrable_comp_reflect_left hab.le hg_int
  have hG_cont : ContinuousAt G a := by
    rw [ContinuousAt, show G a = g a by simp [G, hρ_self]]; exact hg_cont.tendsto.comp hρ_tendsto
  have hint_lim := tendsto_laplace_interior_min (by linarith : 2 * a - b < a) hab
    hΦ_cont hΦ_min hh hΦ_taylor hG_int hG_cont
  have hsplit : ∀ lam : ℝ, (∫ x in (2 * a - b)..b, Real.exp (-lam * Φ x) • G x) =
      (2 : ℝ) • ∫ x in a..b, Real.exp (-lam * ϕ x) • g x := fun lam ↦ by
    let H : ℝ → E := fun y ↦ Real.exp (-lam * ϕ y) • g y
    have hH_int : IntervalIntegrable H volume a b := by
      refine hg_int.continuousOn_smul ?_
      rw [uIcc_of_le hab.le]
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hϕ_cont)
    have hHR_int : IntervalIntegrable (H ∘ ρ) volume (2 * a - b) b :=
      intervalIntegrable_comp_reflect_left hab.le hH_int
    change ∫ x in (2 * a - b)..b, (H ∘ ρ) x = (2 : ℝ) • ∫ x in a..b, H x
    have hsub1 : uIcc (2 * a - b) a ⊆ uIcc (2 * a - b) b :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hab.le⟩)
    have hsub2 : uIcc a b ⊆ uIcc (2 * a - b) b :=
      uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hab.le⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hHR_int.mono_set hsub1) (hHR_int.mono_set hsub2)]
    have hleft : (∫ x in (2 * a - b)..a, (H ∘ ρ) x) = ∫ x in a..b, H x := by
      have hcongr : EqOn (H ∘ ρ) (fun x ↦ H (2 * a - x)) (uIcc (2 * a - b) a) := fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; dsimp [Function.comp_apply, ρ]
        rw [abs_of_nonpos (by linarith [hx.2] : x - a ≤ 0)]; congr 1; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left H (2 * a)]
      congr 1 <;> ring
    have hright : (∫ x in a..b, (H ∘ ρ) x) = ∫ x in a..b, H x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx; dsimp [Function.comp_apply, ρ]
      rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - a)]; congr 1; ring
    rw [hleft, hright, two_smul]
  have hΦa : Φ a = ϕ a := by dsimp [Φ]; rw [hρ_self]
  have hGa : G a = g a := by dsimp [G]; rw [hρ_self]
  refine (hint_lim.const_smul (1 / 2 : ℝ)).congr' (Eventually.of_forall fun lam ↦ ?_) |>.trans ?_
  · rw [hΦa, hsplit lam, smul_comm (1 / 2 : ℝ), smul_smul (1 / 2 : ℝ) (2 : ℝ)]; norm_num
  · refine le_of_eq (congrArg 𝓝 ?_)
    rw [hGa, smul_smul]; congr 1
    have hsq14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq14, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

/-- **Laplace's Method at a Stationary Left Boundary Minimum (scalar asymptotic equivalence).** -/
theorem isEquivalent_laplace_left_stationary_min {a b h : ℝ} (hab : a < b) {ϕ g : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Icc a b, x ≠ a → ϕ a < ϕ x) (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ a - (h / 2) * (x - a) ^ 2) =o[𝓝[≥] a] (fun x ↦ (x - a) ^ 2))
    (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousWithinAt g (Ici a) a)
    (hga : g a ≠ 0) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ g a * Real.sqrt (Real.pi / (2 * lam * h)) * Real.exp (-lam * ϕ a)) :=
  isEquivalent_of_tendsto_sqrt_stationary hh hga
    (tendsto_laplace_left_stationary_min hab hϕ_cont hϕ_min hh hϕ_taylor hg_int hg_cont)

/-- **Laplace's Method at a Stationary Right Boundary Minimum (Banach-space-valued form).** Let
$a < b$, let $\phi$ be continuous on $[a, b]$ with strict global minimum at $b$ and one-sided
Peano expansion $\phi(x) - \phi(b) - \frac{h}{2}(x - b)^2 = o((x - b)^2)$ ($h > 0$) as
$x \to b^-$, and let $g : \mathbb{R} \to E$ be Bochner integrable on $[a, b]$ and left-continuous
at $b$. Then $\sqrt{\lambda}\,\mathrm{e}^{\lambda \phi(b)} \int_a^b \mathrm{e}^{-\lambda \phi(x)}
g(x)\,\mathrm{d}x \to \sqrt{\frac{\pi}{2 h}}\,g(b)$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_right_stationary_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b h : ℝ} (hab : a < b) {ϕ : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Icc a b, x ≠ b → ϕ b < ϕ x) (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ b - (h / 2) * (x - b) ^ 2) =o[𝓝[≤] b] (fun x ↦ (x - b) ^ 2))
    {g : ℝ → E} (hg_int : IntervalIntegrable g volume a b)
    (hg_cont : ContinuousWithinAt g (Iic b) b) :
    Tendsto (fun lam : ℝ ↦ (Real.sqrt lam * Real.exp (lam * ϕ b)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop
      (𝓝 (Real.sqrt (Real.pi / (2 * h)) • g b)) := by
  let τ : ℝ → ℝ := fun x ↦ a + b - x
  have hτ_cont : Continuous τ := continuous_const.sub continuous_id
  have hτ_a : τ a = b := by dsimp [τ]; ring
  have hτ_maps : MapsTo τ (Icc a b) (Icc a b) := fun x hx ↦
    ⟨by dsimp [τ]; linarith [hx.2], by dsimp [τ]; linarith [hx.1]⟩
  have hτ_tendsto : Tendsto τ (𝓝[≥] a) (𝓝[≤] b) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [hτ_a] using (hτ_cont.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x (hx : a ≤ x) ↦ by change τ x ≤ b; dsimp [τ]; linarith⟩
  let ϕ' : ℝ → ℝ := ϕ ∘ τ; let g' : ℝ → E := g ∘ τ
  have hϕ'_cont : ContinuousOn ϕ' (Icc a b) := hϕ_cont.comp hτ_cont.continuousOn hτ_maps
  have hϕ'_min : ∀ x ∈ Icc a b, x ≠ a → ϕ' a < ϕ' x := fun x hx hne ↦ by
    dsimp [ϕ']; rw [hτ_a]
    exact hϕ_min (τ x) (hτ_maps hx) (by dsimp [τ]; intro h0; exact hne (by linarith))
  have hϕ'_taylor : (fun x ↦ ϕ' x - ϕ' a - (h / 2) * (x - a) ^ 2) =o[𝓝[≥] a]
      (fun x ↦ (x - a) ^ 2) := by
    refine (hϕ_taylor.comp_tendsto hτ_tendsto).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [Function.comp_apply, ϕ']; rw [hτ_a]; dsimp [τ]; ring
    · dsimp [τ]; ring
  have hg'_int : IntervalIntegrable g' volume a b := by
    have hcomp := hg_int.comp_sub_left (a + b)
    rw [show a + b - a = b by ring, show a + b - b = a by ring] at hcomp; exact hcomp.symm
  have hg'_cont : ContinuousWithinAt g' (Ici a) a := by
    rw [ContinuousWithinAt, show g' a = g b by simp [g', hτ_a]]
    exact hg_cont.tendsto.comp hτ_tendsto
  have hleft := tendsto_laplace_left_stationary_min hab hϕ'_cont hϕ'_min hh hϕ'_taylor
    hg'_int hg'_cont
  dsimp only [Function.comp_apply, ϕ', g'] at hleft; rw [hτ_a] at hleft
  refine hleft.congr fun lam ↦ congrArg _ ?_
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y ↦ Real.exp (-lam * ϕ y) • g y) (a + b) (a := a) (b := b)
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at hsub; exact hsub

/-- **Laplace's Method at a Stationary Right Boundary Minimum (scalar asymptotic equivalence).** -/
theorem isEquivalent_laplace_right_stationary_min {a b h : ℝ} (hab : a < b) {ϕ g : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Icc a b, x ≠ b → ϕ b < ϕ x) (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ b - (h / 2) * (x - b) ^ 2) =o[𝓝[≤] b] (fun x ↦ (x - b) ^ 2))
    (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousWithinAt g (Iic b) b)
    (hgb : g b ≠ 0) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ g b * Real.sqrt (Real.pi / (2 * lam * h)) * Real.exp (-lam * ϕ b)) :=
  isEquivalent_of_tendsto_sqrt_stationary hh hgb
    (tendsto_laplace_right_stationary_min hab hϕ_cont hϕ_min hh hϕ_taylor hg_int hg_cont)

/-- Concrete one-sided Gaussian benchmark for stationary-boundary Laplace's method:
$\int_0^1 \mathrm{e}^{-\lambda x^2}\,\mathrm{d}x \sim \sqrt{\frac{\pi}{4 \lambda}}$ as
$\lambda \to +\infty$. -/
theorem isEquivalent_intervalIntegral_exp_neg_mul_sq :
    (fun lam : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.exp (-lam * x ^ 2)) ~[atTop]
      (fun lam ↦ Real.sqrt (Real.pi / (4 * lam))) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Icc 0 1) := (continuous_id.pow 2).continuousOn
  have hmin : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ 0 → (0 : ℝ) ^ 2 < x ^ 2 := fun x _ hx ↦ by
    simpa using sq_pos_of_ne_zero hx
  have htaylor : (fun x : ℝ ↦ x ^ 2 - (0 : ℝ) ^ 2 - (2 / 2 : ℝ) * (x - 0) ^ 2) =o[𝓝[≥] 0]
      (fun x ↦ (x - 0) ^ 2) := by
    convert isLittleO_zero (fun x : ℝ ↦ (x - 0) ^ 2) (𝓝[≥] 0) with x; ring
  have h := isEquivalent_laplace_left_stationary_min (a := 0) (b := 1) (h := 2)
    (ϕ := fun x : ℝ ↦ x ^ 2) (g := fun _ ↦ 1) zero_lt_one hcont hmin zero_lt_two htaylor
    intervalIntegrable_const continuousWithinAt_const one_ne_zero
  refine (h.congr_left (Eventually.of_forall fun lam ↦ by simp)).congr_right
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ ?_)
  dsimp only; rw [show Real.exp (-lam * (0 : ℝ) ^ 2) = 1 by norm_num, mul_one, one_mul]
  congr 1; ring

end LaplaceStationaryBoundary

end Asymptotics
