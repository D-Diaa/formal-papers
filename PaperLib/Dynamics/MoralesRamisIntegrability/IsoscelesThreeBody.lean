module

public import PaperLib.Dynamics.MoralesRamisIntegrability.Defs
public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Complexified Planar Isosceles Three-Body Problem

This module develops the complex-analytic geometry, Euler collinear Darboux point, transverse
Yoshida coefficient, and arithmetic Morales–Ramis–Simó table exclusion for the planar Newtonian
isosceles three-body problem with real mass-ratio parameter $\alpha = m_3 / m$:

1. **Complexified Aspect Ratio, Scaling Cone, and Potential**: the dimensionless aspect-ratio
   expression $w_\alpha(q_0, q_1) = \frac{\alpha q_0^2 + (\alpha + 2) q_1^2}{\alpha q_0^2}$
   (`Dynamics.isoscelesAspectTerm`), the slit-plane configuration cone $\Omega_\alpha \subseteq
   \mathbb{C}^2$ (`Dynamics.isoscelesThreeBodyCone`), and the single-valued principal-branch
   potential $U_\alpha^{\mathrm{iso}}(q_0, q_1) = -q_0^{-1} - 4\alpha q_0^{-1}
   w_\alpha(q_0, q_1)^{-1/2}$ (`Dynamics.isoscelesThreeBodyPotential`).
2. **Scaling Cone, Homogeneity, Analyticity, and Physical Real-Slice Agreement**: for nonzero mass
   ratio $\alpha \ne 0$, $\Omega_\alpha$ is an open $\mathbb{C}^\times$-scaling cone
   (`Dynamics.isOpenScalingCone_isoscelesThreeBodyCone`) on which $U_\alpha^{\mathrm{iso}}$ is
   complex-analytic (`Dynamics.analyticOnNhd_isoscelesThreeBodyPotential`) and complex-homogeneous
   of degree $-1$ (`Dynamics.isComplexHomogeneousOn_isoscelesThreeBodyPotential`); on $(0, \infty)
   \times \mathbb{R}$ for $\alpha > 0$, $(q_0, q_1) \in \Omega_\alpha$
   (`Dynamics.ofReal_mem_isoscelesThreeBodyCone`) and $U_\alpha^{\mathrm{iso}}$ agrees with
   $-q_0^{-1} - 4\alpha^{3/2} / \sqrt{\alpha q_0^2 + (\alpha + 2) q_1^2}$
   (`Dynamics.isoscelesThreeBodyPotential_real_eq`).
3. **Euler Collinear Darboux Point and Arithmetic Exclusion**: for every $\alpha > 0$,
   $U_\alpha^{\mathrm{iso}}$ admits a collinear complex Darboux point $c = (c_0, 0) \in
   \Omega_\alpha$ satisfying $c_0^3 = 1 + 4\alpha$ with transverse eigenvector $e_1 = (0, 1)$ and
   Yoshida coefficient $\frac{8 + 4\alpha}{1 + 4\alpha} > 1$
   (`Dynamics.exists_collinear_isDarbouxPoint_isoscelesThreeBody`,
   `Dynamics.exists_isDarbouxPoint_isoscelesThreeBody`), excluded from the real and complex
   Morales–Ramis–Simó tables at degree $k = -1$
   (`Dynamics.not_inRealMoralesRamisTable_isoscelesThreeBody`,
   `Dynamics.not_inMoralesRamisTable_isoscelesThreeBody`).

## Main declarations

- `Dynamics.isoscelesAspectTerm`, `Dynamics.isoscelesThreeBodyCone`,
  `Dynamics.isoscelesThreeBodyPotential`: complexified aspect-ratio expression $w_\alpha$,
  slit-plane configuration cone $\Omega_\alpha$, and degree-$-1$ potential
  $U_\alpha^{\mathrm{iso}}$.
- `Dynamics.isOpenScalingCone_isoscelesThreeBodyCone`,
  `Dynamics.isComplexHomogeneousOn_isoscelesThreeBodyPotential`,
  `Dynamics.analyticOnNhd_isoscelesThreeBodyPotential`: open $\mathbb{C}^\times$-cone structure,
  degree-$-1$ complex homogeneity, and complex analyticity on $\Omega_\alpha$.
- `Dynamics.ofReal_mem_isoscelesThreeBodyCone`, `Dynamics.isoscelesThreeBodyPotential_real_eq`:
  inclusion of $(0, \infty) \times \mathbb{R}$ in $\Omega_\alpha$ and exact agreement with the real
  planar isosceles gravitational potential for $\alpha > 0$.
- `Dynamics.exists_collinear_isDarbouxPoint_isoscelesThreeBody`,
  `Dynamics.exists_isDarbouxPoint_isoscelesThreeBody`,
  `Dynamics.not_inRealMoralesRamisTable_isoscelesThreeBody`,
  `Dynamics.not_inMoralesRamisTable_isoscelesThreeBody`: Euler collinear Darboux point with Yoshida
  coefficient $\frac{8 + 4\alpha}{1 + 4\alpha}$ and exclusion from `InRealMoralesRamisTable (-1)`
  and `InMoralesRamisTable (-1)`.

## Source correspondence

- `\label{sec:isosceles_three_body}`: module overview of the complexified planar isosceles
  three-body problem.
- `\label{def:isosceles_three_body_potential}`: `Dynamics.isoscelesAspectTerm`,
  `Dynamics.isoscelesAspectTerm_def`, `Dynamics.isoscelesAspectTerm_apply`,
  `Dynamics.isoscelesThreeBodyCone`, `Dynamics.isoscelesThreeBodyCone_def`,
  `Dynamics.mem_isoscelesThreeBodyCone_iff`, `Dynamics.isoscelesThreeBodyPotential`,
  `Dynamics.isoscelesThreeBodyPotential_def`, `Dynamics.isoscelesThreeBodyPotential_apply`,
  `Dynamics.exists_nontrivial_mem_isoscelesThreeBodyCone`,
  `Dynamics.exists_nontrivial_not_mem_isoscelesThreeBodyCone`.
- `\label{prop:isosceles_three_body_darboux_exclusion}`: `Dynamics.isoscelesAspectTerm_eq_one_add`,
  `Dynamics.isoscelesAspectTerm_smul`, `Dynamics.isOpenScalingCone_isoscelesThreeBodyCone`,
  `Dynamics.isComplexHomogeneousOn_isoscelesThreeBodyPotential`,
  `Dynamics.analyticOnNhd_isoscelesThreeBodyPotential`,
  `Dynamics.ofReal_mem_isoscelesThreeBodyCone`, `Dynamics.isoscelesThreeBodyPotential_real_eq`,
  `Dynamics.exists_collinear_isDarbouxPoint_isoscelesThreeBody`,
  `Dynamics.exists_isDarbouxPoint_isoscelesThreeBody`,
  `Dynamics.not_inRealMoralesRamisTable_isoscelesThreeBody`,
  `Dynamics.not_inMoralesRamisTable_isoscelesThreeBody`.
-/

@[expose] public section

namespace Dynamics

section ConeAndPotential

/-- The complexified aspect-ratio expression
$w_\alpha(q_0, q_1) = \frac{\alpha q_0^2 + (\alpha + 2) q_1^2}{\alpha q_0^2}$ on $\mathbb{C}^2$ for
the planar isosceles three-body problem with real mass-ratio parameter $\alpha \in \mathbb{R}$. -/
noncomputable def isoscelesAspectTerm (α : ℝ) (q : Fin 2 → ℂ) : ℂ :=
  ((α : ℂ) * q 0 ^ 2 + ((α + 2 : ℝ) : ℂ) * q 1 ^ 2) / ((α : ℂ) * q 0 ^ 2)

/-- Definitional equality for `isoscelesAspectTerm`. -/
lemma isoscelesAspectTerm_def (α : ℝ) :
    isoscelesAspectTerm α = fun q ↦
      ((α : ℂ) * q 0 ^ 2 + ((α + 2 : ℝ) : ℂ) * q 1 ^ 2) / ((α : ℂ) * q 0 ^ 2) :=
  rfl

/-- Evaluation formula for `isoscelesAspectTerm`. -/
@[simp, grind =]
lemma isoscelesAspectTerm_apply (α : ℝ) (q : Fin 2 → ℂ) :
    isoscelesAspectTerm α q =
      ((α : ℂ) * q 0 ^ 2 + ((α + 2 : ℝ) : ℂ) * q 1 ^ 2) / ((α : ℂ) * q 0 ^ 2) :=
  rfl

/-- The complexified planar isosceles configuration cone
$\Omega_\alpha = \{q \in \mathbb{C}^2 \mid q_0 \ne 0 \text{ and } w_\alpha(q) \in
\mathbb{C} \setminus (-\infty, 0]\}$ for a real mass-ratio parameter $\alpha \in \mathbb{R}$. -/
def isoscelesThreeBodyCone (α : ℝ) : Set (Fin 2 → ℂ) :=
  {q : Fin 2 → ℂ | q 0 ≠ 0 ∧ isoscelesAspectTerm α q ∈ Complex.slitPlane}

/-- Definitional equality for `isoscelesThreeBodyCone`. -/
lemma isoscelesThreeBodyCone_def (α : ℝ) :
    isoscelesThreeBodyCone α =
      {q : Fin 2 → ℂ | q 0 ≠ 0 ∧ isoscelesAspectTerm α q ∈ Complex.slitPlane} :=
  rfl

/-- Membership characterization for `isoscelesThreeBodyCone`. -/
@[simp, grind =]
lemma mem_isoscelesThreeBodyCone_iff {α : ℝ} {q : Fin 2 → ℂ} :
    q ∈ isoscelesThreeBodyCone α ↔
      q 0 ≠ 0 ∧ isoscelesAspectTerm α q ∈ Complex.slitPlane :=
  Iff.rfl

/-- The complexified planar isosceles three-body potential
$U_\alpha^{\mathrm{iso}}(q_0, q_1) = -q_0^{-1} - 4\alpha q_0^{-1} w_\alpha(q_0, q_1)^{-1/2}$ on
$\mathbb{C}^2$ defined via the principal complex power for a real mass-ratio parameter
$\alpha \in \mathbb{R}$. -/
noncomputable def isoscelesThreeBodyPotential (α : ℝ) (q : Fin 2 → ℂ) : ℂ :=
  -(q 0)⁻¹ - 4 * (α : ℂ) * (q 0)⁻¹ * (isoscelesAspectTerm α q) ^ (-1 / 2 : ℂ)

/-- Definitional equality for `isoscelesThreeBodyPotential`. -/
lemma isoscelesThreeBodyPotential_def (α : ℝ) :
    isoscelesThreeBodyPotential α = fun q ↦
      -(q 0)⁻¹ - 4 * (α : ℂ) * (q 0)⁻¹ * (isoscelesAspectTerm α q) ^ (-1 / 2 : ℂ) :=
  rfl

/-- Evaluation formula for `isoscelesThreeBodyPotential`. -/
@[simp, grind =]
lemma isoscelesThreeBodyPotential_apply (α : ℝ) (q : Fin 2 → ℂ) :
    isoscelesThreeBodyPotential α q =
      -(q 0)⁻¹ - 4 * (α : ℂ) * (q 0)⁻¹ * (isoscelesAspectTerm α q) ^ (-1 / 2 : ℂ) :=
  rfl

/-- For every nonzero mass ratio $\alpha \in \mathbb{R} \setminus \{0\}$ and configuration
$q \in \mathbb{C}^2$ with $q_0 \ne 0$, the aspect-ratio expression equals
$1 + \frac{\alpha + 2}{\alpha}(q_1 q_0^{-1})^2$. -/
lemma isoscelesAspectTerm_eq_one_add {α : ℝ} (hα : α ≠ 0) {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    isoscelesAspectTerm α q = 1 + (((α + 2) / α : ℝ) : ℂ) * (q 1 * (q 0)⁻¹) ^ 2 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [isoscelesAspectTerm_apply]
  push_cast
  field_simp [hαC, hq0]

/-- For every nonzero mass ratio $\alpha \in \mathbb{R} \setminus \{0\}$, nonzero complex scalar
$\zeta \in \mathbb{C} \setminus \{0\}$, and configuration $q \in \mathbb{C}^2$ with $q_0 \ne 0$,
`isoscelesAspectTerm α` satisfies $w_\alpha(\zeta q) = w_\alpha(q)$. -/
lemma isoscelesAspectTerm_smul {α : ℝ} (hα : α ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0)
    {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    isoscelesAspectTerm α (ζ • q) = isoscelesAspectTerm α q := by
  rw [isoscelesAspectTerm_eq_one_add hα (mul_ne_zero hζ hq0),
    isoscelesAspectTerm_eq_one_add hα hq0]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrat : ζ * q 1 * (ζ * q 0)⁻¹ = q 1 * (q 0)⁻¹ := by field_simp [hζ, hq0]
  rw [hrat]

/-- **Physical Real-Slice Cone Inclusion**: for every positive mass ratio $\alpha > 0$ and every
physical configuration $(q_0, q_1) \in (0, \infty) \times \mathbb{R}$, the real configuration
embedded in $\mathbb{C}^2$ belongs to `isoscelesThreeBodyCone α`. -/
theorem ofReal_mem_isoscelesThreeBodyCone {α q₀ q₁ : ℝ} (hα : 0 < α) (hq₀ : 0 < q₀) :
    (fun i : Fin 2 ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)) ∈ isoscelesThreeBodyCone α := by
  let q : Fin 2 → ℂ := fun i ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)
  have hq0C : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have h1pos : 0 < 1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2 := by positivity
  have hw : isoscelesAspectTerm α q = ((1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2 : ℝ) : ℂ) := by
    rw [isoscelesAspectTerm_eq_one_add hα.ne' (by simpa [q] using hq0C)]
    simp [q]
  rw [mem_isoscelesThreeBodyCone_iff]
  refine ⟨hq0C, ?_⟩
  rw [hw, Complex.ofReal_mem_slitPlane]
  exact h1pos

/-- **Physical Real-Slice Potential Agreement**: on the physical half-plane $q_0 > 0$,
$q_1 \in \mathbb{R}$ for positive mass ratio $\alpha > 0$, `isoscelesThreeBodyPotential α` agrees
with the real planar isosceles gravitational potential
$-q_0^{-1} - 4\alpha^{3/2} / \sqrt{\alpha q_0^2 + (\alpha + 2) q_1^2}$. -/
theorem isoscelesThreeBodyPotential_real_eq {α q₀ q₁ : ℝ} (hα : 0 < α) (hq₀ : 0 < q₀) :
    isoscelesThreeBodyPotential α
        (fun i : Fin 2 ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)) =
      ((-q₀⁻¹ - 4 * α ^ (3 / 2 : ℝ) / Real.sqrt (α * q₀ ^ 2 + (α + 2) * q₁ ^ 2) : ℝ) : ℂ) := by
  let q : Fin 2 → ℂ := fun i ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)
  have hq0C : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have h1pos : 0 < 1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2 := by positivity
  have hw : isoscelesAspectTerm α q = ((1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2 : ℝ) : ℂ) := by
    rw [isoscelesAspectTerm_eq_one_add hα.ne' (by simpa [q] using hq0C)]
    simp [q]
  simp only [isoscelesThreeBodyPotential_apply, q, ↓reduceIte, hw]
  have hpow : ((1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) =
      (((1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h1pos.le (-1 / 2 : ℝ)]
    congr 1; push_cast; rfl
  rw [hpow]
  have hrad : α * q₀ ^ 2 + (α + 2) * q₁ ^ 2 =
      α * q₀ ^ 2 * (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) := by field_simp [hα.ne', hq₀.ne']
  have hsqrt : Real.sqrt (α * q₀ ^ 2 + (α + 2) * q₁ ^ 2) =
      Real.sqrt α * q₀ * Real.sqrt (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul hα.le, Real.sqrt_sq hq₀.le]
  have hrpow : (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1pos.le, Real.sqrt_eq_rpow]
  have halp : α ^ (3 / 2 : ℝ) = α * Real.sqrt α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hα.le (by norm_num)]; norm_num
  have hreal : -q₀⁻¹ - 4 * α * q₀⁻¹ * (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) =
      -q₀⁻¹ - 4 * α ^ (3 / 2 : ℝ) / Real.sqrt (α * q₀ ^ 2 + (α + 2) * q₁ ^ 2) := by
    rw [hrpow, hsqrt, halp]
    have hsqa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsq1 : Real.sqrt (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr h1pos).ne'
    field_simp [hq₀.ne', hsqa, hsq1]
  calc -(q₀ : ℂ)⁻¹ - 4 * (α : ℂ) * (q₀ : ℂ)⁻¹ *
          (((1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
      = ((-q₀⁻¹ - 4 * α * q₀⁻¹ *
          (1 + (α + 2) / α * (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    _ = ((-q₀⁻¹ - 4 * α ^ (3 / 2 : ℝ) /
          Real.sqrt (α * q₀ ^ 2 + (α + 2) * q₁ ^ 2) : ℝ) : ℂ) :=
      congr_arg Complex.ofReal hreal

/-- For every nonzero mass ratio $\alpha \in \mathbb{R} \setminus \{0\}$,
`isoscelesThreeBodyCone α` is an open $\mathbb{C}^\times$-scaling cone in $\mathbb{C}^2$. -/
theorem isOpenScalingCone_isoscelesThreeBodyCone {α : ℝ} (hα : α ≠ 0) :
    IsOpenScalingCone (isoscelesThreeBodyCone α) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [isOpenScalingCone_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨hq0, hslit⟩ := mem_isoscelesThreeBodyCone_iff.mp hq
    have hc0 : ContinuousAt (fun x : Fin 2 → ℂ ↦ x 0) q := (continuous_apply 0).continuousAt
    have hc1 : ContinuousAt (fun x : Fin 2 → ℂ ↦ x 1) q := (continuous_apply 1).continuousAt
    have hcont : ContinuousAt (isoscelesAspectTerm α) q :=
      ((continuousAt_const.mul (hc0.pow 2)).add (continuousAt_const.mul (hc1.pow 2))).div
        (continuousAt_const.mul (hc0.pow 2)) (mul_ne_zero hαC (pow_ne_zero 2 hq0))
    filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hq0,
      hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)] with x hx0 hxslit
    exact mem_isoscelesThreeBodyCone_iff.mpr ⟨hx0, hxslit⟩
  · refine ⟨Pi.single 0 1, mem_isoscelesThreeBodyCone_iff.mpr ⟨by simp, ?_⟩⟩
    rw [isoscelesAspectTerm_eq_one_add hα (by simp)]
    simp [Complex.one_mem_slitPlane]
  · intro ζ hζ q hq
    obtain ⟨hq0, hslit⟩ := mem_isoscelesThreeBodyCone_iff.mp hq
    rw [mem_isoscelesThreeBodyCone_iff]
    refine ⟨mul_ne_zero hζ hq0, ?_⟩
    rwa [isoscelesAspectTerm_smul hα hζ hq0]

/-- For every nonzero mass ratio $\alpha \in \mathbb{R} \setminus \{0\}$,
`isoscelesThreeBodyPotential α` is complex-homogeneous of degree $-1$ on
`isoscelesThreeBodyCone α`. -/
theorem isComplexHomogeneousOn_isoscelesThreeBodyPotential {α : ℝ} (hα : α ≠ 0) :
    IsComplexHomogeneousOn (-1) (isoscelesThreeBodyPotential α)
      (isoscelesThreeBodyCone α) := by
  rw [isComplexHomogeneousOn_iff]
  intro ζ hζ q hq
  have hq0 : q 0 ≠ 0 := (mem_isoscelesThreeBodyCone_iff.mp hq).1
  simp only [isoscelesThreeBodyPotential_apply, isoscelesAspectTerm_smul hα hζ hq0,
    Pi.smul_apply, smul_eq_mul, zpow_neg_one, mul_inv_rev]
  ring

/-- For every nonzero mass ratio $\alpha \in \mathbb{R} \setminus \{0\}$,
`isoscelesThreeBodyPotential α` is complex-analytic on `isoscelesThreeBodyCone α`. -/
theorem analyticOnNhd_isoscelesThreeBodyPotential {α : ℝ} (hα : α ≠ 0) :
    AnalyticOnNhd ℂ (isoscelesThreeBodyPotential α) (isoscelesThreeBodyCone α) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  intro q hq
  obtain ⟨hq0, hslit⟩ := mem_isoscelesThreeBodyCone_iff.mp hq
  have ha0 : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ x 0) q :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q
  have ha1 : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ x 1) q :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q
  have hainv : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ (x 0)⁻¹) q := ha0.inv hq0
  have haw : AnalyticAt ℂ (isoscelesAspectTerm α) q :=
    ((analyticAt_const.mul (ha0.pow 2)).add (analyticAt_const.mul (ha1.pow 2))).div
      (analyticAt_const.mul (ha0.pow 2)) (mul_ne_zero hαC (pow_ne_zero 2 hq0))
  exact hainv.neg.sub ((analyticAt_const.mul hainv).mul (haw.cpow analyticAt_const hslit))

end ConeAndPotential

section DarbouxAndExclusion

open scoped Topology

private lemma hasFDerivAt_isoscelesThreeBodyPotential {α : ℝ} (hα : α ≠ 0)
    {q : Fin 2 → ℂ} (hq : q ∈ isoscelesThreeBodyCone α) :
    HasFDerivAt (isoscelesThreeBodyPotential α)
      ((((q 0)⁻¹ ^ 2 + 4 * (α : ℂ) * (q 0)⁻¹ ^ 2 * (isoscelesAspectTerm α q) ^ (-1 / 2 : ℂ) -
            4 * ((α + 2 : ℝ) : ℂ) * q 1 ^ 2 * (q 0)⁻¹ ^ 4 *
              (isoscelesAspectTerm α q) ^ (-3 / 2 : ℂ)) •
          ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) +
        ((4 * ((α + 2 : ℝ) : ℂ) * q 1 * (q 0)⁻¹ ^ 3 *
            (isoscelesAspectTerm α q) ^ (-3 / 2 : ℂ)) •
          ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))) q := by
  obtain ⟨hq0, hslit⟩ := mem_isoscelesThreeBodyCone_iff.mp hq
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 0) p0 q := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1) p1 q := p1.hasFDerivAt
  have hinv : HasFDerivAt (fun x : Fin 2 → ℂ ↦ (x 0)⁻¹) (-(q 0 ^ 2)⁻¹ • p0) q :=
    (hasDerivAt_inv hq0).comp_hasFDerivAt q h0
  have hrat : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1 * (x 0)⁻¹)
      ((q 0)⁻¹ • p1 - (q 1 * (q 0 ^ 2)⁻¹) • p0) q := by
    refine (h1.mul hinv).congr_fderiv ?_
    ext v
    simp only [p0, p1, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hw_eq : isoscelesAspectTerm α =ᶠ[𝓝 q]
      fun x ↦ 1 + (((α + 2) / α : ℝ) : ℂ) * (x 1 * (x 0)⁻¹) ^ 2 := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hq0] with x hx0
    exact isoscelesAspectTerm_eq_one_add hα hx0
  have hw : HasFDerivAt (isoscelesAspectTerm α)
      ((((α + 2) / α : ℝ) : ℂ) • ((2 : ℕ) • (q 1 * (q 0)⁻¹) ^ (2 - 1)) •
        ((q 0)⁻¹ • p1 - (q 1 * (q 0 ^ 2)⁻¹) • p0)) q :=
    (((hrat.pow 2).const_mul (((α + 2) / α : ℝ) : ℂ)).const_add (1 : ℂ)).congr_of_eventuallyEq
      hw_eq
  have hcpow_d : HasDerivAt (fun w : ℂ ↦ w ^ (-1 / 2 : ℂ))
      ((-1 / 2 : ℂ) * (isoscelesAspectTerm α q) ^ (-3 / 2 : ℂ)) (isoscelesAspectTerm α q) := by
    refine ((hasDerivAt_id (isoscelesAspectTerm α q)).cpow_const (c := (-1 / 2 : ℂ))
      hslit).congr_deriv ?_
    rw [id_eq, mul_one, show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num]
  have hcpow : HasFDerivAt (fun x : Fin 2 → ℂ ↦ (isoscelesAspectTerm α x) ^ (-1 / 2 : ℂ))
      (((-1 / 2 : ℂ) * (isoscelesAspectTerm α q) ^ (-3 / 2 : ℂ)) •
        ((((α + 2) / α : ℝ) : ℂ) • ((2 : ℕ) • (q 1 * (q 0)⁻¹) ^ (2 - 1)) •
          ((q 0)⁻¹ • p1 - (q 1 * (q 0 ^ 2)⁻¹) • p0))) q :=
    hcpow_d.comp_hasFDerivAt q hw
  refine (hinv.neg.sub ((hinv.const_mul (4 * (α : ℂ))).mul hcpow)).congr_fderiv ?_
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  ext v
  simp only [p0, p1, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Nat.reduceSub, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat]
  push_cast
  field_simp [hαC, hq0]
  ring

private lemma complexHessian_isoscelesEuler_apply_single_one {α : ℝ} (hα : 0 < α)
    {c₀ : ℂ} (hc₀_ne : c₀ ≠ 0) (hc₀3 : c₀ ^ 3 = ((1 + 4 * α : ℝ) : ℂ)) :
    complexHessian (isoscelesThreeBodyPotential α) (Pi.single 0 c₀) (Pi.single 1 1) =
      (((8 + 4 * α) / (1 + 4 * α) : ℝ) : ℂ) • Pi.single 1 1 := by
  have h14_pos : 0 < 1 + 4 * α := by linarith
  have h14C_ne : ((1 + 4 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h14_pos.ne'
  let c : Fin 2 → ℂ := Pi.single 0 c₀
  let e1 : Fin 2 → ℂ := Pi.single 1 1
  have hc0_apply : c 0 ≠ 0 := by simpa [c] using hc₀_ne
  have hc_mem : c ∈ isoscelesThreeBodyCone α := by
    rw [mem_isoscelesThreeBodyCone_iff]
    refine ⟨hc0_apply, ?_⟩
    rw [isoscelesAspectTerm_eq_one_add hα.ne' hc0_apply]
    simp [c, Complex.one_mem_slitPlane]
  have hcone := isOpenScalingCone_isoscelesThreeBodyCone hα.ne'
  have hU := analyticOnNhd_isoscelesThreeBodyPotential hα.ne'
  have h0_eq : complexHessian (isoscelesThreeBodyPotential α) c e1 0 = 0 := by
    rw [complexHessian_symm_of_analyticAt (hU c hc_mem) 1 0]
    have hrad := congr_fun (complexHessian_apply_self_of_isComplexHomogeneousOn hcone
      (isComplexHomogeneousOn_isoscelesThreeBodyPotential hα.ne') hU hc_mem) 1
    have hc_eq : c = c₀ • Pi.single 0 1 := by ext j; fin_cases j <;> simp [c]
    have hgrad1 : complexGrad (isoscelesThreeBodyPotential α) c 1 = 0 := by
      rw [complexGrad_apply, (hasFDerivAt_isoscelesThreeBodyPotential hα.ne' hc_mem).fderiv]
      simp [c]
    rw [Pi.smul_apply, smul_eq_mul, hgrad1, mul_zero] at hrad
    nth_rw 2 [hc_eq] at hrad
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left hc₀_ne
  let γ : ℂ → (Fin 2 → ℂ) := fun z ↦ c + z • e1
  have hγ_deriv : HasDerivAt γ e1 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const e1).const_add c
  have hdiff_fd : DifferentiableAt ℂ (fderiv ℂ (isoscelesThreeBodyPotential α)) c :=
    ((hU.fderiv_of_isOpen hcone.isOpen) c hc_mem).differentiableAt
  have hγ_mem : ∀ᶠ z : ℂ in 𝓝 0, γ z ∈ isoscelesThreeBodyCone α :=
    hγ_deriv.continuousAt.eventually_mem (by simpa [γ] using hcone.isOpen.mem_nhds hc_mem)
  have h_lhs1 : HasDerivAt
      (fun z : ℂ ↦ fderiv ℂ (isoscelesThreeBodyPotential α) (γ z) e1)
      (complexHessian (isoscelesThreeBodyPotential α) c e1 1) 0 := by
    have hf : HasFDerivAt
        (fun q : Fin 2 → ℂ ↦ fderiv ℂ (isoscelesThreeBodyPotential α) q e1)
        ((ContinuousLinearMap.apply ℂ ℂ e1).comp
          (fderiv ℂ (fderiv ℂ (isoscelesThreeBodyPotential α)) c)) (γ 0) := by
      rw [show γ 0 = c by simp [γ]]
      exact (ContinuousLinearMap.apply ℂ ℂ e1).hasFDerivAt.comp c hdiff_fd.hasFDerivAt
    simpa [Function.comp_def, complexHessian_apply, e1] using hf.comp_hasDerivAt (0 : ℂ) hγ_deriv
  have heq1 : (fun z : ℂ ↦ fderiv ℂ (isoscelesThreeBodyPotential α) (γ z) e1)
      =ᶠ[𝓝 0] (fun z : ℂ ↦ (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3) * z) *
        (1 + (((α + 2) / α : ℝ) : ℂ) * (z * c₀⁻¹) ^ 2) ^ (-3 / 2 : ℂ)) := by
    filter_upwards [hγ_mem] with z hz
    rw [(hasFDerivAt_isoscelesThreeBodyPotential hα.ne' hz).fderiv,
      isoscelesAspectTerm_eq_one_add hα.ne' (mem_isoscelesThreeBodyCone_iff.mp hz).1]
    simp only [γ, c, e1, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, mul_one,
      zero_add, add_zero]
    ring
  have hw_z : HasDerivAt (fun z : ℂ ↦ 1 + (((α + 2) / α : ℝ) : ℂ) * (z * c₀⁻¹) ^ 2) 0 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ z * c₀⁻¹) c₀⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const c₀⁻¹
    have hsq0 : HasDerivAt (fun z : ℂ ↦ (z * c₀⁻¹) ^ 2) 0 0 :=
      (hlin.pow 2).congr_deriv (by ring)
    exact ((hsq0.const_mul (((α + 2) / α : ℝ) : ℂ)).const_add (1 : ℂ)).congr_deriv (by ring)
  have hcp2 : HasDerivAt
      (fun z : ℂ ↦ (1 + (((α + 2) / α : ℝ) : ℂ) * (z * c₀⁻¹) ^ 2) ^ (-3 / 2 : ℂ)) 0 0 := by
    have hslit0 : (1 + (((α + 2) / α : ℝ) : ℂ) * ((0 : ℂ) * c₀⁻¹) ^ 2) ∈
        Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
    exact (hw_z.cpow_const (c := (-3 / 2 : ℂ)) hslit0).congr_deriv (by ring)
  have hz1 : HasDerivAt (fun z : ℂ ↦ 4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3) * z)
      (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3))).congr_deriv
      (mul_one (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3)))
  have h_rhs1 : HasDerivAt
      (fun z : ℂ ↦ (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3) * z) *
        (1 + (((α + 2) / α : ℝ) : ℂ) * (z * c₀⁻¹) ^ 2) ^ (-3 / 2 : ℂ))
      (4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3)) 0 :=
    (hz1.mul hcp2).congr_deriv (by simp)
  have h1_eq := h_lhs1.unique (h_rhs1.congr_of_eventuallyEq heq1)
  ext i
  fin_cases i
  · exact (show complexHessian (isoscelesThreeBodyPotential α) c e1 0 = 0 from h0_eq).trans
      (by simp)
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [show complexHessian (isoscelesThreeBodyPotential α) (Pi.single 0 c₀) (Pi.single 1 1) 1 =
      4 * ((α + 2 : ℝ) : ℂ) * (c₀⁻¹ ^ 3) from h1_eq, inv_pow, hc₀3]
    push_cast
    field_simp [h14C_ne]
    ring

/-- **Collinear Euler Darboux Point Specification**: for every positive mass ratio $\alpha > 0$,
`isoscelesThreeBodyPotential α` admits a complex Darboux point $c = (c_0, 0) \in \Omega_\alpha$
along the collinear symmetry axis $c_1 = 0$ satisfying $c_0^3 = 1 + 4\alpha$, at which the
transverse coordinate vector $e_1 = (0, 1)$ satisfies
$D^2 U_\alpha^{\mathrm{iso}}(c)(e_1) = \frac{8 + 4\alpha}{1 + 4\alpha} e_1$ and
$\frac{8 + 4\alpha}{1 + 4\alpha}$ is a Yoshida coefficient. -/
theorem exists_collinear_isDarbouxPoint_isoscelesThreeBody {α : ℝ} (hα : 0 < α) :
    ∃ c : Fin 2 → ℂ,
      c 1 = 0 ∧
      c 0 ^ 3 = ((1 + 4 * α : ℝ) : ℂ) ∧
      IsDarbouxPoint (isoscelesThreeBodyPotential α) (isoscelesThreeBodyCone α) c ∧
      complexHessian (isoscelesThreeBodyPotential α) c (Pi.single 1 1) =
        (((8 + 4 * α) / (1 + 4 * α) : ℝ) : ℂ) • Pi.single 1 1 ∧
      IsYoshidaCoefficient (isoscelesThreeBodyPotential α) c
        (((8 + 4 * α) / (1 + 4 * α) : ℝ) : ℂ) := by
  have h14_pos : 0 < 1 + 4 * α := by linarith
  have h14C_ne : ((1 + 4 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h14_pos.ne'
  let c₀ : ℂ := Complex.exp (Complex.log ((1 + 4 * α : ℝ) : ℂ) / 3)
  have hc₀3 : c₀ ^ 3 = ((1 + 4 * α : ℝ) : ℂ) := by
    calc c₀ ^ 3 = Complex.exp (Complex.log ((1 + 4 * α : ℝ) : ℂ) / 3) *
          Complex.exp (Complex.log ((1 + 4 * α : ℝ) : ℂ) / 3) *
          Complex.exp (Complex.log ((1 + 4 * α : ℝ) : ℂ) / 3) := by ring
      _ = Complex.exp (Complex.log ((1 + 4 * α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      _ = ((1 + 4 * α : ℝ) : ℂ) := Complex.exp_log h14C_ne
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hc₀3
    exact h14C_ne hc₀3.symm
  let c : Fin 2 → ℂ := Pi.single 0 c₀
  have hc0_apply : c 0 ≠ 0 := by simpa [c] using hc₀_ne
  have hc_mem : c ∈ isoscelesThreeBodyCone α := by
    rw [mem_isoscelesThreeBodyCone_iff]
    refine ⟨hc0_apply, ?_⟩
    rw [isoscelesAspectTerm_eq_one_add hα.ne' hc0_apply]
    simp [c, Complex.one_mem_slitPlane]
  have hc_ne : c ≠ 0 := fun h ↦ hc₀_ne (by simpa [c] using congr_fun h 0)
  have he1_ne : (Pi.single 1 1 : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h1 : (Pi.single 1 1 : Fin 2 → ℂ) 1 = 0 := congr_fun h 1
    simp at h1
  have hhess := complexHessian_isoscelesEuler_apply_single_one hα hc₀_ne hc₀3
  refine ⟨c, by simp [c], by simpa [c] using hc₀3, ?_, hhess, ?_⟩
  · rw [isDarbouxPoint_iff]
    refine ⟨hc_mem, hc_ne, analyticOnNhd_isoscelesThreeBodyPotential hα.ne' c hc_mem, ?_⟩
    ext i
    rw [complexGrad_apply, (hasFDerivAt_isoscelesThreeBodyPotential hα.ne' hc_mem).fderiv]
    have hw0 : isoscelesAspectTerm α c = 1 := by
      rw [isoscelesAspectTerm_eq_one_add hα.ne' hc0_apply]
      simp [c]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, add_zero,
        hw0, c, Complex.one_cpow, zero_pow two_ne_zero, zero_mul, sub_zero]
      field_simp [hc₀_ne]
      calc 1 + 4 * (α : ℂ) = ((1 + 4 * α : ℝ) : ℂ) := by push_cast; rfl
        _ = c₀ ^ 3 := hc₀3.symm
    · simp [c]
  · rw [isYoshidaCoefficient_iff]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, he1_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hhess

/-- **Euler Collinear Darboux Point and Yoshida Coefficient of the Planar Isosceles Three-Body
Problem**: for every positive mass ratio $\alpha > 0$, `isoscelesThreeBodyPotential α` admits a
complex Darboux point $c \in \Omega_\alpha$ with Yoshida coefficient
$\frac{8 + 4\alpha}{1 + 4\alpha}$. -/
theorem exists_isDarbouxPoint_isoscelesThreeBody {α : ℝ} (hα : 0 < α) :
    ∃ c : Fin 2 → ℂ,
      IsDarbouxPoint (isoscelesThreeBodyPotential α) (isoscelesThreeBodyCone α) c ∧
        IsYoshidaCoefficient (isoscelesThreeBodyPotential α) c
          (((8 + 4 * α) / (1 + 4 * α) : ℝ) : ℂ) := by
  let ⟨c, h⟩ := exists_collinear_isDarbouxPoint_isoscelesThreeBody hα
  exact ⟨c, h.2.2.1, h.2.2.2.2⟩

/-- **Real Arithmetic Exclusion for the Planar Isosceles Three-Body Problem**: for every positive
mass ratio $\alpha > 0$, the Euler-axis Yoshida coefficient $\frac{8 + 4\alpha}{1 + 4\alpha}$ is
strictly greater than $1$ and therefore never belongs to `InRealMoralesRamisTable (-1)`. -/
theorem not_inRealMoralesRamisTable_isoscelesThreeBody {α : ℝ} (hα : 0 < α) :
    ¬ InRealMoralesRamisTable (-1) ((8 + 4 * α) / (1 + 4 * α)) := by
  intro hR
  have hle := le_one_of_inRealMoralesRamisTable_neg_one hR
  have hpos : 0 < 1 + 4 * α := by linarith
  have hgt : 1 < (8 + 4 * α) / (1 + 4 * α) := by
    rw [one_lt_div hpos]
    linarith
  linarith

/-- **Arithmetic Exclusion for the Planar Isosceles Three-Body Problem**: for every positive mass
ratio $\alpha > 0$, the Euler-axis Yoshida coefficient $\frac{8 + 4\alpha}{1 + 4\alpha}$ never
belongs to `InMoralesRamisTable (-1)`. -/
theorem not_inMoralesRamisTable_isoscelesThreeBody {α : ℝ} (hα : 0 < α) :
    ¬ InMoralesRamisTable (-1) (((8 + 4 * α) / (1 + 4 * α) : ℝ) : ℂ) := by
  rw [inMoralesRamisTable_ofReal_iff]
  exact not_inRealMoralesRamisTable_isoscelesThreeBody hα

end DarbouxAndExclusion

section SeparationWitnesses

/-- Non-vacuity witness for `isoscelesThreeBodyCone`: for every nonzero real parameter
$\alpha \in \mathbb{R} \setminus \{0\}$, the nonzero configuration $e_0 = (1, 0) \in
\mathbb{C}^2 \setminus \{0\}$ belongs to `isoscelesThreeBodyCone α`. -/
theorem exists_nontrivial_mem_isoscelesThreeBodyCone {α : ℝ} (hα : α ≠ 0) :
    ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ q ∈ isoscelesThreeBodyCone α := by
  refine ⟨Pi.single 0 1, ?_, mem_isoscelesThreeBodyCone_iff.mpr ⟨by simp, ?_⟩⟩
  · intro h0
    have h := congr_fun h0 0
    simp at h
  · rw [isoscelesAspectTerm_eq_one_add hα (by simp)]
    simp [Complex.one_mem_slitPlane]

/-- Non-tautology witness for `isoscelesThreeBodyCone`: for every real parameter
$\alpha \in \mathbb{R}$, the nonzero configuration $e_1 = (0, 1) \in \mathbb{C}^2 \setminus \{0\}$
along the binary-collision locus $q_0 = 0$ does not belong to `isoscelesThreeBodyCone α`. -/
theorem exists_nontrivial_not_mem_isoscelesThreeBodyCone (α : ℝ) :
    ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ q ∉ isoscelesThreeBodyCone α := by
  refine ⟨Pi.single 1 1, ?_, fun h ↦ (mem_isoscelesThreeBodyCone_iff.mp h).1 (by simp)⟩
  intro h0
  have h := congr_fun h0 1
  simp at h

end SeparationWitnesses

end Dynamics
