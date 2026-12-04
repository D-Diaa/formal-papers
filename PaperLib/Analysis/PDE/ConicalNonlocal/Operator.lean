module

public import PaperLib.Analysis.PDE.ConicalNonlocal.TwoFoldCone
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Nonlocal Operators with Conical Kernels and Carré du Champ Calculus

Admissible zero-homogeneous conical jump kernels `a : E → ℝ`, the symmetric second-difference
nonlocal operator `L_a^s`, the nonlocal carré du champ `Γ_a^s` and its symmetrized form `Γ̃_a^s`,
and their analytic calculus on finite-dimensional real inner product spaces (`0 < s < 1`):
integrability on `L_s(E)` at `C²` points, continuity, `O((1 + ‖x‖^{n + 2s})⁻¹)` tail decay for
`C_c²(E)`, isotropic specialization and scaling laws, pointwise Leibniz product rules (explicit
integrability, unconditional `Γ̃_a^s`, and `C_c²(E)`), global symmetric integration by parts,
conical vanishing at a global zero minimum, and a sharpness counterexample on `ℝ`.

## Main definitions

* `PaperLib.ConicalNonlocal.IsAdmissibleConicalKernel`: admissible zero-homogeneous conical jump
  kernels (`0 < d ≤ D`, unit axis `ν₀`, aperture `τ₀ ∈ (0, 1]`).
* `PaperLib.ConicalNonlocal.conicalOpIntegrand`, `conicalOp`, `conicalCarreIntegrand`,
  `conicalCarre`, `conicalCarreSymmIntegrand`, `conicalCarreSymm`: nonlocal operator `L_a^s` and
  carré du champ forms.

## Main results

* `integrable_conicalOpIntegrand_of_contDiffAt`, `continuousAt_conicalOp`,
  `continuousOn_conicalOp`, `continuous_conicalOp`,
  `exists_bound_integral_abs_conicalOpIntegrand_of_hasCompactSupport`,
  `exists_bound_conicalOp_of_hasCompactSupport`
* `fracLaplacianPointwise_eq_neg_mul_conicalOp_one`, `conicalOp_comp_add_smul`,
  `conicalOp_comp_add`, `conicalOp_comp_smul`, `conicalOp_comp_inv_smul`
* `conicalCarreSymm_eq_conicalCarre`, `integrable_conicalOpIntegrand_mul`,
  `conicalOp_mul_eq_of_integrable`, `integrable_conicalCarreSymmIntegrand_of_contDiffAt`,
  `conicalOp_mul_eq_symm`, `integrable_conicalCarreIntegrand_of_hasCompactSupport`,
  `conicalOp_mul_of_hasCompactSupport`
* `integral_mul_conicalOp_eq`, `conicalOp_eq_zero_and_ae_eq_zero_twoFoldCone_of_nonpos`,
  `exists_contDiff_disjoint_support_not_integrable_conicalOpIntegrand`

## References

* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer (2016),
  DOI `10.1007/978-3-319-28739-3`.
* X. Ros-Oton and J. Serra, *Regularity theory for general stable operators*,
  J. Differential Equations 260 (2016), 8675–8715, DOI `10.1016/j.jde.2016.02.033`.
* L. Caffarelli and L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), 597–638, DOI `10.1002/cpa.20274`.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573, DOI `10.1016/j.bulsci.2011.12.004`.
-/

public section

noncomputable section

namespace PaperLib.ConicalNonlocal

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib
open scoped ENNReal InnerProductSpace NNReal Real Topology

private theorem norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

section AdmissibleKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An admissible zero-homogeneous conical jump kernel `a : E → ℝ` with ellipticity bounds
`0 < d ≤ D`, unit axis `ν₀` (`‖ν₀‖ = 1`), and aperture `τ₀ ∈ (0, 1]`. -/
def IsAdmissibleConicalKernel (a : E → ℝ) (d D : ℝ) (ν₀ : E) (τ₀ : ℝ) : Prop :=
  0 < d ∧ d ≤ D ∧ ‖ν₀‖ = 1 ∧ τ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    AEStronglyMeasurable (fun z : E ↦ a (‖z‖⁻¹ • z)) volume ∧
    (∀ θ : E, ‖θ‖ = 1 → 0 ≤ a θ ∧ a θ ≤ D ∧ a (-θ) = a θ) ∧
    (∀ θ : E, ‖θ‖ = 1 → θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ → d ≤ a θ)

/-- Definitional expansion of `IsAdmissibleConicalKernel`. -/
theorem isAdmissibleConicalKernel_def (a : E → ℝ) (d D : ℝ) (ν₀ : E) (τ₀ : ℝ) :
    IsAdmissibleConicalKernel a d D ν₀ τ₀ =
      (0 < d ∧ d ≤ D ∧ ‖ν₀‖ = 1 ∧ τ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
        AEStronglyMeasurable (fun z : E ↦ a (‖z‖⁻¹ • z)) volume ∧
        (∀ θ : E, ‖θ‖ = 1 → 0 ≤ a θ ∧ a θ ≤ D ∧ a (-θ) = a θ) ∧
        (∀ θ : E, ‖θ‖ = 1 → θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ → d ≤ a θ)) := by rfl
@[grind =]
theorem isAdmissibleConicalKernel_iff (a : E → ℝ) (d D : ℝ) (ν₀ : E) (τ₀ : ℝ) :
    IsAdmissibleConicalKernel a d D ν₀ τ₀ ↔
      0 < d ∧ d ≤ D ∧ ‖ν₀‖ = 1 ∧ τ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
        AEStronglyMeasurable (fun z : E ↦ a (‖z‖⁻¹ • z)) volume ∧
        (∀ θ : E, ‖θ‖ = 1 → 0 ≤ a θ ∧ a θ ≤ D ∧ a (-θ) = a θ) ∧
        (∀ θ : E, ‖θ‖ = 1 → θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ → d ≤ a θ) := Iff.rfl

section Accessors
variable {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ : ℝ}
theorem IsAdmissibleConicalKernel.d_pos (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) : 0 < d := ha.1
theorem IsAdmissibleConicalKernel.d_le_D (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    d ≤ D := ha.2.1
theorem IsAdmissibleConicalKernel.D_pos (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    0 < D := ha.d_pos.trans_le ha.d_le_D
theorem IsAdmissibleConicalKernel.norm_axis (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    ‖ν₀‖ = 1 := ha.2.2.1
theorem IsAdmissibleConicalKernel.aperture_mem (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    τ₀ ∈ Set.Ioc (0 : ℝ) 1 := ha.2.2.2.1
theorem IsAdmissibleConicalKernel.aestronglyMeasurable
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    AEStronglyMeasurable (fun z : E ↦ a (‖z‖⁻¹ • z)) volume := ha.2.2.2.2.1
theorem IsAdmissibleConicalKernel.nonneg_of_norm_eq_one (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {θ : E} (hθ : ‖θ‖ = 1) : 0 ≤ a θ := (ha.2.2.2.2.2.1 θ hθ).1
theorem IsAdmissibleConicalKernel.le_upper_of_norm_eq_one
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {θ : E} (hθ : ‖θ‖ = 1) : a θ ≤ D :=
  (ha.2.2.2.2.2.1 θ hθ).2.1
theorem IsAdmissibleConicalKernel.even_of_norm_eq_one (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {θ : E} (hθ : ‖θ‖ = 1) : a (-θ) = a θ := (ha.2.2.2.2.2.1 θ hθ).2.2
theorem IsAdmissibleConicalKernel.lower_of_mem_twoFoldCone
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {θ : E} (hθ : ‖θ‖ = 1)
    (hcone : θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀) : d ≤ a θ := ha.2.2.2.2.2.2 θ hθ hcone
theorem IsAdmissibleConicalKernel.nonneg_unit (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {z : E} (hz : z ≠ 0) : 0 ≤ a (‖z‖⁻¹ • z) := ha.nonneg_of_norm_eq_one (norm_inv_smul_eq_one hz)
theorem IsAdmissibleConicalKernel.le_upper_unit (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {z : E} (hz : z ≠ 0) : a (‖z‖⁻¹ • z) ≤ D := ha.le_upper_of_norm_eq_one (norm_inv_smul_eq_one hz)
theorem IsAdmissibleConicalKernel.even_unit (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {z : E} (hz : z ≠ 0) : a (‖-z‖⁻¹ • (-z)) = a (‖z‖⁻¹ • z) := by
  rw [norm_neg, smul_neg]; exact ha.even_of_norm_eq_one (norm_inv_smul_eq_one hz)
theorem IsAdmissibleConicalKernel.lower_of_mem_twoFoldCone_zero
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {z : E} (hz : z ≠ 0)
    (hcone : z ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀) : d ≤ a (‖z‖⁻¹ • z) :=
  ha.lower_of_mem_twoFoldCone (norm_inv_smul_eq_one hz)
    (EuclideanGeometry.smul_mem_twoFoldCone_zero hcone)
end Accessors

/-- Positive witness: every positive constant kernel `fun _ ↦ c` is admissible with `d = D = c`. -/
theorem isAdmissibleConicalKernel_const {c : ℝ} (hc : 0 < c) {ν₀ : E} (hν₀ : ‖ν₀‖ = 1)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) 1) : IsAdmissibleConicalKernel (fun _ : E ↦ c) c c ν₀ τ₀ :=
  ⟨hc, le_rfl, hν₀, hτ₀, aestronglyMeasurable_const, fun _ _ ↦ ⟨hc.le, le_rfl, rfl⟩,
    fun _ _ _ ↦ le_rfl⟩

/-- Positive witness: the scaled indicator `c • 1_{twoFoldCone 0 ν₀ τ₀}` is admissible. -/
theorem isAdmissibleConicalKernel_twoFoldCone_indicator {c : ℝ} (hc : 0 < c) {ν₀ : E}
    (hν₀ : ‖ν₀‖ = 1) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IsAdmissibleConicalKernel
      ((EuclideanGeometry.twoFoldCone 0 ν₀ τ₀).indicator (fun _ : E ↦ c)) c c ν₀ τ₀ := by
  refine ⟨hc, le_rfl, hν₀, hτ₀, ((measurable_const.indicator
      (EuclideanGeometry.isClosed_twoFoldCone 0 ν₀ τ₀).measurableSet).comp
      ((measurable_norm.inv).smul measurable_id)).aestronglyMeasurable,
    fun θ _ ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ hc.le) θ,
      by by_cases h : θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ <;> simp [h, hc.le], by
        by_cases h : θ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀
        · simp [h, EuclideanGeometry.neg_mem_twoFoldCone_zero h]
        · have hn : -θ ∉ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ :=
            fun h' ↦ h (by simpa using EuclideanGeometry.neg_mem_twoFoldCone_zero h')
          simp [h, hn]⟩, fun _ _ hcone ↦ by simp [hcone]⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero kernel fails admissibility. -/
theorem exists_not_isAdmissibleConicalKernel_euclideanSpace_fin_two :
    ∃ a : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ d D : ℝ, ∀ ν₀ : EuclideanSpace ℝ (Fin 2), ∀ τ₀ : ℝ,
      ¬ IsAdmissibleConicalKernel a d D ν₀ τ₀ := by
  refine ⟨0, fun d D ν₀ τ₀ ha ↦ ?_⟩
  have hν : ν₀ ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ := by
    rw [EuclideanGeometry.mem_twoFoldCone_iff, sub_zero, real_inner_self_eq_norm_sq, ha.norm_axis,
      one_pow, abs_one, mul_one]; linarith [ha.aperture_mem.1]
  have hd_le : d ≤ 0 := ha.lower_of_mem_twoFoldCone ha.norm_axis hν; linarith [ha.d_pos]

end AdmissibleKernel

section OperatorIntegrandDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric second-difference integrand of the conical nonlocal operator `L_a^s u (x)`. -/
def conicalOpIntegrand (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x z : E) : ℝ :=
  ((u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * a (‖z‖⁻¹ • z)

/-- Definitional formula for `conicalOpIntegrand`. -/
theorem conicalOpIntegrand_def (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x z : E) :
    conicalOpIntegrand a s u x z = ((u (x + z) + u (x - z) - 2 * u x) /
      ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * a (‖z‖⁻¹ • z) := by rfl
/-- Single-difference integrand of the nonlocal carré du champ `Γ_a^s[g, h](x)`. -/
def conicalCarreIntegrand (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x z : E) : ℝ :=
  ((g (x + z) - g x) * (h (x + z) - h x) / ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
    a (‖z‖⁻¹ • z)
/-- Definitional formula for `conicalCarreIntegrand`. -/
theorem conicalCarreIntegrand_def (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x z : E) :
    conicalCarreIntegrand a s g h x z = ((g (x + z) - g x) * (h (x + z) - h x) /
      ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * a (‖z‖⁻¹ • z) := by rfl
/-- Symmetrized difference integrand of the symmetrized carré du champ `Γ̃_a^s[g, h](x)`. -/
def conicalCarreSymmIntegrand (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x z : E) : ℝ :=
  (((g (x + z) - g x) * (h (x + z) - h x) + (g (x - z) - g x) * (h (x - z) - h x)) /
    ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * a (‖z‖⁻¹ • z)
/-- Definitional formula for `conicalCarreSymmIntegrand`. -/
theorem conicalCarreSymmIntegrand_def (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x z : E) :
    conicalCarreSymmIntegrand a s g h x z =
      (((g (x + z) - g x) * (h (x + z) - h x) + (g (x - z) - g x) * (h (x - z) - h x)) /
        ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * a (‖z‖⁻¹ • z) := by rfl

@[simp] theorem conicalOpIntegrand_zero (a : E → ℝ) (s : ℝ) (x z : E) :
    conicalOpIntegrand a s (0 : E → ℝ) x z = 0 := by simp [conicalOpIntegrand_def]
@[simp] theorem conicalOpIntegrand_const (a : E → ℝ) (s c : ℝ) (x z : E) :
    conicalOpIntegrand a s (fun _ : E ↦ c) x z = 0 := by rw [conicalOpIntegrand_def]; ring
@[simp] theorem conicalOpIntegrand_smul (a : E → ℝ) (s c : ℝ) (u : E → ℝ) (x z : E) :
    conicalOpIntegrand a s (c • u) x z = c * conicalOpIntegrand a s u x z := by
  simp only [conicalOpIntegrand_def, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem conicalOpIntegrand_neg (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x z : E) :
    conicalOpIntegrand a s (-u) x z = -conicalOpIntegrand a s u x z := by
  simp only [conicalOpIntegrand_def, Pi.neg_apply]; ring
theorem conicalOpIntegrand_add (a : E → ℝ) (s : ℝ) (u v : E → ℝ) (x z : E) :
    conicalOpIntegrand a s (u + v) x z =
      conicalOpIntegrand a s u x z + conicalOpIntegrand a s v x z := by
  simp only [conicalOpIntegrand_def, Pi.add_apply]; ring
theorem conicalOpIntegrand_sub (a : E → ℝ) (s : ℝ) (u v : E → ℝ) (x z : E) :
    conicalOpIntegrand a s (u - v) x z =
      conicalOpIntegrand a s u x z - conicalOpIntegrand a s v x z := by
  simp only [conicalOpIntegrand_def, Pi.sub_apply]; ring

private theorem conicalCarreSymmIntegrand_eq_add_neg {a : E → ℝ} {s : ℝ} {g h : E → ℝ} {x : E}
    (ha_even : ∀ θ : E, ‖θ‖ = 1 → a (-θ) = a θ) :
    conicalCarreSymmIntegrand a s g h x =
      fun z : E ↦ conicalCarreIntegrand a s g h x z + conicalCarreIntegrand a s g h x (-z) := by
  ext z; rw [conicalCarreSymmIntegrand_def, add_div, add_mul, ← conicalCarreIntegrand_def]
  congr 1; rw [conicalCarreIntegrand_def, ← sub_eq_add_neg, norm_neg]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [smul_neg, ha_even _ (norm_inv_smul_eq_one hz)]

private theorem conicalOpIntegrand_mul_eq (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x z : E) :
    conicalOpIntegrand a s (fun y ↦ g y * h y) x z =
      g x * conicalOpIntegrand a s h x z + h x * conicalOpIntegrand a s g x z +
        conicalCarreSymmIntegrand a s g h x z := by
  simp only [conicalOpIntegrand_def, conicalCarreSymmIntegrand_def]; ring

end OperatorIntegrandDefs

section OperatorDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Conical nonlocal operator `L_a^s u (x)` of order `2s` with angular jump kernel `a`. -/
def conicalOp (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : E, conicalOpIntegrand a s u x z
/-- Definitional formula for `conicalOp`. -/
theorem conicalOp_def (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x : E) :
    conicalOp a s u x = (1 / 2 : ℝ) * ∫ z : E, conicalOpIntegrand a s u x z := by rfl
/-- Nonlocal carré du champ bilinear form `Γ_a^s[g, h](x)` associated with `L_a^s`. -/
def conicalCarre (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : E, conicalCarreIntegrand a s g h x z
/-- Definitional formula for `conicalCarre`. -/
theorem conicalCarre_def (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarre a s g h x = (1 / 2 : ℝ) * ∫ z : E, conicalCarreIntegrand a s g h x z := by rfl
/-- Symmetrized nonlocal carré du champ bilinear form `Γ̃_a^s[g, h](x)`. -/
def conicalCarreSymm (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) : ℝ :=
  (1 / 4 : ℝ) * ∫ z : E, conicalCarreSymmIntegrand a s g h x z
/-- Definitional formula for `conicalCarreSymm`. -/
theorem conicalCarreSymm_def (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarreSymm a s g h x = (1 / 4 : ℝ) * ∫ z : E, conicalCarreSymmIntegrand a s g h x z := by
  rfl

@[simp] theorem conicalOp_zero (a : E → ℝ) (s : ℝ) (x : E) :
    conicalOp a s (0 : E → ℝ) x = 0 := by simp [conicalOp_def]
@[simp] theorem conicalOp_const (a : E → ℝ) (s c : ℝ) (x : E) :
    conicalOp a s (fun _ : E ↦ c) x = 0 := by simp [conicalOp_def]
@[simp] theorem conicalOp_smul (a : E → ℝ) (s c : ℝ) (u : E → ℝ) (x : E) :
    conicalOp a s (c • u) x = c * conicalOp a s u x := by
  simp only [conicalOp_def, conicalOpIntegrand_smul, integral_const_mul]; ring
@[simp] theorem conicalOp_neg (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x : E) :
    conicalOp a s (-u) x = -conicalOp a s u x := by
  simp only [conicalOp_def, conicalOpIntegrand_neg, integral_neg, mul_neg]
theorem conicalOp_add {a : E → ℝ} {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (conicalOpIntegrand a s u x) volume)
    (hv : Integrable (conicalOpIntegrand a s v x) volume) :
    conicalOp a s (u + v) x = conicalOp a s u x + conicalOp a s v x := by
  simp only [conicalOp_def, conicalOpIntegrand_add, integral_add hu hv, mul_add]
theorem conicalOp_sub {a : E → ℝ} {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (conicalOpIntegrand a s u x) volume)
    (hv : Integrable (conicalOpIntegrand a s v x) volume) :
    conicalOp a s (u - v) x = conicalOp a s u x - conicalOp a s v x := by
  simp only [conicalOp_def, conicalOpIntegrand_sub, integral_sub hu hv, mul_sub]
@[simp] theorem conicalCarre_zero_left (a : E → ℝ) (s : ℝ) (h : E → ℝ) (x : E) :
    conicalCarre a s (0 : E → ℝ) h x = 0 := by simp [conicalCarre_def, conicalCarreIntegrand_def]
@[simp] theorem conicalCarre_zero_right (a : E → ℝ) (s : ℝ) (g : E → ℝ) (x : E) :
    conicalCarre a s g (0 : E → ℝ) x = 0 := by simp [conicalCarre_def, conicalCarreIntegrand_def]
@[simp] theorem conicalCarre_const_left (a : E → ℝ) (s c : ℝ) (h : E → ℝ) (x : E) :
    conicalCarre a s (fun _ : E ↦ c) h x = 0 := by
  simp [conicalCarre_def, conicalCarreIntegrand_def]
@[simp] theorem conicalCarre_const_right (a : E → ℝ) (s c : ℝ) (g : E → ℝ) (x : E) :
    conicalCarre a s g (fun _ : E ↦ c) x = 0 := by
  simp [conicalCarre_def, conicalCarreIntegrand_def]
@[simp] theorem conicalCarre_smul_left (a : E → ℝ) (s c : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarre a s (c • g) h x = c * conicalCarre a s g h x := by
  simp only [conicalCarre_def, show ∀ z, conicalCarreIntegrand a s (c • g) h x z =
    c * conicalCarreIntegrand a s g h x z from fun z ↦ by
      simp only [conicalCarreIntegrand_def, Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul]; ring
@[simp] theorem conicalCarre_smul_right (a : E → ℝ) (s c : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarre a s g (c • h) x = c * conicalCarre a s g h x := by
  simp only [conicalCarre_def, show ∀ z, conicalCarreIntegrand a s g (c • h) x z =
    c * conicalCarreIntegrand a s g h x z from fun z ↦ by
      simp only [conicalCarreIntegrand_def, Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul]; ring
theorem conicalCarre_comm (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarre a s g h x = conicalCarre a s h g x := by
  simp only [conicalCarre_def, conicalCarreIntegrand_def, mul_comm (g _ - g x)]
@[simp] theorem conicalCarreSymm_zero_left (a : E → ℝ) (s : ℝ) (h : E → ℝ) (x : E) :
    conicalCarreSymm a s (0 : E → ℝ) h x = 0 := by
  simp [conicalCarreSymm_def, conicalCarreSymmIntegrand_def]
@[simp] theorem conicalCarreSymm_zero_right (a : E → ℝ) (s : ℝ) (g : E → ℝ) (x : E) :
    conicalCarreSymm a s g (0 : E → ℝ) x = 0 := by
  simp [conicalCarreSymm_def, conicalCarreSymmIntegrand_def]
@[simp] theorem conicalCarreSymm_const_left (a : E → ℝ) (s c : ℝ) (h : E → ℝ) (x : E) :
    conicalCarreSymm a s (fun _ : E ↦ c) h x = 0 := by
  simp [conicalCarreSymm_def, conicalCarreSymmIntegrand_def]
@[simp] theorem conicalCarreSymm_const_right (a : E → ℝ) (s c : ℝ) (g : E → ℝ) (x : E) :
    conicalCarreSymm a s g (fun _ : E ↦ c) x = 0 := by
  simp [conicalCarreSymm_def, conicalCarreSymmIntegrand_def]
@[simp] theorem conicalCarreSymm_smul_left (a : E → ℝ) (s c : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarreSymm a s (c • g) h x = c * conicalCarreSymm a s g h x := by
  simp only [conicalCarreSymm_def, show ∀ z, conicalCarreSymmIntegrand a s (c • g) h x z =
    c * conicalCarreSymmIntegrand a s g h x z from fun z ↦ by
      simp only [conicalCarreSymmIntegrand_def, Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul]; ring
@[simp] theorem conicalCarreSymm_smul_right (a : E → ℝ) (s c : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarreSymm a s g (c • h) x = c * conicalCarreSymm a s g h x := by
  simp only [conicalCarreSymm_def, show ∀ z, conicalCarreSymmIntegrand a s g (c • h) x z =
    c * conicalCarreSymmIntegrand a s g h x z from fun z ↦ by
      simp only [conicalCarreSymmIntegrand_def, Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul]; ring
theorem conicalCarreSymm_comm (a : E → ℝ) (s : ℝ) (g h : E → ℝ) (x : E) :
    conicalCarreSymm a s g h x = conicalCarreSymm a s h g x := by
  simp only [conicalCarreSymm_def]; congr 2; ext z; simp only [conicalCarreSymmIntegrand_def]; ring

/-- Whenever `a` is even on the unit sphere and the single-difference carré du champ integrand is
integrable at `x`, `conicalCarreSymm a s g h x = conicalCarre a s g h x`. -/
theorem conicalCarreSymm_eq_conicalCarre {a : E → ℝ} {s : ℝ} {g h : E → ℝ} {x : E}
    (ha_even : ∀ θ : E, ‖θ‖ = 1 → a (-θ) = a θ)
    (h_int : Integrable (conicalCarreIntegrand a s g h x) volume) :
    conicalCarreSymm a s g h x = conicalCarre a s g h x := by
  rw [conicalCarreSymm_def, conicalCarre_def, conicalCarreSymmIntegrand_eq_add_neg ha_even,
    integral_add h_int h_int.comp_neg, integral_neg_eq_self (conicalCarreIntegrand a s g h x)]; ring

end OperatorDefs

section NormHelpers

variable {E : Type*} [NormedAddCommGroup E]

private theorem pos_one_add_norm_rpow (x : E) (r : ℝ) : 0 < 1 + ‖x‖ ^ r :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) r))

private theorem inv_rpow_le_div_one_add_norm {α ρ R₀ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hR₀ : 0 ≤ R₀)
    {x z : E} (hx : ‖x‖ ≤ R₀) (hz : ρ ≤ ‖z‖) :
    (‖z‖ ^ α)⁻¹ ≤ (ρ ^ (-α) + (R₀ / ρ + 1) ^ α) / (1 + ‖x + z‖ ^ α) := by
  have hz_pos : 0 < ‖z‖ := hρ.trans_le hz
  rw [le_div_iff₀ (pos_one_add_norm_rpow (x + z) α), inv_mul_eq_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hz_pos α)]
  have h1 : (1 : ℝ) ≤ ρ ^ (-α) * ‖z‖ ^ α := by
    rw [Real.rpow_neg hρ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hρ α)]
    exact Real.rpow_le_rpow hρ.le hz hα.le
  have hsum : ‖x + z‖ ≤ (R₀ / ρ + 1) * ‖z‖ := by
    have hR : R₀ ≤ (R₀ / ρ) * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; exact mul_le_mul_of_nonneg_left hz hR₀
    linarith [norm_add_le x z]
  have h2 : ‖x + z‖ ^ α ≤ (R₀ / ρ + 1) ^ α * ‖z‖ ^ α :=
    (Real.rpow_le_rpow (norm_nonneg _) hsum hα.le).trans_eq
      (Real.mul_rpow (by positivity) (norm_nonneg z))
  linarith

private theorem exists_open_contDiffOn_of_contDiffAt [NormedSpace ℝ E] {u : E → ℝ} {x : E}
    (hux : ContDiffAt ℝ 2 u x) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 u U := by
  obtain ⟨V, hV_nhds, huV⟩ := hux.contDiffOn (m := (2 : ℕ∞)) le_rfl (by simp)
  obtain ⟨U, hUV, hU, hxU⟩ := _root_.mem_nhds_iff.mp hV_nhds
  exact ⟨U, hU, hxU, huV.mono hUV⟩

private theorem abs_second_diff_le_of_contDiffOn [InnerProductSpace ℝ E] {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x z : E} {M : ℝ} (hball : closedBall x ‖z‖ ⊆ U)
    (hbdd : ∀ y ∈ closedBall x ‖z‖, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) :
    |u (x + z) + u (x - z) - 2 * u x| ≤ 2 * M * ‖z‖ ^ 2 := by
  have hu_d : ∀ y ∈ U, DifferentiableAt ℝ u y :=
    fun y hy ↦ (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
  have hfd_d : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    ((hu.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hy)
  let g : ℝ → ℝ := fun t ↦ u (x + t • z) + u (x - t • z) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • z) - fderiv ℝ u (x - t • z)) z
  have hmp : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ closedBall x ‖z‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg z) ht.2
  have hmn : ∀ t ∈ Icc (0 : ℝ) 1, x - t • z ∈ closedBall x ‖z‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg z) ht.2
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hf1 : HasDerivAt (fun τ : ℝ ↦ u (x + τ • z)) (fderiv ℝ u (x + t • z) z) t :=
      (hu_d _ (hball (hmp t ht))).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const z).const_add x)
    have hf2 : HasDerivAt (fun τ : ℝ ↦ u (x - τ • z)) (-(fderiv ℝ u (x - t • z) z)) t := by
      have h := (hu_d _ (hball (hmn t ht))).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const z).const_sub x)
      rw [map_neg] at h; exact h
    exact ((by simp [g', sub_eq_add_neg] :
      fderiv ℝ u (x + t • z) z + -fderiv ℝ u (x - t • z) z = g' t) ▸
      (hf1.add hf2).sub_const (2 * u x)).hasDerivWithinAt
  have hM_nn : 0 ≤ M :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hbdd x (mem_closedBall_self (norm_nonneg z)))
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖z‖ ^ 2 := fun t ht ↦ by
    have hmv := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hfd_d y (hball hy)) hbdd (hmn t ht) (hmp t ht)
    have hdist : ‖(x + t • z) - (x - t • z)‖ ≤ 2 * ‖z‖ := by
      rw [show (x + t • z) - (x - t • z) = (2 * t) • z by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1])]; nlinarith [ht.2, norm_nonneg z]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • z) - fderiv ℝ u (x - t • z)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (M * (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hmv.trans (mul_le_mul_of_nonneg_left hdist hM_nn))
            (norm_nonneg z)
      _ = 2 * M * ‖z‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  rw [show g 1 = u (x + z) + u (x - z) - 2 * u x by simp [g], hg0, sub_zero,
    Real.norm_eq_abs] at hmvt; simpa using hmvt

end NormHelpers

section MeasureHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem ae_ne_zero [Nontrivial E] : ∀ᵐ z : E ∂volume, z ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : E))

private theorem integrableOn_norm_rpow_two_sub_ball {s ρ : ℝ} (hs₁ : s < 1) :
    IntegrableOn (fun z : E ↦ ‖z‖ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * s)))
      (ball (0 : E) ρ) volume := TauCeti.integrableOn_norm_rpow_ball (by linarith)

private theorem integrableOn_norm_rpow_neg_compl_ball [Nontrivial E] {s ρ : ℝ}
    (hs₀ : 0 < s) (hρ : 0 < ρ) :
    IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
      (ball (0 : E) ρ)ᶜ volume :=
  ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (half_pos hρ)).mpr
    (by linarith)).mono_set fun z hz ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith

private theorem aestronglyMeasurable_comp_add_left {u : E → ℝ}
    (hu : AEStronglyMeasurable u volume) (x : E) :
    AEStronglyMeasurable (fun z : E ↦ u (x + z)) volume := by
  simpa [Function.comp_def, add_comm] using
    hu.comp_measurePreserving (measurePreserving_add_right (volume : Measure E) x)

private theorem aestronglyMeasurable_conicalOpIntegrand {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (x : E) :
    AEStronglyMeasurable (conicalOpIntegrand a s u x) volume := by
  have hsub : AEStronglyMeasurable (fun z : E ↦ u (x - z)) volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (aestronglyMeasurable_comp_add_left hu_meas x).comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure E))
  have hnum : AEStronglyMeasurable (fun z : E ↦ u (x + z) + u (x - z) - 2 * u x) volume :=
    ((aestronglyMeasurable_comp_add_left hu_meas x).add hsub).sub aestronglyMeasurable_const
  exact ((hnum.mul (measurable_norm.pow_const
    ((Module.finrank ℝ E : ℝ) + 2 * s)).inv.aestronglyMeasurable).mul ha.aestronglyMeasurable).congr
    (.of_forall fun z ↦ by simp [conicalOpIntegrand_def, div_eq_mul_inv])

private theorem abs_conicalOpIntegrand_le_of_second_diff {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} {U : Set E} (hU : IsOpen U)
    (huU : ContDiffOn ℝ 2 u U) {x z : E} (hz_ne : z ≠ 0) {M : ℝ} (hball : closedBall x ‖z‖ ⊆ U)
    (hbdd : ∀ y ∈ closedBall x ‖z‖, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) :
    |conicalOpIntegrand a s u x z| ≤
      2 * M * D * ‖z‖ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s; have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hM_nn : 0 ≤ M :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hbdd x (mem_closedBall_self (norm_nonneg z)))
  rw [conicalOpIntegrand_def, abs_mul, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hz_pos α), abs_of_nonneg (ha.nonneg_unit hz_ne)]
  calc |u (x + z) + u (x - z) - 2 * u x| / ‖z‖ ^ α * a (‖z‖⁻¹ • z)
      ≤ (2 * M * ‖z‖ ^ 2) / ‖z‖ ^ α * D := mul_le_mul
        (div_le_div_of_nonneg_right (abs_second_diff_le_of_contDiffOn hU huU hball hbdd)
          (Real.rpow_nonneg (norm_nonneg z) α))
        (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
        (div_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg z) α))
    _ = 2 * M * D * (‖z‖ ^ (2 : ℝ) / ‖z‖ ^ α) := by rw [Real.rpow_two]; ring
    _ = 2 * M * D * ‖z‖ ^ (2 - α) := by rw [← Real.rpow_sub hz_pos]

private theorem integrableOn_add_mul_kernel_compl {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s ρ : ℝ} (hs₀ : 0 < s) (hρ : 0 < ρ)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u) (x : E) :
    IntegrableOn (fun z : E ↦ u (x + z) *
      ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z)))
      (ball (0 : E) ρ)ᶜ volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s; have hα : 0 < α := by dsimp only [α]; positivity
  set C : ℝ := ρ ^ (-α) + (‖x‖ / ρ + 1) ^ α
  have htr : Integrable (fun z : E ↦ |u (x + z)| / (1 + ‖x + z‖ ^ α)) volume :=
    (hu.integrable_weighted.norm.comp_add_left x).congr (.of_forall fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow (x + z) α)])
  refine ((htr.const_mul (D * C)).integrableOn).mono'
    ((aestronglyMeasurable_comp_add_left hu.aestronglyMeasurable x).mul
      ((measurable_norm.pow_const α).inv.aestronglyMeasurable.mul
        ha.aestronglyMeasurable)).restrict
    ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ ?_))
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
  have hz_pos : 0 < ‖z‖ := hρ.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hinv := inv_rpow_le_div_one_add_norm hα hρ (norm_nonneg x) (x := x) le_rfl hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hz_pos α),
    abs_of_nonneg (ha.nonneg_unit hz_ne)]
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hinv (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
    (div_nonneg hC_nn (pos_one_add_norm_rpow _ _).le)) (abs_nonneg _)).trans_eq (by ring)

private theorem integrableOn_sub_mul_kernel_compl_and_eq {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s ρ : ℝ} (hs₀ : 0 < s) (hρ : 0 < ρ)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u) (x : E) :
    IntegrableOn (fun z : E ↦ u (x - z) *
      ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z))) (ball (0 : E) ρ)ᶜ volume ∧
      (∫ z in (ball (0 : E) ρ)ᶜ, u (x - z) *
          ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z))) =
        ∫ z in (ball (0 : E) ρ)ᶜ, u (x + z) *
          ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z)) := by
  let K : E → ℝ := fun z ↦ (‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z)
  have h1 := integrableOn_add_mul_kernel_compl hs₀ hρ ha hu x
  have hpre : (fun z : E ↦ -z) ⁻¹' (ball (0 : E) ρ)ᶜ = (ball (0 : E) ρ)ᶜ := by ext z; simp
  have hpres := Measure.measurePreserving_neg (volume : Measure E)
  have hemb := (MeasurableEquiv.neg E).measurableEmbedding
  have hpt : ∀ z ∈ (ball (0 : E) ρ)ᶜ, u (x - z) * K z = u (x + (-z)) * K (-z) := fun z hz ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    dsimp only [K]; rw [← sub_eq_add_neg, ha.even_unit (norm_pos_iff.mp (hρ.trans_le hz)), norm_neg]
  have hneg := (hpres.integrableOn_comp_preimage hemb (s := (ball (0 : E) ρ)ᶜ)).mpr h1
  rw [hpre] at hneg
  exact ⟨hneg.congr_fun (fun z hz ↦ (hpt z hz).symm) isOpen_ball.isClosed_compl.measurableSet,
    (setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet hpt).trans (by
      simpa only [hpre] using
        hpres.setIntegral_preimage_emb hemb (fun z : E ↦ u (x + z) * K z) (ball (0 : E) ρ)ᶜ)⟩

private theorem integrableOn_kernel_compl [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s ρ : ℝ}
    (hs₀ : 0 < s) (hρ : 0 < ρ) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) :
    IntegrableOn (fun z : E ↦ (‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z))
      (ball (0 : E) ρ)ᶜ volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  refine ((integrableOn_norm_rpow_neg_compl_ball (E := E) hs₀ hρ).const_mul D).mono'
    ((measurable_norm.pow_const α).inv.aestronglyMeasurable.mul ha.aestronglyMeasurable).restrict
    ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ ?_))
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
  have hz_pos : 0 < ‖z‖ := hρ.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hz_pos α),
    abs_of_nonneg (ha.nonneg_unit hz_ne), ← Real.rpow_neg hz_pos.le, mul_comm D]
  exact mul_le_mul_of_nonneg_left (ha.le_upper_unit hz_ne) (by positivity)

private theorem integrableOn_conicalOpIntegrand_compl [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s ρ : ℝ} (hs₀ : 0 < s) (hρ : 0 < ρ)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u) (x : E) :
    IntegrableOn (conicalOpIntegrand a s u x) (ball (0 : E) ρ)ᶜ volume :=
  (((integrableOn_add_mul_kernel_compl hs₀ hρ ha hu x).add
    (integrableOn_sub_mul_kernel_compl_and_eq hs₀ hρ ha hu x).1).sub
    ((integrableOn_kernel_compl hs₀ hρ ha).const_mul (2 * u x))).congr_fun
    (fun z _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, conicalOpIntegrand_def, div_eq_mul_inv]; ring)
    isOpen_ball.isClosed_compl.measurableSet

private theorem abs_setIntegral_add_mul_kernel_compl_le {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s ρ R₀ : ℝ} (hs₀ : 0 < s) (hρ : 0 < ρ) (hR₀ : 0 ≤ R₀)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u)
    {x : E} (hx : ‖x‖ ≤ R₀) :
    |∫ z in (ball (0 : E) ρ)ᶜ,
        u (x + z) * ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z))| ≤
      D * (ρ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) +
        (R₀ / ρ + 1) ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) * weightedLsNorm s u := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα : 0 < α := by dsimp only [α]; positivity
  set C₀ : ℝ := D * (ρ ^ (-α) + (R₀ / ρ + 1) ^ α)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg ha.D_pos.le (by positivity)
  have hint := integrableOn_add_mul_kernel_compl hs₀ hρ ha hu x
  have hdom : Integrable (fun z : E ↦ C₀ * (|u (x + z)| / (1 + ‖x + z‖ ^ α))) volume :=
    ((hu.integrable_weighted.norm.comp_add_left x).const_mul C₀).congr (.of_forall fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow (x + z) α)])
  calc |∫ z in (ball (0 : E) ρ)ᶜ, u (x + z) * ((‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z))|
      ≤ ∫ z in (ball (0 : E) ρ)ᶜ, C₀ * (|u (x + z)| / (1 + ‖x + z‖ ^ α)) := by
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint.abs hdom.integrableOn
          isOpen_ball.isClosed_compl.measurableSet fun z hz ↦ ?_)
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
        have hz_pos : 0 < ‖z‖ := hρ.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        have hinv := inv_rpow_le_div_one_add_norm hα hρ hR₀ hx hz
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hz_pos α),
          abs_of_nonneg (ha.nonneg_unit hz_ne)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hinv (ha.le_upper_unit hz_ne)
          (ha.nonneg_unit hz_ne) (by positivity)) (abs_nonneg _)).trans_eq
          (by dsimp only [C₀]; ring)
    _ ≤ ∫ z : E, C₀ * (|u (x + z)| / (1 + ‖x + z‖ ^ α)) :=
        setIntegral_le_integral hdom (.of_forall fun z ↦ mul_nonneg hC₀_nn
          (div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow (x + z) α).le))
    _ = C₀ * weightedLsNorm s u := by
        rw [integral_const_mul, integral_add_left_eq_self (fun w : E ↦ |u w| / (1 + ‖w‖ ^ α)) x,
          weightedLsNorm_def]

private theorem continuousAt_exterior_add_kernel {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s ρ : ℝ} (hs₀ : 0 < s) (hρ_pos : 0 < ρ)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u) (x₀ : E) :
    ContinuousAt (fun x : E ↦ ∫ z in (ball (0 : E) ρ)ᶜ,
      u (x + z) * ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z))) x₀ := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s; have hα : 0 < α := by dsimp only [α]; positivity
  let K : E → ℝ := fun z ↦ (‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)
  have hK_bdd : ∀ z ∈ (ball (0 : E) ρ)ᶜ, |K z| ≤ D * ρ ^ (-α) := fun z hz ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    have hz_pos : 0 < ‖z‖ := hρ_pos.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    rw [abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hz_pos α),
      abs_of_nonneg (ha.nonneg_unit hz_ne), ← Real.rpow_neg hz_pos.le, mul_comm D]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hρ_pos hz (neg_nonpos.mpr hα.le))
      (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne) (by positivity)
  rw [Metric.continuousAt_iff]; intro ε hε
  set R₀ : ℝ := ‖x₀‖ + ρ; have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  set C₀ : ℝ := D * (ρ ^ (-α) + (R₀ / ρ + 1) ^ α)
  have hC₀_pos : 0 < C₀ := mul_pos ha.D_pos (by positivity)
  have htail_tend : Tendsto (fun N : ℕ ↦
      weightedLsNorm s ((closedBall (0 : E) (N : ℝ))ᶜ.indicator u)) atTop (nhds 0) := by
    have hnorm_int : Integrable (fun y : E ↦ |u y| / (1 + ‖y‖ ^ α)) volume :=
      hu.integrable_weighted.norm.congr (.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow y α)])
    have hconv : Tendsto (fun N : ℕ ↦ ∫ y : E,
        (closedBall (0 : E) (N : ℝ))ᶜ.indicator (fun y ↦ |u y| / (1 + ‖y‖ ^ α)) y)
        atTop (nhds (∫ _ : E, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ |u y| / (1 + ‖y‖ ^ α))
        (fun N ↦ hnorm_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
        hnorm_int (fun N ↦ .of_forall fun y ↦ by
          have hle := norm_indicator_le_norm_self (s := (closedBall (0 : E) (N : ℝ))ᶜ)
            (fun y ↦ |u y| / (1 + ‖y‖ ^ α)) y
          rwa [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow y α).le)]
            at hle)
        (.of_forall fun y ↦ tendsto_const_nhds.congr' (by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
          filter_upwards [eventually_ge_atTop N₀] with N hN
          simp [mem_closedBall_zero_iff.mpr (hN₀.le.trans (Nat.cast_le.mpr hN))]))
    rw [integral_zero] at hconv
    refine hconv.congr fun N ↦ ?_; rw [weightedLsNorm_def]
    exact integral_congr_ae (.of_forall fun y ↦ by
      by_cases hy : y ∈ (closedBall (0 : E) (N : ℝ))ᶜ <;> simp [hy, α])
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / (4 * C₀)) (by positivity)
  let S : Set E := closedBall (0 : E) (N : ℝ)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  let u₁ : E → ℝ := S.indicator u; let u₂ : E → ℝ := Sᶜ.indicator u
  have hW₂_lt : weightedLsNorm s u₂ < ε / (4 * C₀) := by
    have hlt := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedLsNorm_nonneg s _)] at hlt
  have hu₁_int : Integrable u₁ volume := (integrable_indicator_iff hS).mpr
    ((hu.locallyIntegrable hs₀).integrableOn_isCompact (isCompact_closedBall 0 (N : ℝ)))
  have hu₁_W : MemWeightedLs s u₁ := hu.indicator hS
  have hu₂_W : MemWeightedLs s u₂ := hu.indicator hS.compl
  have hDρ_pos : 0 < D * ρ ^ (-α) := mul_pos ha.D_pos (Real.rpow_pos_of_pos hρ_pos (-α))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp (by
    simpa only [sub_neg_eq_add] using hu₁_int.tendsto_integral_norm_translate_sub
      (c := fun x : E ↦ -x) (b := -x₀) (l := nhds x₀) continuous_neg.continuousAt.tendsto)
    (ε / (2 * (D * ρ ^ (-α)))) (by positivity)
  refine ⟨min ρ δ₁, lt_min hρ_pos hδ₁_pos, fun x hx ↦ ?_⟩
  have hx_R₀ : ‖x‖ ≤ R₀ := by
    have := dist_eq_norm x x₀ ▸ hx.trans_le (min_le_left _ _)
    dsimp only [R₀]; linarith [norm_le_insert' x x₀]
  have hu₂_bd : ∀ y : E, ‖y‖ ≤ R₀ → |∫ z in (ball (0 : E) ρ)ᶜ, u₂ (y + z) * K z| ≤ ε / 4 :=
    fun y hy ↦ (abs_setIntegral_add_mul_kernel_compl_le hs₀ hρ_pos hR₀_nn ha hu₂_W hy).trans
      ((mul_le_mul_of_nonneg_left hW₂_lt.le hC₀_pos.le).trans_eq
        (by rw [mul_div_assoc', mul_comm (4 : ℝ) C₀, mul_div_mul_left _ _ hC₀_pos.ne']))
  have hu₁_diff : |(∫ z in (ball (0 : E) ρ)ᶜ, u₁ (x + z) * K z) -
      (∫ z in (ball (0 : E) ρ)ᶜ, u₁ (x₀ + z) * K z)| < ε / 2 := by
    have hi1 : IntegrableOn (fun z : E ↦ u₁ (x + z) * K z) (ball (0 : E) ρ)ᶜ volume :=
      integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu₁_W x
    have hi2 : IntegrableOn (fun z : E ↦ u₁ (x₀ + z) * K z) (ball (0 : E) ρ)ᶜ volume :=
      integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu₁_W x₀
    have hdom1 : Integrable (fun z : E ↦ (D * ρ ^ (-α)) * ‖u₁ (z + x) - u₁ (z + x₀)‖) volume :=
      ((hu₁_int.comp_add_right x).sub (hu₁_int.comp_add_right x₀)).norm.const_mul _
    rw [← integral_sub hi1 hi2]
    have hle : |∫ z in (ball (0 : E) ρ)ᶜ, (u₁ (x + z) * K z - u₁ (x₀ + z) * K z)| ≤
        (D * ρ ^ (-α)) * ∫ z : E, ‖u₁ (z + x) - u₁ (z + x₀)‖ := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hi1.sub hi2).abs
        hdom1.integrableOn isOpen_ball.isClosed_compl.measurableSet fun z hz ↦ ?_).trans
        (setIntegral_le_integral hdom1 (.of_forall fun z ↦ mul_nonneg hDρ_pos.le (norm_nonneg _))))
      change |u₁ (x + z) * K z - u₁ (x₀ + z) * K z| ≤ (D * ρ ^ (-α)) * ‖u₁ (z + x) - u₁ (z + x₀)‖
      rw [← sub_mul, abs_mul, add_comm z x, add_comm z x₀, Real.norm_eq_abs, mul_comm (D * _)]
      exact mul_le_mul_of_nonneg_left (hK_bdd z hz) (abs_nonneg _)
    have htr_lt : ∫ z : E, ‖u₁ (z + x) - u₁ (z + x₀)‖ < ε / (2 * (D * ρ ^ (-α))) := by
      have hlt := hδ₁ (hx.trans_le (min_le_right _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
    exact hle.trans_lt ((mul_lt_mul_of_pos_left htr_lt hDρ_pos).trans_eq
      (by rw [mul_div_assoc', mul_comm (2 : ℝ) (D * ρ ^ (-α)), mul_div_mul_left _ _ hDρ_pos.ne']))
  have hsplit : ∀ y : E, (∫ z in (ball (0 : E) ρ)ᶜ, u (y + z) * K z) =
      (∫ z in (ball (0 : E) ρ)ᶜ, u₁ (y + z) * K z) +
        (∫ z in (ball (0 : E) ρ)ᶜ, u₂ (y + z) * K z) := fun y ↦ by
    rw [← integral_add (integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu₁_W y)
      (integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu₂_W y)]
    exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun z _ ↦ by
      dsimp only [K, α]; by_cases hyz : y + z ∈ S <;> simp [u₁, u₂, hyz]
  rw [Real.dist_eq, hsplit x, hsplit x₀]
  set A₁ := ∫ z in (ball (0 : E) ρ)ᶜ, u₁ (x + z) * K z
  set A₂ := ∫ z in (ball (0 : E) ρ)ᶜ, u₂ (x + z) * K z
  set B₁ := ∫ z in (ball (0 : E) ρ)ᶜ, u₁ (x₀ + z) * K z
  set B₂ := ∫ z in (ball (0 : E) ρ)ᶜ, u₂ (x₀ + z) * K z
  rw [show (A₁ + A₂) - (B₁ + B₂) = ((A₁ - B₁) + A₂) + (-B₂) by ring]
  have h1 := abs_add_le ((A₁ - B₁) + A₂) (-B₂); rw [abs_neg] at h1
  linarith [h1, abs_add_le (A₁ - B₁) A₂, hu₂_bd x hx_R₀, hu₂_bd x₀ (by dsimp only [R₀]; linarith)]

end MeasureHelpers

section OperatorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part (i): Pointwise integrability, continuity, and compactly supported tail bounds -/

/-- Absolute integrability of `conicalOpIntegrand a s u x` whenever `u ∈ L_s(E)` is `C²` at `x`. -/
theorem integrable_conicalOpIntegrand_of_contDiffAt [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u)
    {x : E} (hux : ContDiffAt ℝ 2 u x) :
    Integrable (conicalOpIntegrand a s u x) volume := by
  obtain ⟨U, hU, hxU, huU⟩ := exists_open_contDiffOn_of_contDiffAt hux
  obtain ⟨r, hr_pos, hball_r⟩ := Metric.isOpen_iff.mp hU x hxU
  set ρ : ℝ := r / 2
  have hcl_sub : closedBall x ρ ⊆ U :=
    (closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hball_r
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x ρ).bddAbove_image
    (((huU.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono
      hcl_sub)
  have hball : IntegrableOn (conicalOpIntegrand a s u x) (ball (0 : E) ρ) volume := by
    refine ((integrableOn_norm_rpow_two_sub_ball (E := E) (ρ := ρ) hs₁).const_mul
      (2 * max M₀ 0 * D)).mono'
      (aestronglyMeasurable_conicalOpIntegrand ha hu.aestronglyMeasurable x).restrict ?_
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
      ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
    have hsub : closedBall x ‖z‖ ⊆ closedBall x ρ :=
      closedBall_subset_closedBall (mem_ball_zero_iff.mp hz).le
    simpa [Real.norm_eq_abs] using abs_conicalOpIntegrand_le_of_second_diff ha hU huU hz_ne
      (hsub.trans hcl_sub) fun y hy ↦ (hM₀ (mem_image_of_mem _ (hsub hy))).trans (le_max_left M₀ 0)
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) ρ)]
  exact hball.union (integrableOn_conicalOpIntegrand_compl hs₀ (half_pos hr_pos) ha hu x)

/-- Local continuity of `x ↦ conicalOp a s u x` at any point where `u ∈ L_s(E)` is `C²`. -/
theorem continuousAt_conicalOp [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {u : E → ℝ} (hu : MemWeightedLs s u) {x₀ : E} (hux₀ : ContDiffAt ℝ 2 u x₀) :
    ContinuousAt (conicalOp a s u) x₀ := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  obtain ⟨U, hU, hx₀U, huU⟩ := exists_open_contDiffOn_of_contDiffAt hux₀
  obtain ⟨r, hr_pos, hball_r⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  set ρ : ℝ := r / 4; have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hcl2_sub : closedBall x₀ (2 * ρ) ⊆ U :=
    (closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hball_r
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (2 * ρ)).bddAbove_image
    (((huU.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono
      hcl2_sub)
  have hcl_x_sub : ∀ x ∈ ball x₀ ρ, closedBall x ρ ⊆ closedBall x₀ (2 * ρ) := fun x hx y hy ↦ by
    rw [mem_ball] at hx; rw [mem_closedBall] at hy ⊢; linarith [dist_triangle y x x₀]
  have hball_cont : ContinuousAt
      (fun x : E ↦ ∫ z in ball (0 : E) ρ, conicalOpIntegrand a s u x z) x₀ := by
    refine continuousAt_of_dominated (μ := volume.restrict (ball (0 : E) ρ))
      (bound := fun z : E ↦ 2 * max M₀ 0 * D * ‖z‖ ^ (2 - α))
      (.of_forall fun x ↦
        (aestronglyMeasurable_conicalOpIntegrand ha hu.aestronglyMeasurable x).restrict) ?_
      ((integrableOn_norm_rpow_two_sub_ball (E := E) (ρ := ρ) hs₁).const_mul (2 * max M₀ 0 * D)) ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with x hx
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
        ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
      have hsub : closedBall x ‖z‖ ⊆ closedBall x₀ (2 * ρ) :=
        (closedBall_subset_closedBall (mem_ball_zero_iff.mp hz).le).trans (hcl_x_sub x hx)
      simpa [Real.norm_eq_abs] using abs_conicalOpIntegrand_le_of_second_diff ha hU huU hz_ne
        (hsub.trans hcl2_sub) fun y hy ↦
          (hM₀ (mem_image_of_mem _ (hsub hy))).trans (le_max_left M₀ 0)
    · filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz)]
        with z hz
      rw [mem_ball_zero_iff] at hz
      have hz1 : x₀ + z ∈ U := hcl2_sub (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith)
      have hz2 : x₀ - z ∈ U := hcl2_sub (by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
      have hc1 : ContinuousAt (fun x : E ↦ u (x + z)) x₀ :=
        (huU.continuousOn.continuousAt (hU.mem_nhds hz1)).comp_of_eq
          (continuous_id.add continuous_const).continuousAt rfl
      have hc2 : ContinuousAt (fun x : E ↦ u (x - z)) x₀ :=
        (huU.continuousOn.continuousAt (hU.mem_nhds hz2)).comp_of_eq
          (continuous_id.sub continuous_const).continuousAt rfl
      have hc3 : ContinuousAt (fun x : E ↦ 2 * u x) x₀ :=
        continuousAt_const.mul (huU.continuousOn.continuousAt (hU.mem_nhds hx₀U))
      exact (((hc1.add hc2).sub hc3).div_const _).mul continuousAt_const
  let K : E → ℝ := fun z ↦ (‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)
  have hext_cont : ContinuousAt
      (fun x : E ↦ ∫ z in (ball (0 : E) ρ)ᶜ, conicalOpIntegrand a s u x z) x₀ :=
    (ContinuousAt.sub (f := fun x : E ↦ 2 * ∫ z in (ball (0 : E) ρ)ᶜ, u (x + z) * K z)
      (g := fun x : E ↦ (2 * u x) * ∫ z in (ball (0 : E) ρ)ᶜ, K z)
      (continuousAt_const.mul (continuousAt_exterior_add_kernel hs₀ hρ_pos ha hu x₀))
      ((continuousAt_const.mul (huU.continuousOn.continuousAt (hU.mem_nhds hx₀U))).mul
        continuousAt_const)).congr (.of_forall fun x ↦ by
          have h1 := integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu x
          obtain ⟨h2, h2_int⟩ := integrableOn_sub_mul_kernel_compl_and_eq hs₀ hρ_pos ha hu x
          have h3 := (integrableOn_kernel_compl hs₀ hρ_pos ha).const_mul (2 * u x)
          have h12 : IntegrableOn (fun z : E ↦ u (x + z) * K z + u (x - z) * K z)
              (ball (0 : E) ρ)ᶜ volume := h1.add h2
          simp only [Pi.sub_apply]
          rw [setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet
              (fun z _ ↦ by simp only [conicalOpIntegrand_def, K, div_eq_mul_inv]; ring :
                EqOn (conicalOpIntegrand a s u x)
                  (fun z : E ↦ (u (x + z) * K z + u (x - z) * K z) - (2 * u x) * K z)
                  (ball (0 : E) ρ)ᶜ),
            integral_sub h12 h3, integral_add h1 h2, h2_int, integral_const_mul]
          dsimp only [K, α]; ring)
  refine (continuousAt_const.mul (hball_cont.add hext_cont) : ContinuousAt
    (fun x : E ↦ (1 / 2 : ℝ) * ((∫ z in ball (0 : E) ρ, conicalOpIntegrand a s u x z) +
      (∫ z in (ball (0 : E) ρ)ᶜ, conicalOpIntegrand a s u x z))) x₀).congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with x hx
  rw [conicalOp_def, Pi.mul_apply, integral_add_compl isOpen_ball.measurableSet
    (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hu
      (huU.contDiffAt (hU.mem_nhds (hcl2_sub ((hcl_x_sub x hx) (mem_closedBall_self hρ_pos.le))))))]

/-- Continuity of `conicalOp a s u` on any open set `U` where `u ∈ L_s(E)` is `C²`. -/
theorem continuousOn_conicalOp [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {u : E → ℝ} (hu : MemWeightedLs s u) {U : Set E} (hU : IsOpen U)
    (huU : ContDiffOn ℝ 2 u U) : ContinuousOn (conicalOp a s u) U := fun _ hx ↦
  (continuousAt_conicalOp hs₀ hs₁ ha hu (huU.contDiffAt (hU.mem_nhds hx))).continuousWithinAt

/-- Global continuity of `conicalOp a s u` when `u ∈ L_s(E)` is globally `C²`. -/
theorem continuous_conicalOp [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {u : E → ℝ} (hu : MemWeightedLs s u) (hu_c2 : ContDiff ℝ 2 u) :
    Continuous (conicalOp a s u) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_conicalOp hs₀ hs₁ ha hu hu_c2.contDiffAt

private theorem exists_uniform_bound_integral_abs_conicalOpIntegrand_on_compact [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {u : E → ℝ} (hu : MemWeightedLs s u)
    {U K : Set E} (hU : IsOpen U) (huU : ContDiffOn ℝ 2 u U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ K, ∫ z : E, |conicalOpIntegrand a s u x z| ≤ B := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s; have _hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨δ₁, hδ₁_pos, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨δ₂, hδ₂_pos, hKδ₂⟩ := hK.exists_isCompact_cthickening
  set ρ : ℝ := min (min (δ₁ / 2) δ₂) 1
  have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hδ₁_pos) hδ₂_pos) zero_lt_one
  have hKρ_sub : cthickening ρ K ⊆ U :=
    (cthickening_subset_thickening' hδ₁_pos
      ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))) K).trans hthick
  have hKρ_comp : IsCompact (cthickening ρ K) := hKδ₂.of_isClosed_subset isClosed_cthickening
    (cthickening_mono ((min_le_left _ _).trans (min_le_right _ _)) K)
  obtain ⟨M₂₀, hM₂₀⟩ := hKρ_comp.bddAbove_image
    (((huU.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono
      hKρ_sub)
  set M₂ : ℝ := max M₂₀ 0; have _hM₂_nn : 0 ≤ M₂ := le_max_right M₂₀ 0
  obtain ⟨M₀₀, hM₀₀⟩ := hK.bddAbove_image (huU.continuousOn.mono hKU).abs
  set M₀ : ℝ := max M₀₀ 0; have _hM₀_nn : 0 ≤ M₀ := le_max_right M₀₀ 0
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hI₁_int := integrableOn_norm_rpow_two_sub_ball (E := E) (ρ := ρ) hs₁
  have hI₂_int := integrableOn_norm_rpow_neg_compl_ball (E := E) hs₀ hρ_pos
  set I₁ : ℝ := ∫ z in ball (0 : E) ρ, ‖z‖ ^ (2 - α)
  set I₂ : ℝ := ∫ z in (ball (0 : E) ρ)ᶜ, ‖z‖ ^ (-α)
  have _hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity
  have _hD_nn : 0 ≤ D := ha.D_pos.le
  set Cext : ℝ := D * (ρ ^ (-α) + (R / ρ + 1) ^ α)
  have _hCext_nn : 0 ≤ Cext := by dsimp only [Cext]; positivity
  set W : ℝ := weightedLsNorm s u; have _hW_nn : 0 ≤ W := weightedLsNorm_nonneg s u
  refine ⟨2 * M₂ * D * I₁ + (2 * Cext * W + 2 * M₀ * D * I₂), by positivity, fun x hx ↦ ?_⟩
  have hint_x := (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hu
    (huU.contDiffAt (hU.mem_nhds (hKU hx)))).abs
  rw [← integral_add_compl (s := ball (0 : E) ρ) isOpen_ball.measurableSet hint_x]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_x.integrableOn (hI₁_int.const_mul (2 * M₂ * D)) ?_
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
      ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
    have hsub : closedBall x ‖z‖ ⊆ cthickening ρ K :=
      (closedBall_subset_closedBall (mem_ball_zero_iff.mp hz).le).trans
        fun y hy ↦ mem_cthickening_of_dist_le y x ρ K hx (mem_closedBall.mp hy)
    exact abs_conicalOpIntegrand_le_of_second_diff ha hU huU hz_ne (hsub.trans hKρ_sub)
      fun y hy ↦ (hM₂₀ (mem_image_of_mem _ (hsub hy))).trans (le_max_left M₂₀ 0)
  · let K_ker : E → ℝ := fun z ↦ (‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)
    have h1 := integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hu.abs x
    obtain ⟨h2, h2_eq⟩ := integrableOn_sub_mul_kernel_compl_and_eq hs₀ hρ_pos ha hu.abs x
    have h3 : IntegrableOn (fun z : E ↦ 2 * M₀ * D * ‖z‖ ^ (-α)) (ball (0 : E) ρ)ᶜ volume :=
      hI₂_int.const_mul (2 * M₀ * D)
    have h12 : IntegrableOn (fun z : E ↦ |u (x + z)| * K_ker z + |u (x - z)| * K_ker z)
        (ball (0 : E) ρ)ᶜ volume := h1.add h2
    have hmono : ∫ z in (ball (0 : E) ρ)ᶜ, |conicalOpIntegrand a s u x z| ≤
        ∫ z in (ball (0 : E) ρ)ᶜ,
          ((|u (x + z)| * K_ker z + |u (x - z)| * K_ker z) + 2 * M₀ * D * ‖z‖ ^ (-α)) := by
      refine setIntegral_mono_on hint_x.integrableOn (h12.add h3)
        isOpen_ball.isClosed_compl.measurableSet fun z hz ↦ ?_
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      have hz_pos : 0 < ‖z‖ := hρ_pos.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have htri : |u (x + z) + u (x - z) - 2 * u x| ≤ |u (x + z)| + |u (x - z)| + 2 * M₀ := by
        have h1 := abs_sub (u (x + z) + u (x - z)) (2 * u x)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith [abs_add_le (u (x + z)) (u (x - z)),
          (hM₀₀ (mem_image_of_mem _ hx)).trans (le_max_left M₀₀ 0)]
      have hK_le : K_ker z ≤ D * ‖z‖ ^ (-α) := by
        dsimp only [K_ker]; rw [Real.rpow_neg hz_pos.le, mul_comm D]
        exact mul_le_mul_of_nonneg_left (ha.le_upper_unit hz_ne) (by positivity)
      rw [conicalOpIntegrand_def, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hz_pos α), abs_of_nonneg (ha.nonneg_unit hz_ne),
        div_eq_mul_inv]
      calc |u (x + z) + u (x - z) - 2 * u x| * (‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)
          ≤ (|u (x + z)| + |u (x - z)| + 2 * M₀) * K_ker z := by
            dsimp only [K_ker]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htri (by positivity)) (ha.nonneg_unit hz_ne)
        _ = (|u (x + z)| * K_ker z + |u (x - z)| * K_ker z) + 2 * M₀ * K_ker z := by ring
        _ ≤ (|u (x + z)| * K_ker z + |u (x - z)| * K_ker z) + 2 * M₀ * D * ‖z‖ ^ (-α) := by
            have := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 2 * M₀); linarith
    have h1_le : ∫ z in (ball (0 : E) ρ)ᶜ, |u (x + z)| * K_ker z ≤ Cext * W := by
      have hbd := abs_setIntegral_add_mul_kernel_compl_le hs₀ hρ_pos hR_nn ha hu.abs
        ((mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0))
      rw [show weightedLsNorm s (fun y ↦ |u y|) = W by simp only [W, weightedLsNorm_def, abs_abs]]
        at hbd
      exact (le_abs_self _).trans hbd
    rw [integral_add h12 h3, integral_add h1 h2, h2_eq, integral_const_mul] at hmono; linarith

/-- Uniform `O((1 + ‖x‖^{n + 2s})⁻¹)` tail bound for `∫ z, |conicalOpIntegrand a s φ x z|`
of a compactly supported `C²` function `φ`. -/
theorem exists_bound_integral_abs_conicalOpIntegrand_of_hasCompactSupport [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C > 0, ∀ x : E,
      ∫ z : E, |conicalOpIntegrand a s φ x z| ≤
        C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s; have hα : 0 < α := by dsimp only [α]; positivity
  have hD_nn : 0 ≤ D := ha.D_pos.le
  obtain ⟨R₀, hR₀⟩ := hc.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 1; have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hφ_zero : ∀ y : E, R ≤ ‖y‖ → φ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport
    fun hmem ↦ by
      have := mem_ball_zero_iff.mp ((hR₀.trans (ball_subset_ball (le_max_left R₀ 1))) hmem)
      linarith
  obtain ⟨M₀, hM₀⟩ := hc.exists_bound_of_continuous hφ.continuous
  set M₀' : ℝ := max M₀ 0; have hM₀'_nn : 0 ≤ M₀' := le_max_right M₀ 0
  have hφ_bd : ∀ y : E, |φ y| ≤ M₀' :=
    fun y ↦ (Real.norm_eq_abs (φ y) ▸ hM₀ y).trans (le_max_left M₀ 0)
  have hφ_W : MemWeightedLs s φ :=
    MemWeightedLs.of_bounded hs₀ hφ.continuous.aestronglyMeasurable (.of_forall hφ_bd)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_uniform_bound_integral_abs_conicalOpIntegrand_on_compact
    hs₀ hs₁ ha hφ_W isOpen_univ hφ.contDiffOn (isCompact_closedBall (0 : E) (2 * R)) (subset_univ _)
  set V_R : ℝ := volume.real (ball (0 : E) R)
  have _hV_R_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  set C₁ : ℝ := B₀ * (1 + (2 * R) ^ α); set C₂ : ℝ := 2 * (2 ^ α * (2 * D * M₀' * V_R))
  set C : ℝ := max C₁ C₂ + 1
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C, by dsimp only [C]; linarith [hC₁_nn.trans (le_max_left C₁ C₂)], fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2 * R
  · rw [le_div_iff₀ (pos_one_add_norm_rpow x α)]
    exact (mul_le_mul (hB₀ x (mem_closedBall_zero_iff.mpr hx)) (by gcongr)
      (pos_one_add_norm_rpow x α).le hB₀_nn).trans
      ((le_max_left C₁ C₂).trans (by dsimp only [C]; linarith))
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx
    have hφx0 : φ x = 0 := hφ_zero x (by linarith)
    have hint :=
      (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hφ_W (hφ.contDiffAt (x := x))).abs
    let S₁ : Set E := ball (-x) R; let S₂ : Set E := ball x R
    have hS₁ : Integrable (S₁.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    have hS₂ : Integrable (S₂.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    have hpt_far : ∀ z : E, |conicalOpIntegrand a s φ x z| ≤ (2 ^ α * D * M₀' / ‖x‖ ^ α) *
        (S₁.indicator (fun _ : E ↦ (1 : ℝ)) z + S₂.indicator (fun _ : E ↦ (1 : ℝ)) z) := by
      intro z
      have hind_nn : 0 ≤ S₁.indicator (fun _ : E ↦ (1 : ℝ)) z +
          S₂.indicator (fun _ : E ↦ (1 : ℝ)) z := add_nonneg
        (indicator_nonneg (fun _ _ ↦ zero_le_one) z) (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      by_cases hmem : z ∈ S₁ ∨ z ∈ S₂
      · have hz_ge : ‖x‖ / 2 ≤ ‖z‖ := by
          rcases hmem with h1 | h2
          · rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
            have := norm_sub_le (z + x) z; rw [add_sub_cancel_left] at this; linarith
          · rw [mem_ball, dist_eq_norm] at h2
            have := norm_sub_le z (z - x); rw [sub_sub_cancel] at this; linarith
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hx_pos) hz_ge
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        have hinv : (‖z‖ ^ α)⁻¹ ≤ 2 ^ α / ‖x‖ ^ α := by
          have hpow := Real.rpow_le_rpow (by positivity) hz_ge hα.le
          rw [Real.div_rpow hx_pos.le zero_le_two] at hpow
          simpa [inv_div] using inv_anti₀ (by positivity) hpow
        have h1 : |φ (x + z)| ≤ M₀' * S₁.indicator (fun _ ↦ 1) z := by
          by_cases hz1 : z ∈ S₁
          · simp [hz1, hφ_bd (x + z)]
          · rw [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt, add_comm] at hz1
            simp [S₁, mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm z x,
              not_lt.mpr hz1, hφ_zero (x + z) hz1]
        have h2 : |φ (x - z)| ≤ M₀' * S₂.indicator (fun _ ↦ 1) z := by
          by_cases hz2 : z ∈ S₂
          · simp [hz2, hφ_bd (x - z)]
          · rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hz2
            simp [S₂, mem_ball, dist_eq_norm, norm_sub_rev z x,
              not_lt.mpr hz2, hφ_zero (x - z) hz2]
        have hnum : |φ (x + z) + φ (x - z) - 2 * φ x| ≤
            M₀' * (S₁.indicator (fun _ ↦ 1) z + S₂.indicator (fun _ ↦ 1) z) := by
          rw [hφx0, mul_zero, sub_zero]; linarith [abs_add_le (φ (x + z)) (φ (x - z))]
        rw [conicalOpIntegrand_def, abs_mul, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hz_pos α),
          abs_of_nonneg (ha.nonneg_unit hz_ne), div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul hnum hinv (by positivity) (mul_nonneg hM₀'_nn hind_nn))
          (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
          (mul_nonneg (mul_nonneg hM₀'_nn hind_nn) (by positivity))).trans_eq (by ring)
      · push Not at hmem
        have h1 : φ (x + z) = 0 := hφ_zero (x + z) (by
          have := hmem.1; rwa [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt, add_comm] at this)
        have h2 : φ (x - z) = 0 := hφ_zero (x - z) (by
          have := hmem.2; rwa [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at this)
        rw [conicalOpIntegrand_def, h1, h2, hφx0]
        simpa using mul_nonneg (by positivity : 0 ≤ 2 ^ α * D * M₀' / ‖x‖ ^ α) hind_nn
    have hint_le : ∫ z : E, |conicalOpIntegrand a s φ x z| ≤
        (2 ^ α * D * M₀' / ‖x‖ ^ α) * (2 * V_R) := by
      refine (integral_mono hint ((hS₁.add hS₂).const_mul _) hpt_far).trans_eq ?_
      rw [integral_const_mul]; congr 1
      change (∫ z : E, S₁.indicator (fun _ ↦ (1 : ℝ)) z + S₂.indicator (fun _ ↦ 1) z) = 2 * V_R
      rw [integral_add hS₁ hS₂, integral_indicator_const _ isOpen_ball.measurableSet,
        integral_indicator_const _ isOpen_ball.measurableSet,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      simp only [V_R, Measure.real, Measure.addHaar_ball_center volume (-x) R,
        Measure.addHaar_ball_center volume x R, two_mul]
    have hden_le : 1 + ‖x‖ ^ α ≤ 2 * ‖x‖ ^ α := by
      linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ ‖x‖) hα.le]
    calc ∫ z : E, |conicalOpIntegrand a s φ x z|
        ≤ C₂ / (2 * ‖x‖ ^ α) := hint_le.trans_eq (by dsimp only [C₂]; ring)
      _ ≤ C₂ / (1 + ‖x‖ ^ α) := div_le_div_of_nonneg_left hC₂_nn (pos_one_add_norm_rpow x α) hden_le
      _ ≤ C / (1 + ‖x‖ ^ α) := div_le_div_of_nonneg_right
          ((le_max_right C₁ C₂).trans (by dsimp only [C]; linarith)) (pos_one_add_norm_rpow x α).le

/-- Uniform `O((1 + ‖x‖^{n + 2s})⁻¹)` tail bound for `|conicalOp a s φ x|` of `φ ∈ C_c²(E)`. -/
theorem exists_bound_conicalOp_of_hasCompactSupport [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C > 0, ∀ x : E, |conicalOp a s φ x| ≤ C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_bound_integral_abs_conicalOpIntegrand_of_hasCompactSupport hs₀ hs₁ ha hφ hc
  refine ⟨C / 2, half_pos hC, fun x ↦ ?_⟩
  rw [conicalOp_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (hbd x))
    (by norm_num)).trans_eq (by ring)

/-! ### Part (ii): Isotropic specialization and translation/dilation scaling laws -/

/-- For `a ≡ 1`, `fracLaplacianPointwise s u x = -c_{n, 2s} * conicalOp (fun _ ↦ 1) s u x`. -/
theorem fracLaplacianPointwise_eq_neg_mul_conicalOp_one (s : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s u x =
      -MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        conicalOp (fun _ : E ↦ (1 : ℝ)) s u x := by
  rw [fracLaplacianPointwise_def, conicalOp_def]; simp only [conicalOpIntegrand_def, mul_one]; ring

/-- Translation and positive-dilation scaling law for `conicalOp`. -/
theorem conicalOp_comp_add_smul {a : E → ℝ} {s r : ℝ} (hr : 0 < r) (u : E → ℝ) (x₀ x : E) :
    conicalOp a s (fun y : E ↦ u (x₀ + r • y)) x = r ^ (2 * s) * conicalOp a s u (x₀ + r • x) := by
  set n : ℕ := Module.finrank ℝ E; set α : ℝ := (n : ℝ) + 2 * s
  rw [conicalOp_def, conicalOp_def]
  have heq : (fun z : E ↦ conicalOpIntegrand a s (fun y : E ↦ u (x₀ + r • y)) x z) =
      fun z : E ↦ r ^ α * conicalOpIntegrand a s u (x₀ + r • x) (r • z) := by
    ext z; simp only [conicalOpIntegrand_def]
    rw [show x₀ + r • (x + z) = (x₀ + r • x) + r • z by rw [smul_add, add_assoc],
      show x₀ + r • (x - z) = (x₀ + r • x) - r • z by rw [smul_sub, add_sub_assoc],
      show ‖r • z‖⁻¹ • (r • z) = ‖z‖⁻¹ • z by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_comm r⁻¹, mul_assoc,
          inv_mul_cancel₀ hr.ne', mul_one]]
    change (u (x₀ + r • x + r • z) + u (x₀ + r • x - r • z) - 2 * u (x₀ + r • x)) / ‖z‖ ^ α *
        a (‖z‖⁻¹ • z) =
      r ^ α * ((u (x₀ + r • x + r • z) + u (x₀ + r • x - r • z) - 2 * u (x₀ + r • x)) /
        ‖r • z‖ ^ α * a (‖z‖⁻¹ • z))
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg z)]
    field_simp [(Real.rpow_pos_of_pos hr α).ne']
  rw [heq, integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := volume) _ r (hR := hr.le),
    smul_eq_mul]
  have hpow : r ^ α * (r ^ n)⁻¹ = r ^ (2 * s) := by
    rw [← Real.rpow_natCast r n, ← div_eq_mul_inv, ← Real.rpow_sub hr]
    congr 1; dsimp only [α]; ring
  rw [show (1 / 2 : ℝ) * (r ^ α * ((r ^ n)⁻¹ * ∫ z : E, conicalOpIntegrand a s u (x₀ + r • x) z)) =
      (r ^ α * (r ^ n)⁻¹) *
        ((1 / 2 : ℝ) * ∫ z : E, conicalOpIntegrand a s u (x₀ + r • x) z) by ring, hpow]

/-- Translation invariance of `conicalOp`. -/
theorem conicalOp_comp_add (a : E → ℝ) (s : ℝ) (u : E → ℝ) (x₀ x : E) :
    conicalOp a s (fun y : E ↦ u (x₀ + y)) x = conicalOp a s u (x₀ + x) := by
  simpa using conicalOp_comp_add_smul (a := a) (s := s) (r := 1) zero_lt_one u x₀ x

/-- Positive dilation scaling of `conicalOp`. -/
theorem conicalOp_comp_smul {a : E → ℝ} {s r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    conicalOp a s (fun y : E ↦ u (r • y)) x = r ^ (2 * s) * conicalOp a s u (r • x) := by
  simpa using conicalOp_comp_add_smul (a := a) (s := s) hr u 0 x

/-- Inverse positive dilation scaling of `conicalOp`. -/
theorem conicalOp_comp_inv_smul {a : E → ℝ} {s r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    conicalOp a s (fun y : E ↦ u (r⁻¹ • y)) x = r ^ (-(2 * s)) * conicalOp a s u (r⁻¹ • x) := by
  rw [conicalOp_comp_smul (inv_pos.mpr hr) u x, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]

/-! ### Part (iii) and (iv): Pointwise Leibniz product rule and symmetrized carré du champ -/

/-- Integrability of `conicalOpIntegrand a s (g * h) x` under individual integrability and
unit-sphere evenness of `a`. -/
theorem integrable_conicalOpIntegrand_mul {a : E → ℝ} {s : ℝ} {g h : E → ℝ} {x : E}
    (ha_even : ∀ θ : E, ‖θ‖ = 1 → a (-θ) = a θ)
    (hg : Integrable (conicalOpIntegrand a s g x) volume)
    (hh : Integrable (conicalOpIntegrand a s h x) volume)
    (hgh : Integrable (conicalCarreIntegrand a s g h x) volume) :
    Integrable (conicalOpIntegrand a s (fun y ↦ g y * h y) x) volume :=
  (((hh.const_mul (g x)).add (hg.const_mul (h x))).add
    (by rw [conicalCarreSymmIntegrand_eq_add_neg ha_even]; exact hgh.add hgh.comp_neg)).congr
    (.of_forall fun z ↦ (conicalOpIntegrand_mul_eq a s g h x z).symm)

/-- Pointwise Leibniz product rule under explicit individual integrability. -/
theorem conicalOp_mul_eq_of_integrable {a : E → ℝ} {s : ℝ} {g h : E → ℝ} {x : E}
    (ha_even : ∀ θ : E, ‖θ‖ = 1 → a (-θ) = a θ)
    (hg : Integrable (conicalOpIntegrand a s g x) volume)
    (hh : Integrable (conicalOpIntegrand a s h x) volume)
    (hgh : Integrable (conicalCarreIntegrand a s g h x) volume) :
    conicalOp a s (fun y ↦ g y * h y) x =
      g x * conicalOp a s h x + h x * conicalOp a s g x + 2 * conicalCarre a s g h x := by
  have hsymm : Integrable (conicalCarreSymmIntegrand a s g h x) volume := by
    rw [conicalCarreSymmIntegrand_eq_add_neg ha_even]; exact hgh.add hgh.comp_neg
  have h12 : Integrable (fun z : E ↦ g x * conicalOpIntegrand a s h x z +
      h x * conicalOpIntegrand a s g x z) volume := (hh.const_mul (g x)).add (hg.const_mul (h x))
  rw [← conicalCarreSymm_eq_conicalCarre ha_even hgh, conicalOp_def, conicalOp_def, conicalOp_def,
    conicalCarreSymm_def,
    integral_congr_ae (.of_forall fun z ↦ conicalOpIntegrand_mul_eq a s g h x z),
    integral_add h12 hsymm, integral_add (hh.const_mul (g x)) (hg.const_mul (h x)),
    integral_const_mul, integral_const_mul]; ring

/-- Automatic integrability of `conicalCarreSymmIntegrand a s g h x` for `g, h, g * h ∈ L_s(E)`
that are `C²` at `x`. -/
theorem integrable_conicalCarreSymmIntegrand_of_contDiffAt [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {g h : E → ℝ} (hg : MemWeightedLs s g) (hh : MemWeightedLs s h)
    (hgh : MemWeightedLs s (fun y ↦ g y * h y))
    {x : E} (hgx : ContDiffAt ℝ 2 g x) (hhx : ContDiffAt ℝ 2 h x) :
    Integrable (conicalCarreSymmIntegrand a s g h x) volume :=
  (((integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hgh (hgx.mul hhx)).sub
    ((integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hh hhx).const_mul (g x))).sub
    ((integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hg hgx).const_mul (h x))).congr
    (.of_forall fun z ↦ by
      simp only [Pi.sub_apply]; linarith [conicalOpIntegrand_mul_eq a s g h x z])

/-- Unconditional symmetrized carré du champ product identity. -/
theorem conicalOp_mul_eq_symm [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {g h : E → ℝ} (hg : MemWeightedLs s g) (hh : MemWeightedLs s h)
    (hgh : MemWeightedLs s (fun y ↦ g y * h y))
    {x : E} (hgx : ContDiffAt ℝ 2 g x) (hhx : ContDiffAt ℝ 2 h x) :
    conicalOp a s (fun y ↦ g y * h y) x =
      g x * conicalOp a s h x + h x * conicalOp a s g x + 2 * conicalCarreSymm a s g h x := by
  have hg' := integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hg hgx
  have hh' := integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hh hhx
  have h12 : Integrable (fun z : E ↦ g x * conicalOpIntegrand a s h x z +
      h x * conicalOpIntegrand a s g x z) volume := (hh'.const_mul (g x)).add (hg'.const_mul (h x))
  rw [conicalOp_def, conicalOp_def, conicalOp_def, conicalCarreSymm_def,
    integral_congr_ae (.of_forall fun z ↦ conicalOpIntegrand_mul_eq a s g h x z),
    integral_add h12
      (integrable_conicalCarreSymmIntegrand_of_contDiffAt hs₀ hs₁ ha hg hh hgh hgx hhx),
    integral_add (hh'.const_mul (g x)) (hg'.const_mul (h x)),
    integral_const_mul, integral_const_mul]; ring

/-- Automatic integrability of `conicalCarreIntegrand a s g h x` when `g ∈ L_s(E)` is `C²` at `x`
and `h ∈ C_c²(E)`. -/
theorem integrable_conicalCarreIntegrand_of_hasCompactSupport [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {g h : E → ℝ} (hg : MemWeightedLs s g) {x : E} (hgx : ContDiffAt ℝ 2 g x)
    (hh : ContDiff ℝ 2 h) (hhc : HasCompactSupport h) :
    Integrable (conicalCarreIntegrand a s g h x) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  obtain ⟨U, hU, hxU, hgU⟩ := exists_open_contDiffOn_of_contDiffAt hgx
  obtain ⟨r, hr_pos, hball_r⟩ := Metric.isOpen_iff.mp hU x hxU
  set ρ : ℝ := r / 2; have hρ_pos : 0 < ρ := half_pos hr_pos
  have hcl_sub : closedBall x ρ ⊆ U :=
    (closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hball_r
  obtain ⟨Lg₀, hLg₀⟩ := (isCompact_closedBall x ρ).bddAbove_image
    ((hgU.continuousOn_fderiv_of_isOpen hU (by norm_num)).norm.mono hcl_sub)
  obtain ⟨Lh₀, hLh₀⟩ := (isCompact_closedBall x ρ).bddAbove_image
    ((hh.continuous_fderiv (by norm_num)).norm.continuousOn)
  obtain ⟨Mh₀, hMh₀⟩ := hhc.exists_bound_of_continuous hh.continuous
  set Lg : ℝ := max Lg₀ 0; set Lh : ℝ := max Lh₀ 0; set Mh : ℝ := max Mh₀ 0
  have hmeas : AEStronglyMeasurable (conicalCarreIntegrand a s g h x) volume :=
    ((((aestronglyMeasurable_comp_add_left hg.aestronglyMeasurable x).sub
      (aestronglyMeasurable_const (b := g x))).mul
      (((hh.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable :
          AEStronglyMeasurable (fun z : E ↦ h (x + z) - h x) volume)).mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable |>.mul ha.aestronglyMeasurable).congr
      (.of_forall fun z ↦ by dsimp only [α]; simp [conicalCarreIntegrand_def, div_eq_mul_inv])
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) ρ)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_norm_rpow_two_sub_ball (E := E) (ρ := ρ) hs₁).const_mul
      (Lg * Lh * D)).mono' hmeas.restrict ?_
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
      ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hxz : x + z ∈ closedBall x ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_ball_zero_iff.mp hz).le
    have hmg : |g (x + z) - g x| ≤ Lg * ‖z‖ := by
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using
        (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ (hgU.differentiableOn (by norm_num)).differentiableAt
            (hU.mem_nhds (hcl_sub hy)))
          (fun y hy ↦ (hLg₀ (mem_image_of_mem _ hy)).trans (le_max_left Lg₀ 0))
          (mem_closedBall_self hρ_pos.le) hxz
    have hmh : |h (x + z) - h x| ≤ Lh * ‖z‖ := by
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using
        (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ (hh.differentiable (by norm_num)).differentiableAt)
          (fun y hy ↦ (hLh₀ (mem_image_of_mem _ hy)).trans (le_max_left Lh₀ 0))
          (mem_closedBall_self hρ_pos.le) hxz
    rw [conicalCarreIntegrand_def, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hz_pos α), abs_of_nonneg (ha.nonneg_unit hz_ne)]
    calc |g (x + z) - g x| * |h (x + z) - h x| / ‖z‖ ^ α * a (‖z‖⁻¹ • z)
        ≤ (Lg * ‖z‖) * (Lh * ‖z‖) / ‖z‖ ^ α * D := mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul hmg hmh (abs_nonneg _) (mul_nonneg (le_max_right Lg₀ 0) (norm_nonneg z)))
            (Real.rpow_nonneg (norm_nonneg z) α))
          (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
          (div_nonneg (mul_nonneg (mul_nonneg (le_max_right Lg₀ 0) (norm_nonneg z))
            (mul_nonneg (le_max_right Lh₀ 0) (norm_nonneg z)))
            (Real.rpow_nonneg (norm_nonneg z) α))
      _ = Lg * Lh * D * (‖z‖ ^ (2 : ℝ) / ‖z‖ ^ α) := by rw [Real.rpow_two]; ring
      _ = Lg * Lh * D * ‖z‖ ^ (2 - α) := by rw [← Real.rpow_sub hz_pos]
  · refine (((integrableOn_add_mul_kernel_compl hs₀ hρ_pos ha hg.abs x).add
      ((integrableOn_norm_rpow_neg_compl_ball (E := E) hs₀ hρ_pos).const_mul
        (|g x| * D))).const_mul (2 * Mh)).mono' hmeas.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ ?_))
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    have hz_pos : 0 < ‖z‖ := hρ_pos.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have ha_nn : 0 ≤ a (‖z‖⁻¹ • z) := ha.nonneg_unit hz_ne
    have hdiff_h : |h (x + z) - h x| ≤ 2 * Mh := by
      linarith [abs_sub (h (x + z)) (h x),
        (Real.norm_eq_abs (h (x + z)) ▸ hMh₀ (x + z)).trans (le_max_left Mh₀ 0),
        (Real.norm_eq_abs (h x) ▸ hMh₀ x).trans (le_max_left Mh₀ 0)]
    have hdiff_g : |g (x + z) - g x| ≤ |g (x + z)| + |g x| := abs_sub (g (x + z)) (g x)
    rw [conicalCarreIntegrand_def, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hz_pos α), abs_of_nonneg ha_nn]
    calc |g (x + z) - g x| * |h (x + z) - h x| / ‖z‖ ^ α * a (‖z‖⁻¹ • z)
        ≤ (|g (x + z)| + |g x|) * (2 * Mh) / ‖z‖ ^ α * a (‖z‖⁻¹ • z) := by gcongr
      _ = 2 * Mh * (|g (x + z)| * ((‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)) +
            |g x| * a (‖z‖⁻¹ • z) * (‖z‖ ^ α)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ 2 * Mh * (|g (x + z)| * ((‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)) +
            |g x| * D * ‖z‖ ^ (-α)) := by
          rw [Real.rpow_neg hz_pos.le]; gcongr; exact ha.le_upper_unit hz_ne

/-- Pointwise Leibniz rule for `g ∈ L_s(E)` (`C²` at `x`) and compactly supported `h ∈ C_c²(E)`. -/
theorem conicalOp_mul_of_hasCompactSupport [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {g h : E → ℝ} (hg : MemWeightedLs s g) {x : E} (hgx : ContDiffAt ℝ 2 g x)
    (hh : ContDiff ℝ 2 h) (hhc : HasCompactSupport h) :
    conicalOp a s (fun y ↦ g y * h y) x =
      g x * conicalOp a s h x + h x * conicalOp a s g x + 2 * conicalCarre a s g h x := by
  obtain ⟨Mh, hMh⟩ := hhc.exists_bound_of_continuous hh.continuous
  exact conicalOp_mul_eq_of_integrable (fun _ hθ ↦ ha.even_of_norm_eq_one hθ)
    (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hg hgx)
    (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha
      (MemWeightedLs.of_bounded hs₀ hh.continuous.aestronglyMeasurable
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hMh y)) (hh.contDiffAt (x := x)))
    (integrable_conicalCarreIntegrand_of_hasCompactSupport hs₀ hs₁ ha hg hgx hh hhc)

/-! ### Part (v): Global symmetric integration by parts against `C_c²(E)` -/

/-- Global symmetric integration by parts for `L_a^s`: for `φ ∈ C_c²(E)` and `u ∈ L_s(E)` which is
`C²` on an open neighborhood `U` of `tsupport φ`, both `φ * L_a^s u` and `u * L_a^s φ` are
integrable on `E`, and `∫ x, φ x * L_a^s u x = ∫ x, u x * L_a^s φ x`. -/
theorem integral_mul_conicalOp_eq [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {u φ : E → ℝ} (hu : MemWeightedLs s u) {U : Set E} (hU : IsOpen U)
    (huU : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ U) :
    Integrable (fun x : E ↦ φ x * conicalOp a s u x) volume ∧
      Integrable (fun x : E ↦ u x * conicalOp a s φ x) volume ∧
      ∫ x : E, φ x * conicalOp a s u x = ∫ x : E, u x * conicalOp a s φ x := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  let F₁ : E × E → ℝ := fun p ↦ φ p.1 * conicalOpIntegrand a s u p.1 p.2
  let F₂ : E × E → ℝ := fun p ↦ u p.1 * conicalOpIntegrand a s φ p.1 p.2
  have hden_m : AEStronglyMeasurable (fun p : E × E ↦ (‖p.2‖ ^ α)⁻¹)
      ((volume : Measure E).prod volume) :=
    ((measurable_norm.comp measurable_snd).pow_const α).inv.aestronglyMeasurable
  have ha_m : AEStronglyMeasurable (fun p : E × E ↦ a (‖p.2‖⁻¹ • p.2))
      ((volume : Measure E).prod volume) :=
    ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hu_fst : AEStronglyMeasurable (fun p : E × E ↦ u p.1) ((volume : Measure E).prod volume) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hF₁_meas : AEStronglyMeasurable F₁ ((volume : Measure E).prod volume) :=
    ((hφ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      ((((hu.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_add _ _)).add
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub _ _))).sub
        (hu_fst.const_mul 2)).mul hden_m |>.mul ha_m)).congr
      (.of_forall fun p ↦ by dsimp only [F₁, α]; simp [conicalOpIntegrand_def, div_eq_mul_inv])
  have hF₂_meas : AEStronglyMeasurable F₂ ((volume : Measure E).prod volume) :=
    (hu_fst.mul (((by fun_prop : Continuous fun p : E × E ↦
        φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1).aestronglyMeasurable.mul hden_m).mul ha_m)).congr
      (.of_forall fun p ↦ by dsimp only [F₂, α]; simp [conicalOpIntegrand_def, div_eq_mul_inv])
  obtain ⟨Mφ₀, hMφ₀⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hF₂_int : Integrable F₂ ((volume : Measure E).prod volume) := by
    obtain ⟨C, hC_pos, hbd⟩ :=
      exists_bound_integral_abs_conicalOpIntegrand_of_hasCompactSupport hs₀ hs₁ ha hφ hφc
    have hφ_W : MemWeightedLs s φ := MemWeightedLs.of_bounded hs₀ hφ.continuous.aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hMφ₀ y)
    refine ⟨hF₂_meas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF₂_meas.eNorm]
    have hw_int : Integrable (fun x : E ↦ C * (|u x| / (1 + ‖x‖ ^ α))) volume :=
      (hu.integrable_weighted.norm.const_mul C).congr (.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x α)])
    have hle2 : ∀ x : E, (∫⁻ z : E, ‖F₂ (x, z)‖ₑ) ≤
        ENNReal.ofReal (C * (|u x| / (1 + ‖x‖ ^ α))) := fun x ↦ by
      have hx := (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hφ_W
        (hφ.contDiffAt (x := x))).abs
      rw [lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul],
        ← ofReal_integral_eq_lintegral_ofReal (hx.const_mul |u x|)
          (.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)).trans_eq (by ring))
    calc (∫⁻ x : E, ∫⁻ z : E, ‖F₂ (x, z)‖ₑ)
        ≤ ∫⁻ x : E, ENNReal.ofReal (C * (|u x| / (1 + ‖x‖ ^ α))) := lintegral_mono hle2
      _ = ENNReal.ofReal (∫ x : E, C * (|u x| / (1 + ‖x‖ ^ α))) :=
          (ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall fun x ↦ mul_nonneg hC_pos.le
            (div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow x α).le))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hF₁_int : Integrable F₁ ((volume : Measure E).prod volume) := by
    obtain ⟨B, _, hbound_x⟩ :=
      exists_uniform_bound_integral_abs_conicalOpIntegrand_on_compact hs₀ hs₁ ha hu hU huU hφc hsupp
    refine ⟨hF₁_meas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF₁_meas.eNorm]
    calc (∫⁻ x : E, ∫⁻ z : E, ‖F₁ (x, z)‖ₑ)
        ≤ ∫⁻ x : E, (tsupport φ).indicator (fun _ : E ↦ ENNReal.ofReal (max Mφ₀ 0 * B)) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ tsupport φ
            · rw [indicator_of_mem hx]
              have hint_x := (integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hu
                (huU.contDiffAt (hU.mem_nhds (hsupp hx)))).abs
              rw [lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul],
                ← ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul |φ x|)
                  (.of_forall fun _ ↦ by positivity), integral_const_mul]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul
                ((Real.norm_eq_abs (φ x) ▸ hMφ₀ x).trans (le_max_left Mφ₀ 0)) (hbound_x x hx)
                (integral_nonneg fun _ ↦ abs_nonneg _) (le_max_right Mφ₀ 0))
            · rw [indicator_of_notMem hx]; simp [F₁, image_eq_zero_of_notMem_tsupport hx]
      _ = ENNReal.ofReal (max Mφ₀ 0 * B) * volume (tsupport φ) :=
          lintegral_indicator_const hφc.isClosed.measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφc.measure_lt_top
  refine ⟨(hF₁_int.integral_prod_left.const_mul (1 / 2 : ℝ)).congr (.of_forall fun x ↦ by
      dsimp only [F₁]; rw [conicalOp_def, integral_const_mul]; ring),
    (hF₂_int.integral_prod_left.const_mul (1 / 2 : ℝ)).congr (.of_forall fun x ↦ by
      dsimp only [F₂]; rw [conicalOp_def, integral_const_mul]; ring), ?_⟩
  rw [show ∫ x : E, φ x * conicalOp a s u x = (1 / 2 : ℝ) * ∫ z : E, ∫ x : E, F₁ (x, z) by
      rw [← integral_integral_swap hF₁_int, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [F₁]; rw [conicalOp_def, integral_const_mul]; ring),
    show ∫ x : E, u x * conicalOp a s φ x = (1 / 2 : ℝ) * ∫ z : E, ∫ x : E, F₂ (x, z) by
      rw [← integral_integral_swap hF₂_int, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [F₂]; rw [conicalOp_def, integral_const_mul]; ring)]
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [F₁, F₂]
  simp_rw [show ∀ x : E, φ x * conicalOpIntegrand a s u x z =
      (φ x * (u (x + z) + u (x - z) - 2 * u x)) * ((‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)) from fun x ↦ by
        rw [conicalOpIntegrand_def, div_eq_mul_inv]; ring,
    show ∀ x : E, u x * conicalOpIntegrand a s φ x z =
      (u x * (φ (x + z) + φ (x - z) - 2 * φ x)) * ((‖z‖ ^ α)⁻¹ * a (‖z‖⁻¹ • z)) from fun x ↦ by
        rw [conicalOpIntegrand_def, div_eq_mul_inv]; ring, integral_mul_const]; congr 1
  have hφ_u_int : ∀ w : E, Integrable (fun x : E ↦ φ x * u (x + w)) volume := fun w ↦ by
    have hK_w : IsCompact ((fun x : E ↦ x + w) '' tsupport φ) :=
      hφc.image (continuous_id.add continuous_const)
    have hu_tr := ((integrable_indicator_iff hK_w.isClosed.measurableSet).mpr
      ((hu.locallyIntegrable hs₀).integrableOn_isCompact hK_w)).comp_add_right w
    refine (hu_tr.norm.const_mul (max Mφ₀ 0)).mono' (hφ.continuous.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume w)))
      (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem (mem_image_of_mem _ hx), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs (φ x) ▸ hMφ₀ x).trans (le_max_left Mφ₀ 0))
        (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right Mφ₀ 0) (norm_nonneg _)
  have hi1 := hφ_u_int z
  have hi2 : Integrable (fun x : E ↦ φ x * u (x - z)) volume := by
    simpa [sub_eq_add_neg] using hφ_u_int (-z)
  have hi3 : Integrable (fun x : E ↦ 2 * (φ x * u x)) volume := by
    simpa [add_zero] using (hφ_u_int 0).const_mul 2
  have hj1 : Integrable (fun x : E ↦ u x * φ (x + z)) volume :=
    (hi2.comp_add_right z).congr (.of_forall fun x ↦ by simp [add_sub_cancel_right, mul_comm])
  have hj2 : Integrable (fun x : E ↦ u x * φ (x - z)) volume :=
    (hi1.comp_sub_right z).congr (.of_forall fun x ↦ by simp [sub_add_cancel, mul_comm])
  have hj3 : Integrable (fun x : E ↦ 2 * (u x * φ x)) volume :=
    hi3.congr (.of_forall fun x ↦ by ring)
  have hi12 : Integrable (fun x : E ↦ φ x * u (x + z) + φ x * u (x - z)) volume := hi1.add hi2
  have hj12 : Integrable (fun x : E ↦ u x * φ (x + z) + u x * φ (x - z)) volume := hj1.add hj2
  rw [show (fun x : E ↦ φ x * (u (x + z) + u (x - z) - 2 * u x)) =
      fun x : E ↦ (φ x * u (x + z) + φ x * u (x - z)) - 2 * (φ x * u x) by ext x; ring,
    show (fun x : E ↦ u x * (φ (x + z) + φ (x - z) - 2 * φ x)) =
      fun x : E ↦ (u x * φ (x + z) + u x * φ (x - z)) - 2 * (u x * φ x) by ext x; ring,
    integral_sub hi12 hi3, integral_add hi1 hi2, integral_sub hj12 hj3, integral_add hj1 hj2,
    show (∫ x : E, φ x * u (x + z)) = ∫ x : E, u x * φ (x - z) by
      rw [← integral_sub_right_eq_self (fun y : E ↦ φ y * u (y + z)) z]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sub_add_cancel, mul_comm]),
    show (∫ x : E, φ x * u (x - z)) = ∫ x : E, u x * φ (x + z) by
      rw [← integral_add_right_eq_self (fun y : E ↦ φ y * u (y - z)) z]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [add_sub_cancel_right, mul_comm]),
    show (∫ x : E, 2 * (φ x * u x)) = ∫ x : E, 2 * (u x * φ x) from
      integral_congr_ae (.of_forall fun x ↦ by ring)]; ring

/-! ### Part (vi): Conical vanishing at a global zero minimum -/

/-- Conical vanishing at a global zero minimum: if `u ≥ 0` everywhere, `u x = 0`, the
second-difference integrand of `L_a^s u x` is integrable, and `L_a^s u x ≤ 0`, then
`L_a^s u x = 0` and `u y = 0` for Lebesgue almost every `y ∈ twoFoldCone x ν₀ τ₀`. -/
theorem conicalOp_eq_zero_and_ae_eq_zero_twoFoldCone_of_nonpos [Nontrivial E] {a : E → ℝ}
    {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ} (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {u : E → ℝ} (hu_nn : ∀ y : E, 0 ≤ u y) {x : E} (hux : u x = 0)
    (hint : Integrable (conicalOpIntegrand a s u x) volume)
    (hle : conicalOp a s u x ≤ 0) :
    conicalOp a s u x = 0 ∧
      ∀ᵐ y : E ∂volume, y ∈ EuclideanGeometry.twoFoldCone x ν₀ τ₀ → u y = 0 := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hnn_ae : 0 ≤ᵐ[volume] conicalOpIntegrand a s u x := by
    filter_upwards [ae_ne_zero (E := E)] with z hz_ne
    rw [conicalOpIntegrand_def, hux, mul_zero, sub_zero]
    exact mul_nonneg (div_nonneg (add_nonneg (hu_nn (x + z)) (hu_nn (x - z)))
      (Real.rpow_nonneg (norm_nonneg z) α)) (ha.nonneg_unit hz_ne)
  have hzero : conicalOp a s u x = 0 := le_antisymm hle
    (by rw [conicalOp_def]; exact mul_nonneg (by norm_num) (integral_nonneg_of_ae hnn_ae))
  refine ⟨hzero, ?_⟩
  have hae_z : ∀ᵐ z : E ∂volume, z ∈ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ → u (x + z) = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn_ae hint).mp
      (by rw [conicalOp_def] at hzero; linarith), ae_ne_zero (E := E)] with z hz0 hz_ne hcone
    have hpow : 0 < ‖z‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) α
    have ha_pos : 0 < a (‖z‖⁻¹ • z) :=
      ha.d_pos.trans_le (ha.lower_of_mem_twoFoldCone_zero hz_ne hcone)
    rw [Pi.zero_apply, conicalOpIntegrand_def, hux, mul_zero, sub_zero] at hz0
    have hsum0 : u (x + z) + u (x - z) = 0 :=
      (div_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_right ha_pos.ne')).resolve_right hpow.ne'
    linarith [hu_nn (x + z), hu_nn (x - z)]
  filter_upwards [(measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving
    |>.tendsto_ae.eventually hae_z] with y hy hcone
  simpa [add_sub_cancel] using hy (EuclideanGeometry.sub_mem_twoFoldCone_zero_iff.mpr hcone)

/-! ### Part (vii): Counterexample showing necessity of individual integrability in Leibniz rule -/

/-- Counterexample on `ℝ` (`n = 1`, `a ≡ 1`): for every `s ∈ (0, 1)`, there exist smooth functions
`g, h : ℝ → ℝ` with disjoint supports (`g * h ≡ 0`) and `g 0 = h 0 = 0` such that
`conicalOpIntegrand (fun _ ↦ 1) s (g * h) 0` and `conicalCarreIntegrand (fun _ ↦ 1) s g h 0`
both vanish identically (hence are integrable), yet `conicalOpIntegrand (fun _ ↦ 1) s g 0` is not
integrable on `ℝ`. -/
theorem exists_contDiff_disjoint_support_not_integrable_conicalOpIntegrand {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ g h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ t : ℝ, g t * h t = 0) ∧ g 0 = 0 ∧ h 0 = 0 ∧
      Integrable (conicalOpIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s (fun t ↦ g t * h t) 0) volume ∧
      Integrable (conicalCarreIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s g h 0) volume ∧
      ¬ Integrable (conicalOpIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s g 0) volume := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t * Real.smoothTransition (t - 1)
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.smoothTransition (-t - 1)
  have hmul : ∀ t : ℝ, g t * h t = 0 := fun t ↦ by
    dsimp only [g, h]; rcases le_or_gt t 1 with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]; ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0)]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h]
  refine ⟨g, h, Real.contDiff_exp.mul (Real.smoothTransition.contDiff.comp (by fun_prop)),
    (Real.contDiff_exp.comp contDiff_neg).mul
      (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)),
    hmul, hg0, hh0,
    (by rw [show conicalOpIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s (fun t ↦ g t * h t) 0 = 0 by
      ext z; simp [conicalOpIntegrand_def, hmul]]; exact integrable_zero _ _ _),
    (by rw [show conicalCarreIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s g h 0 = 0 by
      ext z; simp [conicalCarreIntegrand_def, hg0, hh0, hmul]]; exact integrable_zero _ _ _),
    fun hint_g ↦ ?_⟩
  have hge_const : IntegrableOn (fun _ : ℝ ↦ (1 / 6 : ℝ)) (Ici (2 : ℝ)) volume := by
    refine hint_g.integrableOn.mono' aestronglyMeasurable_const.restrict
      ((ae_restrict_iff' measurableSet_Ici).mpr (.of_forall fun z hz ↦ ?_))
    rw [mem_Ici] at hz; have hz_pos : 0 < z := by linarith
    have hgz : g z = Real.exp z := by
      simp [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z - 1)]
    have hgneg : g (-z) = 0 := by
      simp [g, Real.smoothTransition.zero_of_nonpos (by linarith : -z - 1 ≤ 0)]
    have hpow : z ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ≤ z ^ (3 : ℕ) := by
      rw [Module.finrank_self, Nat.cast_one, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ z) (by push_cast; linarith)
    have hexp : z ^ (3 : ℕ) / 6 ≤ Real.exp z := by
      have := Real.pow_div_factorial_le_exp z hz_pos.le 3
      norm_num [Nat.factorial] at this; exact this
    rw [show conicalOpIntegrand (fun _ : ℝ ↦ (1 : ℝ)) s g 0 z =
        Real.exp z / z ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) by
        rw [conicalOpIntegrand_def, zero_add, zero_sub, hgz, hgneg, hg0, add_zero, mul_zero,
          sub_zero, mul_one, Real.norm_of_nonneg hz_pos.le],
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
      le_div_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
    calc (1 / 6 : ℝ) * z ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s)
        ≤ (1 / 6 : ℝ) * z ^ (3 : ℕ) := by gcongr
      _ = z ^ (3 : ℕ) / 6 := by ring
      _ ≤ Real.exp z := hexp
  exact (((integrableOn_const_iff (C := (1 / 6 : ℝ))).mp hge_const).resolve_left
    (by norm_num)).ne Real.volume_Ici
end OperatorCalculus
end PaperLib.ConicalNonlocal
