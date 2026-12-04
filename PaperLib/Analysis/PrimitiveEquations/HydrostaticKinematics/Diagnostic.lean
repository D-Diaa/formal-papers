module

public import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Defs
public import PaperLib.Analysis.PrimitiveEquations.VerticalSplitting

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Integral

/-!
# Diagnostic Vertical Velocity, Hydrostatic ODE, and Slab Regularity Helpers

This module establishes the diagnostic continuity, Leibniz commutation, baroclinic invariance,
hydrostatic vertical ODE characterization, and cylindrical slab regularity and Fubini infrastructure
for the three-dimensional primitive equations on $\Omega_h \times [a, b]$:

* recovery of full three-dimensional incompressibility $\mathrm{div}_h v + \partial_z W_a[v] = 0$
  both globally on $\mathbb{R}$ and in the interior $(a, b)$;
* Leibniz differentiation of the fiberwise barotropic projection $\mathcal{P}_{\mathrm{bt}}^{[a, b]}
  v$ and commutation with horizontal divergence, equivalence of the rigid-lid condition
  $W_a[v](x, b) = 0$ with barotropic solenoidality
  $\mathrm{div}_h(\mathcal{P}_{\mathrm{bt}}^{[a, b]} v)(x) = 0$, and invariance of $W_a[v]$ under
  projecting onto the baroclinic mode;
* vertical ODE characterization of hydrostatic pressure $P_b[p_s, \rho]$ and its horizontal
  gradient formula;
* joint continuity of horizontal and vertical derivatives and $W_a[v]$, together with Fubini swap
  and vertical-slice integrability on cylindrical slabs.

## Main declarations

* `TauCeti.PDE.hasDerivAt_diagnosticVertVel`,
  `TauCeti.PDE.pointwiseDiv_add_deriv_diagnosticVertVel_eq_zero`,
  `TauCeti.PDE.hasDerivAt_diagnosticVertVel_of_continuousOn`,
  `TauCeti.PDE.pointwiseDiv_add_deriv_diagnosticVertVel_eq_zero_of_mem_Ioo`: global and interior
  three-dimensional diagnostic incompressibility.
* `TauCeti.PDE.differentiableOn_barotropicField`, `TauCeti.PDE.fderiv_barotropicField_eq`,
  `TauCeti.PDE.pointwiseDiv_barotropicField_eq_barotropicMean`,
  `TauCeti.PDE.pointwiseDiv_barotropicField_eq_neg_inv_mul_diagnosticVertVel`,
  `TauCeti.PDE.diagnosticVertVel_top_eq_zero_iff_pointwiseDiv_barotropicField_eq_zero`,
  `TauCeti.PDE.diagnosticVertVel_eq_zero_of_isBarotropicOn`,
  `TauCeti.PDE.diagnosticVertVel_eq_baroclinicField`,
  `TauCeti.PDE.diagnosticVertVel_eq_intervalIntegral_baroclinicField_top`: Leibniz divergence
  commutation, rigid-lid barotropic solenoidality equivalence, and baroclinic invariance of
  $W_a[v]$.
* `TauCeti.PDE.hasDerivAt_hydrostaticPressure`,
  `TauCeti.PDE.eq_hydrostaticPressure_iff_hasDerivAt`, `TauCeti.PDE.eq_hydrostaticPressure_iff`,
  `TauCeti.PDE.gradient_hydrostaticPressure_eq`: vertical ODE characterizations and horizontal
  gradient formula for hydrostatic pressure.
* `TauCeti.PDE.continuous_fderiv_horiz`, `TauCeti.PDE.continuous_deriv_vert`,
  `TauCeti.PDE.setIntegral_swap_slab`, `TauCeti.PDE.integrableOn_slab_vert`,
  `TauCeti.PDE.continuous_diagnosticVertVel_uncurry`: joint continuity of horizontal and vertical
  derivatives and $W_a[v]$, plus Fubini swap and vertical-slice integrability on cylindrical slabs.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace _root_.MeasureTheory Set
open scoped Gradient Interval Topology

/-! ### Diagnostic continuity, Leibniz commutation, rigid-lid solenoidality, and baroclinic mode -/

section DiagnosticVelocity

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]

/-- If $\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $\mathbb{R}$, then
$z \mapsto W_a[v](x, z)$ has vertical derivative $-\mathrm{div}_h(v(\cdot, z))(x)$ at every
$z \in \mathbb{R}$. -/
theorem hasDerivAt_diagnosticVertVel {a : ℝ} {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hcont : Continuous fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (z : ℝ) :
    HasDerivAt (diagnosticVertVel a v x) (-pointwiseDiv (fun y ↦ v y z) x) z := by
  have hd : HasDerivAt (fun u ↦ ∫ ζ in a..u, pointwiseDiv (fun y ↦ v y ζ) x)
      (pointwiseDiv (fun y ↦ v y z) x) z :=
    (hcont.integral_hasStrictDerivAt a z).hasDerivAt
  exact hd.fun_neg

/-- Three-dimensional diagnostic incompressibility on $\mathbb{R}$: if
$\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $\mathbb{R}$, then
$\mathrm{div}_h(v(\cdot, z))(x) + \partial_z(W_a[v](x, \cdot))(z) = 0$ for all $z \in \mathbb{R}$.
-/
theorem pointwiseDiv_add_deriv_diagnosticVertVel_eq_zero {a : ℝ} {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hcont : Continuous fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (z : ℝ) :
    pointwiseDiv (fun y ↦ v y z) x + deriv (diagnosticVertVel a v x) z = 0 := by
  rw [(hasDerivAt_diagnosticVertVel hcont z).deriv, add_neg_cancel]

/-- Interior vertical differentiability of $W_a[v]$: if
$\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $[a, b]$, then
$z \mapsto W_a[v](x, z)$ has derivative $-\mathrm{div}_h(v(\cdot, z))(x)$ at every interior depth
$z \in (a, b)$. -/
theorem hasDerivAt_diagnosticVertVel_of_continuousOn {a b : ℝ} {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hcont : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b))
    {z : ℝ} (hz : z ∈ Ioo a b) :
    HasDerivAt (diagnosticVertVel a v x) (-pointwiseDiv (fun y ↦ v y z) x) z := by
  have hmem : Icc a b ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  have hu : uIcc a z ⊆ Icc a b := uIcc_of_le hz.1.le ▸ Icc_subset_Icc_right hz.2.le
  have hint : IntervalIntegrable (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) volume a z :=
    (hcont.mono hu).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (𝓝 z) volume :=
    (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz
  have hc_at : ContinuousAt (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) z :=
    hcont.continuousAt hmem
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hc_at).hasDerivAt.fun_neg

/-- Interior three-dimensional diagnostic incompressibility on $(a, b)$: if
$\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $[a, b]$, then
$\mathrm{div}_h(v(\cdot, z))(x) + \partial_z(W_a[v](x, \cdot))(z) = 0$ for every $z \in (a, b)$. -/
theorem pointwiseDiv_add_deriv_diagnosticVertVel_eq_zero_of_mem_Ioo {a b : ℝ} {v : Eₕ → ℝ → Eₕ}
    {x : Eₕ} (hcont : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b))
    {z : ℝ} (hz : z ∈ Ioo a b) :
    pointwiseDiv (fun y ↦ v y z) x + deriv (diagnosticVertVel a v x) z = 0 := by
  rw [(hasDerivAt_diagnosticVertVel_of_continuousOn hcont hz).deriv, add_neg_cancel]

private lemma hasFDerivAt_barotropicField {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) :
    HasFDerivAt (barotropicField a b v)
      (barotropicMean a b fun ζ ↦ fderiv ℝ (fun y ↦ v y ζ) x) x := by
  have hnhds : Ωₕ ∈ 𝓝 x := hΩ.mem_nhds hx
  have hvol : (volume : Measure ℝ) (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv hnhds isCompact_Icc measurableSet_Icc
    hvol Subset.rfl hcont hdiff hfderiv
  have hbar : barotropicField a b v = fun y ↦ (b - a)⁻¹ • ∫ ζ in Icc a b, v y ζ := by
    ext y
    rw [barotropicField_apply, barotropicMean_def, setAverage_eq, Real.volume_real_Icc_of_le hab.le]
  have hmean : barotropicMean a b (fun ζ ↦ fderiv ℝ (fun y ↦ v y ζ) x) =
      (b - a)⁻¹ • ∫ ζ in Icc a b, fderiv ℝ (fun y ↦ v y ζ) x := by
    rw [barotropicMean_def, setAverage_eq, Real.volume_real_Icc_of_le hab.le]
  rw [hbar, hmean]
  exact hd.const_smul (b - a)⁻¹

/-- Under joint continuity of $v$ and $D_h v$ on $\Omega_h \times [a, b]$ ($a < b$, $\Omega_h$
open), the fiberwise barotropic field $\mathcal{P}_{\mathrm{bt}}^{[a, b]} v$ is differentiable on
$\Omega_h$. -/
theorem differentiableOn_barotropicField {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b)) :
    DifferentiableOn ℝ (barotropicField a b v) Ωₕ := fun _ hx ↦
  (hasFDerivAt_barotropicField hab hΩ hcont hdiff hfderiv
    hx).differentiableAt.differentiableWithinAt

/-- Leibniz differentiation under the vertical barotropic average: at every $x \in \Omega_h$, the
Fréchet derivative of $\mathcal{P}_{\mathrm{bt}}^{[a, b]} v$ equals the barotropic mean of the
slice Fréchet derivatives $\zeta \mapsto D_h(v(\cdot, \zeta))(x)$. -/
theorem fderiv_barotropicField_eq {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) :
    fderiv ℝ (barotropicField a b v) x =
      barotropicMean a b (fun ζ ↦ fderiv ℝ (fun y ↦ v y ζ) x) :=
  (hasFDerivAt_barotropicField hab hΩ hcont hdiff hfderiv hx).fderiv

/-- If $v$ is purely barotropic on $[a, b]$ across an open domain $\Omega_h$ and its barotropic
horizontal divergence vanishes at $x \in \Omega_h$, then $W_a[v](x, z) = 0$ throughout
$z \in [a, b]$. -/
theorem diagnosticVertVel_eq_zero_of_isBarotropicOn {Ωₕ : Set Eₕ} {a b : ℝ}
    (hΩ : IsOpen Ωₕ) {v : Eₕ → ℝ → Eₕ}
    (hbt : ∀ y ∈ Ωₕ, IsBarotropicOn a b (v y))
    {x : Eₕ} (hx : x ∈ Ωₕ) (hdiv : pointwiseDiv (barotropicField a b v) x = 0)
    {z : ℝ} (hz : z ∈ Icc a b) :
    diagnosticVertVel a v x z = 0 := by
  have hu : uIcc a z ⊆ Icc a b := uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2
  have hdiv_slice : ∀ ζ ∈ uIcc a z, pointwiseDiv (fun y ↦ v y ζ) x = 0 := by
    intro ζ hζ
    have hev : (fun y ↦ v y ζ) =ᶠ[𝓝 x] barotropicField a b v :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by
        rw [barotropicField_apply]
        exact (isBarotropicOn_iff.mp (hbt y hy)) ζ (hu hζ)
    rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply, hdiv]
  rw [diagnosticVertVel_def, intervalIntegral.integral_congr hdiv_slice]
  simp

section FiniteDimDiagnostic

variable [FiniteDimensional ℝ Eₕ]

/-- Leibniz commutation of horizontal divergence with the barotropic projection on a
finite-dimensional real inner product space:
$\mathrm{div}_h(\mathcal{P}_{\mathrm{bt}}^{[a, b]} v)(x) =
\overline{\mathrm{div}_h(v(\cdot, \bullet))(x)}_{[a, b]}$. -/
theorem pointwiseDiv_barotropicField_eq_barotropicMean {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a < b)
    (hΩ : IsOpen Ωₕ) {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) :
    pointwiseDiv (barotropicField a b v) x =
      barotropicMean a b (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) := by
  have hf := fderiv_barotropicField_eq hab hΩ hcont hdiff hfderiv hx
  have hslice_cont : ContinuousOn (fun ζ ↦ fderiv ℝ (fun y ↦ v y ζ) x) (Icc a b) :=
    hfderiv.comp (continuousOn_const.prodMk continuousOn_id) fun ζ hζ ↦ ⟨hx, hζ⟩
  have htr := (TauCeti.traceCLM ℝ Eₕ).map_barotropicMean hab hslice_cont.integrableOn_Icc
  rw [pointwiseDiv_apply, hf]
  simpa only [TauCeti.traceCLM_apply, pointwiseDiv_apply] using htr

/-- Top diagnostic vertical velocity formula: at every $x \in \Omega_h$ ($a < b$),
$\mathrm{div}_h(\mathcal{P}_{\mathrm{bt}}^{[a, b]} v)(x) = -(b - a)^{-1}\,W_a[v](x, b)$. -/
theorem pointwiseDiv_barotropicField_eq_neg_inv_mul_diagnosticVertVel {Ωₕ : Set Eₕ} {a b : ℝ}
    (hab : a < b) (hΩ : IsOpen Ωₕ) {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) :
    pointwiseDiv (barotropicField a b v) x = -(b - a)⁻¹ * diagnosticVertVel a v x b := by
  rw [pointwiseDiv_barotropicField_eq_barotropicMean hab hΩ hcont hdiff hfderiv hx,
    barotropicMean_def, setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, diagnosticVertVel_def]
  ring

/-- Rigid-lid barotropic solenoidality equivalence: at every $x \in \Omega_h$ ($a < b$), the top
impermeability condition $W_a[v](x, b) = 0$ holds if and only if
$\mathrm{div}_h(\mathcal{P}_{\mathrm{bt}}^{[a, b]} v)(x) = 0$. -/
theorem diagnosticVertVel_top_eq_zero_iff_pointwiseDiv_barotropicField_eq_zero {Ωₕ : Set Eₕ}
    {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ) {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) :
    diagnosticVertVel a v x b = 0 ↔ pointwiseDiv (barotropicField a b v) x = 0 := by
  have hba : -(b - a)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (sub_pos.mpr hab).ne')
  rw [pointwiseDiv_barotropicField_eq_neg_inv_mul_diagnosticVertVel hab hΩ hcont hdiff hfderiv hx,
    mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hba⟩

/-- Under the rigid-lid condition $W_a[v](x, b) = 0$ at $x \in \Omega_h$, the diagnostic vertical
velocity of $v$ coincides with that of its baroclinic projection $\mathcal{P}_{\mathrm{bc}}^{[a, b]}
v$ throughout $z \in [a, b]$. -/
theorem diagnosticVertVel_eq_baroclinicField {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) (hlid : diagnosticVertVel a v x b = 0)
    {z : ℝ} (hz : z ∈ Icc a b) :
    diagnosticVertVel a v x z = diagnosticVertVel a (baroclinicField a b v) x z := by
  have hdiv_bt : pointwiseDiv (barotropicField a b v) x = 0 :=
    (diagnosticVertVel_top_eq_zero_iff_pointwiseDiv_barotropicField_eq_zero
      hab hΩ hcont hdiff hfderiv hx).mp hlid
  have hd_bt : DifferentiableAt ℝ (barotropicField a b v) x :=
    (differentiableOn_barotropicField hab hΩ hcont hdiff hfderiv x hx).differentiableAt
      (hΩ.mem_nhds hx)
  have hu : uIcc a z ⊆ Icc a b := uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2
  rw [diagnosticVertVel_def, diagnosticVertVel_def]
  congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  have hd_v : DifferentiableAt ℝ (fun y ↦ v y ζ) x :=
    (hdiff ζ (hu hζ) x hx).differentiableAt (hΩ.mem_nhds hx)
  have hsub : (fun y ↦ baroclinicField a b v y ζ) = fun y ↦ v y ζ - barotropicField a b v y := by
    ext y
    rw [baroclinicField_apply, baroclinicPart_apply, barotropicField_apply]
  rw [hsub]
  symm
  rw [pointwiseDiv_apply, fderiv_fun_sub hd_v hd_bt, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ← pointwiseDiv_apply, ← pointwiseDiv_apply, hdiv_bt, sub_zero]

/-- Upper-tail baroclinic representation under the rigid-lid condition $W_a[v](x, b) = 0$: for all
$z \in [a, b]$, $W_a[v](x, z) =
\int_z^b \mathrm{div}_h((\mathcal{P}_{\mathrm{bc}}^{[a, b]} v)(\cdot, \zeta))(x)\,d\zeta$. -/
theorem diagnosticVertVel_eq_intervalIntegral_baroclinicField_top {Ωₕ : Set Eₕ} {a b : ℝ}
    (hab : a < b) (hΩ : IsOpen Ωₕ) {v : Eₕ → ℝ → Eₕ}
    (hcont : ContinuousOn v.uncurry (Ωₕ ×ˢ Icc a b))
    (hdiff : ∀ ζ ∈ Icc a b, DifferentiableOn ℝ (fun y ↦ v y ζ) Ωₕ)
    (hfderiv : ContinuousOn (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) (Ωₕ ×ˢ Icc a b))
    {x : Eₕ} (hx : x ∈ Ωₕ) (hlid : diagnosticVertVel a v x b = 0)
    {z : ℝ} (hz : z ∈ Icc a b) :
    diagnosticVertVel a v x z =
      ∫ ζ in z..b, pointwiseDiv (fun y ↦ baroclinicField a b v y ζ) x := by
  have hbc_z := diagnosticVertVel_eq_baroclinicField hab hΩ hcont hdiff hfderiv hx hlid hz
  have hbc_b := diagnosticVertVel_eq_baroclinicField hab hΩ hcont hdiff hfderiv hx hlid
    ⟨hab.le, le_rfl⟩
  rw [hlid] at hbc_b
  have hslice_cont : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ baroclinicField a b v y ζ) x)
      (Icc a b) := by
    have hfd_cont : ContinuousOn (fun ζ ↦ fderiv ℝ (fun y ↦ v y ζ) x) (Icc a b) :=
      hfderiv.comp (continuousOn_const.prodMk continuousOn_id) fun ζ hζ ↦ ⟨hx, hζ⟩
    have hdiv_v_cont : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b) := by
      simpa only [Function.comp_def, TauCeti.traceCLM_apply, pointwiseDiv_apply] using
        (TauCeti.traceCLM ℝ Eₕ).continuous.comp_continuousOn hfd_cont
    have hd_bt : DifferentiableAt ℝ (barotropicField a b v) x :=
      (differentiableOn_barotropicField hab hΩ hcont hdiff hfderiv x hx).differentiableAt
        (hΩ.mem_nhds hx)
    refine (hdiv_v_cont.sub
      (continuousOn_const (c := pointwiseDiv (barotropicField a b v) x))).congr
      fun ζ hζ ↦ ?_
    have hd_v : DifferentiableAt ℝ (fun y ↦ v y ζ) x :=
      (hdiff ζ hζ x hx).differentiableAt (hΩ.mem_nhds hx)
    have hsub : (fun y ↦ baroclinicField a b v y ζ) = fun y ↦ v y ζ - barotropicField a b v y := by
      ext y
      rw [baroclinicField_apply, baroclinicPart_apply, barotropicField_apply]
    rw [hsub, pointwiseDiv_apply, fderiv_fun_sub hd_v hd_bt, ContinuousLinearMap.toLinearMap_sub,
      map_sub, ← pointwiseDiv_apply, ← pointwiseDiv_apply]
    rfl
  have hint1 : IntervalIntegrable (fun ζ ↦ pointwiseDiv (fun y ↦ baroclinicField a b v y ζ) x)
      volume a z :=
    (hslice_cont.mono (uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun ζ ↦ pointwiseDiv (fun y ↦ baroclinicField a b v y ζ) x)
      volume z b :=
    (hslice_cont.mono (uIcc_of_le hz.2 ▸ Icc_subset_Icc_left hz.1)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [hbc_z, diagnosticVertVel_def]
  rw [diagnosticVertVel_def] at hbc_b
  linarith

end FiniteDimDiagnostic

end DiagnosticVelocity

/-! ### Hydrostatic pressure ODE and slab continuity, Fubini, and gradient helpers -/

section HydrostaticODE

variable {M : Type*}

/-- Vertical hydrostatic balance: if $\zeta \mapsto \rho(x, \zeta)$ is continuous on $\mathbb{R}$,
then $z \mapsto P_b[p_s, \rho](x, z)$ has derivative $-\rho(x, z)$ at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_hydrostaticPressure {b : ℝ} {pₛ : M → ℝ} {ρ : M → ℝ → ℝ} {x : M}
    (hcont : Continuous (ρ x)) (z : ℝ) :
    HasDerivAt (hydrostaticPressure b pₛ ρ x) (-ρ x z) z := by
  have hd : HasDerivAt (fun u ↦ ∫ ζ in u..b, ρ x ζ) (-ρ x z) z :=
    (intervalIntegral.integral_hasStrictDerivAt_left (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).hasDerivAt
  have hsum := (hasDerivAt_const z (pₛ x)).fun_add hd
  rw [zero_add] at hsum
  exact hsum

/-- Vertical ODE characterization of hydrostatic pressure (`HasDerivAt` form): when
$\zeta \mapsto \rho(x, \zeta)$ is continuous on $\mathbb{R}$, a profile $q : \mathbb{R} \to
\mathbb{R}$ satisfies $q(b) = p_s(x)$ and $q'(z) = -\rho(x, z)$ everywhere if and only if
$q = P_b[p_s, \rho](x, \cdot)$. -/
theorem eq_hydrostaticPressure_iff_hasDerivAt {b : ℝ} {pₛ : M → ℝ} {ρ : M → ℝ → ℝ} {x : M}
    (hcont : Continuous (ρ x)) {q : ℝ → ℝ} :
    (q b = pₛ x ∧ ∀ z, HasDerivAt q (-ρ x z) z) ↔
      ∀ z, q z = hydrostaticPressure b pₛ ρ x z := by
  refine ⟨fun ⟨hqb, hqd⟩ z ↦ ?_, fun hq ↦ ?_⟩
  · have hsub_d : ∀ r, HasDerivAt (fun s ↦ q s - hydrostaticPressure b pₛ ρ x s) 0 r := fun r ↦ by
      simpa only [sub_self] using (hqd r).fun_sub (hasDerivAt_hydrostaticPressure hcont r)
    have hdiff : Differentiable ℝ (fun r ↦ q r - hydrostaticPressure b pₛ ρ x r) :=
      fun r ↦ (hsub_d r).differentiableAt
    have hzero : ∀ r, deriv (fun s ↦ q s - hydrostaticPressure b pₛ ρ x s) r = 0 :=
      fun r ↦ (hsub_d r).deriv
    have hconst := is_const_of_deriv_eq_zero hdiff hzero z b
    rw [hqb, hydrostaticPressure_self, sub_self, sub_eq_zero] at hconst
    exact hconst
  · refine ⟨by rw [hq b, hydrostaticPressure_self], fun z ↦ ?_⟩
    have hfun : q = hydrostaticPressure b pₛ ρ x := funext hq
    rw [hfun]
    exact hasDerivAt_hydrostaticPressure hcont z

/-- Vertical ODE characterization of hydrostatic pressure (`Differentiable` + `deriv` form). -/
theorem eq_hydrostaticPressure_iff {b : ℝ} {pₛ : M → ℝ} {ρ : M → ℝ → ℝ} {x : M}
    (hcont : Continuous (ρ x)) {q : ℝ → ℝ} :
    (Differentiable ℝ q ∧ q b = pₛ x ∧ ∀ z, deriv q z = -ρ x z) ↔
      ∀ z, q z = hydrostaticPressure b pₛ ρ x z := by
  rw [← eq_hydrostaticPressure_iff_hasDerivAt hcont]
  refine ⟨fun ⟨hd, hqb, hder⟩ ↦ ⟨hqb, fun z ↦ hder z ▸ (hd z).hasDerivAt⟩,
    fun ⟨hqb, hqd⟩ ↦ ⟨fun z ↦ (hqd z).differentiableAt, hqb, fun z ↦ (hqd z).deriv⟩⟩

end HydrostaticODE

section SlabContinuityAndGradient

/-- Joint continuity of the horizontal Fréchet derivative $(x, z) \mapsto D_x(g(\cdot, z))(x)$
for a $C^1$ slab field $g : E_h \to \mathbb{R} \to G$. -/
theorem continuous_fderiv_horiz {Eₕ G : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Eₕ → ℝ → G} (hg : ContDiff ℝ 1 g.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ g y p.2) p.1 := by
  have h := (hg.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 0)
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h.continuous

/-- Joint continuity of the vertical derivative $(x, z) \mapsto \partial_z(g(x, \cdot))(z)$
for a $C^1$ slab field $g : E_h \to \mathbb{R} \to G$. -/
theorem continuous_deriv_vert {Eₕ G : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Eₕ → ℝ → G} (hg : ContDiff ℝ 1 g.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ deriv (g p.1) p.2 := by
  let swapg : ℝ → Eₕ → G := fun z x ↦ g x z
  have hswap : ContDiff ℝ 1 swapg.uncurry :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have h := (hswap.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 0)
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact (h.continuous.comp (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const

/-- Fubini swap on a cylindrical slab $\Omega_h \times [a, b]$ for a jointly continuous real
integrand vanishing horizontally outside a compact subset $K \subseteq \Omega_h$. -/
theorem setIntegral_swap_slab {Eₕ : Type*} [NormedAddCommGroup Eₕ] [MeasurableSpace Eₕ]
    [OpensMeasurableSpace Eₕ] {μₕ : Measure Eₕ} [IsFiniteMeasureOnCompacts μₕ] [SFinite μₕ]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (H : Eₕ → ℝ → ℝ)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hH_cont : Continuous H.uncurry)
    (hH_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, H x z = 0) :
    ∫ x in Ωₕ, (∫ z in Icc a b, H x z) ∂μₕ =
      ∫ z in Icc a b, (∫ x in Ωₕ, H x z ∂μₕ) := by
  have h1 : ∀ x ∉ K, ∫ z in Icc a b, H x z = 0 := fun x hxK ↦
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ hH_supp x hxK z hz
  have h2 : ∀ z ∈ Icc a b, ∫ x in Ωₕ, H x z ∂μₕ = ∫ x in K, H x z ∂μₕ := fun z hz ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ hH_supp x (fun hxK ↦ hxΩ (hKΩ hxK)) z hz),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hxK ↦ hH_supp x hxK z hz)]
  have hlhs : ∫ x in Ωₕ, (∫ z in Icc a b, H x z) ∂μₕ = ∫ x in K, (∫ z in Icc a b, H x z) ∂μₕ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ h1 x (fun hxK ↦ hxΩ (hKΩ hxK))),
      setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  have hrhs : ∫ z in Icc a b, (∫ x in Ωₕ, H x z ∂μₕ) = ∫ z in Icc a b, (∫ x in K, H x z ∂μₕ) :=
    setIntegral_congr_fun measurableSet_Icc h2
  rw [hlhs, hrhs]
  have hint_prod : IntegrableOn H.uncurry (K ×ˢ Icc a b) (μₕ.prod volume) :=
    hH_cont.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  exact (setIntegral_prod H.uncurry hint_prod).symm.trans
    ((setIntegral_prod_swap K (Icc a b) H.uncurry).symm.trans
      (setIntegral_prod _ hint_prod.swap))

/-- Horizontal integrability on $\Omega_h$ of the vertical slab integral
$x \mapsto \int_{[a, b]} H(x, z)\,dz$ for a jointly continuous integrand vanishing horizontally
outside a compact set $K$. -/
theorem integrableOn_slab_vert {Eₕ : Type*} [NormedAddCommGroup Eₕ] [MeasurableSpace Eₕ]
    [OpensMeasurableSpace Eₕ] {μₕ : Measure Eₕ} [IsFiniteMeasureOnCompacts μₕ] [SFinite μₕ]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (H : Eₕ → ℝ → ℝ)
    (hK : IsCompact K)
    (hH_cont : Continuous H.uncurry)
    (hH_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, H x z = 0) :
    IntegrableOn (fun x ↦ ∫ z in Icc a b, H x z) Ωₕ μₕ := by
  have hint_prod : IntegrableOn H.uncurry (K ×ˢ Icc a b) (μₕ.prod volume) :=
    hH_cont.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have hint_K : IntegrableOn (fun x ↦ ∫ z in Icc a b, H x z) K μₕ := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    exact hint_prod.integral_prod_left
  have hsupp_x : Function.support (fun x ↦ ∫ z in Icc a b, H x z) ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ hH_supp x hxK z hz)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp_x).mp hint_K).integrableOn

section GradientHydrostatic

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [CompleteSpace Eₕ]

/-- Horizontal gradient of hydrostatic pressure under $C^1$ regularity of $p_s$ and $\rho$:
$\nabla_h(P_b[p_s, \rho](\cdot, z))(x) = \nabla_h p_s(x) + \int_z^b \nabla_h(\rho(\cdot, \zeta))(x)
\,d\zeta$. -/
theorem gradient_hydrostaticPressure_eq
    {b : ℝ} {pₛ : Eₕ → ℝ} {ρ : Eₕ → ℝ → ℝ}
    (hpₛ : ContDiff ℝ 1 pₛ) (hρ : ContDiff ℝ 1 ρ.uncurry) (x : Eₕ) (z : ℝ) :
    ∇ (fun y ↦ hydrostaticPressure b pₛ ρ y z) x =
      ∇ pₛ x + ∫ ζ in z..b, ∇ (fun y ↦ ρ y ζ) x := by
  have hd_int : HasFDerivAt (fun y ↦ ∫ ζ in z..b, ρ y ζ)
      (∫ ζ in z..b, fderiv ℝ (fun y ↦ ρ y ζ) x) x :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem hρ.contDiffOn
  have hd_ps : HasFDerivAt pₛ (fderiv ℝ pₛ x) x :=
    (hpₛ.differentiable one_ne_zero x).hasFDerivAt
  have hd_tot : HasFDerivAt (fun y ↦ hydrostaticPressure b pₛ ρ y z)
      (fderiv ℝ pₛ x + ∫ ζ in z..b, fderiv ℝ (fun y ↦ ρ y ζ) x) x :=
    hd_ps.fun_add hd_int
  rw [gradient, hd_tot.fderiv, map_add, ← gradient]
  congr 1
  exact ((toDual ℝ Eₕ).symm.toLinearIsometry.intervalIntegral_comp_comm
    (fun ζ ↦ fderiv ℝ (fun y ↦ ρ y ζ) x)).symm

end GradientHydrostatic

section FiniteDimHelpers

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]

private lemma continuous_pointwiseDiv_uncurry
    {v : Eₕ → ℝ → Eₕ} (hv : ContDiff ℝ 1 v.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1 := by
  simpa only [Function.comp_def, TauCeti.traceCLM_apply, pointwiseDiv_apply] using
    (TauCeti.traceCLM ℝ Eₕ).continuous.comp (continuous_fderiv_horiz hv)

/-- Joint continuity of the diagnostic vertical velocity $(x, z) \mapsto W_a[v](x, z)$ for a
$C^1$ horizontal velocity field $v : E_h \to \mathbb{R} \to E_h$ on a finite-dimensional horizontal
inner product space $E_h$. -/
theorem continuous_diagnosticVertVel_uncurry
    (a : ℝ) {v : Eₕ → ℝ → Eₕ} (hv : ContDiff ℝ 1 v.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ diagnosticVertVel a v p.1 p.2 := by
  let G : (Eₕ × ℝ) → ℝ → ℝ := fun p ζ ↦ pointwiseDiv (fun y ↦ v y ζ) p.1
  have hG : Continuous G.uncurry :=
    (continuous_pointwiseDiv_uncurry hv).comp (continuous_fst.fst.prodMk continuous_snd)
  have hprim : Continuous fun p : Eₕ × ℝ ↦ ∫ ζ in a..p.2, G p ζ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd
  exact continuous_neg.comp hprim

end FiniteDimHelpers

end SlabContinuityAndGradient

end TauCeti.PDE
