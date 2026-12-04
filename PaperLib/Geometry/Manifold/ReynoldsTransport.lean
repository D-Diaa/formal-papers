module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Eulerian
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Dynamic Reynolds Transport and Kelvin's Circulation Theorem on Manifolds

This module develops time-dependent exterior calculus along smooth isotopies on boundaryless
smooth manifolds `M` modelled on a real normed space `E` (with no finite-dimensionality or
Hausdorff requirement on `M`):

1. **Partial time derivative of time-dependent differential forms
   (`ExteriorCalculus.timeDerivForm`)**:
   pointwise time differentiation `∂_t α_t(x) = d/ds|_{s=t} α_s(x)` in `E [⋀^Fin k]→L[ℝ] F`,
   with algebraic linearity, Leibniz, and pullback rules.
2. **Time-dependent pullback differentiation (`ExteriorCalculus.hasDerivAt_mpullback_isotopy`)**:
   along a jointly `C²` isotopy `φ : ℝ → M ≃ M` with Eulerian velocity
   `X_t = TauCeti.eulerianField I φ t`, the dynamic Cartan/Reynolds identity
   `d/dt (φ_t^* α_t) = φ_t^* (∂_t α_t + L_{X_t} α_t)`.
3. **Dynamic Reynolds transport for line integrals
   (`ExteriorCalculus.hasDerivAt_pathIntegral_isotopy`)**:
   for a jointly `C²` `1`-form `α_t` and a `C¹` curve `γ₀`,
   `d/dt ∫_{φ_t ∘ γ₀} α_t = ∫_{φ_t ∘ γ₀} (∂_t α_t + L_{X_t} α_t)`.
4. **Abstract Kelvin circulation theorem
   (`ExteriorCalculus.hasDerivAt_kelvinCirculation_eq_zero`,
   `ExteriorCalculus.kelvinCirculation_const_of_exact`)**: whenever
   `∂_t α_t + L_{X_t} α_t = df_t` is exact, the circulation `∫_{φ_t ∘ γ₀} α_t` around any closed
   `C¹` loop `γ₀` is constant in time.
5. **Advected forms, material Leibniz rule, and quotient conservation law**:
   advected forms `φ_t^* μ_t = μ_0` satisfy `∂_t μ_t + L_{X_t} μ_t = 0`; material derivatives
   obey the Leibniz rule
   `(∂_t + L_{X_t})(g_t θ_t) = (∂_t g_t + X_t g_t) θ_t + g_t (∂_t + L_{X_t}) θ_t`
   and the corresponding quotient conservation law.
6. **Moving-frame isotopy decomposition (`ExteriorCalculus.movingFrame_eulerianField_eq`,
   `ExteriorCalculus.movingFrame_materialDeriv_mpullback`,
   `ExteriorCalculus.movingFrame_kelvinCirculation_const`)**:
   for `φ_t = O_t ∘ ψ_t`, velocity decomposition, intertwining of material derivatives with `O_t^*`,
   and moving-frame Kelvin circulation conservation.

## Main declarations

* `ExteriorCalculus.timeDerivForm`, `ExteriorCalculus.timeDerivForm_def`,
  `ExteriorCalculus.timeDerivForm_apply`, `ExteriorCalculus.timeDerivForm_of_hasDerivAt`.
* `ExteriorCalculus.hasDerivAt_mpullback_isotopy_at`,
  `ExteriorCalculus.hasDerivAt_mpullback_isotopy`.
* `ExteriorCalculus.hasDerivAt_pathIntegral_isotopy`.
* `ExteriorCalculus.hasDerivAt_kelvinCirculation_eq_zero`,
  `ExteriorCalculus.kelvinCirculation_const_of_exact`.
* `ExteriorCalculus.mlieDerivForm_fun_smul`,
  `ExteriorCalculus.timeDerivForm_add_mlieDerivForm_eq_zero_of_mpullback_eq`,
  `ExteriorCalculus.mpullback_eq_of_timeDerivForm_add_mlieDerivForm_eq_zero`,
  `ExteriorCalculus.timeDerivForm_add_mlieDerivForm_fun_smul`,
  `ExteriorCalculus.timeDerivForm_add_mlieDerivForm_fun_div_smul_apply`.
* `ExteriorCalculus.movingFrame_eulerianField_eq`,
  `ExteriorCalculus.movingFrame_materialDeriv_mpullback`,
  `ExteriorCalculus.movingFrame_kelvinCirculation_const`.
-/

public section

noncomputable section

open Bundle ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace ExteriorCalculus

/-! ### 1. Partial time derivative of time-dependent differential forms -/

section TimeDerivForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Partial time derivative `∂_t α_t` of a time-dependent rough differential form
`α : ℝ → RoughForm I M F k` at time `t : ℝ`, computed pointwise at each `x : M` in the normed
space `E [⋀^Fin k]→L[ℝ] F` (which identifies definitionally with
`TangentSpace I x [⋀^Fin k]→L[ℝ] F`). -/
def timeDerivForm (α : ℝ → RoughForm I M F k) (t : ℝ) : RoughForm I M F k :=
  fun x ↦ deriv (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t

/-- Defining formula for `ExteriorCalculus.timeDerivForm`. -/
theorem timeDerivForm_def (α : ℝ → RoughForm I M F k) (t : ℝ) :
    timeDerivForm α t = fun x ↦ deriv (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t := (rfl)

/-- Pointwise evaluation of `ExteriorCalculus.timeDerivForm`. -/
@[simp, grind =]
theorem timeDerivForm_apply (α : ℝ → RoughForm I M F k) (t : ℝ) (x : M) :
    timeDerivForm α t x = deriv (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t := (rfl)

/-- Identifying `ExteriorCalculus.timeDerivForm` at a point from a `HasDerivAt` witness. -/
theorem timeDerivForm_of_hasDerivAt_apply {α : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    {η' : TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (h : HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) η' t) :
    timeDerivForm α t x = η' := h.deriv

/-- Identifying `ExteriorCalculus.timeDerivForm` globally from pointwise `HasDerivAt` witnesses. -/
theorem timeDerivForm_of_hasDerivAt {α : ℝ → RoughForm I M F k} {t : ℝ}
    {η' : RoughForm I M F k}
    (h : ∀ x, HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) (η' x) t) :
    timeDerivForm α t = η' := funext fun x ↦ (h x).deriv

/-- Evaluating `ExteriorCalculus.timeDerivForm` on a fixed tuple of tangent vectors commutes with
differentiation when the time curve is differentiable at `t`. -/
theorem timeDerivForm_apply_apply {α : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    (hα : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t)
    (v : Fin k → TangentSpace I x) :
    timeDerivForm α t x v = deriv (fun s ↦ α s x v) t := by
  let ev : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] F := ContinuousAlternatingMap.apply ℝ E F v
  exact (ev.hasFDerivAt.comp_hasDerivAt t hα.hasDerivAt).deriv.symm

/-- The partial time derivative of the zero time-dependent form vanishes. -/
@[simp]
theorem timeDerivForm_zero (t : ℝ) :
    timeDerivForm (0 : ℝ → RoughForm I M F k) t = 0 :=
  funext fun _ ↦ deriv_const t (0 : E [⋀^Fin k]→L[ℝ] F)

/-- The partial time derivative of a time-independent form vanishes. -/
@[simp]
theorem timeDerivForm_const (η : RoughForm I M F k) (t : ℝ) :
    timeDerivForm (fun _ : ℝ ↦ η) t = 0 :=
  funext fun x ↦ deriv_const (F := E [⋀^Fin k]→L[ℝ] F) t (η x)

/-- Pointwise additivity of `ExteriorCalculus.timeDerivForm`. -/
theorem timeDerivForm_add_apply {α β : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    (hα : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t)
    (hβ : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ β s x) t) :
    timeDerivForm (α + β) t x = timeDerivForm α t x + timeDerivForm β t x := deriv_add hα hβ

/-- Additivity of `ExteriorCalculus.timeDerivForm`. -/
theorem timeDerivForm_add {α β : ℝ → RoughForm I M F k} {t : ℝ}
    (hα : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t)
    (hβ : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ β s x) t) :
    timeDerivForm (α + β) t = timeDerivForm α t + timeDerivForm β t :=
  funext fun x ↦ timeDerivForm_add_apply (hα x) (hβ x)

/-- Negation commutes with `ExteriorCalculus.timeDerivForm`. -/
@[simp]
theorem timeDerivForm_neg (α : ℝ → RoughForm I M F k) (t : ℝ) :
    timeDerivForm (-α) t = -timeDerivForm α t :=
  funext fun x ↦ deriv.neg (F := E [⋀^Fin k]→L[ℝ] F) (f := fun s ↦ α s x)

/-- Pointwise subtraction rule for `ExteriorCalculus.timeDerivForm`. -/
theorem timeDerivForm_sub_apply {α β : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    (hα : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t)
    (hβ : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ β s x) t) :
    timeDerivForm (α - β) t x = timeDerivForm α t x - timeDerivForm β t x := deriv_sub hα hβ

/-- Subtraction rule for `ExteriorCalculus.timeDerivForm`. -/
theorem timeDerivForm_sub {α β : ℝ → RoughForm I M F k} {t : ℝ}
    (hα : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t)
    (hβ : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ β s x) t) :
    timeDerivForm (α - β) t = timeDerivForm α t - timeDerivForm β t :=
  funext fun x ↦ timeDerivForm_sub_apply (hα x) (hβ x)

/-- Constant scalar multiplication commutes with `ExteriorCalculus.timeDerivForm`. -/
@[simp]
theorem timeDerivForm_smul (c : ℝ) (α : ℝ → RoughForm I M F k) (t : ℝ) :
    timeDerivForm (c • α) t = c • timeDerivForm α t :=
  funext fun x ↦ deriv_fun_const_smul_field (F := E [⋀^Fin k]→L[ℝ] F) c (fun s ↦ α s x)

/-- Pointwise Leibniz rule for `ExteriorCalculus.timeDerivForm` under scalar-function
multiplication. -/
theorem timeDerivForm_fun_smul_apply {g : ℝ → M → ℝ} {α : ℝ → RoughForm I M F k}
    {t : ℝ} {x : M} (hg : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hα : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t) :
    timeDerivForm (fun s y ↦ g s y • α s y) t x =
      deriv (fun s ↦ g s x) t • α t x + g t x • timeDerivForm α t x := by
  rw [timeDerivForm_apply]
  exact (deriv_smul hg hα).trans (add_comm _ _)

/-- Leibniz rule for `ExteriorCalculus.timeDerivForm` under scalar-function multiplication. -/
theorem timeDerivForm_fun_smul {g : ℝ → M → ℝ} {α : ℝ → RoughForm I M F k} {t : ℝ}
    (hg : ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hα : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t) :
    timeDerivForm (fun s y ↦ g s y • α s y) t =
      fun x ↦ deriv (fun s ↦ g s x) t • α t x + g t x • timeDerivForm α t x :=
  funext fun x ↦ timeDerivForm_fun_smul_apply (hg x) (hα x)

/-- Pulling back along a time-independent map commutes with `ExteriorCalculus.timeDerivForm` when
the time curve is differentiable at the image point. -/
theorem timeDerivForm_mpullback_const {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M')
    {α : ℝ → RoughForm I' M' F k} {t : ℝ} {x : M}
    (hα : DifferentiableAt ℝ (F := E' [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s (f x)) t) :
    timeDerivForm (fun s ↦ mpullback I I' f (α s)) t x =
      mpullback I I' f (timeDerivForm α t) x := by
  let L : (E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := F)
      (mfderiv I I' f x : E →L[ℝ] E')
  let g : ℝ → E' [⋀^Fin k]→L[ℝ] F := fun s ↦ α s (f x)
  have hg : DifferentiableAt ℝ g t := hα
  have h1 : (fun s ↦ (mpullback I I' f (α s) x : E [⋀^Fin k]→L[ℝ] F)) = L ∘ g :=
    funext fun s ↦ mpullback_apply_eq_compContinuousLinearMapCLM f (α s) x
  rw [timeDerivForm_apply, h1, (L.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv]
  exact (mpullback_apply_eq_compContinuousLinearMapCLM f (timeDerivForm α t) x).symm

end TimeDerivForm

/-! ### 2. Joint regularity and pullback differentiation along isotopies -/

section IsotopyPullback

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private theorem inCoordinates_self_eq (x : M) (η : TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
      E F x x x x η = η := by
  let θ : RoughForm I M F k := fun _ ↦ η
  rw [show (η : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) = θ x from rfl,
    RoughForm.inCoordinates_eq_inChartAt θ (mem_extChartAt_source x)]
  ext v
  rw [RoughForm.inChartAt_chart_apply θ x (mem_extChartAt_source x)]
  congr 1
  funext i
  exact tangentCoordChange_self (mem_extChartAt_source x)

private theorem trivializationAt_alt_snd (y z : M)
    (η : TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun w : M ↦ TangentSpace I w [⋀^Fin k]→L[ℝ] Trivial M F w) y
      (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z η)).2 =
      ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
        E F y z y z η := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]

private theorem inCoordinates_add_right (y z : M)
    (η₁ η₂ : TangentSpace I z [⋀^Fin k]→L[ℝ] F) :
    ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
        E F y z y z (η₁ + η₂) =
      ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
          E F y z y z η₁ +
        ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
          E F y z y z η₂ := by
  ext v
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.add_apply, map_add]

private theorem inCoordinates_sub_right (y z : M)
    (η₁ η₂ : TangentSpace I z [⋀^Fin k]→L[ℝ] F) :
    ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
        E F y z y z (η₁ - η₂) =
      ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
          E F y z y z η₁ -
        ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
          E F y z y z η₂ := by
  ext v
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.sub_apply, map_sub]

omit [IsManifold I 2 M] in
private theorem mfderiv_right_inv {f g : M → M} {x y : M}
    (hf : MDifferentiableAt I I f x) (hg : MDifferentiableAt I I g y)
    (hfg : f ∘ g = id) (hxy : g y = x) (v : TangentSpace I y) :
    mfderiv I I f x (mfderiv I I g y v) = v := by
  subst hxy
  have hcomp := mfderiv_comp y hf hg
  rw [hfg, mfderiv_id] at hcomp
  exact congrArg (· v) hcomp.symm

/-- For a jointly `C¹` time-dependent form `α`, the curve `s ↦ α s x` in `E [⋀^Fin k]→L[ℝ] F`
is differentiable at `t`. -/
theorem differentiableAt_timeCurve_of_contMDiffAt {α : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    (hα : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2))
      (t, x)) :
    DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) t := by
  have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun s : ℝ ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x (α s x)) t :=
    ContMDiffAt.comp_of_eq (f := fun s : ℝ ↦ (s, x))
      (g := fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2))
      hα (contMDiffAt_id.prodMk (contMDiffAt_const (c := x))) rfl
  have hfib := (contMDiffAt_totalSpace_iff.1 hcurve).2
  rw [contMDiffAt_iff_contDiffAt] at hfib
  refine (hfib.differentiableAt one_ne_zero).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [trivializationAt_alt_snd]
  exact (inCoordinates_self_eq x (α s x)).symm

/-- For a jointly `C¹` time-dependent form `α`, `s ↦ α s x` has derivative `timeDerivForm α t x`
at `t`. -/
theorem hasDerivAt_timeDerivForm_of_contMDiffAt {α : ℝ → RoughForm I M F k} {t : ℝ} {x : M}
    (hα : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2))
      (t, x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ α s x) (timeDerivForm α t x) t :=
  (differentiableAt_timeCurve_of_contMDiffAt hα).hasDerivAt

section Boundaryless

variable [I.Boundaryless]

omit [IsManifold I 2 M] [I.Boundaryless] in
private theorem hasDerivAt_prod_snd_comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : ℝ × M → G} {γ : ℝ → M} {t : ℝ}
    (hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, G) Φ (t, γ t))
    (hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (fun u ↦ Φ (t, γ u))
      (mvfderiv I (fun z ↦ Φ (t, z)) (γ t) (Manifold.curveVelocity I γ t)) t :=
  Manifold.hasDerivAt_comp_curve
    (MDifferentiableAt.comp (f := fun z : M ↦ (t, z)) (g := Φ) (γ t) hΦd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
    (Manifold.hasMFDerivAt_curveVelocity hγd)

/-- **Time-dependent pullback differentiation along a smooth isotopy (pointwise form).**
For a jointly `C²` isotopy `φ : ℝ → M ≃ M` with Eulerian velocity `X t = eulerianField I φ t`
and a time-dependent form `α` which is jointly `C¹` at `(t, φ t x)`, the pullbacks
`u ↦ mpullback I I (φ u) (α u) x` have derivative
`mpullback I I (φ t) (timeDerivForm α t + mlieDerivForm (X t) (α t)) x` at time `t`. -/
theorem hasDerivAt_mpullback_isotopy_at {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {α : ℝ → RoughForm I M F k} (t : ℝ) (x : M)
    (hα : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2))
      (t, φ t x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (φ u) (α u) x)
      (mpullback I I (φ t) (timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t)) x)
      t := by
  let y : M := φ t x
  have hαt : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α t z)) y :=
    (hα.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hspatial := hasDerivAt_mpullback_eulerianField hφ hφ' t x hαt
  let eT := trivializationAt E (TangentSpace I) y
  let eAlt := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) y
  let mkAlt : (z : M) → (TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) →
      TotalSpace (E [⋀^Fin k]→L[ℝ] F)
        (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) :=
    fun z η ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) z η
  let Φ : ℝ × M → E [⋀^Fin k]→L[ℝ] F := fun p ↦ (eAlt (mkAlt p.2 (α p.1 p.2))).2
  have hΦ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) 1 Φ (t, y) :=
    (contMDiffAt_totalSpace_iff.1 hα).2
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) Φ (t, y) :=
    hΦ.mdifferentiableAt one_ne_zero
  let γ : ℝ → M := fun u ↦ φ u x
  have hγc : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := hφ.comp (contMDiff_id.prodMk contMDiff_const)
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγc.mdifferentiable two_ne_zero t
  let B : ℝ → E [⋀^Fin k]→L[ℝ] F := fun u ↦ Φ (u, γ u) - Φ (t, γ u)
  have hB : HasDerivAt B (timeDerivForm α t y) t := by
    have hcomp1 : HasDerivAt (fun u ↦ Φ (u, γ u))
        (mvfderiv (𝓘(ℝ, ℝ).prod I) Φ (t, γ t) ((1 : ℝ), Manifold.curveVelocity I γ t)) t := by
      have hid : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) t := mdifferentiableAt_id
      have hg1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u ↦ (u, γ u)) t :=
        hid.prodMk hγd
      have hvel : Manifold.curveVelocity (𝓘(ℝ, ℝ).prod I) (fun u ↦ (u, γ u)) t =
          ((1 : ℝ), Manifold.curveVelocity I γ t) := by
        rw [Manifold.curveVelocity_apply, mfderiv_prodMk hid hγd]
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1) = _
        rw [mfderiv_id]
        exact Prod.ext rfl (Manifold.curveVelocity_apply (I := I) (γ := γ) (t := t)).symm
      have hdrv := Manifold.hasDerivAt_comp_curve hΦd (Manifold.hasMFDerivAt_curveVelocity hg1)
      rw [hvel] at hdrv; exact hdrv
    have hsplit : mvfderiv (𝓘(ℝ, ℝ).prod I) Φ (t, γ t) ((1 : ℝ), Manifold.curveVelocity I γ t) =
        mvfderiv 𝓘(ℝ, ℝ) (fun u ↦ Φ (u, y)) t (1 : ℝ) +
          mvfderiv I (fun z ↦ Φ (t, z)) (γ t) (Manifold.curveVelocity I γ t) :=
      hΦd.mvfderiv_prod_eq_add_apply ((1 : ℝ), Manifold.curveVelocity I γ t)
    have htime : mvfderiv 𝓘(ℝ, ℝ) (fun u ↦ Φ (u, y)) t (1 : ℝ) = timeDerivForm α t y := by
      have hΦt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) (fun u ↦ Φ (u, y)) t :=
        MDifferentiableAt.comp (f := fun u : ℝ ↦ (u, y)) (g := Φ) t hΦd
          (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := y)))
      have hhd : HasDerivAt (fun u ↦ Φ (u, y))
          (mvfderiv 𝓘(ℝ, ℝ) (fun u ↦ Φ (u, y)) t (1 : ℝ)) t := by
        have h0 := Manifold.hasDerivAt_comp_curve hΦt
          (Manifold.hasMFDerivAt_curveVelocity mdifferentiableAt_id)
        have hid_vel : Manifold.curveVelocity 𝓘(ℝ, ℝ) id t = (1 : ℝ) := by
          rw [Manifold.curveVelocity_apply, mfderiv_id]; rfl
        rw [hid_vel] at h0; exact h0
      rw [← hhd.deriv]; congr 1; funext u
      dsimp only [Φ, mkAlt]; rw [trivializationAt_alt_snd]; exact inCoordinates_self_eq y (α u y)
    have hcomp2 : HasDerivAt (fun u ↦ Φ (t, γ u))
        (mvfderiv I (fun z ↦ Φ (t, z)) (γ t) (Manifold.curveVelocity I γ t)) t :=
      hasDerivAt_prod_snd_comp hΦd hγd
    refine (hcomp1.sub hcomp2).congr_deriv ?_
    rw [hsplit, htime]
    exact add_sub_cancel_right (timeDerivForm α t y : E [⋀^Fin k]→L[ℝ] F) _
  let A : ℝ → E →L[ℝ] E :=
    inTangentCoordinates I I (fun _ : ℝ ↦ x) γ (fun u ↦ mfderiv I I (φ u) x) t
  have hA_cm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E) 1 A t :=
    (hφ.contMDiffAt).mfderiv (fun u z ↦ φ u z) (fun _ ↦ x) contMDiffAt_const (by norm_num)
  have hAd : DifferentiableAt ℝ A t :=
    (contMDiffAt_iff_contDiffAt.1 hA_cm).differentiableAt one_ne_zero
  let fB : ℝ →L[ℝ] E [⋀^Fin k]→L[ℝ] F := (1 : ℝ →L[ℝ] ℝ).smulRight (timeDerivForm α t y)
  let fA : ℝ →L[ℝ] E →L[ℝ] E := fderiv ℝ A t
  have hfB : HasFDerivAt B fB t := hB.hasFDerivAt
  have hfA : HasFDerivAt A fA t := hAd.hasFDerivAt
  have hprod := (hfB.continuousAlternatingMapCompContinuousLinearMap hfA).hasDerivAt
  have hBt : B t = 0 := sub_self (Φ (t, γ t))
  have hAt : A t = mfderiv I I (φ t) x := by
    ext v
    simp only [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hx : x ∈ (chartAt H x).source := mem_chart_source H x
    have hy' : γ t ∈ (chartAt H (γ t)).source := mem_chart_source H (γ t)
    have h1 : (trivializationAt E (TangentSpace I) x).symmL ℝ x v = v := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hx]
      exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v
    have h2 : (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
        (mfderiv I I (φ t) x v) = mfderiv I I (φ t) x v := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
      exact (tangentBundleCore I M).coordChange_self (achart H (γ t)) (γ t)
        (mem_chart_source H (γ t)) _
    rw [h1, h2]; rfl
  have h0fderiv : (0 : E [⋀^Fin k]→L[ℝ] F).fderivCompContinuousLinearMap (A t) = 0 := by
    have h1 : HasFDerivAt
        (fun L : E →L[ℝ] E ↦ (0 : E [⋀^Fin k]→L[ℝ] F).compContinuousLinearMap L)
        (0 : (E →L[ℝ] E) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F)) (A t) := by
      rw [(funext fun L ↦ by ext v; simp :
        (fun L : E →L[ℝ] E ↦ (0 : E [⋀^Fin k]→L[ℝ] F).compContinuousLinearMap L) = fun _ ↦ 0)]
      exact hasFDerivAt_const 0 (A t)
    simpa using ((hasFDerivAt_const (0 : E [⋀^Fin k]→L[ℝ] F) (A t)
      ).continuousAlternatingMapCompContinuousLinearMap (hasFDerivAt_id (A t))).unique h1
  have hfB1 : fB (1 : ℝ) = timeDerivForm α t y := by simp [fB]
  have hderiv_eq : (compContinuousLinearMapCLM (A t) ∘L fB +
      (B t).fderivCompContinuousLinearMap (A t) ∘L fA) (1 : ℝ) =
      mpullback I I (φ t) (timeDerivForm α t) x := by
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hBt,
      h0fderiv, zero_apply, add_zero, hAt, hfB1]
    exact (mpullback_apply_eq_compContinuousLinearMapCLM (φ t) (timeDerivForm α t) x).symm
  have hrem : HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (φ u) (α u - α t) x)
      (mpullback I I (φ t) (timeDerivForm α t) x) t := by
    refine (hprod.congr_deriv hderiv_eq).congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ u in 𝓝 t, γ u ∈ eT.baseSet :=
      hγc.continuous.continuousAt.preimage_mem_nhds
        (eT.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ y))
    filter_upwards [hmem] with u hu
    have hin := inCoordinates_mpullback_family (I := I) (I' := I) (α u - α t)
      (fun u z ↦ φ u z) (fun _ ↦ x) t u hu
    rw [inCoordinates_self_eq x] at hin
    rw [hin]; congr 1; rw [Pi.sub_apply]; dsimp only [B, Φ, mkAlt]
    rw [trivializationAt_alt_snd, trivializationAt_alt_snd]
    exact inCoordinates_sub_right y (γ u) (α u (γ u)) (α t (γ u))
  have hsum : (fun u ↦ (mpullback I I (φ u) (α u) x : E [⋀^Fin k]→L[ℝ] F)) =
      fun u ↦ mpullback I I (φ u) (α t) x + mpullback I I (φ u) (α u - α t) x :=
    funext fun u ↦ by rw [← Pi.add_apply, ← mpullback_add, add_sub_cancel]
  rw [hsum, mpullback_add, Pi.add_apply, add_comm]
  exact hspatial.add hrem

/-- **Time-dependent pullback differentiation along a smooth isotopy.**
For a jointly `C²` isotopy `φ : ℝ → M ≃ M` with Eulerian velocity `X t = eulerianField I φ t`
and a jointly `C²` time-dependent form `α : ℝ → RoughForm I M F k`,
`d/dt (φ_t^* α_t)_x = (φ_t^* (∂_t α_t + L_{X_t} α_t))_x`. -/
theorem hasDerivAt_mpullback_isotopy {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {α : ℝ → RoughForm I M F k}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    (t : ℝ) (x : M) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (φ u) (α u) x)
      (mpullback I I (φ t) (timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t)) x)
      t :=
  hasDerivAt_mpullback_isotopy_at hφ hφ' t x (hα.contMDiffAt.of_le one_le_two)

/-- Chart characterization of joint `C^m` regularity for a time-dependent form
`η : ℝ → RoughForm I M F k` on a boundaryless manifold. -/
theorem contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt
    {η : ℝ → RoughForm I M F k} {t₀ : ℝ} {y₀ : M} {m : WithTop ℕ∞} :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
        (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (η p.1 p.2))
        (t₀, y₀) ↔
      ContDiffAt ℝ m (fun q : ℝ × E ↦ (η q.1).inChartAt y₀ q.2) (t₀, extChartAt I y₀ y₀) := by
  let e := extChartAt I y₀
  let eAlt := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) y₀
  let mkAlt : (z : M) → (TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) →
      TotalSpace (E [⋀^Fin k]→L[ℝ] F)
        (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) :=
    fun z θ ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) z θ
  constructor
  · intro hη
    have hfib : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
        (fun p : ℝ × M ↦ (eAlt (mkAlt p.2 (η p.1 p.2))).2) (t₀, y₀) :=
      (contMDiffAt_totalSpace_iff.1 hη).2
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I ⊤ e.symm (e y₀) := by
      have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ⊤) y₀
      rwa [I.range_eq_univ, contMDiffWithinAt_univ] at h
    have hsnd_symm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I m
        (fun q : ℝ × E ↦ e.symm q.2) (t₀, e y₀) :=
      (hsymm.comp_of_eq contMDiffAt_snd rfl).of_le le_top
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
        (fun q : ℝ × E ↦ (eAlt (mkAlt (e.symm q.2) (η q.1 (e.symm q.2)))).2) (t₀, e y₀) :=
      hfib.comp_of_eq (contMDiffAt_fst.prodMk hsnd_symm)
        (Prod.ext rfl (extChartAt_to_inv y₀))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    have htgt : (fun q : ℝ × E ↦ q.2) ⁻¹' e.target ∈ 𝓝 (t₀, e y₀) :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds y₀)
    filter_upwards [htgt] with q hq
    have hq' : q.2 ∈ (extChartAt I y₀).target := hq
    have hin := RoughForm.inCoordinates_eq_inChartAt (η q.1) ((extChartAt I y₀).map_target hq')
    rw [(extChartAt I y₀).right_inv hq'] at hin
    dsimp only [mkAlt]
    rw [trivializationAt_alt_snd]
    simpa only [e] using hin.symm
  · intro hq
    have hq' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
        (fun q : ℝ × E ↦ (η q.1).inChartAt y₀ q.2) (t₀, e y₀) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
      exact hq
    have he : ContMDiffAt I 𝓘(ℝ, E) ⊤ e y₀ := contMDiffAt_extChartAt
    have hsnd_e : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) m (fun p : ℝ × M ↦ e p.2) (t₀, y₀) :=
      (he.comp_of_eq contMDiffAt_snd rfl).of_le le_top
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
        (fun p : ℝ × M ↦ (η p.1).inChartAt y₀ (e p.2)) (t₀, y₀) :=
      hq'.comp_of_eq (contMDiffAt_fst.prodMk hsnd_e) rfl
    refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, hcomp.congr_of_eventuallyEq ?_⟩
    have hsrc : (fun p : ℝ × M ↦ p.2) ⁻¹' e.source ∈ 𝓝 (t₀, y₀) :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds y₀)
    filter_upwards [hsrc] with p hp
    have hp' : p.2 ∈ (extChartAt I y₀).source := hp
    have hin := RoughForm.inCoordinates_eq_inChartAt (η p.1) hp'
    rw [trivializationAt_alt_snd]
    simpa only [e] using hin

/-- If `α` is jointly `C^(m + 1)`, then its partial time derivative `Manifold.timeDerivForm α` is
jointly `C^m`. -/
theorem contMDiff_timeDerivForm {α : ℝ → RoughForm I M F k} {m : WithTop ℕ∞}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (m + 1)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
        p.2 (timeDerivForm α p.1 p.2)) := by
  intro ⟨t₀, y₀⟩
  rw [contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt]
  have hq : ContDiffAt ℝ (m + 1) (fun q : ℝ × E ↦ (α q.1).inChartAt y₀ q.2)
      (t₀, extChartAt I y₀ y₀) :=
    contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt.1 (hα (t₀, y₀))
  let F' : (ℝ × E) → ℝ → E [⋀^Fin k]→L[ℝ] F := fun q r ↦ (α r).inChartAt y₀ q.2
  have hF' : ContDiffAt ℝ (m + 1) (Function.uncurry F')
      ((t₀, extChartAt I y₀ y₀), t₀) :=
    hq.comp ((t₀, extChartAt I y₀ y₀), t₀) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hd : ContDiffAt ℝ m
      (fun q : ℝ × E ↦ fderiv ℝ (fun r ↦ (α r).inChartAt y₀ q.2) q.1 (1 : ℝ))
      (t₀, extChartAt I y₀ y₀) :=
    (hF'.fderiv contDiffAt_fst le_rfl).clm_apply contDiffAt_const
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [fderiv_apply_one_eq_deriv]
  set x := (extChartAt I y₀).symm q.2
  let L : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := F)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I y₀).symm (range I) q.2 : E →L[ℝ] E)
  let g : ℝ → E [⋀^Fin k]→L[ℝ] F := fun r ↦ α r x
  have hg : DifferentiableAt ℝ g q.1 :=
    differentiableAt_timeCurve_of_contMDiffAt ((hα (q.1, x)).of_le le_add_self)
  have hchart : (fun r ↦ (α r).inChartAt y₀ q.2) = L ∘ g := by
    funext r
    ext v
    rw [RoughForm.inChartAt_apply (α r) y₀ q.2 v]
    rfl
  rw [hchart, (L.hasFDerivAt.comp_hasDerivAt q.1 hg.hasDerivAt).deriv]
  ext v
  rw [RoughForm.inChartAt_apply (timeDerivForm α q.1) y₀ q.2 v]
  rfl

/-- If `β` is jointly `C^(m + 1)`, then its spatial exterior derivative `u ↦ mextDeriv (β u)` is
jointly `C^m`. -/
theorem contMDiff_mextDeriv_timeDependentForm {β : ℝ → RoughForm I M F k} {m : WithTop ℕ∞}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (m + 1)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (β p.1 p.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) m
      (fun p : ℝ × M ↦
        TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[ℝ] Trivial M F y)
          p.2 (mextDeriv (β p.1) p.2)) := by
  intro ⟨t₀, y₀⟩
  rw [contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt (η := fun u ↦ mextDeriv (β u))]
  have hq : ContDiffAt ℝ (m + 1) (fun q : ℝ × E ↦ (β q.1).inChartAt y₀ q.2)
      (t₀, extChartAt I y₀ y₀) :=
    contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt.1 (hβ (t₀, y₀))
  let F' : (ℝ × E) → E → E [⋀^Fin k]→L[ℝ] F := fun q z ↦ (β q.1).inChartAt y₀ z
  have hF' : ContDiffAt ℝ (m + 1) (Function.uncurry F')
      ((t₀, extChartAt I y₀ y₀), extChartAt I y₀ y₀) :=
    hq.comp ((t₀, extChartAt I y₀ y₀), extChartAt I y₀ y₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ m
      (fun q : ℝ × E ↦
        ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F
          (fderiv ℝ ((β q.1).inChartAt y₀) q.2))
      (t₀, extChartAt I y₀ y₀) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).contDiff.comp_contDiffAt _
      (hF'.fderiv contDiffAt_snd le_rfl)
  refine hd.congr_of_eventuallyEq ?_
  have htgt : (fun q : ℝ × E ↦ q.2) ⁻¹' (extChartAt I y₀).target ∈ 𝓝 (t₀, extChartAt I y₀ y₀) :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds y₀)
  filter_upwards [htgt] with q hq2
  have hβu : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (β q.1 y)) :=
    (hβ.of_le le_add_self).comp (contMDiff_const.prodMk contMDiff_id)
  have hdiff : DifferentiableWithinAt ℝ
      ((β q.1).inChartAt ((extChartAt I y₀).symm q.2)) (range I)
      (extChartAt I ((extChartAt I y₀).symm q.2) ((extChartAt I y₀).symm q.2)) :=
    (β q.1).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
      ((hβu _).mdifferentiableAt one_ne_zero)
  rw [(β q.1).inChartAt_mextDeriv hq2 hdiff, I.range_eq_univ, extDerivWithin_univ]
  rfl

/-- If `β` and `X` are jointly `C^m`, then the interior product `u ↦ (β u).interior (X u)` is
jointly `C^m`. -/
theorem contMDiff_interior_timeDependentForm {β : ℝ → RoughForm I M F (k + 1)}
    {X : ℝ → (x : M) → TangentSpace I x} {m : WithTop ℕ∞}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[ℝ] Trivial M F y)
        p.2 (β p.1 p.2)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent m
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
        p.2 ((β p.1).interior (X p.1) p.2)) := by
  intro ⟨t₀, y₀⟩
  rw [contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt
    (η := fun u ↦ (β u).interior (X u))]
  have hq : ContDiffAt ℝ m (fun q : ℝ × E ↦ (β q.1).inChartAt y₀ q.2)
      (t₀, extChartAt I y₀ y₀) :=
    contMDiffAt_timeDependentForm_iff_contDiffAt_inChartAt.1 (hβ (t₀, y₀))
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ⊤ (extChartAt I y₀).symm (extChartAt I y₀ y₀) := by
    have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ⊤) y₀
    rwa [I.range_eq_univ, contMDiffWithinAt_univ] at h
  have hXfib : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) m
      (fun p : ℝ × M ↦ (trivializationAt E (TangentSpace I) y₀ ⟨p.2, X p.1 p.2⟩).2) (t₀, y₀) :=
    (contMDiffAt_totalSpace_iff.1 (hX (t₀, y₀))).2
  have hsnd_symm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I m
      (fun q : ℝ × E ↦ (extChartAt I y₀).symm q.2) (t₀, extChartAt I y₀ y₀) :=
    (hsymm.comp_of_eq contMDiffAt_snd rfl).of_le le_top
  have hXq := hXfib.comp_of_eq (contMDiffAt_fst.prodMk hsnd_symm)
    (Prod.ext rfl (extChartAt_to_inv y₀))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hXq
  have hq_md : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F) m
      (fun q : ℝ × E ↦ (β q.1).inChartAt y₀ q.2) (t₀, extChartAt I y₀ y₀) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact hq
  have hq_prod := hq_md.comp (t₀, extChartAt I y₀ y₀) (contMDiffAt_fst.prodMk contMDiffAt_snd)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hq_prod
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (E [⋀^Fin (k + 1)]→L[ℝ] F) × E ↦ p.1.curryLeft p.2) :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun η v₁ v₂ ↦ ContinuousLinearMap.map_add η.curryLeft v₁ v₂
      smul_right := fun c η v ↦ ContinuousLinearMap.map_smul η.curryLeft c v
      bound := ⟨1, zero_lt_one, fun η v ↦ by
        simpa only [one_mul, ContinuousAlternatingMap.norm_curryLeft] using
          η.curryLeft.le_opNorm v⟩ }
  have hpair := ((hbil.contDiff.contDiffAt (x := ((β t₀).inChartAt y₀ (extChartAt I y₀ y₀),
      (trivializationAt E (TangentSpace I) y₀
        ⟨(extChartAt I y₀).symm (extChartAt I y₀ y₀),
          X t₀ ((extChartAt I y₀).symm (extChartAt I y₀ y₀))⟩).2))).of_le le_top).comp
    (t₀, extChartAt I y₀ y₀) (hq_prod.prodMk hXq)
  have hpair_md : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
      (fun q : ℝ × E ↦ ((β q.1).inChartAt y₀ q.2).curryLeft
        (trivializationAt E (TangentSpace I) y₀
          ⟨(extChartAt I y₀).symm q.2, X q.1 ((extChartAt I y₀).symm q.2)⟩).2)
      (t₀, extChartAt I y₀ y₀) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact hpair
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hpair_md
  refine hpair_md.congr_of_eventuallyEq ?_
  have htgt : (fun q : ℝ × E ↦ q.2) ⁻¹' (extChartAt I y₀).target ∈ 𝓝 (t₀, extChartAt I y₀ y₀) :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds y₀)
  filter_upwards [htgt] with q hq2
  rw [RoughForm.inChartAt_interior (X q.1) (β q.1) hq2]
  refine congrArg (((β q.1).inChartAt y₀ q.2).curryLeft) ?_
  have hy : (extChartAt I y₀).symm q.2 ∈ (chartAt H y₀).source := by
    simpa only [extChartAt_source] using (extChartAt I y₀).map_target hq2
  set w := (mfderivWithin 𝓘(ℝ, E) I (extChartAt I y₀).symm (range I) q.2).inverse
    (X q.1 ((extChartAt I y₀).symm q.2))
  have hw : mfderivWithin 𝓘(ℝ, E) I (extChartAt I y₀).symm (range I) q.2 w =
      X q.1 ((extChartAt I y₀).symm q.2) :=
    (isInvertible_mfderivWithin_extChartAt_symm hq2).self_apply_inverse _
  rw [← (trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt_apply_of_mem ℝ hy,
    TangentBundle.continuousLinearMapAt_trivializationAt hy,
    VectorField.mpullbackWithin_apply]
  change w = _
  rw [← hw]
  exact (congrArg (· w) (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hq2)).symm

/-- If `α` and `X` are jointly `C^(m + 1)`, then `u ↦ mlieDerivForm (X u) (α u)` is jointly
`C^m`. -/
theorem contMDiff_mlieDerivForm_timeDependentForm {α : ℝ → RoughForm I M F k}
    {X : ℝ → (x : M) → TangentSpace I x} {m : WithTop ℕ∞}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (m + 1)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦
        TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
          p.2 (mlieDerivForm (X p.1) (α p.1) p.2)) := by
  cases k with
  | zero =>
    have h1 := contMDiff_interior_timeDependentForm (β := fun u ↦ mextDeriv (α u)) (m := m)
      (contMDiff_mextDeriv_timeDependentForm hα) (hX.of_le le_self_add)
    refine h1.congr fun p ↦ ?_
    rw [mlieDerivForm_eq_interior_mextDeriv]
  | succ k' =>
    have h1 := contMDiff_interior_timeDependentForm (β := fun u ↦ mextDeriv (α u)) (m := m)
      (contMDiff_mextDeriv_timeDependentForm hα) (hX.of_le le_self_add)
    have h2 := contMDiff_mextDeriv_timeDependentForm (β := fun u ↦ (α u).interior (X u)) (m := m)
      (contMDiff_interior_timeDependentForm (β := α) (X := X) hα hX)
    intro p₀
    refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, ?_⟩
    have h1f := (contMDiffAt_totalSpace_iff.1 (h1 p₀)).2
    have h2f := (contMDiffAt_totalSpace_iff.1 (h2 p₀)).2
    refine (h1f.add h2f).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    have hαp : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k' + 1)]→L[ℝ] F))
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin (k' + 1)]→L[ℝ] F) z (α p.1 z)) p.2 :=
      ((hα.of_le le_add_self).comp (contMDiff_const.prodMk contMDiff_id) p.2).mdifferentiableAt
        one_ne_zero
    have hXp : MDifferentiableAt I I.tangent (fun z ↦ (X p.1 z : TangentBundle I M)) p.2 :=
      ((hX.of_le le_add_self).comp (contMDiff_const.prodMk contMDiff_id) p.2).mdifferentiableAt
        one_ne_zero
    rw [Pi.add_apply]
    dsimp only
    rw [mlieDerivForm_eq_interior_mextDeriv_add_apply hαp hXp, trivializationAt_alt_snd,
      trivializationAt_alt_snd, trivializationAt_alt_snd]
    exact inCoordinates_add_right p₀.2 p.2 _ _

omit [I.Boundaryless] in
/-- Pulling back a jointly `C^m` time-dependent form along a jointly `C^n` family of maps yields
a jointly `C^m` time-dependent form whenever `m + 1 ≤ n`. -/
theorem contMDiff_mpullback_timeDependentForm {φ : ℝ → M → M} {m n : WithTop ℕ∞}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ φ p.1 p.2))
    {η : ℝ → RoughForm I M F k}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (η p.1 p.2)))
    (hmn : m + 1 ≤ n) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦
        TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
          p.2 (mpullback I I (φ p.1) (η p.1) p.2)) := by
  intro ⟨t₀, x₀⟩
  let y₀ := φ t₀ x₀
  let eTy := trivializationAt E (TangentSpace I) y₀
  let eAlty := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Trivial M F z) y₀
  have hcomp_η : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
        (φ p.1 p.2) (η p.1 (φ p.1 p.2)))
      (t₀, x₀) :=
    (hη (t₀, y₀)).comp_of_eq
      (contMDiffAt_fst.prodMk ((hφ (t₀, x₀)).of_le (le_self_add.trans hmn))) rfl
  have hfib_η : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) m
      (fun p : ℝ × M ↦ (eAlty (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
        (φ p.1 p.2) (η p.1 (φ p.1 p.2)))).2) (t₀, x₀) :=
    (contMDiffAt_totalSpace_iff.1 hcomp_η).2
  have hf_unc : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod I) I n
      (Function.uncurry (fun p : ℝ × M ↦ φ p.1)) ((t₀, x₀), x₀) :=
    (hφ (t₀, x₀)).comp ((t₀, x₀), x₀) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have hderiv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) m
      (inTangentCoordinates I I Prod.snd (fun p : ℝ × M ↦ φ p.1 p.2)
        (fun p : ℝ × M ↦ mfderiv I I (φ p.1) p.2) (t₀, x₀))
      (t₀, x₀) :=
    hf_unc.mfderiv (fun p : ℝ × M ↦ φ p.1) Prod.snd contMDiffAt_snd hmn
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E) (G := F) (ι := Fin k) m
  have hp := (hpre.comp_contMDiffAt hderiv).clm_apply hfib_η
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, hp.congr_of_eventuallyEq ?_⟩
  have hmem : (fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' eTy.baseSet ∈ 𝓝 (t₀, x₀) :=
    (hφ (t₀, x₀)).continuousAt.preimage_mem_nhds
      (eTy.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ y₀))
  filter_upwards [hmem] with p hp_mem
  have hin := inCoordinates_mpullback_family (I := I) (I' := I) (η p.1)
    (fun p : ℝ × M ↦ φ p.1) Prod.snd (t₀, x₀) p hp_mem
  simp only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  rw [trivializationAt_alt_snd, trivializationAt_alt_snd]
  exact hin

end Boundaryless

end IsotopyPullback

/-! ### 3. Dynamic Reynolds transport theorem for line integrals -/

section PathIntegralTransport

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pairing a jointly continuous time-dependent form with continuous tangent-bundle curves
yields a continuous function on the parameter space. -/
private theorem continuous_timeDependentForm_apply {P : Type*} [TopologicalSpace P] {k : ℕ}
    {η : ℝ → RoughForm I M F k}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (η p.1 p.2)))
    {u : P → ℝ} (hu : Continuous u) {x : P → M} (hx : Continuous x)
    {v : (q : P) → Fin k → TangentSpace I (x q)}
    (hv : ∀ j, Continuous fun q ↦ (⟨x q, v q j⟩ : TangentBundle I M)) :
    Continuous fun q ↦ η (u q) (x q) (v q) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  set x₀ := x q₀
  set T := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  let eAlt := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀
  let mkAlt : (y : M) → (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) →
      TotalSpace (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) :=
    fun y θ ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) y θ
  let A : P → E [⋀^Fin k]→L[ℝ] F := fun q ↦
    ContinuousAlternatingMap.inCoordinates (E₁ := TangentSpace I) (E₂ := Trivial M F)
      E F x₀ (x q) x₀ (x q) (η (u q) (x q))
  have hA : ContinuousAt A q₀ := by
    have hcomp : Continuous fun q ↦ mkAlt (x q) (η (u q) (x q)) :=
      hη.continuous.comp (hu.prodMk hx)
    have hsrc : mkAlt (x q₀) (η (u q₀) (x q₀)) ∈ eAlt.source := by
      dsimp only [mkAlt]
      rw [eAlt.mem_source]
      change x q₀ ∈ eAlt.baseSet
      rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
      exact ⟨hx₀, FiberBundle.mem_baseSet_trivializationAt F (Trivial M F) x₀⟩
    have htriv : ContinuousAt (fun q ↦ (eAlt (mkAlt (x q) (η (u q) (x q)))).2) q₀ :=
      continuousAt_snd.comp
        (ContinuousAt.comp (f := fun q ↦ mkAlt (x q) (η (u q) (x q))) (g := eAlt)
          (eAlt.continuousOn.continuousAt (eAlt.open_source.mem_nhds hsrc)) hcomp.continuousAt)
    refine htriv.congr (Eventually.of_forall fun q ↦ ?_)
    exact trivializationAt_alt_snd x₀ (x q) (η (u q) (x q))
  have hηA (q : P) (hq : x q ∈ T.baseSet) (w : Fin k → TangentSpace I (x q)) :
      η (u q) (x q) w = A q fun j ↦ T.continuousLinearMapAt ℝ (x q) (w j) := by
    simp only [A, ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    funext j
    exact (T.symmL_continuousLinearMapAt hq (w j)).symm
  have hcoord : Tendsto (fun q j ↦ T.continuousLinearMapAt ℝ (x q) (v q j)) (𝓝 q₀)
      (𝓝 fun j ↦ T.continuousLinearMapAt ℝ x₀ (v q₀ j)) :=
    tendsto_pi_nhds.2 fun j ↦ ((T.tendsto_mk_nhds_mk_iff ℝ hx₀).1 (hv j).continuousAt).2
  rw [ContinuousAt, hηA q₀ hx₀]
  refine ((continuous_eval.tendsto _).comp (hA.tendsto.prodMk_nhds hcoord)).congr' ?_
  filter_upwards [hx.continuousAt.preimage_mem_nhds (T.open_baseSet.mem_nhds hx₀)] with q hq
  exact (hηA q hq (v q)).symm

variable [I.Boundaryless]

/-- **Dynamic Reynolds transport theorem for line integrals.**
For a jointly `C²` isotopy `φ : ℝ → M ≃ M` with Eulerian velocity `X t = eulerianField I φ t`,
a jointly `C²` `1`-form `α : ℝ → RoughForm I M F 1`, and a `C¹` curve `γ₀ : ℝ → M`, let
`γ t := φ t ∘ γ₀`. Then `d/dt (pathIntegral (α t) (γ t) a b)` equals
`pathIntegral (timeDerivForm α t + mlieDerivForm (X t) (α t)) (γ t) a b`. -/
theorem hasDerivAt_pathIntegral_isotopy {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {α : ℝ → RoughForm I M F 1}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    {γ₀ : ℝ → M} (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₀) (a b t : ℝ) :
    HasDerivAt (fun u ↦ pathIntegral (α u) (φ u ∘ γ₀) a b)
      (pathIntegral (timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t))
        (φ t ∘ γ₀) a b)
      t := by
  have hφ_slice (u : ℝ) : MDifferentiable I I (φ u) :=
    ((hφ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable two_ne_zero)
  have hγ₀d : MDifferentiable 𝓘(ℝ, ℝ) I γ₀ := hγ₀.mdifferentiable one_ne_zero
  have hrew (u : ℝ) (η : RoughForm I M F 1) :
      pathIntegral η (φ u ∘ γ₀) a b = pathIntegral (mpullback I I (φ u) η) γ₀ a b :=
    (pathIntegral_mpullback η (fun s _ ↦ hφ_slice u (γ₀ s)) (fun s _ ↦ hγ₀d s)).symm
  simp_rw [hrew]
  rw [pathIntegral_def]
  simp_rw [pathIntegral_def]
  let G : ℝ → ℝ → F := fun u s ↦
    mpullback I I (φ u) (α u) (γ₀ s) fun _ ↦ Manifold.curveVelocity I γ₀ s
  let G' : ℝ → ℝ → F := fun u s ↦
    mpullback I I (φ u) (timeDerivForm α u + mlieDerivForm (eulerianField I φ u) (α u)) (γ₀ s)
      fun _ ↦ Manifold.curveVelocity I γ₀ s
  have hvel_cont : Continuous fun s : ℝ ↦
      (⟨γ₀ s, Manifold.curveVelocity I γ₀ s⟩ : TangentBundle I M) :=
    hγ₀.continuous_curveVelocityLift.congr
      (fun s ↦ Manifold.curveVelocityLift_apply γ₀ s)
  have hG_cm : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y)
        p.2 (mpullback I I (φ p.1) (α p.1) p.2)) :=
    contMDiff_mpullback_timeDependentForm (φ := fun u ↦ (φ u : M → M)) (m := 0) (n := 2)
      hφ (hα.of_le zero_le_two) one_le_two
  have hG_cont : Continuous (Function.uncurry G) :=
    continuous_timeDependentForm_apply (η := fun u ↦ mpullback I I (φ u) (α u))
      hG_cm continuous_fst (hγ₀.continuous.comp continuous_snd)
      (fun _ ↦ hvel_cont.comp continuous_snd)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, eulerianField I φ p.1 p.2⟩ : TangentBundle I M)) :=
    contMDiff_eulerianField (m := 1) (n := 2) le_rfl hφ (hφ'.of_le one_le_two)
  have hdt : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y)
        p.2 (timeDerivForm α p.1 p.2)) :=
    (contMDiff_timeDerivForm hα).of_le zero_le_one
  have hlie : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y)
        p.2 (mlieDerivForm (eulerianField I φ p.1) (α p.1) p.2)) :=
    contMDiff_mlieDerivForm_timeDependentForm (hα.of_le one_le_two) hX
  have hsum_cm : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y)
        p.2 ((timeDerivForm α p.1 + mlieDerivForm (eulerianField I φ p.1) (α p.1)) p.2)) := by
    intro p₀
    refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, ?_⟩
    refine ((contMDiffAt_totalSpace_iff.1 (hdt p₀)).2.add
      (contMDiffAt_totalSpace_iff.1 (hlie p₀)).2).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ ?_)
    rw [Pi.add_apply, Pi.add_apply]
    dsimp only
    rw [trivializationAt_alt_snd, trivializationAt_alt_snd, trivializationAt_alt_snd]
    exact inCoordinates_add_right p₀.2 p.2 _ _
  have hG'_cm := contMDiff_mpullback_timeDependentForm (φ := fun u ↦ (φ u : M → M))
    (η := fun u ↦ timeDerivForm α u + mlieDerivForm (eulerianField I φ u) (α u))
    (m := 0) (n := 2) hφ hsum_cm one_le_two
  have hG'_cont : Continuous (Function.uncurry G') :=
    continuous_timeDependentForm_apply
      (η := fun u ↦ mpullback I I (φ u)
        (timeDerivForm α u + mlieDerivForm (eulerianField I φ u) (α u)))
      hG'_cm continuous_fst (hγ₀.continuous.comp continuous_snd)
      (fun _ ↦ hvel_cont.comp continuous_snd)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
      (f := Function.uncurry G') hG'_cont.continuousOn
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (x₀ := t) (s := Icc (t - 1) (t + 1)) (a := a) (b := b)
    (bound := fun _ ↦ C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun u ↦
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun s hs u hu ↦ hC (u, s) ⟨hu, uIoc_subset_uIcc hs⟩)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun s _ u _ ↦ by
      let ev : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] F :=
        ContinuousAlternatingMap.apply ℝ E F (fun _ ↦ Manifold.curveVelocity I γ₀ s)
      exact ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_mpullback_isotopy hφ hφ' hα u (γ₀ s)))
  exact hdom.2

end PathIntegralTransport

/-! ### 4. Abstract Kelvin circulation theorem -/

section KelvinCirculation

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Pointwise time derivative of circulation along a closed loop.**
If `timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t)` equals
`mextDeriv (RoughForm.ofFunction I f)` for a `C¹` function `f : M → F` and `γ₀ a = γ₀ b`, then the
time derivative of `u ↦ pathIntegral (α u) (φ u ∘ γ₀) a b` at `t` vanishes. -/
theorem hasDerivAt_kelvinCirculation_eq_zero {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {α : ℝ → RoughForm I M F 1}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    {γ₀ : ℝ → M} (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₀) {a b t : ℝ} (hloop : γ₀ a = γ₀ b)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (hexact : timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t) =
      mextDeriv (RoughForm.ofFunction I f)) :
    HasDerivAt (fun u ↦ pathIntegral (α u) (φ u ∘ γ₀) a b) 0 t := by
  have hd := hasDerivAt_pathIntegral_isotopy hφ hφ' hα hγ₀ a b t
  have hγt : ContMDiff 𝓘(ℝ, ℝ) I 1 (φ t ∘ γ₀) :=
    ((hφ.comp (contMDiff_const.prodMk contMDiff_id)).of_le one_le_two).comp hγ₀
  rw [hexact, pathIntegral_mextDeriv_ofFunction hf hγt a b, Function.comp_apply,
    Function.comp_apply, hloop, sub_self] at hd
  exact hd

/-- **Abstract Kelvin circulation theorem.**
If `timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t)` equals
`mextDeriv (RoughForm.ofFunction I (f t))` for `C¹` functions `f t : M → F` at all times `t`, then
for any closed `C¹` loop `γ₀` (`γ₀ a = γ₀ b`), `pathIntegral (α t) (φ t ∘ γ₀) a b` is constant
in `t`. -/
theorem kelvinCirculation_const_of_exact {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {α : ℝ → RoughForm I M F 1}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    {γ₀ : ℝ → M} (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₀) {a b : ℝ} (hloop : γ₀ a = γ₀ b)
    (f : ℝ → M → F) (hf : ∀ t, ContMDiff I 𝓘(ℝ, F) 1 (f t))
    (hexact : ∀ t, timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t) =
      mextDeriv (RoughForm.ofFunction I (f t)))
    (t : ℝ) :
    pathIntegral (α t) (φ t ∘ γ₀) a b = pathIntegral (α 0) (φ 0 ∘ γ₀) a b := by
  have hd : ∀ s, HasDerivAt (fun u ↦ pathIntegral (α u) (φ u ∘ γ₀) a b) 0 s :=
    fun s ↦ hasDerivAt_kelvinCirculation_eq_zero hφ hφ' hα hγ₀ hloop (hf s) (hexact s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end KelvinCirculation

/-! ### 5. Advected forms, material Leibniz rule, and quotient conservation law -/

section AdvectionAndQuotient

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise Leibniz rule for the manifold Lie derivative `mlieDerivForm` of a scalar function
multiplied by a rough form: `L_V (f • θ)(x) = (df_x (V_x)) • θ_x + f(x) • L_V θ(x)`. -/
theorem mlieDerivForm_fun_smul_apply (V : (x : M) → TangentSpace I x)
    {f : M → ℝ} {θ : RoughForm I M F k} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hθ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (θ y)) x) :
    mlieDerivForm V (fun y ↦ f y • θ y) x =
      mvfderiv I f x (V x) • θ x + f x • mlieDerivForm V θ x := by
  let e := extChartAt I x
  let z₀ := e x
  let W : E → E := fun z ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I e.symm V (range I) z
  let fθ : RoughForm I M F k := fun y ↦ f y • θ y
  have hchart : fθ.inChartAt x = fun z ↦ (f ∘ e.symm) z • θ.inChartAt x z := by
    funext z
    ext v
    have h1 : fθ.inChartAt x z v = f (e.symm z) •
        θ (e.symm z) (fun i ↦ mfderivWithin 𝓘(ℝ, E) I e.symm (range I) z (v i)) :=
      RoughForm.inChartAt_apply fθ x z v
    have h2 : ((f ∘ e.symm) z • θ.inChartAt x z) v = f (e.symm z) •
        θ (e.symm z) (fun i ↦ mfderivWithin 𝓘(ℝ, E) I e.symm (range I) z (v i)) := by
      rw [ContinuousAlternatingMap.smul_apply, RoughForm.inChartAt_apply θ x z v]
      rfl
    exact h1.trans h2.symm
  change mlieDerivForm V fθ x = _
  rw [mlieDerivForm_def, hchart]
  have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f ((extChartAt I x).symm z₀) := by
    simpa only [z₀, e, extChartAt_to_inv] using hf
  have hf' : DifferentiableWithinAt ℝ (f ∘ e.symm) (range I) z₀ :=
    (hfx.comp_mdifferentiableWithinAt z₀
      (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x))).differentiableWithinAt
  have hθ' : DifferentiableWithinAt ℝ (θ.inChartAt x) (range I) z₀ :=
    θ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hθ
  have hs : UniqueDiffWithinAt ℝ (range I) z₀ :=
    I.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)
  have hW : W z₀ = V x := VectorField.mpullbackWithin_extChartAt_symm_self V x
  have hmvf : fderivWithin ℝ (f ∘ e.symm) (range I) z₀ (W z₀) = mvfderiv I f x (V x) := by
    rw [hW, hf.mvfderiv]
    rfl
  have hex : (f ∘ e.symm) z₀ = f x := congrArg f (extChartAt_to_inv x)
  have hθz₀ : θ.inChartAt x z₀ = θ x := by
    ext w
    change θ.inChartAt x (extChartAt I x x) w = θ x w
    rw [RoughForm.inChartAt_chart_apply θ x (mem_extChartAt_source x)]
    simp_rw [tangentCoordChange_self (mem_extChartAt_source x)]
  ext v
  have hf_smul : (fun z ↦ (f ∘ e.symm) z • θ.inChartAt x z) = (f ∘ e.symm) • θ.inChartAt x := rfl
  change (lieDerivFormWithin W (fun z ↦ (f ∘ e.symm) z • θ.inChartAt x z) (range I) z₀) v = _
  rw [lieDerivFormWithin_apply, hf_smul, fderivWithin_smul hs hf' hθ', _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, hmvf, hex]
  have hsum : (∑ i, (f x • θ.inChartAt x z₀)
      (Function.update v i (fderivWithin ℝ W (range I) z₀ (v i)))) =
      f x • ∑ i, θ.inChartAt x z₀
        (Function.update v i (fderivWithin ℝ W (range I) z₀ (v i))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousAlternatingMap.smul_apply]
  rw [hsum, add_comm (f x • _), add_assoc, ← smul_add, ← lieDerivFormWithin_apply, hθz₀]
  have hlie : lieDerivFormWithin W (θ.inChartAt x) (range I) z₀ = mlieDerivForm V θ x :=
    (mlieDerivForm_def V θ x).symm
  rw [hlie]
  rfl

/-- Global Leibniz rule for `mlieDerivForm` of a scalar function multiplied by a rough form. -/
theorem mlieDerivForm_fun_smul (V : (x : M) → TangentSpace I x)
    {f : M → ℝ} {θ : RoughForm I M F k}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hθ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (θ y))) :
    mlieDerivForm V (fun y ↦ f y • θ y) =
      fun x ↦ mvfderiv I f x (V x) • θ x + f x • mlieDerivForm V θ x :=
  funext fun x ↦ mlieDerivForm_fun_smul_apply V (hf x) (hθ x)

section Boundaryless

variable [I.Boundaryless] [IsManifold I 2 M]

/-- **Advected form conservation law.**
If a jointly `C¹` time-dependent form `μ : ℝ → RoughForm I M F k` is advected by a jointly `C²`
isotopy `φ` (`∀ t, mpullback I I (φ t) (μ t) = μ 0`), then its material derivative vanishes:
`timeDerivForm μ t + mlieDerivForm (eulerianField I φ t) (μ t) = 0`. -/
theorem timeDerivForm_add_mlieDerivForm_eq_zero_of_mpullback_eq {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {μ : ℝ → RoughForm I M F k}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (μ p.1 p.2)))
    (hadv : ∀ t, mpullback I I (φ t) (μ t) = μ 0) (t : ℝ) :
    timeDerivForm μ t + mlieDerivForm (eulerianField I φ t) (μ t) = 0 := by
  funext y
  set x := (φ t).symm y
  have hxy : φ t x = y := (φ t).apply_symm_apply y
  have hd := hasDerivAt_mpullback_isotopy_at hφ hφ' t x (hxy ▸ hμ (t, y))
  let c₀ : E [⋀^Fin k]→L[ℝ] F := μ 0 x
  have hconst : (fun u ↦ (mpullback I I (φ u) (μ u) x : E [⋀^Fin k]→L[ℝ] F)) =
      fun _ ↦ c₀ :=
    funext fun u ↦ congrFun (hadv u) x
  have hc0 : HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (φ u) (μ u) x) 0 t := by
    rw [hconst]
    exact hasDerivAt_const t c₀
  have h0 : mpullback I I (φ t)
      (timeDerivForm μ t + mlieDerivForm (eulerianField I φ t) (μ t)) x = 0 :=
    hd.unique hc0
  have hφt : MDifferentiable I I (φ t) :=
    (hφ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable two_ne_zero
  have hφt' : MDifferentiable I I (φ t).symm :=
    (hφ'.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable two_ne_zero
  have hsurj : Function.Surjective (mfderiv I I (φ t) x) :=
    fun v ↦ ⟨mfderiv I I (φ t).symm (φ t x) v, mfderiv_right_inv (hφt x) (hφt' (φ t x))
      (funext (φ t).apply_symm_apply) ((φ t).symm_apply_apply x) v⟩
  have hzero : mpullback I I (φ t) (0 : RoughForm I M F k) x = 0 := by
    rw [mpullback_zero]
    rfl
  have heq := (mpullback_apply_eq_mpullback_apply_iff hsurj).1 (h0.trans hzero.symm)
  rwa [hxy] at heq

/-- **Pullback invariance from vanishing material derivative.**
If a jointly `C¹` time-dependent form `μ` satisfies
`∀ t, timeDerivForm μ t + mlieDerivForm (eulerianField I φ t) (μ t) = 0`, then
`mpullback I I (φ t) (μ t) = mpullback I I (φ 0) (μ 0)` for all `t`. -/
theorem mpullback_eq_of_timeDerivForm_add_mlieDerivForm_eq_zero {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    {μ : ℝ → RoughForm I M F k}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (μ p.1 p.2)))
    (hmat : ∀ t, timeDerivForm μ t + mlieDerivForm (eulerianField I φ t) (μ t) = 0)
    (t : ℝ) :
    mpullback I I (φ t) (μ t) = mpullback I I (φ 0) (μ 0) := by
  funext x
  have hd : ∀ s, HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (φ u) (μ u) x) 0 s := by
    intro s
    have h := hasDerivAt_mpullback_isotopy_at hφ hφ' s x (hμ (s, φ s x))
    rw [hmat s, mpullback_zero] at h
    exact h
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end Boundaryless

/-- **Pointwise material Leibniz rule** for `timeDerivForm` and `mlieDerivForm`:
`(∂_t (g θ) + L_V (g θ))(x) = (∂_t g(x) + dg_x (V_x)) • θ_t(x) + g_t(x) • (∂_t θ + L_V θ)(x)`. -/
theorem timeDerivForm_add_mlieDerivForm_fun_smul_apply
    (V : (x : M) → TangentSpace I x) {g : ℝ → M → ℝ} {θ : ℝ → RoughForm I M F k}
    {t : ℝ} {x : M}
    (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hgx : MDifferentiableAt I 𝓘(ℝ, ℝ) (g t) x)
    (hθt : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ θ s x) t)
    (hθx : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (θ t y)) x) :
    (timeDerivForm (fun s y ↦ g s y • θ s y) t +
        mlieDerivForm V (fun y ↦ g t y • θ t y)) x =
      (deriv (fun s ↦ g s x) t + mvfderiv I (g t) x (V x)) • θ t x +
        g t x • (timeDerivForm θ t + mlieDerivForm V (θ t)) x := by
  rw [Pi.add_apply, Pi.add_apply, timeDerivForm_fun_smul_apply hgt hθt,
    mlieDerivForm_fun_smul_apply V hgx hθx, add_smul, smul_add]
  abel

/-- **Material Leibniz rule** for `timeDerivForm` and `mlieDerivForm` with scalar functions. -/
theorem timeDerivForm_add_mlieDerivForm_fun_smul
    (V : (x : M) → TangentSpace I x) {g : ℝ → M → ℝ} {θ : ℝ → RoughForm I M F k} {t : ℝ}
    (hgt : ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hgx : MDifferentiable I 𝓘(ℝ, ℝ) (g t))
    (hθt : ∀ x, DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ θ s x) t)
    (hθx : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (θ t y))) :
    timeDerivForm (fun s y ↦ g s y • θ s y) t + mlieDerivForm V (fun y ↦ g t y • θ t y) =
      (fun x ↦ (deriv (fun s ↦ g s x) t + mvfderiv I (g t) x (V x)) • θ t x) +
        (fun x ↦ g t x • (timeDerivForm θ t + mlieDerivForm V (θ t)) x) :=
  funext fun x ↦ timeDerivForm_add_mlieDerivForm_fun_smul_apply V (hgt x) (hgx x) (hθt x) (hθx x)

/-- If `μ` has zero material derivative and `g • μ` also has zero material derivative, then the
material derivative of `g` annihilates `μ_t(x)`. -/
theorem scalarAdvection_smul_eq_zero_of_materialDeriv_eq_zero
    (V : (x : M) → TangentSpace I x) {g : ℝ → M → ℝ} {μ : ℝ → RoughForm I M F k}
    {t : ℝ} {x : M}
    (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hgx : MDifferentiableAt I 𝓘(ℝ, ℝ) (g t) x)
    (hμt : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ μ s x) t)
    (hμx : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (μ t y)) x)
    (hμ : (timeDerivForm μ t + mlieDerivForm V (μ t)) x = 0)
    (hgμ : (timeDerivForm (fun s y ↦ g s y • μ s y) t +
      mlieDerivForm V (fun y ↦ g t y • μ t y)) x = 0) :
    (deriv (fun s ↦ g s x) t + mvfderiv I (g t) x (V x)) • μ t x = 0 := by
  have hleib := timeDerivForm_add_mlieDerivForm_fun_smul_apply V hgt hgx hμt hμx
  rw [hμ, smul_zero, add_zero] at hleib
  exact hleib.symm.trans hgμ

/-- **Material quotient rule** for scalar functions `f, g : ℝ → M → ℝ` and a form `θ`:
at any point where `g t x ≠ 0`,
`(∂_t + L_V)((f/g) • θ) = ((g (∂_t f + V f) - f (∂_t g + V g)) / g^2) • θ +`
`(f/g) • (∂_t + L_V) θ`. -/
theorem timeDerivForm_add_mlieDerivForm_fun_div_smul_apply
    (V : (x : M) → TangentSpace I x) {f g : ℝ → M → ℝ} {θ : ℝ → RoughForm I M F k}
    {t : ℝ} {x : M}
    (hft : DifferentiableAt ℝ (fun s ↦ f s x) t)
    (hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) (f t) x)
    (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hgx : MDifferentiableAt I 𝓘(ℝ, ℝ) (g t) x)
    (hgne : g t x ≠ 0)
    (hθt : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ θ s x) t)
    (hθx : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (θ t y)) x) :
    (timeDerivForm (fun s y ↦ (f s y / g s y) • θ s y) t +
        mlieDerivForm V (fun y ↦ (f t y / g t y) • θ t y)) x =
      ((g t x * (deriv (fun s ↦ f s x) t + mvfderiv I (f t) x (V x)) -
        f t x * (deriv (fun s ↦ g s x) t + mvfderiv I (g t) x (V x))) / (g t x) ^ 2) • θ t x +
        (f t x / g t x) • (timeDerivForm θ t + mlieDerivForm V (θ t)) x := by
  have hqt : DifferentiableAt ℝ (fun s ↦ f s x / g s x) t := hft.div hgt hgne
  have hqx : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ f t y / g t y) x :=
    (hfx.mul (hgx.inv hgne)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f t y) (g t y)).symm)
  have hleib := timeDerivForm_add_mlieDerivForm_fun_smul_apply V (g := fun s y ↦ f s y / g s y)
    hqt hqx hθt hθx
  have hdt : deriv (fun s ↦ f s x / g s x) t =
      (deriv (fun s ↦ f s x) t * g t x - f t x * deriv (fun s ↦ g s x) t) / (g t x) ^ 2 :=
    deriv_div hft hgt hgne
  have hdx : mvfderiv I (fun y ↦ f t y / g t y) x (V x) =
      (mvfderiv I (f t) x (V x) * g t x - f t x * mvfderiv I (g t) x (V x)) / (g t x) ^ 2 := by
    have hmul : (fun y ↦ f t y / g t y) = f t * (g t)⁻¹ :=
      funext fun y ↦ div_eq_mul_inv (f t y) (g t y)
    rw [hmul]
    have hm := congrArg (· (V x)) (mvfderiv_mul hfx (hgx.inv hgne))
    have hinv : mvfderiv I ((g t)⁻¹) x = (-(g t x ^ 2)⁻¹) • mvfderiv I (g t) x := by
      have hc : mvfderiv I ((g t)⁻¹) x = deriv Inv.inv (g t x) • mvfderiv I (g t) x :=
        mvfderiv_scalar_comp (φ := Inv.inv) hgx (differentiableAt_inv hgne)
      rw [hc, deriv_inv']
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      hinv, _root_.smul_apply, smul_eq_mul] at hm
    rw [hm, Pi.inv_apply]
    field_simp [hgne]
    ring
  rw [hleib, hdt, hdx]
  congr 2
  ring

/-- **Quotient conservation law for advected densities.**
If `μ`, `f • μ`, and `g • μ` all have vanishing material derivative at `(t, x)` with `μ t x ≠ 0`
and `g t x ≠ 0`, then `(f / g) • μ` also has vanishing material derivative at `(t, x)`. -/
theorem timeDerivForm_add_mlieDerivForm_fun_div_smul_eq_zero
    (V : (x : M) → TangentSpace I x) {f g : ℝ → M → ℝ} {μ : ℝ → RoughForm I M F k}
    {t : ℝ} {x : M}
    (hft : DifferentiableAt ℝ (fun s ↦ f s x) t)
    (hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) (f t) x)
    (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hgx : MDifferentiableAt I 𝓘(ℝ, ℝ) (g t) x)
    (hgne : g t x ≠ 0)
    (hμt : DifferentiableAt ℝ (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ μ s x) t)
    (hμx : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (μ t y)) x)
    (hμne : μ t x ≠ 0)
    (hμ : (timeDerivForm μ t + mlieDerivForm V (μ t)) x = 0)
    (hfμ : (timeDerivForm (fun s y ↦ f s y • μ s y) t +
      mlieDerivForm V (fun y ↦ f t y • μ t y)) x = 0)
    (hgμ : (timeDerivForm (fun s y ↦ g s y • μ s y) t +
      mlieDerivForm V (fun y ↦ g t y • μ t y)) x = 0) :
    (timeDerivForm (fun s y ↦ (f s y / g s y) • μ s y) t +
      mlieDerivForm V (fun y ↦ (f t y / g t y) • μ t y)) x = 0 := by
  have hdf := smul_eq_zero.1
    (scalarAdvection_smul_eq_zero_of_materialDeriv_eq_zero V hft hfx hμt hμx hμ hfμ)
  have hdg := smul_eq_zero.1
    (scalarAdvection_smul_eq_zero_of_materialDeriv_eq_zero V hgt hgx hμt hμx hμ hgμ)
  have hf0 : deriv (fun s ↦ f s x) t + mvfderiv I (f t) x (V x) = 0 := hdf.resolve_right hμne
  have hg0 : deriv (fun s ↦ g s x) t + mvfderiv I (g t) x (V x) = 0 := hdg.resolve_right hμne
  rw [timeDerivForm_add_mlieDerivForm_fun_div_smul_apply V hft hfx hgt hgx hgne hμt hμx,
    hf0, hg0, hμ]
  simp

end AdvectionAndQuotient

/-! ### 6. Moving-frame isotopy decomposition and transport intertwining -/

section MovingFrame

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

omit [IsManifold I 2 M] in
/-- **Moving-frame Eulerian velocity decomposition.**
For two jointly `C²` isotopies `O, ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)` and `φ t := (ψ t).trans (O t)`
(so `φ t y = O t (ψ t y)`), the Eulerian velocity of `φ` at `O t y` splits as
`X_φ(t, O_t y) = X_O(t, O_t y) + d(O_t)_y (X_ψ(t, y))`. -/
theorem movingFrame_eulerianField_eq {O ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ O p.1 p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2))
    (t : ℝ) (y : M) :
    eulerianField I (fun u ↦ ((ψ u).trans (O u)).toEquiv) t (O t y) =
      eulerianField I (fun u ↦ (O u).toEquiv) t (O t y) +
        mfderiv I I (O t) y (eulerianField I (fun u ↦ (ψ u).toEquiv) t y) := by
  have hO_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ O p.1 p.2) (t, y) :=
    (hO (t, y)).mdifferentiableAt two_ne_zero
  have hψ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u ((ψ t).symm y)) t :=
    ((hψ.comp (contMDiff_id.prodMk contMDiff_const)) t).mdifferentiableAt two_ne_zero
  exact eulerianField_trans hO_at hψ_at

variable [I.Boundaryless]

/-- **Moving-frame transport intertwining.**
For jointly `C²` isotopies `O, ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)` with `φ t := (ψ t).trans (O t)` and any
jointly `C²` time-dependent form `α : ℝ → RoughForm I M F k`,
`∂_t (O_t^* α_t) + L_{X_ψ(t)} (O_t^* α_t) = O_t^* (∂_t α_t + L_{X_φ(t)} α_t)`. -/
theorem movingFrame_materialDeriv_mpullback {O ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hψ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (ψ p.1).symm p.2))
    {α : ℝ → RoughForm I M F k}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    (t : ℝ) :
    timeDerivForm (fun u ↦ mpullback I I (O u) (α u)) t +
        mlieDerivForm (eulerianField I (fun u ↦ (ψ u).toEquiv) t)
          (mpullback I I (O t) (α t)) =
      mpullback I I (O t)
        (timeDerivForm α t +
          mlieDerivForm (eulerianField I (fun u ↦ ((ψ u).trans (O u)).toEquiv) t) (α t)) := by
  let ψe : ℝ → M ≃ M := fun u ↦ (ψ u).toEquiv
  let φ : ℝ → M ≃ M := fun u ↦ ((ψ u).trans (O u)).toEquiv
  have hψe : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψe p.1 p.2) := hψ
  have hψe' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (ψe p.1).symm p.2) := hψ'
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2) :=
    hO.comp (contMDiff_fst.prodMk hψ)
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2) :=
    hψ'.comp (contMDiff_fst.prodMk hO')
  let β : ℝ → RoughForm I M F k := fun u ↦ mpullback I I (O u) (α u)
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2 (β p.1 p.2)) := by
    dsimp only [β]
    exact contMDiff_mpullback_timeDependentForm (φ := fun u ↦ (O u : M → M)) (m := 1) (n := 2)
      hO (hα.of_le one_le_two) le_rfl
  have hψd (u : ℝ) : MDifferentiable I I (ψ u) := (ψ u).mdifferentiable (by simp)
  have hOd (u : ℝ) : MDifferentiable I I (O u) := (O u).mdifferentiable (by simp)
  have hpull_eq (u : ℝ) : mpullback I I (φ u) (α u) = mpullback I I (ψe u) (β u) :=
    mpullback_comp (hψd u) (hOd u) (α u)
  have heq_pull : mpullback I I (ψe t)
      (timeDerivForm β t + mlieDerivForm (eulerianField I ψe t) (β t)) =
      mpullback I I (ψe t) (mpullback I I (O t)
        (timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t))) := by
    funext x
    have hd1 := hasDerivAt_mpullback_isotopy hφ hφ' hα t x
    have hd2 := hasDerivAt_mpullback_isotopy_at hψe hψe' t x (hβ (t, ψe t x))
    rw [(funext fun u ↦ congrFun (hpull_eq u) x :
      (fun u ↦ (mpullback I I (φ u) (α u) x : E [⋀^Fin k]→L[ℝ] F)) =
        fun u ↦ mpullback I I (ψe u) (β u) x)] at hd1
    rw [hd2.unique hd1]
    exact congrFun (mpullback_comp (hψd t) (hOd t)
      (timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t))) x
  have hsurj : ∀ x, Function.Surjective (mfderiv I I (ψe t) x) :=
    fun x v ↦ ⟨mfderiv I I (ψ t).symm (ψ t x) v, mfderiv_right_inv (hψd t x)
      ((ψ t).symm.mdifferentiable (by simp) (ψ t x))
      (funext (ψ t).apply_symm_apply) ((ψ t).symm_apply_apply x) v⟩
  exact mpullback_injective_of_surjective (ψe t).surjective hsurj heq_pull

/-- **Moving-frame Kelvin circulation theorem.**
Under the moving-frame decomposition `φ t := (ψ t).trans (O t)`, if
`timeDerivForm α t + mlieDerivForm (eulerianField I φ t) (α t)` equals
`mextDeriv (RoughForm.ofFunction I (f t))` for `C¹` functions `f t : M → F`, then for any closed
`C¹` loop `γ₀` (`γ₀ a = γ₀ b`), `pathIntegral (mpullback I I (O t) (α t)) (ψ t ∘ γ₀) a b` is
constant in `t`. -/
theorem movingFrame_kelvinCirculation_const [CompleteSpace F] {O ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hψ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (ψ p.1).symm p.2))
    {α : ℝ → RoughForm I M F 1}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) p.2 (α p.1 p.2)))
    {γ₀ : ℝ → M} (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₀) {a b : ℝ} (hloop : γ₀ a = γ₀ b)
    (f : ℝ → M → F) (hf : ∀ t, ContMDiff I 𝓘(ℝ, F) 1 (f t))
    (hexact : ∀ t,
      timeDerivForm α t +
        mlieDerivForm (eulerianField I (fun u ↦ ((ψ u).trans (O u)).toEquiv) t) (α t) =
      mextDeriv (RoughForm.ofFunction I (f t)))
    (t : ℝ) :
    pathIntegral (mpullback I I (O t) (α t)) (ψ t ∘ γ₀) a b =
      pathIntegral (mpullback I I (O 0) (α 0)) (ψ 0 ∘ γ₀) a b := by
  let φ : ℝ → M ≃ M := fun u ↦ ((ψ u).trans (O u)).toEquiv
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2) :=
    hO.comp (contMDiff_fst.prodMk hψ)
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ (φ p.1).symm p.2) :=
    hψ'.comp (contMDiff_fst.prodMk hO')
  have hγ₀d : MDifferentiable 𝓘(ℝ, ℝ) I γ₀ := hγ₀.mdifferentiable one_ne_zero
  have hrew (u : ℝ) :
      pathIntegral (mpullback I I (O u) (α u)) (ψ u ∘ γ₀) a b = pathIntegral (α u) (φ u ∘ γ₀) a b :=
    pathIntegral_mpullback (α u) (f := O u) (γ := ψ u ∘ γ₀) (a := a) (b := b)
      (fun s _ ↦ (O u).mdifferentiable (by simp) (ψ u (γ₀ s)))
      (fun s _ ↦ ((ψ u).mdifferentiable (by simp) (γ₀ s)).comp s (hγ₀d s))
  rw [hrew t, hrew 0]
  exact kelvinCirculation_const_of_exact hφ hφ' hα hγ₀ hloop f hf hexact t

end MovingFrame
end ExteriorCalculus
