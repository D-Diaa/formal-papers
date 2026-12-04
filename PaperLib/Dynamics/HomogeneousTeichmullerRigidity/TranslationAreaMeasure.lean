module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RelativePeriodBasis
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Orientation.Atlas

/-!
# Translation Area Forms, Canonical Orientation, Flat Area, and Area Measure

Under standard Lean axioms, differential-form, orientation, and measure infrastructure for marked
`Dynamics.TranslationStructure`s on a compact connected smooth surface `S₀`:

1. **Nonvanishing off marked points, real/imaginary/area forms, and flat frame**:
   proves that `α.complexOneForm` has vanishing order `0` (hence is nonvanishing) outside
   `Set.range p₀` and order `κ i` at `p₀ i`, defines the closed smooth real `1`-forms
   `Dynamics.reForm`, `Dynamics.imForm`, the area `2`-form `Dynamics.areaForm`, the base pullback
   `Dynamics.baseAreaForm`, and the canonical flat frame `Dynamics.complexHorizontalVec` and
   `Dynamics.complexVerticalVec`.
2. **Canonical orientation, `flatArea`, `areaMeasure`, and diffeomorphism/linear laws**:
   defines `Dynamics.complexSurfaceOrientation`, `Dynamics.flatArea`, and `Dynamics.areaMeasure`,
   proves `Dynamics.integral_areaMeasure_eq_integralTopForm`, `Dynamics.flatArea_pos`,
   `Dynamics.areaMeasure_univ`, `Dynamics.isOpenPosMeasure_areaMeasure`, and orientation, area,
   and measure transformation laws under marked `C¹`-diffeomorphisms and positive-determinant
   linear deformations.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 1. Nonvanishing off marked points, real/imaginary/area forms, and flat frame -/

section NonvanishingAndForms

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Linear combination identity for evaluating a continuous alternating `1`-form on `Fin 1`. -/
lemma altMap_fin1_smul_add {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (φ : E [⋀^Fin 1]→L[ℝ] F) (a b : ℝ) (u v : E) :
    φ ![a • u + b • v] = a • φ ![u] + b • φ ![v] := by
  have hvec : (![a • u + b • v] : Fin 1 → E) =
      Function.update (![u] : Fin 1 → E) 0 (a • u + b • v) := by
    ext i; fin_cases i; rfl
  have hu1 : Function.update (![u] : Fin 1 → E) 0 (a • u) = ![a • u] := by
    ext i; fin_cases i; rfl
  have hu2 : Function.update (![u] : Fin 1 → E) 0 (b • v) = ![b • v] := by
    ext i; fin_cases i; rfl
  have hu2' : Function.update (![v] : Fin 1 → E) 0 (b • v) = ![b • v] := by
    ext i; fin_cases i; rfl
  have hu10 : Function.update (![u] : Fin 1 → E) 0 u = ![u] := by
    ext i; fin_cases i; rfl
  have hu20 : Function.update (![v] : Fin 1 → E) 0 v = ![v] := by
    ext i; fin_cases i; rfl
  rw [hvec, φ.map_update_add, hu1, hu2, ← hu1, φ.map_update_smul, hu10,
    ← hu2', φ.map_update_smul, hu20]

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Every nonempty open subset of `S₀` meets `(Set.range p₀)ᶜ`. -/
theorem exists_notMem_range_of_isOpen {U : Set S₀} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, x ∉ Set.range p₀ := by
  obtain ⟨x₁, hx₁U⟩ := hUne
  by_contra h
  push Not at h
  have hfin : U.Finite := (Set.finite_range p₀).subset h
  set e := chartAt ℂ x₁
  have hopen_img : IsOpen (e '' (U ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hUo.inter e.open_source) inter_subset_right
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen_img (e x₁)
    ⟨x₁, ⟨hx₁U, mem_chart_source ℂ x₁⟩, rfl⟩
  have hinf : (Metric.ball (e x₁) r).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ e x₁ + ((r / (n + 2 : ℝ) : ℝ) : ℂ)) := by
      intro a b hab
      dsimp only at hab
      have h2 : r / (a + 2 : ℝ) = r / (b + 2 : ℝ) :=
        Complex.ofReal_injective (add_left_cancel hab)
      have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        field_simp [show (a : ℝ) + 2 ≠ 0 by positivity,
          show (b : ℝ) + 2 ≠ 0 by positivity] at h2
        nlinarith
      exact_mod_cast add_right_cancel h3
    refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hrpos (by linarith)
  exact hinf (((hfin.subset inter_subset_left).image e).subset hrball)

/-- The holomorphic `1`-form of a `TranslationStructure` has finite order everywhere. -/
theorem complexOneForm_order_ne_top (α : TranslationStructure S₀ p₀ κ) (x : ComplexSurface α) :
    α.complexOneForm.order x ≠ ⊤ := by
  intro htop
  have hzero : α.complexOneForm = 0 :=
    (TauCeti.RiemannSurface.OneForm.order_eq_top_iff_eq_zero
      α.complexOneForm_holomorphic x).mp htop
  obtain ⟨y, hy⟩ := α.ne_zero
  exact hy (congrFun hzero y)

private lemma finsupp_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (⟨⟨fun g : α →₀ M ↦ g a, rfl⟩, fun _ _ ↦ rfl⟩ : (α →₀ M) →+ M) f s

/-- Outside `Set.range p₀`, `α.complexOneForm` has vanishing order `0`. -/
theorem complexOneForm_order_eq_zero_of_notMem_range (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) :
    α.complexOneForm.order (toComplexSurface α x) = 0 := by
  have hmer : ∀ y : ComplexSurface α, α.complexOneForm.MeromorphicAt y :=
    fun y ↦ (α.complexOneForm_holomorphic y).meromorphicAt
  have hcoe := TauCeti.RiemannSurface.OneForm.coe_coeff_divisor hmer
    (complexOneForm_order_ne_top α (toComplexSurface α x))
  rw [← hcoe]
  have hdiv : TauCeti.AlgebraicGeometry.WeilDivisor.coeff α.complexOneForm.divisor
      (toComplexSurface α x) = 0 := by
    have hdiv_eq : α.complexOneForm.divisor =
        ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint
          (toComplexSurface α (p₀ i)) := α.divisor_eq
    rw [hdiv_eq]
    change (∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint
      (toComplexSurface α (p₀ i))) (toComplexSurface α x) = 0
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : toComplexSurface α x ≠ toComplexSurface α (p₀ i) :=
      fun h ↦ hx ⟨i, h.symm⟩
    simpa [TauCeti.AlgebraicGeometry.WeilDivisor.coeff] using
      congrArg ((κ i : ℤ) * ·) (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne)
  rw [hdiv]
  rfl

/-- At an injectively marked point `p₀ i`, `α.complexOneForm` has vanishing order `κ i`. -/
theorem complexOneForm_order_at_marked (hp₀ : Function.Injective p₀)
    (α : TranslationStructure S₀ p₀ κ) (i : Fin m) :
    α.complexOneForm.order (toComplexSurface α (p₀ i)) = (κ i : ℤ) := by
  have hmer : ∀ y : ComplexSurface α, α.complexOneForm.MeromorphicAt y :=
    fun y ↦ (α.complexOneForm_holomorphic y).meromorphicAt
  have hcoe := TauCeti.RiemannSurface.OneForm.coe_coeff_divisor hmer
    (complexOneForm_order_ne_top α (toComplexSurface α (p₀ i)))
  rw [← hcoe]
  have hdiv : TauCeti.AlgebraicGeometry.WeilDivisor.coeff α.complexOneForm.divisor
      (toComplexSurface α (p₀ i)) = (κ i : ℤ) := by
    have hdiv_eq : α.complexOneForm.divisor =
        ∑ j : Fin m, (κ j : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint
          (toComplexSurface α (p₀ j)) := α.divisor_eq
    rw [hdiv_eq]
    change (∑ j : Fin m, (κ j : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint
      (toComplexSurface α (p₀ j))) (toComplexSurface α (p₀ i)) = (κ i : ℤ)
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
    · simpa [TauCeti.AlgebraicGeometry.WeilDivisor.coeff] using
        congrArg ((κ i : ℤ) * ·)
          (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self (toComplexSurface α (p₀ i)))
    · intro j _ hji
      have hne : toComplexSurface α (p₀ i) ≠ toComplexSurface α (p₀ j) :=
        fun h ↦ hji (hp₀ h).symm
      simpa [TauCeti.AlgebraicGeometry.WeilDivisor.coeff] using
        congrArg ((κ j : ℤ) * ·) (TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiv]

/-- In any chart `e` of the maximal complex atlas of `ComplexSurface α`, the coefficient of
`α.complexOneForm` is nonvanishing outside `Set.range p₀`. -/
theorem complexOneForm_coeff_ne_zero_of_notMem_range (α : TranslationStructure S₀ p₀ κ)
    {e : OpenPartialHomeomorph (ComplexSurface α) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (ComplexSurface α))
    {x : S₀} (hx : x ∉ Set.range p₀) (hxs : toComplexSurface α x ∈ e.source) :
    α.complexOneForm.coeff e (e (toComplexSurface α x)) ≠ 0 := by
  have hana : AnalyticAt ℂ (α.complexOneForm.coeff e) (e (toComplexSurface α x)) :=
    (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas he hxs).mp
      (α.complexOneForm_holomorphic (toComplexSurface α x))
  have hord : meromorphicOrderAt (α.complexOneForm.coeff e) (e (toComplexSurface α x)) = 0 := by
    rw [← α.complexOneForm.order_eq_of_mem_maximalAtlas he hxs]
    exact complexOneForm_order_eq_zero_of_notMem_range α hx
  rw [hana.meromorphicOrderAt_eq] at hord
  have hord0 : analyticOrderAt (α.complexOneForm.coeff e) (e (toComplexSurface α x)) = 0 := by
    have hnat : analyticOrderAt (α.complexOneForm.coeff e) (e (toComplexSurface α x)) ≠ ⊤ := by
      intro ht; simp [ht] at hord
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hnat
    rw [← hk] at hord ⊢
    change ((k : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) at hord
    have hk0 : k = 0 := by exact_mod_cast WithTop.coe_injective hord
    rw [hk0]; rfl
  exact hana.analyticOrderAt_eq_zero.mp hord0

/-- Outside `Set.range p₀`, `α.complexOneForm` is nonzero at every point. -/
theorem complexOneForm_ne_zero_of_notMem_range (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) :
    α.complexOneForm (toComplexSurface α x) ≠ 0 := by
  intro h0
  have hc := (α.complexOneForm.coeff_eq_iff
    (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x))
    (mem_chart_source ℂ (toComplexSurface α x))).mpr (by rw [zero_smul, h0])
  exact complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x)) hx
    (mem_chart_source ℂ (toComplexSurface α x)) hc

/-- Real part `Re(η)` of a holomorphic `1`-form as a real-valued `1`-form on `(M, 𝓘(ℝ, ℂ))`. -/
def reForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) : TauCeti.RoughForm 𝓘(ℝ, ℂ) M ℝ 1 :=
  TauCeti.RoughForm.mapCoeff Complex.reCLM (holomorphicRealOneForm η)

/-- Imaginary part `Im(η)` of a holomorphic `1`-form as a real-valued `1`-form on
`(M, 𝓘(ℝ, ℂ))`. -/
def imForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) : TauCeti.RoughForm 𝓘(ℝ, ℂ) M ℝ 1 :=
  TauCeti.RoughForm.mapCoeff Complex.imCLM (holomorphicRealOneForm η)

/-- Translation area `2`-form `Re(η) ∧ Im(η)` of a holomorphic `1`-form on `(M, 𝓘(ℝ, ℂ))`. -/
def areaForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) : TauCeti.RoughForm 𝓘(ℝ, ℂ) M ℝ 2 :=
  (reForm η).wedge (imForm η)

/-- Pullback of `areaForm α.complexOneForm` to the base smooth structure on `S₀`. -/
def baseAreaForm (α : TranslationStructure S₀ p₀ κ) : TauCeti.RoughForm 𝓘(ℝ, ℂ) S₀ ℝ 2 :=
  TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (areaForm α.complexOneForm)

@[simp] lemma reForm_apply {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) :
    reForm η x v = (holomorphicRealCovector η x (v 0)).re := by
  rw [reForm, TauCeti.RoughForm.mapCoeff_apply, holomorphicRealOneForm_apply]; rfl

@[simp] lemma imForm_apply {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) :
    imForm η x v = (holomorphicRealCovector η x (v 0)).im := by
  rw [imForm, TauCeti.RoughForm.mapCoeff_apply, holomorphicRealOneForm_apply]; rfl

@[simp] lemma areaForm_apply_pair {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (η : TauCeti.RiemannSurface.OneForm M) (x : M) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    areaForm η x ![v, w] =
      (holomorphicRealCovector η x v).re * (holomorphicRealCovector η x w).im -
        (holomorphicRealCovector η x w).re * (holomorphicRealCovector η x v).im := by
  rw [areaForm, TauCeti.RoughForm.wedge_apply_one_one, reForm_apply, reForm_apply,
    imForm_apply, imForm_apply]
  rfl

@[simp] lemma baseAreaForm_apply_pair (α : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    baseAreaForm α x ![v, w] =
      α.realCovector x v 0 * α.realCovector x w 1 -
        α.realCovector x w 0 * α.realCovector x v 1 := by
  rw [baseAreaForm, TauCeti.mpullback_apply]
  have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) x (![v, w] i)) =
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) x v,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) x w] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, areaForm_apply_pair]
  rfl

lemma isSmoothForm_reForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) ∞ (reForm η) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  exact (isSmoothForm_holomorphicRealOneForm η hhol).mapCoeff Complex.reCLM

lemma isSmoothForm_imForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) ∞ (imForm η) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  exact (isSmoothForm_holomorphicRealOneForm η hhol).mapCoeff Complex.imCLM

lemma isSmoothForm_areaForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) ∞ (areaForm η) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  exact (isSmoothForm_reForm η hhol).wedge (isSmoothForm_imForm η hhol)

lemma isSmoothForm_baseAreaForm (α : TranslationStructure S₀ p₀ κ) :
    TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (baseAreaForm α) := by
  have harea : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (areaForm α.complexOneForm) :=
    (isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le (by simp)
  exact harea.mpullback (by simpa using contMDiff_toComplexSurface α)

lemma mextDeriv_reForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.mextDeriv (reForm η) = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  rw [reForm, TauCeti.mextDeriv_mapCoeff Complex.reCLM
      ((isSmoothForm_holomorphicRealOneForm η hhol).of_le (by simp)),
    mextDeriv_holomorphicRealOneForm η hhol, TauCeti.RoughForm.mapCoeff_zero]

lemma mextDeriv_imForm {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.mextDeriv (imForm η) = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  rw [imForm, TauCeti.mextDeriv_mapCoeff Complex.imCLM
      ((isSmoothForm_holomorphicRealOneForm η hhol).of_le (by simp)),
    mextDeriv_holomorphicRealOneForm η hhol, TauCeti.RoughForm.mapCoeff_zero]

/-- Applying a continuous linear map `L` to the coefficients commutes with
`TauCeti.pathClassIntegral` for closed `C¹` `1`-forms. -/
private lemma pathClassIntegral_mapCoeff
    {M F G : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) {φ : TauCeti.RoughForm 𝓘(ℝ, ℂ) M F 1}
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1 φ) (hcl : TauCeti.mextDeriv φ = 0)
    {x y : M} (q : Path.Homotopic.Quotient x y) :
    TauCeti.pathClassIntegral (TauCeti.RoughForm.mapCoeff L φ) q =
      L (TauCeti.pathClassIntegral φ q) := by
  induction q with | mk γ =>
  have hLφ : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1 (TauCeti.RoughForm.mapCoeff L φ) := hφ.mapCoeff L
  have hLcl : TauCeti.mextDeriv (TauCeti.RoughForm.mapCoeff L φ) = 0 := by
    rw [TauCeti.mextDeriv_mapCoeff L hφ, hcl, TauCeti.RoughForm.mapCoeff_zero]
  have hp := TauCeti.PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hcl
  obtain ⟨Γ, hΓγ, -⟩ := hp.exists_path_lifts γ.toContinuousMap
    (TauCeti.PrimitiveSpace.graph φ 0 x) (by simp)
  have hΓγ' (t : unitInterval) : TauCeti.PrimitiveSpace.proj φ (Γ t) = γ t := congrFun hΓγ t
  let Λ (t : unitInterval) : TauCeti.PrimitiveSpace (TauCeti.RoughForm.mapCoeff L φ) :=
    TauCeti.PrimitiveSpace.graph _ (fun _ ↦ L (TauCeti.PrimitiveSpace.value φ (Γ t))) (γ t)
  have hΛ : Continuous Λ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    obtain ⟨g, _, U, hxU, hgU, c, hc⟩ :=
      TauCeti.PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hφ hcl
        Γ.continuous.continuousAt (t := t₀)
    have hLg : TauCeti.IsPrimitiveOn (TauCeti.RoughForm.mapCoeff L φ)
        (fun z ↦ L (g z) + L c) U := by
      refine ⟨hgU.isOpen, ?_, fun z hz ↦ ?_⟩
      · exact (((L.contDiff (n := 1)).contMDiff.mdifferentiable one_ne_zero).mdifferentiableOn
          (s := Set.univ).comp hgU.mdifferentiableOn (fun _ _ ↦ Set.mem_univ _)).add
          mdifferentiableOn_const
      · ext v
        have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) g z :=
          (hgU.mdifferentiableOn z hz).mdifferentiableAt (hgU.isOpen.mem_nhds hz)
        have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) (fun w ↦ L (g w) + L c) z =
            L.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) g z) := by
          have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, G)) z
            ((L.hasFDerivAt.add_const (L c)).hasMFDerivAt.mdifferentiableAt) hgd
          rw [(L.hasFDerivAt.add_const (L c)).hasMFDerivAt.mfderiv] at h1
          exact h1
        rw [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          TauCeti.RoughForm.mapCoeff_apply, ← hgU.mextDeriv_eq z hz,
          TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hcomp]
        rfl
    refine TauCeti.PrimitiveSpace.continuousAt_of_eventually_value_eq
      (by simp only [Λ, TauCeti.PrimitiveSpace.proj_graph]; exact γ.continuous.continuousAt)
      hLg (by simpa only [Λ, TauCeti.PrimitiveSpace.proj_graph, ← hΓγ'] using hxU) ?_
    filter_upwards [hc] with s hs
    simp only [Λ, TauCeti.PrimitiveSpace.value_graph, TauCeti.PrimitiveSpace.proj_graph, hs.2,
      hΓγ', map_add]
  rw [TauCeti.pathClassIntegral_mk_eq_sub hLφ hLcl hΛ
      fun t ↦ TauCeti.PrimitiveSpace.proj_graph (γ t),
    TauCeti.pathClassIntegral_mk_eq_sub hφ hcl Γ.continuous hΓγ', map_sub]
  simp [Λ, TauCeti.PrimitiveSpace.value_graph]

/-- Path-class integral of `reForm η` equals the real part of `holomorphicPathPeriod η`. -/
theorem pathClassIntegral_reForm {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x)
    {x y : M} (q : Path.Homotopic.Quotient x y) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.pathClassIntegral (reForm η) q = (holomorphicPathPeriod η q).re := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  exact pathClassIntegral_mapCoeff Complex.reCLM
    ((isSmoothForm_holomorphicRealOneForm η hhol).of_le (by simp))
    (mextDeriv_holomorphicRealOneForm η hhol) q

/-- Path-class integral of `imForm η` equals the imaginary part of `holomorphicPathPeriod η`. -/
theorem pathClassIntegral_imForm {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (hhol : ∀ x, η.HolomorphicAt x)
    {x y : M} (q : Path.Homotopic.Quotient x y) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
    TauCeti.pathClassIntegral (imForm η) q = (holomorphicPathPeriod η q).im := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_infty_of_complex_one
  exact pathClassIntegral_mapCoeff Complex.imCLM
    ((isSmoothForm_holomorphicRealOneForm η hhol).of_le (by simp))
    (mextDeriv_holomorphicRealOneForm η hhol) q

/-- Canonical horizontal unit vector field on `ComplexSurface α` (equal to `ω⁻¹(1)` off
`Set.range p₀` and `0` at zeros of `ω`). -/
def complexHorizontalVec (α : TranslationStructure S₀ p₀ κ) (x : ComplexSurface α) :
    TangentSpace 𝓘(ℝ, ℂ) x :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ x
    ((α.complexOneForm.coeff (chartAt ℂ x) (chartAt ℂ x x))⁻¹)

/-- Canonical vertical unit vector field on `ComplexSurface α` (equal to `ω⁻¹(i)` off
`Set.range p₀` and `0` at zeros of `ω`). -/
def complexVerticalVec (α : TranslationStructure S₀ p₀ κ) (x : ComplexSurface α) :
    TangentSpace 𝓘(ℝ, ℂ) x :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ x
    (Complex.I / α.complexOneForm.coeff (chartAt ℂ x) (chartAt ℂ x x))

lemma holomorphicRealCovector_complexHorizontalVec (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) :
    holomorphicRealCovector α.complexOneForm (toComplexSurface α x)
      (complexHorizontalVec α (toComplexSurface α x)) = 1 := by
  rw [complexHorizontalVec,
    holomorphicRealCovector_symmL α.complexOneForm (toComplexSurface α x)
      (mem_chart_source ℂ (toComplexSurface α x))]
  exact mul_inv_cancel₀ (complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x)) hx
    (mem_chart_source ℂ (toComplexSurface α x)))

lemma holomorphicRealCovector_complexVerticalVec (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) :
    holomorphicRealCovector α.complexOneForm (toComplexSurface α x)
      (complexVerticalVec α (toComplexSurface α x)) = Complex.I := by
  rw [complexVerticalVec,
    holomorphicRealCovector_symmL α.complexOneForm (toComplexSurface α x)
      (mem_chart_source ℂ (toComplexSurface α x))]
  exact mul_div_cancel₀ Complex.I (complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x)) hx
    (mem_chart_source ℂ (toComplexSurface α x)))

/-- Outside `Set.range p₀`, `holomorphicRealCovector α.complexOneForm` is injective on the tangent
space. -/
lemma holomorphicRealCovector_injective_of_notMem_range (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) :
    Function.Injective (holomorphicRealCovector α.complexOneForm (toComplexSurface α x)) := by
  intro v₁ v₂ hEq
  have h1 := holomorphicRealCovector_eq_coeff_mul_mfderiv α.complexOneForm (toComplexSurface α x)
    (mem_chart_source ℂ (toComplexSurface α x)) v₁
  have h2 := holomorphicRealCovector_eq_coeff_mul_mfderiv α.complexOneForm (toComplexSurface α x)
    (mem_chart_source ℂ (toComplexSurface α x)) v₂
  have hne := complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x)) hx
    (mem_chart_source ℂ (toComplexSurface α x))
  have hmf : tangentSpaceCastModel 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x) (toComplexSurface α x))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x)) (toComplexSurface α x) v₁) =
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x) (toComplexSurface α x))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x)) (toComplexSurface α x) v₂) :=
    mul_left_cancel₀ hne (h1.symm.trans (hEq.trans h2))
  have hmf' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x)) (toComplexSurface α x) v₁ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x)) (toComplexSurface α x) v₂ :=
    (tangentSpaceCastModel 𝓘(ℝ, ℂ)
      (chartAt ℂ (toComplexSurface α x) (toComplexSurface α x))).injective hmf
  have htriv : ∀ v : TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface α x),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toComplexSurface α x)) (toComplexSurface α x) v = v :=
    fun v ↦ by
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source ℂ (toComplexSurface α x))]
      exact tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (x := toComplexSurface α x)
        (z := toComplexSurface α x) (v := (v : ℂ))
        (mem_extChartAt_source (toComplexSurface α x))
  rwa [htriv v₁, htriv v₂] at hmf'

/-- Outside `Set.range p₀`, every tangent vector decomposes in the flat frame `(H, V)`. -/
lemma tangent_eq_re_smul_horiz_add_im_smul_vert (α : TranslationStructure S₀ p₀ κ)
    {x : S₀} (hx : x ∉ Set.range p₀) (v : TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface α x)) :
    v = (holomorphicRealCovector α.complexOneForm (toComplexSurface α x) v).re •
          complexHorizontalVec α (toComplexSurface α x) +
        (holomorphicRealCovector α.complexOneForm (toComplexSurface α x) v).im •
          complexVerticalVec α (toComplexSurface α x) := by
  apply holomorphicRealCovector_injective_of_notMem_range α hx
  rw [map_add, map_smul, map_smul, holomorphicRealCovector_complexHorizontalVec α hx,
    holomorphicRealCovector_complexVerticalVec α hx, Complex.real_smul, Complex.real_smul,
    mul_one, Complex.re_add_im]

/-- In any local chart `chartAt ℂ x₀`, `complexHorizontalVec` agrees on `source \ range p₀` with
the trivialization frame divided by `coeff`. -/
lemma complexHorizontalVec_eq_symmL (α : TranslationStructure S₀ p₀ κ) (x₀ : ComplexSurface α)
    {y : S₀} (hy : y ∉ Set.range p₀) (hys : toComplexSurface α y ∈ (chartAt ℂ x₀).source) :
    complexHorizontalVec α (toComplexSurface α y) =
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ (toComplexSurface α y)
        ((α.complexOneForm.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ (toComplexSurface α y)))⁻¹) := by
  apply holomorphicRealCovector_injective_of_notMem_range α hy
  rw [holomorphicRealCovector_complexHorizontalVec α hy,
    holomorphicRealCovector_symmL α.complexOneForm x₀ hys]
  exact (mul_inv_cancel₀ (complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas x₀) hy hys)).symm

/-- In any local chart `chartAt ℂ x₀`, `complexVerticalVec` agrees on `source \ range p₀` with
`i / coeff` in the trivialization frame. -/
lemma complexVerticalVec_eq_symmL (α : TranslationStructure S₀ p₀ κ) (x₀ : ComplexSurface α)
    {y : S₀} (hy : y ∉ Set.range p₀) (hys : toComplexSurface α y ∈ (chartAt ℂ x₀).source) :
    complexVerticalVec α (toComplexSurface α y) =
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ (toComplexSurface α y)
        (Complex.I / α.complexOneForm.coeff (chartAt ℂ x₀)
          (chartAt ℂ x₀ (toComplexSurface α y))) := by
  apply holomorphicRealCovector_injective_of_notMem_range α hy
  rw [holomorphicRealCovector_complexVerticalVec α hy,
    holomorphicRealCovector_symmL α.complexOneForm x₀ hys]
  exact (mul_div_cancel₀ Complex.I (complexOneForm_coeff_ne_zero_of_notMem_range α
    (IsManifold.chart_mem_maximalAtlas x₀) hy hys)).symm

/-- For any real `1`-form `η` vanishing on `Set.range p₀`, `Re ω ∧ η` is pointwise equal to
`η(V) • areaForm`. -/
theorem wedge_reForm_eq_smul_areaForm (α : TranslationStructure S₀ p₀ κ)
    (η : TauCeti.RoughForm 𝓘(ℝ, ℂ) (ComplexSurface α) ℝ 1)
    (hη0 : ∀ i : Fin m, η (toComplexSurface α (p₀ i)) = 0)
    (x : ComplexSurface α) :
    (reForm α.complexOneForm).wedge η x =
      (η x ![complexVerticalVec α x]) • areaForm α.complexOneForm x := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : S₀, toComplexSurface α x₀ = x :=
    ⟨(toComplexSurface α).symm x, (toComplexSurface α).apply_symm_apply x⟩
  by_cases hx : x₀ ∈ Set.range p₀
  · obtain ⟨i, rfl⟩ := hx
    ext w
    have hw : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
    rw [hw, TauCeti.RoughForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply, hη0 i]
    simp
  · ext w
    have hw : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
    rw [hw, TauCeti.RoughForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply,
      areaForm_apply_pair, reForm_apply, reForm_apply]
    have hη_lin : ∀ u : TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface α x₀),
        η (toComplexSurface α x₀) ![u] =
          (holomorphicRealCovector α.complexOneForm (toComplexSurface α x₀) u).re *
            η (toComplexSurface α x₀) ![complexHorizontalVec α (toComplexSurface α x₀)] +
          (holomorphicRealCovector α.complexOneForm (toComplexSurface α x₀) u).im *
            η (toComplexSurface α x₀) ![complexVerticalVec α (toComplexSurface α x₀)] := fun u ↦ by
      conv_lhs => rw [tangent_eq_re_smul_horiz_add_im_smul_vert α hx u]
      simpa only [smul_eq_mul] using altMap_fin1_smul_add (η (toComplexSurface α x₀))
        (holomorphicRealCovector α.complexOneForm (toComplexSurface α x₀) u).re
        (holomorphicRealCovector α.complexOneForm (toComplexSurface α x₀) u).im
        (complexHorizontalVec α (toComplexSurface α x₀))
        (complexVerticalVec α (toComplexSurface α x₀))
    rw [hη_lin (w 0), hη_lin (w 1), smul_eq_mul]
    simp only [Matrix.cons_val_zero]
    ring

end NonvanishingAndForms

/-! ### 2. Canonical orientation, `flatArea`, `areaMeasure`, and transformation laws -/

section OrientationAndMeasure

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Canonical `Fin 2`-indexed orientation lift of `ComplexSurface α` with all chart signs `1` and
model orientation `Complex.basisOneI.orientation`. -/
def complexSurfaceOrientationLift (α : TranslationStructure S₀ p₀ κ) :
    TauCeti.Manifold.OrientationLift 𝓘(ℝ, ℂ) (ComplexSurface α) (Fin 2) :=
  TauCeti.Manifold.OrientationLift.ofHasGroupoid
    (I := 𝓘(ℝ, ℂ)) (M := ComplexSurface α)
    Complex.basisOneI.orientation
    (by simp [Complex.finrank_real_complex])

/-- Canonical `Fin 2`-indexed orientation of `ComplexSurface α`. -/
def complexSurfaceOrientation (α : TranslationStructure S₀ p₀ κ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (ComplexSurface α) (Fin 2) :=
  TauCeti.Manifold.Orientation.mk (complexSurfaceOrientationLift α)

/-- Total flat area `∫ Re(ω) ∧ Im(ω)` of a `TranslationStructure`. -/
def flatArea (α : TranslationStructure S₀ p₀ κ) : ℝ :=
  TauCeti.integralTopForm (complexSurfaceOrientation α) (areaForm α.complexOneForm)

/-- Translation area Borel measure `|Re(ω) ∧ Im(ω)|` pushed forward to `S₀`. -/
def areaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) : Measure S₀ :=
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  (TauCeti.RoughForm.measure (areaForm α.complexOneForm)).map (toComplexSurface α).symm

/-- At every point `x : ComplexSurface α`, the canonical orientation equals
`Complex.basisOneI.orientation`. -/
lemma complexSurfaceOrientation_orientationAt (α : TranslationStructure S₀ p₀ κ)
    (x : ComplexSurface α) :
    (complexSurfaceOrientation α).orientationAt x = Complex.basisOneI.orientation := by
  rw [complexSurfaceOrientation, TauCeti.Manifold.Orientation.orientationAt_mk,
    complexSurfaceOrientationLift, TauCeti.Manifold.OrientationLift.orientationAt_ofHasGroupoid]

/-- In `chartAt ℂ c`, `areaForm η` evaluated on `(1, i)` is `‖η.coeff (chartAt ℂ c) z‖²`. -/
lemma areaForm_inChartAt_basisOneI {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (c : M) {z : ℂ}
    (hz : z ∈ (chartAt ℂ c).target) :
    (areaForm η).inChartAt c z Complex.basisOneI =
      Complex.normSq (η.coeff (chartAt ℂ c) z) := by
  rw [TauCeti.RoughForm.inChartAt_apply]
  set D := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) c).symm (Set.range 𝓘(ℝ, ℂ)) z
  have hcomp : (fun i : Fin 2 ↦ D (Complex.basisOneI i)) = ![D (1 : ℂ), D (Complex.I : ℂ)] := by
    funext i; fin_cases i <;> simp
  refine (congrArg (areaForm η ((extChartAt 𝓘(ℝ, ℂ) c).symm z)) hcomp).trans ?_
  rw [areaForm_apply_pair]
  have h1' : holomorphicRealCovector η ((extChartAt 𝓘(ℝ, ℂ) c).symm z) (D (1 : ℂ)) =
      η.coeff (chartAt ℂ c) z := by
    have h := holomorphicRealOneForm_inChartAt η c hz ![(1 : ℂ)]
    rw [TauCeti.RoughForm.inChartAt_apply] at h
    exact h.trans (mul_one _)
  have h2' : holomorphicRealCovector η ((extChartAt 𝓘(ℝ, ℂ) c).symm z) (D (Complex.I : ℂ)) =
      η.coeff (chartAt ℂ c) z * Complex.I := by
    have h := holomorphicRealOneForm_inChartAt η c hz ![Complex.I]
    rw [TauCeti.RoughForm.inChartAt_apply] at h
    exact h
  rw [h1', h2', Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply]
  ring

/-- Evaluating `areaForm η` at `x` on `Complex.basisOneI` equals
`‖η.coeff (chartAt ℂ x) (chartAt ℂ x x)‖²`. -/
lemma areaForm_apply_basisOneI {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (η : TauCeti.RiemannSurface.OneForm M) (x : M) :
    areaForm η x Complex.basisOneI =
      Complex.normSq (η.coeff (chartAt ℂ x) (chartAt ℂ x x)) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 M := (isManifold_real_infty_of_complex_one (M := M)).of_le (by simp)
  have hchart := TauCeti.RoughForm.inChartAt_chart_apply (areaForm η) x
    (mem_extChartAt_source x) Complex.basisOneI
  have hid : (fun i ↦ tangentCoordChange 𝓘(ℝ, ℂ) x x x (Complex.basisOneI i)) =
      Complex.basisOneI := by
    funext i
    exact tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (x := x) (z := x) (v := Complex.basisOneI i)
      (mem_extChartAt_source x)
  rw [hid] at hchart
  rw [← hchart]
  exact areaForm_inChartAt_basisOneI η x ((chartAt ℂ x).map_source (mem_chart_source ℂ x))

/-- The canonical orientation sign of any basis `b` makes the coordinate coefficient of `areaForm`
equal to its absolute value. -/
lemma signBasis_mul_areaForm_inChartAt_eq_abs (α : TranslationStructure S₀ p₀ κ)
    (b : Module.Basis (Fin 2) ℝ ℂ) (c : ComplexSurface α) {z : ℂ}
    (hz : z ∈ (chartAt ℂ c).target) :
    (Orientation.signBasis (complexSurfaceOrientationLift α).modelOrientation b : ℝ) *
      (areaForm α.complexOneForm).inChartAt c z b =
      |(areaForm α.complexOneForm).inChartAt c z b| := by
  have hmod : (complexSurfaceOrientationLift α).modelOrientation =
      Complex.basisOneI.orientation := by
    simp [complexSurfaceOrientationLift]
  rw [hmod]
  have hdet : (Orientation.signBasis Complex.basisOneI.orientation b : ℝ) *
      (areaForm α.complexOneForm).inChartAt c z b =
      |Complex.basisOneI.det b| * (areaForm α.complexOneForm).inChartAt c z Complex.basisOneI :=
    ((areaForm α.complexOneForm).inChartAt c z).toAlternatingMap
      |>.signBasis_mul_apply_eq_abs_det_mul Complex.basisOneI b
  have hnn : 0 ≤ (Orientation.signBasis Complex.basisOneI.orientation b : ℝ) *
      (areaForm α.complexOneForm).inChartAt c z b := by
    rw [hdet, areaForm_inChartAt_basisOneI α.complexOneForm c hz]
    exact mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _)
  have habs_sign : |(Orientation.signBasis Complex.basisOneI.orientation b : ℝ)| = 1 := by
    rcases Int.units_eq_one_or
      (Orientation.signBasis Complex.basisOneI.orientation b) with h | h <;> simp [h]
  rw [← abs_of_nonneg hnn, abs_mul, habs_sign, one_mul]

/-- The flat area of every `TranslationStructure` is strictly positive. -/
theorem flatArea_pos (α : TranslationStructure S₀ p₀ κ) : 0 < flatArea α := by
  have harea_sm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (areaForm α.complexOneForm) :=
    (isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le (by simp)
  have hcomp : IsCompact (_root_.tsupport
      (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (areaForm α.complexOneForm)) :=
    (isClosed_tsupport _).isCompact
  have hnn : ∀ (x : ComplexSurface α) (c : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x)),
      c.orientation = (complexSurfaceOrientation α).orientationAt x →
        0 ≤ areaForm α.complexOneForm x c := by
    intro x c hc
    have hdet : (Orientation.signBasis c.orientation Complex.basisOneI : ℝ) *
        areaForm α.complexOneForm x Complex.basisOneI =
        |c.det Complex.basisOneI| * areaForm α.complexOneForm x c :=
      ((areaForm α.complexOneForm) x).toAlternatingMap
        |>.signBasis_mul_apply_eq_abs_det_mul c Complex.basisOneI
    have hsign : Orientation.signBasis c.orientation Complex.basisOneI = 1 := by
      rw [hc, complexSurfaceOrientation_orientationAt]
      exact _root_.Orientation.signBasis_orientation Complex.basisOneI
    rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
    have hpos_det : 0 < |c.det Complex.basisOneI| :=
      abs_pos.mpr (c.isUnit_det Complex.basisOneI).ne_zero
    have hval : 0 ≤ (areaForm α.complexOneForm x) Complex.basisOneI := by
      rw [areaForm_apply_basisOneI]
      exact Complex.normSq_nonneg _
    nlinarith
  obtain ⟨x₀, hx₀⟩ := α.ne_zero
  have hpos : ∃ x : ComplexSurface α, ∃ c : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x),
      c.orientation = (complexSurfaceOrientation α).orientationAt x ∧
        0 < areaForm α.complexOneForm x c := by
    refine ⟨toComplexSurface α x₀, Complex.basisOneI,
      (complexSurfaceOrientation_orientationAt α (toComplexSurface α x₀)).symm, ?_⟩
    refine (areaForm_apply_basisOneI α.complexOneForm (toComplexSurface α x₀)).symm ▸
      Complex.normSq_pos.mpr fun hc0 ↦ ?_
    apply hx₀
    have h1 := (α.complexOneForm.coeff_eq_iff
      (IsManifold.chart_mem_maximalAtlas (toComplexSurface α x₀))
      (mem_chart_source ℂ (toComplexSurface α x₀))).mp hc0
    rw [zero_smul] at h1
    exact h1.symm
  exact TauCeti.integralTopForm_pos (complexSurfaceOrientation α) harea_sm hcomp hnn hpos

/-- `areaMeasure α` coincides with the measure of the base pullback `baseAreaForm α`. -/
theorem areaMeasure_eq_baseAreaForm_measure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    areaMeasure α = (baseAreaForm α).measure := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hmp := Homeomorph.measurePreserving_measure_mpullback (toComplexSurface α)
    ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) (areaForm α.complexOneForm)
  rw [areaMeasure, ← hmp.map_eq, Measure.map_map (toComplexSurface α).symm.measurable
    (toComplexSurface α).measurable]
  have hid : ((toComplexSurface α).symm : ComplexSurface α → S₀) ∘ (toComplexSurface α) = id :=
    funext (toComplexSurface α).symm_apply_apply
  rw [hid, Measure.map_id]
  rfl

/-- `areaMeasure α` is a finite measure on the compact surface `S₀`. -/
theorem isFiniteMeasure_areaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    IsFiniteMeasure (areaMeasure α) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have _ : IsLocallyFiniteMeasure (TauCeti.RoughForm.measure (areaForm α.complexOneForm)) :=
    TauCeti.RoughForm.isLocallyFiniteMeasure_measure
      ((isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le (by simp))
  have _ : IsFiniteMeasure (TauCeti.RoughForm.measure (areaForm α.complexOneForm)) :=
    CompactSpace.isFiniteMeasure
  rw [areaMeasure]
  exact Measure.isFiniteMeasure_map _ _

/-- Integration against `areaMeasure α` equals the oriented top-form integral of `ψ • areaForm`. -/
theorem integral_areaMeasure_eq_integralTopForm [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {ψ : S₀ → ℝ} (hψ : Continuous ψ) :
    ∫ x, ψ x ∂(areaMeasure α) =
      TauCeti.integralTopForm (complexSurfaceOrientation α)
        (fun x ↦ ψ ((toComplexSurface α).symm x) • areaForm α.complexOneForm x) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let _ : MeasurableSpace ℂ := borel ℂ
  let _ : BorelSpace ℂ := ⟨rfl⟩
  set μ := TauCeti.RoughForm.measure (areaForm α.complexOneForm)
  have _ : IsLocallyFiniteMeasure μ :=
    TauCeti.RoughForm.isLocallyFiniteMeasure_measure
      ((isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le (by simp))
  have _ : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  set g : ComplexSurface α → ℝ := fun x ↦ ψ ((toComplexSurface α).symm x)
  have hg : Continuous g := hψ.comp (toComplexSurface α).symm.continuous
  have hg_int : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hmap : ∫ x, ψ x ∂(areaMeasure α) = ∫ x, g x ∂μ := by
    rw [areaMeasure,
      integral_map (toComplexSurface α).symm.measurable.aemeasurable hψ.aestronglyMeasurable]
  rw [hmap]
  set b := Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex
  set l := complexSurfaceOrientationLift α
  obtain ⟨k, c, u, _, hu, hcover⟩ :=
    TauCeti.exists_finite_precompact_chart_cover (I := 𝓘(ℝ, ℂ))
      (s := (Set.univ : Set (ComplexSurface α))) isCompact_univ
  have hs_meas : ∀ i : Fin k, MeasurableSet (disjointed u i) := by
    intro i
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      (isOpen_biUnion fun j _ ↦ (hu j).1).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin k ↦ disjointed u i) :=
    disjoint_disjointed u
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), disjointed u i) = Set.univ := by
    simp only [Finset.mem_univ, Set.iUnion_true, iUnion_disjointed]
    exact Set.univ_subset_iff.mp hcover
  have hsum_lhs : ∫ x, g x ∂μ = ∑ i : Fin k, ∫ x in disjointed u i, g x ∂μ := by
    rw [← setIntegral_univ, ← huniv,
      integral_biUnion_finset Finset.univ (fun i _ ↦ hs_meas i)
        (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hg_int.integrableOn)]
  have hsm_form : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (fun x ↦ g x • areaForm α.complexOneForm x) :=
    ((isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le
      (by simp)).fun_smul (contMDiff_zero_iff.mpr hg)
  have hint_form : TauCeti.IntegrableTopForm (fun x ↦ g x • areaForm α.complexOneForm x) :=
    hsm_form.integrableTopForm (isClosed_tsupport _).isCompact b
  rw [hsum_lhs, complexSurfaceOrientation,
    TauCeti.integralTopForm_eq_sum_disjointed_chart_integrals l _ hint_form b c u
      (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) (fun x _ ↦ hcover (Set.mem_univ x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := extChartAt 𝓘(ℝ, ℂ) (c i)
  set s := disjointed u i
  have hs_sub : s ⊆ e.source := (disjointed_subset u i).trans (hu i).2.1
  have hA_meas : MeasurableSet (e '' s) := by
    have hme : MeasurableEmbedding (e.source.domRestrict e) :=
      TauCeti.measurableEmbedding_extChartAt_restrict (c i)
    have hset : e '' s = (e.source.domRestrict e) '' (Subtype.val ⁻¹' s) := by
      ext y; constructor
      · rintro ⟨x, hxs, rfl⟩; exact ⟨⟨x, hs_sub hxs⟩, hxs, rfl⟩
      · rintro ⟨⟨x, _⟩, hxs, rfl⟩; exact ⟨x, hxs, rfl⟩
    rw [hset]
    exact hme.measurableSet_image.mpr ((hs_meas i).preimage measurable_subtype_coe)
  set ρ : ℂ → ℝ := fun y ↦ |(areaForm α.complexOneForm).inChartAt (c i) y b|
  have hmap_eq : Measure.map e (μ.restrict s) =
      (b.addHaar.restrict (e '' s)).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
    have he_meas : AEMeasurable e (μ.restrict s) :=
      ((continuousOn_extChartAt (c i)).mono hs_sub).aemeasurable (hs_meas i)
    ext T hT
    have hpre : MeasurableSet (e ⁻¹' T ∩ s) := by
      have hset : e ⁻¹' T ∩ s =
          Subtype.val '' ((e.source.domRestrict e) ⁻¹' T ∩ Subtype.val ⁻¹' s) := by
        ext x; constructor
        · rintro ⟨hxT, hxs⟩; exact ⟨⟨x, hs_sub hxs⟩, ⟨hxT, hxs⟩, rfl⟩
        · rintro ⟨⟨x, _⟩, ⟨hxT, hxs⟩, rfl⟩; exact ⟨hxT, hxs⟩
      rw [hset]
      exact (MeasurableEmbedding.subtype_coe
        (isOpen_extChartAt_source (c i)).measurableSet).measurableSet_image.mpr
        ((hT.preimage (TauCeti.measurableEmbedding_extChartAt_restrict (c i)).measurable).inter
          ((hs_meas i).preimage measurable_subtype_coe))
    rw [Measure.map_apply_of_aemeasurable he_meas hT, Measure.restrict_apply' (hs_meas i),
      TauCeti.RoughForm.measure_apply_of_subset _ hpre (inter_subset_right.trans hs_sub),
      withDensity_apply _ hT, Measure.restrict_restrict hT]
    have himg : e '' (e ⁻¹' T ∩ s) = T ∩ e '' s := by
      ext y; constructor
      · rintro ⟨x, ⟨hxT, hxs⟩, rfl⟩; exact ⟨hxT, x, hxs, rfl⟩
      · rintro ⟨hyT, x, hxs, rfl⟩; exact ⟨x, ⟨hyT, hxs⟩, rfl⟩
    rw [himg]
  have he_aem : AEMeasurable e (μ.restrict s) :=
    ((continuousOn_extChartAt (c i)).mono hs_sub).aemeasurable (hs_meas i)
  have hgs : ∀ x ∈ s, g x = (g ∘ e.symm) (e x) := fun x hx ↦ by
    simp [Function.comp_apply, e.left_inv (hs_sub hx)]
  have hge_aesm : AEStronglyMeasurable (g ∘ e.symm) (Measure.map e (μ.restrict s)) := by
    rw [hmap_eq]
    have hcont_ge : ContinuousOn (g ∘ e.symm) (e '' s) :=
      (hg.comp_continuousOn (continuousOn_extChartAt_symm (c i))).mono
        (e.image_source_eq_target ▸ image_mono hs_sub)
    exact (hcont_ge.aestronglyMeasurable hA_meas).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : ∫ x in s, g x ∂μ = ∫ y, (g ∘ e.symm) y ∂(Measure.map e (μ.restrict s)) := by
    rw [integral_map he_aem hge_aesm]
    exact setIntegral_congr_fun (hs_meas i) hgs
  rw [h1, hmap_eq]
  have hρ_cont : ContinuousOn ρ (e '' s) :=
    (continuous_abs.comp_continuousOn ((continuous_eval_const (b : Fin 2 → ℂ)).comp_continuousOn
      (((isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).continuousOn_inChartAt (c i)))).mono
      (e.image_source_eq_target ▸ image_mono hs_sub)
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hρ_cont.aemeasurable hA_meas |>.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine setIntegral_congr_fun hA_meas fun y hy ↦ ?_
  have hyt : y ∈ e.target := e.image_source_eq_target ▸ image_mono hs_sub hy
  have hyt_c : y ∈ (chartAt ℂ (c i)).target := by simpa [e, extChartAt_target] using hyt
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, Function.comp_apply,
    TauCeti.RoughForm.signedInChartAt_apply, dite_eq_left hyt]
  have hsign1 : (l.signAt (c i) (e.symm y) : ℝ) = 1 := by
    have hmem : e.symm y ∈ (chartAt ℂ (c i)).source := by
      simpa [e, extChartAt_source] using e.map_target hyt
    rw [TauCeti.Manifold.OrientationLift.signAt_of_mem _ hmem]
    simp [l, complexSurfaceOrientationLift]
  rw [hsign1, one_mul]
  have hrhs : TauCeti.RoughForm.inChartAt (fun x ↦ g x • areaForm α.complexOneForm x) (c i) y b =
      g (e.symm y) * (areaForm α.complexOneForm).inChartAt (c i) y b := by
    rw [TauCeti.RoughForm.inChartAt_apply, TauCeti.RoughForm.inChartAt_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hrhs]
  have hin := signBasis_mul_areaForm_inChartAt_eq_abs α b (c i) hyt_c
  rw [← hin]
  ring

/-- The total `areaMeasure α` of `S₀` equals `flatArea α`. -/
theorem areaMeasure_univ [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    (areaMeasure α Set.univ).toReal = flatArea α := by
  have h := integral_areaMeasure_eq_integralTopForm α (ψ := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_smul, Measure.real] at h
  exact h

/-- Singletons have `areaMeasure α` equal to `0`. -/
theorem areaMeasure_singleton_eq_zero [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    areaMeasure α {x} = 0 := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let _ : MeasurableSpace ℂ := borel ℂ
  let _ : BorelSpace ℂ := ⟨rfl⟩
  rw [areaMeasure,
    Measure.map_apply (toComplexSurface α).symm.measurable (measurableSet_singleton x)]
  have hpre : (toComplexSurface α).symm ⁻¹' {x} = {toComplexSurface α x} := by
    ext y; simp [Homeomorph.symm_apply_eq]
  rw [hpre, TauCeti.RoughForm.measure_apply_of_subset _ (measurableSet_singleton _)
    (Set.singleton_subset_iff.mpr (mem_extChartAt_source _)), Set.image_singleton,
    Measure.restrict_singleton, lintegral_smul_measure, measure_singleton, zero_smul]

/-- The finite set of marked points `Set.range p₀` has `areaMeasure α` equal to `0`. -/
theorem areaMeasure_range_eq_zero [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    areaMeasure α (Set.range p₀) = 0 := by
  rw [Set.range_eq_iUnion]
  exact measure_iUnion_null fun i ↦ areaMeasure_singleton_eq_zero α (p₀ i)

/-- Every nonempty open set in `S₀` has strictly positive `areaMeasure α`. -/
theorem isOpenPosMeasure_areaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    (areaMeasure α).IsOpenPosMeasure := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let _ : MeasurableSpace ℂ := borel ℂ
  let _ : BorelSpace ℂ := ⟨rfl⟩
  refine ⟨fun U hUo hUne ↦ ?_⟩
  obtain ⟨x, hxU, hxnot⟩ := exists_notMem_range_of_isOpen (p₀ := p₀) hUo hUne
  set x' := toComplexSurface α x
  set e := extChartAt 𝓘(ℝ, ℂ) x'
  set V := (toComplexSurface α '' U) ∩ e.source
  have hVo : IsOpen V :=
    ((toComplexSurface α).isOpenMap U hUo).inter (isOpen_extChartAt_source x')
  have hVsub : V ⊆ e.source := inter_subset_right
  have hx'V : x' ∈ V := ⟨⟨x, hxU, rfl⟩, mem_extChartAt_source x'⟩
  set b := Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex
  have hpos_val : 0 < |(areaForm α.complexOneForm).inChartAt x' (e x') b| := by
    rw [abs_pos]
    intro h0
    have h2 : (Orientation.signBasis Complex.basisOneI.orientation b : ℝ) *
        (areaForm α.complexOneForm).inChartAt x' (e x') b =
        |Complex.basisOneI.det b| *
          (areaForm α.complexOneForm).inChartAt x' (e x') Complex.basisOneI :=
      ((areaForm α.complexOneForm).inChartAt x' (e x')).toAlternatingMap
        |>.signBasis_mul_apply_eq_abs_det_mul Complex.basisOneI b
    rw [h0, mul_zero, areaForm_inChartAt_basisOneI α.complexOneForm x'
      (by simp [e])] at h2
    have hdet_ne : |Complex.basisOneI.det b| ≠ 0 :=
      abs_ne_zero.mpr (Complex.basisOneI.isUnit_det b).ne_zero
    have hns0 : Complex.normSq (α.complexOneForm.coeff (chartAt ℂ x') (chartAt ℂ x' x')) = 0 :=
      (mul_eq_zero.mp h2.symm).resolve_left hdet_ne
    exact complexOneForm_coeff_ne_zero_of_notMem_range α (IsManifold.chart_mem_maximalAtlas x')
      hxnot (mem_chart_source ℂ x') (Complex.normSq_eq_zero.mp hns0)
  have hcont_d : ContinuousOn (fun y ↦ |(areaForm α.complexOneForm).inChartAt x' y b|) e.target :=
    continuous_abs.comp_continuousOn ((continuous_eval_const (b : Fin 2 → ℂ)).comp_continuousOn
      (((isSmoothForm_areaForm α.complexOneForm α.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).continuousOn_inChartAt x'))
  have hopen_eV : IsOpen (e '' V) :=
    (chartAt ℂ x').isOpen_image_of_subset_source hVo (by simpa [e, extChartAt_source] using hVsub)
  set c₀ := |(areaForm α.complexOneForm).inChartAt x' (e x') b| / 2
  set W := e '' V ∩ {y | |(areaForm α.complexOneForm).inChartAt x' y b| > c₀}
  have hW_open : IsOpen W :=
    (hcont_d.mono (e.image_source_eq_target ▸ image_mono hVsub)).isOpen_inter_preimage
      hopen_eV isOpen_Ioi
  have hW_ne : W.Nonempty := ⟨e x', ⟨x', hx'V, rfl⟩, half_lt_self hpos_val⟩
  have hμV : 0 < TauCeti.RoughForm.measure (areaForm α.complexOneForm) V := by
    rw [TauCeti.RoughForm.measure_apply_of_subset _ hVo.measurableSet hVsub]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal c₀ * b.addHaar W :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hpos_val)).ne'
            (hW_open.measure_pos b.addHaar hW_ne).ne'
      _ = ∫⁻ _ in W, ENNReal.ofReal c₀ ∂b.addHaar := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in W, ENNReal.ofReal |(areaForm α.complexOneForm).inChartAt x' y b| ∂b.addHaar :=
          setLIntegral_mono' hW_open.measurableSet
            fun y hy ↦ ENNReal.ofReal_le_ofReal (le_of_lt hy.2)
      _ ≤ ∫⁻ y in e '' V,
            ENNReal.ofReal |(areaForm α.complexOneForm).inChartAt x' y b| ∂b.addHaar :=
          lintegral_mono_set inter_subset_left
  have hle : TauCeti.RoughForm.measure (areaForm α.complexOneForm) V ≤ areaMeasure α U := by
    rw [areaMeasure, Measure.map_apply (toComplexSurface α).symm.measurable hUo.measurableSet]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨u, huU, rfl⟩ := hy.1
    simpa using huU
  exact (hμV.trans_le hle).ne'

/-- Helper: local continuity of the chart-Jacobian determinant of a `C¹` diffeomorphism
`g : ComplexSurface α₁ ≃ₘ^1 ComplexSurface α₂`. -/
private lemma continuousAt_chartDet_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (g : ComplexSurface α₁ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ComplexSurface α₂)
    (x : ComplexSurface α₁) :
    let e₁ := chartAt ℂ x
    let e₂ := chartAt ℂ (g x)
    ContinuousAt (fun y ↦ (fderiv ℝ (e₂ ∘ g ∘ e₁.symm) (e₁ y)).det) x := by
  set e₁ := chartAt ℂ x
  set e₂ := chartAt ℂ (g x)
  have hU : IsOpen (e₁.source ∩ g ⁻¹' e₂.source) :=
    e₁.open_source.inter (e₂.open_source.preimage g.continuous)
  have hxU : x ∈ e₁.source ∩ g ⁻¹' e₂.source := ⟨mem_chart_source ℂ x, mem_chart_source ℂ (g x)⟩
  have hcd : ContDiffOn ℝ 1 (e₂ ∘ g ∘ e₁.symm) (e₁ '' (e₁.source ∩ g ⁻¹' e₂.source)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (e₂ ∘ g ∘ e₁.symm)
        (e₁ '' (e₁.source ∩ g ⁻¹' e₂.source)) := by
      refine (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := g x)).comp ?_ ?_
      · refine (g.contMDiff.contMDiffOn (s := Set.univ)).comp
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := x)).mono
            (e₁.image_source_eq_target ▸ image_mono inter_subset_left)) (fun _ _ ↦ Set.mem_univ _)
      · rintro z ⟨y, ⟨hy1, hy2⟩, rfl⟩
        simpa [e₁.left_inv hy1] using hy2
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hopen_img : IsOpen (e₁ '' (e₁.source ∩ g ⁻¹' e₂.source)) :=
    e₁.isOpen_image_of_subset_source hU inter_subset_left
  have hcont_det : ContinuousOn
      (fun z ↦ (fderiv ℝ (e₂ ∘ g ∘ e₁.symm) z).det) (e₁ '' (e₁.source ∩ g ⁻¹' e₂.source)) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hcd.continuousOn_fderiv_of_isOpen hopen_img le_rfl)
  exact (hcont_det.continuousAt (hopen_img.mem_nhds ⟨x, hxU, rfl⟩)).comp (e₁.continuousAt hxU.1)

/-- A `C¹` diffeomorphism between `ComplexSurface α₁` and `ComplexSurface α₂` that preserves
orientation at a single point preserves orientation everywhere. -/
theorem isOrientationPreservingAt_of_exists {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (g : ComplexSurface α₁ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ComplexSurface α₂)
    {x₀ : ComplexSurface α₁}
    (hx₀ : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x₀) :
    ∀ x : ComplexSurface α₁, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x := by
  let P : Set (ComplexSurface α₁) :=
    {x | TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x}
  let R : Set (ComplexSurface α₁) :=
    {x | TauCeti.Manifold.Orientation.IsOrientationReversingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x}
  have hcover : ∀ x, x ∈ P ∨ x ∈ R := fun x ↦
    (g.isLocalDiffeomorph x).isOrientationPreservingAt_or_isOrientationReversingAt one_ne_zero
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂)
  have hdisj : Disjoint P R := Set.disjoint_left.mpr fun x hP hR ↦
    TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x ⟨hP, hR⟩
  have hdet_pos : ∀ (c₁ : ComplexSurface α₁) (c₂ : ComplexSurface α₂) (x : ComplexSurface α₁),
      x ∈ (chartAt ℂ c₁).source → g x ∈ (chartAt ℂ c₂).source →
      x ∈ P → 0 < (fderiv ℝ (chartAt ℂ c₂ ∘ g ∘ (chartAt ℂ c₁).symm) (chartAt ℂ c₁ x)).det := by
    intro c₁ c₂ x hx1 hx2 hP
    have hmod_refl : (complexSurfaceOrientationLift α₂).modelOrientation =
        Orientation.map (Fin 2) (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv
          (complexSurfaceOrientationLift α₁).modelOrientation := by
      simp only [complexSurfaceOrientationLift,
        TauCeti.Manifold.OrientationLift.ofHasGroupoid_modelOrientation]
      change Complex.basisOneI.orientation =
        Orientation.map (Fin 2) (LinearEquiv.refl ℝ ℂ) Complex.basisOneI.orientation
      rw [Orientation.map_refl]
      rfl
    have h := TauCeti.Manifold.OrientationLift.signAt_mul_signAt_mul_det_pos
      (complexSurfaceOrientationLift α₁) (complexSurfaceOrientationLift α₂)
      (ContinuousLinearEquiv.refl ℝ ℂ) hmod_refl hP hx1 hx2
    have hs1 : ((complexSurfaceOrientationLift α₁).signAt c₁ x : ℝ) = 1 := by
      rw [TauCeti.Manifold.OrientationLift.signAt_of_mem _ hx1]
      simp [complexSurfaceOrientationLift]
    have hs2 : ((complexSurfaceOrientationLift α₂).signAt c₂ (g x) : ℝ) = 1 := by
      rw [TauCeti.Manifold.OrientationLift.signAt_of_mem _ hx2]
      simp [complexSurfaceOrientationLift]
    rw [hs1, hs2, one_mul, one_mul] at h
    simpa [extChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] using h
  have hdet_neg : ∀ (c₁ : ComplexSurface α₁) (c₂ : ComplexSurface α₂) (x : ComplexSurface α₁),
      x ∈ (chartAt ℂ c₁).source → g x ∈ (chartAt ℂ c₂).source →
      x ∈ R → (fderiv ℝ (chartAt ℂ c₂ ∘ g ∘ (chartAt ℂ c₁).symm) (chartAt ℂ c₁ x)).det < 0 := by
    intro c₁ c₂ x hx1 hx2 hR
    have hPneg : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (TauCeti.Manifold.Orientation.mk (complexSurfaceOrientationLift α₁))
        (TauCeti.Manifold.Orientation.mk (-complexSurfaceOrientationLift α₂)) g x := by
      have h0 := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right
        (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x).mpr hR
      rwa [complexSurfaceOrientation, complexSurfaceOrientation,
        TauCeti.Manifold.Orientation.neg_mk] at h0
    have hdet_c : LinearMap.det (Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI]
      have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = !![1, 0; 0, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]
      rw [hm, Matrix.det_fin_two]; norm_num
    have hconj : Orientation.map (Fin 2) Complex.conjCLE.toLinearEquiv
        Complex.basisOneI.orientation = -Complex.basisOneI.orientation := by
      refine (Orientation.map_eq_neg_iff_det_neg Complex.basisOneI.orientation
        Complex.conjCLE.toLinearEquiv (by simp [Complex.finrank_real_complex])).mpr ?_
      linarith
    have hmod_neg : (-complexSurfaceOrientationLift α₂).modelOrientation =
        Orientation.map (Fin 2) Complex.conjCLE.toLinearEquiv
          (complexSurfaceOrientationLift α₁).modelOrientation := by
      rw [TauCeti.Manifold.OrientationLift.neg_modelOrientation]
      simpa [complexSurfaceOrientationLift] using hconj.symm
    have h := TauCeti.Manifold.OrientationLift.signAt_mul_signAt_mul_det_pos
      (complexSurfaceOrientationLift α₁) (-complexSurfaceOrientationLift α₂)
      Complex.conjCLE hmod_neg hPneg hx1 hx2
    have hs1 : ((complexSurfaceOrientationLift α₁).signAt c₁ x : ℝ) = 1 := by
      rw [TauCeti.Manifold.OrientationLift.signAt_of_mem _ hx1]
      simp [complexSurfaceOrientationLift]
    have hs2 : ((-complexSurfaceOrientationLift α₂).signAt c₂ (g x) : ℝ) = 1 := by
      rw [TauCeti.Manifold.OrientationLift.signAt_of_mem _ hx2]
      simp [complexSurfaceOrientationLift]
    rw [hs1, hs2, one_mul, one_mul] at h
    have hcs_eq : (Complex.conjCLE.symm : ℂ →ₗ[ℝ] ℂ) =
        (Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
      ext z; rfl
    have hmul : ((Complex.conjCLE.symm : ℂ →L[ℝ] ℂ) ∘L
        fderivWithin ℝ (extChartAt 𝓘(ℝ, ℂ) c₂ ∘ g ∘ (extChartAt 𝓘(ℝ, ℂ) c₁).symm)
          (Set.range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) c₁ x)).det =
        -(fderiv ℝ (chartAt ℂ c₂ ∘ g ∘ (chartAt ℂ c₁).symm) (chartAt ℂ c₁ x)).det := by
      change LinearMap.det ((Complex.conjCLE.symm : ℂ →ₗ[ℝ] ℂ).comp
        (fderivWithin ℝ (extChartAt 𝓘(ℝ, ℂ) c₂ ∘ g ∘ (extChartAt 𝓘(ℝ, ℂ) c₁).symm)
          (Set.range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) c₁ x)).toLinearMap) = _
      rw [LinearMap.det_comp, hcs_eq, hdet_c, neg_one_mul]
      simp [extChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rw [hmul] at h
    linarith
  have hopen_P : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro x hxP
    have hU : ((chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source) ∈ 𝓝 x :=
      ((chartAt ℂ x).open_source.inter
        ((chartAt ℂ (g x)).open_source.preimage g.continuous)).mem_nhds
        ⟨mem_chart_source ℂ x, mem_chart_source ℂ (g x)⟩
    have hpos_ev := (continuousAt_chartDet_diffeo g x).eventually
      (lt_mem_nhds (hdet_pos x (g x) x (mem_chart_source ℂ x) (mem_chart_source ℂ (g x)) hxP))
    filter_upwards [hU, hpos_ev] with y hy hpos
    rcases hcover y with hP | hR
    · exact hP
    · linarith [hdet_neg x (g x) y hy.1 hy.2 hR]
  have hopen_R : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro x hxR
    have hU : ((chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source) ∈ 𝓝 x :=
      ((chartAt ℂ x).open_source.inter
        ((chartAt ℂ (g x)).open_source.preimage g.continuous)).mem_nhds
        ⟨mem_chart_source ℂ x, mem_chart_source ℂ (g x)⟩
    have hneg_ev := (continuousAt_chartDet_diffeo g x).eventually
      (gt_mem_nhds (hdet_neg x (g x) x (mem_chart_source ℂ x) (mem_chart_source ℂ (g x)) hxR))
    filter_upwards [hU, hneg_ev] with y hy hneg
    rcases hcover y with hP | hR
    · linarith [hdet_pos x (g x) y hy.1 hy.2 hP]
    · exact hR
  have hclopen : IsClopen P := by
    refine ⟨?_, hopen_P⟩
    have hP_eq : P = Rᶜ := by
      ext y; constructor
      · exact fun hP hR ↦ Set.disjoint_left.mp hdisj hP hR
      · exact fun hR ↦ (hcover y).resolve_right hR
    rw [hP_eq]
    exact hopen_R.isClosed_compl
  have huniv : P = Set.univ := hclopen.eq_univ ⟨x₀, hx₀⟩
  intro x
  change x ∈ P
  rw [huniv]
  exact Set.mem_univ x

/-- Bundle a `C¹` diffeomorphism `f : S₀ ≃ₘ^1 S₀` as a `C¹` diffeomorphism
`ComplexSurface α₁ ≃ₘ^1 ComplexSurface α₂`. -/
def liftDiffeo (α₁ α₂ : TranslationStructure S₀ p₀ κ)
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀) :
    ComplexSurface α₁ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ComplexSurface α₂ where
  toEquiv := ((toComplexSurface α₁).symm.trans f.toHomeomorph).trans (toComplexSurface α₂)
  contMDiff_toFun :=
    (contMDiff_toComplexSurface α₂).comp (f.contMDiff.comp (contMDiff_fromComplexSurface α₁))
  contMDiff_invFun :=
    (contMDiff_toComplexSurface α₁).comp (f.symm.contMDiff.comp (contMDiff_fromComplexSurface α₂))

/-- Helper: if `g : ComplexSurface α₁ ≃ₘ^1 ComplexSurface α₂` pulls `areaForm α₂` back to a
positive multiple `c • areaForm α₁` at some non-zero point `x₀`, then `g` is orientation-preserving
everywhere. -/
private lemma isOrientationPreserving_of_pullback_areaForm_pos
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (g : ComplexSurface α₁ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ComplexSurface α₂)
    {x₀ : ComplexSurface α₁} (hx₀ : α₁.complexOneForm x₀ ≠ 0) {c : ℝ} (hc : 0 < c)
    (hpull : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (areaForm α₂.complexOneForm) x₀ =
      c • areaForm α₁.complexOneForm x₀) :
    ∀ x : ComplexSurface α₁, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) g x := by
  refine isOrientationPreservingAt_of_exists g (x₀ := x₀) ?_
  set D := (g.isLocalDiffeomorph x₀).mfderivToContinuousLinearEquiv one_ne_zero
  have hDcoe : (D : TangentSpace 𝓘(ℝ, ℂ) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (g x₀)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x₀ :=
    (g.isLocalDiffeomorph x₀).mfderivToContinuousLinearEquiv_coe one_ne_zero
  let b₁ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x₀) := Complex.basisOneI
  let b₂ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (g x₀)) := b₁.map D.toLinearEquiv
  have hbb : ∀ i, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x₀ (b₁ i) = b₂ i := fun i ↦ by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x₀ (b₁ i) = D (b₁ i)
    rw [← hDcoe]; rfl
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b₁ b₂ hbb]
  have hb1_or : b₁.orientation = (complexSurfaceOrientation α₁).orientationAt x₀ :=
    (complexSurfaceOrientation_orientationAt α₁ x₀).symm
  have hpos1 : 0 < areaForm α₁.complexOneForm x₀ b₁ := by
    change 0 < areaForm α₁.complexOneForm x₀ Complex.basisOneI
    rw [areaForm_apply_basisOneI, Complex.normSq_pos]
    intro hc0
    apply hx₀
    have h1 := (α₁.complexOneForm.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x₀)
      (mem_chart_source ℂ x₀)).mp hc0
    rw [zero_smul] at h1
    exact h1.symm
  have hpos2 : 0 < areaForm α₂.complexOneForm (g x₀) b₂ := by
    have h1 := congrArg (fun A ↦ A b₁) hpull
    rw [TauCeti.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x₀ (b₁ i)) = b₂ := funext hbb
    rw [hcomp] at h1
    rw [h1]
    exact mul_pos hc hpos1
  have hb2_or : b₂.orientation = (complexSurfaceOrientation α₂).orientationAt (g x₀) := by
    rw [complexSurfaceOrientation_orientationAt]
    rcases (b₂.orientation).eq_or_eq_neg Complex.basisOneI.orientation
      (by simp [Complex.finrank_real_complex]) with h | h
    · exact h
    · exfalso
      have hdet : (Orientation.signBasis b₂.orientation Complex.basisOneI : ℝ) *
          areaForm α₂.complexOneForm (g x₀) Complex.basisOneI =
          |b₂.det Complex.basisOneI| * areaForm α₂.complexOneForm (g x₀) b₂ :=
        ((areaForm α₂.complexOneForm) (g x₀)).toAlternatingMap
          |>.signBasis_mul_apply_eq_abs_det_mul b₂ Complex.basisOneI
      have hsign : Orientation.signBasis b₂.orientation Complex.basisOneI = -1 := by
        rw [h]
        exact (_root_.Orientation.signBasis_neg _ _).trans
          (congrArg Neg.neg (_root_.Orientation.signBasis_orientation Complex.basisOneI))
      rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet
      have hnn2 : 0 ≤ areaForm α₂.complexOneForm (g x₀) Complex.basisOneI := by
        rw [areaForm_apply_basisOneI]
        exact Complex.normSq_nonneg _
      have hpos_det : 0 < |b₂.det Complex.basisOneI| :=
        abs_pos.mpr (b₂.isUnit_det Complex.basisOneI).ne_zero
      nlinarith
  exact ⟨fun _ ↦ hb2_or, fun _ ↦ hb1_or⟩

/-- A `C¹` diffeomorphism pulling back `α₂.realCovector` to `α₁.realCovector` preserves
orientation and `areaForm`. -/
theorem isOrientationPreserving_of_diffeo_pullback {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v) :
    (∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) (liftDiffeo α₁ α₂ f) x) ∧
    TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) (areaForm α₂.complexOneForm) =
      areaForm α₁.complexOneForm := by
  have hpull : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f)
      (areaForm α₂.complexOneForm) = areaForm α₁.complexOneForm := by
    funext x
    ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, TauCeti.mpullback_apply]
    have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x (![w 0, w 1] i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x (w 0),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x (w 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, areaForm_apply_pair, areaForm_apply_pair]
    set x₀ := (toComplexSurface α₁).symm x
    have hcov : ∀ u : TangentSpace 𝓘(ℝ, ℂ) x,
        holomorphicRealCovector α₂.complexOneForm (liftDiffeo α₁ α₂ f x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x u) =
        holomorphicRealCovector α₁.complexOneForm x u := by
      intro u
      set v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x u
      have hfrom_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x :=
        ((contMDiff_fromComplexSurface α₁).mdifferentiable one_ne_zero) x
      have hto1_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ :=
        ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero) x₀
      have hto2_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀) :=
        ((contMDiff_toComplexSurface α₂).mdifferentiable one_ne_zero) (f x₀)
      have hf_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ :=
        (f.contMDiff.mdifferentiable one_ne_zero) x₀
      have hinv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ v = u := by
        have hid : (toComplexSurface α₁) ∘ (toComplexSurface α₁).symm = id :=
          funext (toComplexSurface α₁).apply_symm_apply
        have h1 := mfderiv_comp (M := ComplexSurface α₁) (M' := S₀) (M'' := ComplexSurface α₁)
          x hto1_md hfrom_md
        rw [hid, mfderiv_id] at h1
        exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) h1.symm
      have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x u =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v) := by
        have hfg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (toComplexSurface α₁).symm) x :=
          hf_md.comp x hfrom_md
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ f) x =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (toComplexSurface α₁).symm) x) :=
          mfderiv_comp x hto2_md hfg
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (toComplexSurface α₁).symm) x =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x) :=
          mfderiv_comp x hf_md hfrom_md
        rw [h1, h2]; rfl
      rw [hchain]
      change holomorphicRealCovector α₂.complexOneForm (toComplexSurface α₂ (f x₀))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v)) = _
      rw [← complexCovector_eq_holomorphicRealCovector α₂]
      have hc : α₂.complexCovector (f x₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v) =
          α₁.complexCovector x₀ v :=
        Complex.ext (congrFun (hfω x₀ v) 0) (congrFun (hfω x₀ v) 1)
      rw [hc, complexCovector_eq_holomorphicRealCovector α₁, hinv]
      rfl
    rw [hcov (w 0), hcov (w 1)]
  refine ⟨?_, hpull⟩
  obtain ⟨x₀, hx₀⟩ := α₁.ne_zero
  exact isOrientationPreserving_of_pullback_areaForm_pos (liftDiffeo α₁ α₂ f) hx₀ one_pos
    (by rw [hpull, one_smul])

theorem flatArea_eq_of_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v) :
    flatArea α₂ = flatArea α₁ := by
  obtain ⟨hor, hpull⟩ := isOrientationPreserving_of_diffeo_pullback f hfω
  set g := liftDiffeo α₁ α₂ f
  have hcoe : (g.toHomeomorph : ComplexSurface α₁ → ComplexSurface α₂) = g := rfl
  have hcov := g.toHomeomorph.isOpenEmbedding
    |>.integralTopForm_mpullback_of_isOrientationPreservingAt hor (φ := areaForm α₂.complexOneForm)
      (by rw [g.toHomeomorph.surjective.range_eq]; exact subset_univ _)
  rw [hcoe, hpull] at hcov
  exact hcov.symm

theorem measurePreserving_areaMeasure_of_diffeo [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v) :
    MeasurePreserving f (areaMeasure α₁) (areaMeasure α₂) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨_, hpull⟩ := isOrientationPreserving_of_diffeo_pullback f hfω
  set g := liftDiffeo α₁ α₂ f
  have hcoe : (g.toHomeomorph : ComplexSurface α₁ → ComplexSurface α₂) = g := rfl
  have hmp := Homeomorph.measurePreserving_measure_mpullback g.toHomeomorph
    (g.mdifferentiable one_ne_zero) (areaForm α₂.complexOneForm)
  rw [hcoe, hpull] at hmp
  refine ⟨f.continuous.measurable, ?_⟩
  rw [areaMeasure, areaMeasure, Measure.map_map f.continuous.measurable
      (toComplexSurface α₁).symm.measurable,
    ← hmp.map_eq, Measure.map_map (toComplexSurface α₂).symm.measurable
      g.continuous.measurable]
  congr 1

/-- A positive-determinant linear deformation preserves orientation and scales `areaForm` by
`B.det`. -/
theorem isOrientationPreserving_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det)
    (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    (∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂)
      (liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)) x) ∧
    TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1))
      (areaForm α₂.complexOneForm) = B.det • areaForm α₁.complexOneForm := by
  set g := liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
  have hpull : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (areaForm α₂.complexOneForm) =
      B.det • areaForm α₁.complexOneForm := by
    funext x
    ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x (![w 0, w 1] i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x (w 0), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x (w 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, areaForm_apply_pair, areaForm_apply_pair]
    set x₀ := (toComplexSurface α₁).symm x
    have hvec : ∀ u : TangentSpace 𝓘(ℝ, ℂ) x,
        (holomorphicRealCovector α₂.complexOneForm (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x u)).re =
          B 0 0 * (holomorphicRealCovector α₁.complexOneForm x u).re +
          B 0 1 * (holomorphicRealCovector α₁.complexOneForm x u).im ∧
        (holomorphicRealCovector α₂.complexOneForm (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x u)).im =
          B 1 0 * (holomorphicRealCovector α₁.complexOneForm x u).re +
          B 1 1 * (holomorphicRealCovector α₁.complexOneForm x u).im := by
      intro u
      set v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x u
      have hfrom_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x :=
        ((contMDiff_fromComplexSurface α₁).mdifferentiable one_ne_zero) x
      have hto1_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ :=
        ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero) x₀
      have hto2_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) x₀ :=
        ((contMDiff_toComplexSurface α₂).mdifferentiable one_ne_zero) x₀
      have hinv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ v = u := by
        have hid : (toComplexSurface α₁) ∘ (toComplexSurface α₁).symm = id :=
          funext (toComplexSurface α₁).apply_symm_apply
        have h1 := mfderiv_comp x hto1_md hfrom_md
        rw [hid, mfderiv_id] at h1
        exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) h1.symm
      have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x u =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) x₀ v := by
        have h1 := mfderiv_comp (M := ComplexSurface α₁) (M' := S₀) (M'' := ComplexSurface α₂)
          x hto2_md hfrom_md
        exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) h1
      have hrc := hdef x₀ v
      have hre2 : (holomorphicRealCovector α₂.complexOneForm (g x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x u)).re = α₂.realCovector x₀ v 0 := by
        rw [hchain]; rfl
      have him2 : (holomorphicRealCovector α₂.complexOneForm (g x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x u)).im = α₂.realCovector x₀ v 1 := by
        rw [hchain]; rfl
      have hre1 : (holomorphicRealCovector α₁.complexOneForm x u).re = α₁.realCovector x₀ v 0 := by
        change (holomorphicRealCovector α₁.complexOneForm x u).re =
          (holomorphicRealCovector α₁.complexOneForm (toComplexSurface α₁ x₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ v)).re
        rw [hinv]; rfl
      have him1 : (holomorphicRealCovector α₁.complexOneForm x u).im = α₁.realCovector x₀ v 1 := by
        change (holomorphicRealCovector α₁.complexOneForm x u).im =
          (holomorphicRealCovector α₁.complexOneForm (toComplexSurface α₁ x₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ v)).im
        rw [hinv]; rfl
      rw [hre2, him2, hre1, him1, hrc]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨h0re, h0im⟩ := hvec (w 0)
    obtain ⟨h1re, h1im⟩ := hvec (w 1)
    rw [h0re, h0im, h1re, h1im, Matrix.det_fin_two]
    ring
  refine ⟨?_, hpull⟩
  obtain ⟨x₀, hx₀⟩ := α₁.ne_zero
  exact isOrientationPreserving_of_pullback_areaForm_pos g hx₀ hB (congrFun hpull x₀)

theorem flatArea_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det)
    (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    flatArea α₂ = B.det * flatArea α₁ := by
  obtain ⟨hor, hpull⟩ := isOrientationPreserving_of_linearDeform hB hdef
  set g := liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
  have hcoe : (g.toHomeomorph : ComplexSurface α₁ → ComplexSurface α₂) = g := rfl
  have hcov := g.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hor (φ := areaForm α₂.complexOneForm)
    (by rw [g.toHomeomorph.surjective.range_eq]; exact subset_univ _)
  rw [hcoe, hpull, TauCeti.integralTopForm_smul] at hcov
  exact hcov.symm

theorem areaMeasure_of_linearDeform [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det)
    (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    areaMeasure α₂ = ENNReal.ofReal B.det • areaMeasure α₁ := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨_, hpull⟩ := isOrientationPreserving_of_linearDeform hB hdef
  set g := liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
  have hcoe : (g.toHomeomorph : ComplexSurface α₁ → ComplexSurface α₂) = g := rfl
  have hmp := Homeomorph.measurePreserving_measure_mpullback g.toHomeomorph
    (g.mdifferentiable one_ne_zero) (areaForm α₂.complexOneForm)
  rw [hcoe, hpull, TauCeti.RoughForm.measure_smul, abs_of_pos hB] at hmp
  rw [areaMeasure, areaMeasure, ← hmp.map_eq,
    Measure.map_map (toComplexSurface α₂).symm.measurable g.continuous.measurable]
  exact Measure.map_smul (ENNReal.ofReal B.det) (toComplexSurface α₁).symm.measurable.aemeasurable

end OrientationAndMeasure

end Dynamics
