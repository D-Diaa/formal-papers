module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Analytic Regularity for the Planar Helmholtz and Weak Poisson Equations

standard Lean axioms Petrowsky interior real-analyticity and unique continuation for weak
solutions of the
planar Helmholtz equation `Δ u + c • u = 0` on open subsets `Ω ⊆ EuclideanSpace ℝ (Fin 2)`:
- Bridge between `Laplacian.laplacian` (`Δ`) and `Elasticity.planarScalarLaplacian`.
- Weak Helmholtz predicate `Elasticity.IsWeakHelmholtzOn` with full algebraic, congruence,
  restriction, continuous linear map, and classical-to-weak API.
- 3D harmonic lift `Elasticity.helmholtzLiftFactor` (`u(x) ↦ g(t) • u(x)` on `Ω × ℝ`),
  Petrowsky interior real-analyticity (`IsWeakHelmholtzOn.exists_analyticOnNhd_ae_eq`,
  `IsWeakHelmholtzOn.analyticOnNhd`), unique continuation
  (`IsWeakHelmholtzOn.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball`), and weak Poisson /
  biharmonic slice analyticity (`analyticOnNhd_of_weak_laplacian_eq_harmonic`).
- Positive and negative non-vacuity witnesses (`isWeakHelmholtzOn_cos_coord_zero`,
  `not_isWeakHelmholtzOn_const_one`).

## Main declarations

- `Elasticity.laplacian_eq_planarScalarLaplacian`,
  `Elasticity.planarScalarLaplacian_ofReal_eq_laplacian`,
  `Elasticity.planarScalarLaplacian_testFunction_eq_laplacian`
- `Elasticity.IsWeakHelmholtzOn`, `Elasticity.isWeakHelmholtzOn_iff`,
  `Elasticity.IsWeakHelmholtzOn.of_contDiffOn`,
  `Elasticity.isWeakHelmholtzOn_zero_iff_weaklyHarmonicOn`
- `Elasticity.helmholtzLiftFactor`, `Elasticity.contDiff_helmholtzLiftFactor`,
  `Elasticity.deriv_deriv_helmholtzLiftFactor`
- `Elasticity.IsWeakHelmholtzOn.exists_analyticOnNhd_ae_eq`,
  `Elasticity.IsWeakHelmholtzOn.analyticOnNhd`,
  `Elasticity.IsWeakHelmholtzOn.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball`,
  `Elasticity.analyticOnNhd_of_weak_laplacian_eq_harmonic`
- `Elasticity.isWeakHelmholtzOn_cos_coord_zero`, `Elasticity.not_isWeakHelmholtzOn_const_one`
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev E₃ := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)

/-! ### Bridge between `Laplacian.laplacian` and `planarScalarLaplacian` -/
section LaplacianBridge

/-- On `EuclideanSpace ℝ (Fin 2) → ℂ`, `Δ` agrees with `planarScalarLaplacian` wherever
`fderiv ℝ f` is differentiable. -/
theorem laplacian_eq_planarScalarLaplacian_of_differentiableAt {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = planarScalarLaplacian f x := by
  have hb : ∀ i : Fin 2, EuclideanSpace.basisFun (Fin 2) ℝ i = planarBasis i := fun i ↦ by
    ext j; simp [EuclideanSpace.basisFun_apply, planarBasis_apply]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf,
    planarScalarLaplacian_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [hb i]; rfl

/-- On `EuclideanSpace ℝ (Fin 2) → ℂ`, `Δ` agrees with `planarScalarLaplacian` at `C²` points. -/
theorem laplacian_eq_planarScalarLaplacian {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = planarScalarLaplacian f x :=
  laplacian_eq_planarScalarLaplacian_of_differentiableAt <|
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Applying `planarScalarLaplacian` to a real-valued `C²` function coerced to `ℂ` agrees with
`(Δ f x : ℂ)`. -/
theorem planarScalarLaplacian_ofReal_eq_laplacian {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    planarScalarLaplacian (fun y ↦ (f y : ℂ)) x = (Δ f x : ℂ) := by
  have hcomp : ContDiffAt ℝ 2 (fun y ↦ (f y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  rw [← laplacian_eq_planarScalarLaplacian hcomp]
  exact hf.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

/-- For `φ ∈ 𝓓(Ω, ℝ)`, `planarScalarLaplacian` of `φ` coerced to `ℂ` agrees with `(Δ φ : ℂ)`. -/
theorem planarScalarLaplacian_testFunction_eq_laplacian
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (fun y ↦ ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y : ℂ)) x =
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) :=
  planarScalarLaplacian_ofReal_eq_laplacian (φ.contDiff.of_le (by simp)).contDiffAt

end LaplacianBridge

/-! ### Weak 2D Helmholtz Predicate and API -/
section WeakHelmholtz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2) → F}

/-- Weak (distributional) solution of `Δ u + c • u = 0` on an open set `Ω ⊆ ℝ²`. -/
def IsWeakHelmholtzOn (c : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → F) : Prop :=
  LocallyIntegrableOn u Ω MeasureTheory.volume ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x + c * φ x) • u x = 0

/-- Definitional unfolding of `IsWeakHelmholtzOn`. -/
theorem isWeakHelmholtzOn_iff : IsWeakHelmholtzOn c Ω u ↔
    LocallyIntegrableOn u Ω MeasureTheory.volume ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x + c * φ x) • u x = 0 := Iff.rfl

/-- A weak Helmholtz solution on `Ω` is locally integrable on `Ω`. -/
theorem IsWeakHelmholtzOn.locallyIntegrableOn (h : IsWeakHelmholtzOn c Ω u) :
    LocallyIntegrableOn u Ω MeasureTheory.volume := h.1

/-- The defining variational identity for a weak Helmholtz solution. -/
theorem IsWeakHelmholtzOn.integral_eq_zero (h : IsWeakHelmholtzOn c Ω u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x + c * φ x) • u x = 0 := h.2 φ

private lemma int_lap_smul (hu : LocallyIntegrableOn u Ω volume) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ Δ (φ : E₂ → ℝ) x • u x) volume := by
  simpa only [TestFunction.laplacianCLM_apply] using
    TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E₂ (𝓓(Ω, ℝ)) φ) hu

private lemma int_mul_smul (hu : LocallyIntegrableOn u Ω volume) (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (c * (φ : E₂ → ℝ) x) • u x) volume :=
  ((TestFunction.integrable_smul φ hu).smul c).congr (ae_of_all _ fun _ ↦ by simp [mul_smul])

private lemma int_helm_smul (hu : LocallyIntegrableOn u Ω volume) (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (Δ (φ : E₂ → ℝ) x + c * φ x) • u x) volume :=
  ((int_lap_smul hu φ).add (int_mul_smul hu c φ)).congr (ae_of_all _ fun _ ↦ by simp [add_smul])

/-- The zero function is a weak Helmholtz solution for every parameter `c`. -/
@[simp] theorem isWeakHelmholtzOn_zero :
    IsWeakHelmholtzOn c Ω (0 : EuclideanSpace ℝ (Fin 2) → F) :=
  ⟨locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- Weak Helmholtz solutions are closed under restriction to smaller open sets. -/
theorem IsWeakHelmholtzOn.mono {Ω' : Opens (EuclideanSpace ℝ (Fin 2))}
    (h : IsWeakHelmholtzOn c Ω u) (hΩ : Ω' ≤ Ω) : IsWeakHelmholtzOn c Ω' u :=
  ⟨h.locallyIntegrableOn.mono_set hΩ,
    fun φ ↦ h.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- Weak Helmholtz solutions depend only on their a.e. equivalence class on `Ω`. -/
theorem IsWeakHelmholtzOn.congr_ae (h : IsWeakHelmholtzOn c Ω u)
    (huv : u =ᵐ[volume.restrict Ω] v) : IsWeakHelmholtzOn c Ω v := by
  refine ⟨h.locallyIntegrableOn.congr huv, fun φ ↦ ?_⟩; rw [← h.2 φ]; refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict huv] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E₂)
  · rw [hx hxΩ]
  · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (φ.tsupport_subset h'),
      image_eq_zero_of_notMem_tsupport fun h' ↦
        hxΩ (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h'))]

/-- Weak Helmholtz solutions are closed under negation. -/
theorem IsWeakHelmholtzOn.neg (h : IsWeakHelmholtzOn c Ω u) : IsWeakHelmholtzOn c Ω (-u) :=
  ⟨h.1.neg, fun φ ↦ by simp only [Pi.neg_apply, smul_neg, integral_neg, h.2 φ, neg_zero]⟩

/-- Weak Helmholtz solutions are closed under real scalar multiplication. -/
theorem IsWeakHelmholtzOn.smul (h : IsWeakHelmholtzOn c Ω u) (a : ℝ) :
    IsWeakHelmholtzOn c Ω (a • u) :=
  ⟨h.1.smul a, fun φ ↦ by simp only [Pi.smul_apply, smul_comm _ a, integral_smul, h.2 φ, smul_zero]⟩

/-- Weak Helmholtz solutions are closed under addition. -/
theorem IsWeakHelmholtzOn.add (hu : IsWeakHelmholtzOn c Ω u) (hv : IsWeakHelmholtzOn c Ω v) :
    IsWeakHelmholtzOn c Ω (u + v) := ⟨hu.1.add hv.1, fun φ ↦ by
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (int_helm_smul hu.1 c φ) (int_helm_smul hv.1 c φ), hu.2 φ, hv.2 φ, add_zero]⟩

/-- Weak Helmholtz solutions are closed under subtraction. -/
theorem IsWeakHelmholtzOn.sub (hu : IsWeakHelmholtzOn c Ω u) (hv : IsWeakHelmholtzOn c Ω v) :
    IsWeakHelmholtzOn c Ω (u - v) := by simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Continuous linear maps between complete normed spaces preserve weak Helmholtz solutions. -/
theorem IsWeakHelmholtzOn.clm_comp [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (h : IsWeakHelmholtzOn c Ω u) (L : F →L[ℝ] G) :
    IsWeakHelmholtzOn c Ω (fun x ↦ L (u x)) := ⟨L.locallyIntegrableOn_comp h.1, fun φ ↦ by
  simpa only [map_smul, h.2 φ, map_zero] using L.integral_comp_comm (int_helm_smul h.1 c φ)⟩

/-- Every classical `C²` solution of `Δ u + c • u = 0` on `Ω` is a weak Helmholtz solution. -/
theorem IsWeakHelmholtzOn.of_contDiffOn (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), Δ u x + c • u x = 0) :
    IsWeakHelmholtzOn c Ω u := by
  have hloc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hloc, fun φ ↦ ?_⟩
  by_cases hF : CompleteSpace F
  swap; · exact integral_of_not_completeSpace hF
  have _ : CompleteSpace F := hF
  have hΔloc : LocallyIntegrableOn (Δ u) Ω volume :=
    (hu.continuousOn_laplacian Ω.isOpen).locallyIntegrableOn Ω.isOpen.measurableSet
  have hΔi := TestFunction.integrable_smul φ hΔloc
  have h2' : Integrable (fun x ↦ (φ : E₂ → ℝ) x • (c • u x)) volume :=
    (int_mul_smul hloc c φ).congr (ae_of_all _ fun _ ↦ by dsimp; rw [mul_comm, mul_smul])
  simp_rw [add_smul]
  rw [integral_add (int_lap_smul hloc φ) (int_mul_smul hloc c φ),
    hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ,
    show ∫ x, (c * (φ : E₂ → ℝ) x) • u x = ∫ x, (φ : E₂ → ℝ) x • (c • u x) from
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; rw [mul_comm, mul_smul]),
    ← integral_add hΔi h2']
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.zero_apply]
  by_cases hx : x ∈ (Ω : Set E₂)
  · rw [← smul_add, heq x hx, smul_zero]
  · simp [φ.zero_on_compl hx]

/-- At parameter `c = 0`, `IsWeakHelmholtzOn` coincides with `TauCeti.WeaklyHarmonicOn`. -/
theorem isWeakHelmholtzOn_zero_iff_weaklyHarmonicOn :
    IsWeakHelmholtzOn 0 Ω u ↔ TauCeti.WeaklyHarmonicOn MeasureTheory.volume Ω u := by
  simp [isWeakHelmholtzOn_iff, TauCeti.weaklyHarmonicOn_iff]

end WeakHelmholtz

/-! ### 3D Harmonic Lift and Petrowsky Real-Analyticity -/
section HarmonicLift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Auxiliary 1D multiplier `g(t)` satisfying `g''(t) = c * g(t)` and `g(0) = 1`. -/
noncomputable def helmholtzLiftFactor (c t : ℝ) : ℝ :=
  if 0 ≤ c then Real.exp (Real.sqrt c * t) else Real.cos (Real.sqrt (-c) * t)

/-- Definitional unfolding of `helmholtzLiftFactor`. -/
lemma helmholtzLiftFactor_def (c t : ℝ) : helmholtzLiftFactor c t =
    if 0 ≤ c then Real.exp (Real.sqrt c * t) else Real.cos (Real.sqrt (-c) * t) := rfl

/-- Evaluation of `helmholtzLiftFactor` for `0 ≤ c`. -/
lemma helmholtzLiftFactor_of_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    helmholtzLiftFactor c t = Real.exp (Real.sqrt c * t) := by simp [helmholtzLiftFactor, hc]

/-- Evaluation of `helmholtzLiftFactor` for `c < 0`. -/
lemma helmholtzLiftFactor_of_neg {c : ℝ} (hc : c < 0) (t : ℝ) :
    helmholtzLiftFactor c t = Real.cos (Real.sqrt (-c) * t) := by
  simp [helmholtzLiftFactor, not_le.mpr hc]

/-- Normalization `helmholtzLiftFactor c 0 = 1`. -/
@[simp, grind =] lemma helmholtzLiftFactor_zero (c : ℝ) : helmholtzLiftFactor c 0 = 1 := by
  by_cases hc : 0 ≤ c <;> simp [helmholtzLiftFactor, hc]

/-- `helmholtzLiftFactor c` is smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_helmholtzLiftFactor (c : ℝ) : ContDiff ℝ ⊤ (helmholtzLiftFactor c) := by
  by_cases hc : 0 ≤ c
  · rw [funext (helmholtzLiftFactor_of_nonneg hc)]
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  · rw [funext (helmholtzLiftFactor_of_neg (lt_of_not_ge hc))]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Second-order ODE satisfied by `helmholtzLiftFactor c`: `g''(t) = c * g(t)`. -/
theorem deriv_deriv_helmholtzLiftFactor (c t : ℝ) :
    deriv (deriv (helmholtzLiftFactor c)) t = c * helmholtzLiftFactor c t := by
  by_cases hc : 0 ≤ c
  · have hd : ∀ s, HasDerivAt (fun r ↦ Real.exp (Real.sqrt c * r))
        (Real.sqrt c * Real.exp (Real.sqrt c * s)) s := fun s ↦ by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (Real.sqrt c))
    rw [show deriv (helmholtzLiftFactor c) = fun s ↦ Real.sqrt c * Real.exp (Real.sqrt c * s) from
      funext fun s ↦ by rw [funext (helmholtzLiftFactor_of_nonneg hc)]; exact (hd s).deriv,
      helmholtzLiftFactor_of_nonneg hc, ((hd t).const_mul _).deriv, ← mul_assoc,
      Real.mul_self_sqrt hc]
  · have hcn : c < 0 := lt_of_not_ge hc
    have hd1 : ∀ s, HasDerivAt (fun r ↦ Real.cos (Real.sqrt (-c) * r))
        (-(Real.sqrt (-c) * Real.sin (Real.sqrt (-c) * s))) s := fun s ↦ by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul (Real.sqrt (-c)))
    have hsin : HasDerivAt (fun s ↦ Real.sin (Real.sqrt (-c) * s))
        (Real.cos (Real.sqrt (-c) * t) * Real.sqrt (-c)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (Real.sqrt (-c)))
    rw [show deriv (helmholtzLiftFactor c) =
        fun s ↦ -(Real.sqrt (-c) * Real.sin (Real.sqrt (-c) * s)) from
        funext fun s ↦ by rw [funext (helmholtzLiftFactor_of_neg hcn)]; exact (hd1 s).deriv,
      helmholtzLiftFactor_of_neg hcn, ((hsin.const_mul _).fun_neg).deriv,
      show -(Real.sqrt (-c) * (Real.cos (Real.sqrt (-c) * t) * Real.sqrt (-c))) =
        -(Real.sqrt (-c) * Real.sqrt (-c)) * Real.cos (Real.sqrt (-c) * t) by ring,
      Real.mul_self_sqrt (by linarith)]; ring

private noncomputable abbrev prodCLE := WithLp.prodContinuousLinearEquiv 2 ℝ E₂ ℝ

private noncomputable def inlL : E₂ →L[ℝ] E₃ :=
  prodCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E₂ ℝ)

private noncomputable def inrL : ℝ →L[ℝ] E₃ :=
  prodCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E₂ ℝ)

private def prodCylinder (Ω : Opens E₂) : Opens E₃ :=
  ⟨(fun p : E₃ ↦ (WithLp.ofLp p).1) ⁻¹' (Ω : Set E₂),
    Ω.isOpen.preimage (WithLp.fstL 2 ℝ E₂ ℝ).continuous⟩

private lemma toLp_eq_inlL_add (x : E₂) (t : ℝ) :
    WithLp.toLp 2 (x, t) = inlL x + WithLp.toLp 2 ((0 : E₂), t) := by
  apply WithLp.ofLp_injective 2; ext <;> simp [inlL]

private lemma toLp_eq_inrL_add (x : E₂) (t : ℝ) :
    WithLp.toLp 2 (x, t) = inrL t + WithLp.toLp 2 (x, (0 : ℝ)) := by
  apply WithLp.ofLp_injective 2; ext <;> simp [inrL]

private lemma laplacian_real_eq_dd (g : ℝ → ℝ) (t : ℝ) : Δ g t = deriv (deriv g) t := by
  rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma laplacian_comp_aff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E₃ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (L : E →L[ℝ] E₃) (a : E₃) (x : E) : Δ (fun y ↦ Φ (L y + a)) x =
      ∑ i, fderiv ℝ (fderiv ℝ Φ) (L x + a) (L (stdOrthonormalBasis ℝ E i))
        (L (stdOrthonormalBasis ℝ E i)) := by
  set b := stdOrthonormalBasis ℝ E
  have haff : ∀ y, HasFDerivAt (fun z : E ↦ L z + a) L y := fun y ↦ by
    simpa [add_zero] using L.hasFDerivAt.fun_add (hasFDerivAt_const a y)
  have hcomp : ContDiff ℝ 2 (fun y : E ↦ Φ (L y + a)) := hΦ.comp (L.contDiff.add contDiff_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hcomp.fderiv_right (by norm_num)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ fderiv ℝ (fun z ↦ Φ (L z + a)) y (b i)) =
      fun y ↦ fderiv ℝ Φ (L y + a) (L (b i)) from funext fun y ↦ by
        simpa [Function.comp_def] using congrArg (fun M : E →L[ℝ] ℝ ↦ M (b i))
          ((hΦ.differentiable (by norm_num) (L y + a)).hasFDerivAt.comp y (haff y)).fderiv]
  have hD2 := (ContinuousLinearMap.apply ℝ ℝ (L (b i))).hasFDerivAt.comp (L x + a)
    ((hΦ.fderiv_right (by norm_num)).differentiable one_ne_zero (L x + a)).hasFDerivAt
  simpa [Function.comp_def] using
    congrArg (fun M : E →L[ℝ] ℝ ↦ M (b i)) (hD2.comp x (haff x)).fderiv

private lemma laplacian_slice_x_eq {Φ : E₃ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x : E₂) (t : ℝ) :
    Δ (fun y ↦ Φ (WithLp.toLp 2 (y, t))) x =
      ∑ i, fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x, t)) (inlL (stdOrthonormalBasis ℝ E₂ i))
        (inlL (stdOrthonormalBasis ℝ E₂ i)) := by
  rw [show (fun y ↦ Φ (WithLp.toLp 2 (y, t))) = fun y ↦ Φ (inlL y + WithLp.toLp 2 ((0 : E₂), t))
      from funext fun y ↦ by rw [toLp_eq_inlL_add],
    laplacian_comp_aff hΦ inlL _ x, ← toLp_eq_inlL_add]

private lemma laplacian_withLp_prod_eq {Φ : E₃ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x : E₂) (t : ℝ) :
    Δ Φ (WithLp.toLp 2 (x, t)) =
      Δ (fun y ↦ Φ (WithLp.toLp 2 (y, t))) x + Δ (fun s ↦ Φ (WithLp.toLp 2 (x, s))) t := by
  have ht : Δ (fun s ↦ Φ (WithLp.toLp 2 (x, s))) t =
      ∑ j, fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x, t)) (inrL (stdOrthonormalBasis ℝ ℝ j))
        (inrL (stdOrthonormalBasis ℝ ℝ j)) := by
    rw [show (fun s ↦ Φ (WithLp.toLp 2 (x, s))) = fun s ↦ Φ (inrL s + WithLp.toLp 2 (x, (0 : ℝ)))
      from funext fun s ↦ by rw [toLp_eq_inrL_add],
      laplacian_comp_aff hΦ inrL _ t, ← toLp_eq_inrL_add]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis Φ
      ((stdOrthonormalBasis ℝ E₂).prod (stdOrthonormalBasis ℝ ℝ))) _,
    Fintype.sum_sum_type, laplacian_slice_x_eq hΦ, ht]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · simp [iteratedFDeriv_two_apply, OrthonormalBasis.prod_apply, inlL]
  · simp [iteratedFDeriv_two_apply, OrthonormalBasis.prod_apply, inrL]

private noncomputable def sliceTestX {Ω : Opens E₂} (Φ : 𝓓(prodCylinder Ω, ℝ)) (t : ℝ) :
    𝓓(Ω, ℝ) := by
  have hK : IsCompact (Prod.fst '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ))) :=
    (Φ.hasCompactSupport.isCompact.image prodCLE.continuous).image continuous_fst
  have hsub : tsupport (fun x ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t))) ⊆
      Prod.fst '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ)) :=
    closure_minimal (fun x hx ↦ ⟨(x, t), ⟨_, subset_tsupport _ hx, rfl⟩, rfl⟩) hK.isClosed
  refine ⟨fun x ↦ Φ (WithLp.toLp 2 (x, t)),
    Φ.contDiff.comp (prodCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)),
    hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  rintro _ ⟨⟨x, s⟩, ⟨p, hp, hp'⟩, rfl⟩
  exact (congrArg Prod.fst hp') ▸ (Φ.tsupport_subset hp : (WithLp.ofLp p).1 ∈ (Ω : Set E₂))

private noncomputable def sliceTestT {Ω : Opens E₂} (Φ : 𝓓(prodCylinder Ω, ℝ)) (x : E₂) :
    𝓓((⊤ : Opens ℝ), ℝ) := by
  have hK : IsCompact (Prod.snd '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ))) :=
    (Φ.hasCompactSupport.isCompact.image prodCLE.continuous).image continuous_snd
  have hsub : tsupport (fun t ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t))) ⊆
      Prod.snd '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ)) :=
    closure_minimal (fun t ht ↦ ⟨(x, t), ⟨_, subset_tsupport _ ht, rfl⟩, rfl⟩) hK.isClosed
  exact ⟨fun t ↦ Φ (WithLp.toLp 2 (x, t)),
    Φ.contDiff.comp (prodCLE.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)),
    hK.of_isClosed_subset (isClosed_tsupport _) hsub, subset_univ _⟩

private lemma sliceTestT_coe {Ω : Opens E₂} (Φ : 𝓓(prodCylinder Ω, ℝ)) (x : E₂) :
    (sliceTestT Φ x : ℝ → ℝ) = fun t ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t)) := rfl

private lemma locallyIntegrableOn_prod_smul {Ω : Opens E₂} {v : E₂ → F}
    (hv : LocallyIntegrableOn v Ω volume) {g : ℝ → ℝ} (hg : Continuous g) :
    LocallyIntegrableOn (fun p : E₃ ↦ g (WithLp.ofLp p).2 • v (WithLp.ofLp p).1)
      (prodCylinder Ω) volume := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hp)
  set Kx := closedBall (WithLp.ofLp p).1 r; set Kt := closedBall (WithLp.ofLp p).2 1
  refine ⟨WithLp.ofLp ⁻¹' (Kx ×ˢ Kt), nhdsWithin_le_nhds <|
    prodCLE.continuous.continuousAt.preimage_mem_nhds <|
      prod_mem_nhds (closedBall_mem_nhds _ hr) (closedBall_mem_nhds _ zero_lt_one), ?_⟩
  have hprod : IntegrableOn (fun q : E₂ × ℝ ↦ g q.2 • v q.1) (Kx ×ˢ Kt) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding (g := fun q : ℝ × E₂ ↦ g q.1 • v q.2)).mpr
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).smul_prod
        (hv.integrableOn_compact_subset hball (isCompact_closedBall _ _)))
  exact ((WithLp.volume_preserving_ofLp E₂ ℝ).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (E₂ × ℝ)).symm.measurableEmbedding (s := Kx ×ˢ Kt)
    (f := fun q : E₂ × ℝ ↦ g q.2 • v q.1)).mpr hprod

private lemma integrable_prod_box_smul {Kx : Set E₂} {Kt : Set ℝ} (hKx : IsCompact Kx)
    (hKt : IsCompact Kt) {v : E₂ → F} (hvK : IntegrableOn v Kx volume) {ψ : E₂ × ℝ → ℝ}
    (hψc : Continuous ψ) (hψ0 : ∀ x t, (x, t) ∉ Kx ×ˢ Kt → ψ (x, t) = 0) :
    Integrable (fun q : E₂ × ℝ ↦ ψ q • v q.1) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := (hKx.prod hKt).exists_bound_of_continuousOn hψc.continuousOn
  have h1 := IntegrableOn.integrable_indicator hvK.norm hKx.measurableSet
  have h2 : Integrable (Kt.indicator fun _ : ℝ ↦ M) volume :=
    (integrableOn_const hKt.measure_lt_top.ne).integrable_indicator hKt.measurableSet
  refine (h1.mul_prod h2).mono' ?_ (ae_of_all _ fun ⟨x, t⟩ ↦ ?_)
  · exact (hψc.aestronglyMeasurable.smul
      (IntegrableOn.integrable_indicator hvK hKx.measurableSet).aestronglyMeasurable.comp_fst).congr
      (ae_of_all _ fun ⟨x, t⟩ ↦ by
        by_cases hx : x ∈ Kx
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, hψ0 x t fun h ↦ hx h.1])
  · by_cases hm : (x, t) ∈ Kx ×ˢ Kt
    · simp only [Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2, norm_smul]
      rw [mul_comm ‖v x‖ M]; exact mul_le_mul_of_nonneg_right (hM (x, t) hm) (norm_nonneg _)
    · rw [hψ0 x t hm, zero_smul, norm_zero]
      by_cases hx : x ∈ Kx
      · simp [Set.indicator_of_notMem (fun ht ↦ hm ⟨hx, ht⟩)]
      · simp [Set.indicator_of_notMem hx]

private lemma integral_laplacian_smul_prod_eq [CompleteSpace F] {Ω : Opens E₂} {v : E₂ → F}
    (hv : LocallyIntegrableOn v Ω volume) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (Φ : 𝓓(prodCylinder Ω, ℝ)) :
    ∫ p : E₃, Δ (Φ : E₃ → ℝ) p • (g (WithLp.ofLp p).2 • v (WithLp.ofLp p).1) =
      ∫ t : ℝ, (g t • (∫ x : E₂, Δ (sliceTestX Φ t : E₂ → ℝ) x • v x) +
        deriv (deriv g) t • (∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • v x)) := by
  set Kx := Prod.fst '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ))
  set Kt := Prod.snd '' (WithLp.ofLp '' tsupport (Φ : E₃ → ℝ))
  have hKx := (Φ.hasCompactSupport.isCompact.image prodCLE.continuous).image continuous_fst
  have hKt := (Φ.hasCompactSupport.isCompact.image prodCLE.continuous).image continuous_snd
  have hvK : IntegrableOn v Kx volume := hv.integrableOn_compact_subset (by
    rintro _ ⟨⟨x, s⟩, ⟨p, hp, hp'⟩, rfl⟩
    exact (congrArg Prod.fst hp') ▸ (Φ.tsupport_subset hp : (WithLp.ofLp p).1 ∈ (Ω : Set E₂))) hKx
  have hΦ_s : ∀ x t, (x, t) ∉ Kx ×ˢ Kt → (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t)) = 0 := fun x t h ↦
    image_eq_zero_of_notMem_tsupport (f := (Φ : E₃ → ℝ)) fun hm ↦
      h ⟨⟨(x, t), ⟨_, hm, rfl⟩, rfl⟩, ⟨(x, t), ⟨_, hm, rfl⟩, rfl⟩⟩
  have hLx_s : ∀ x t, (x, t) ∉ Kx ×ˢ Kt →
      Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, t))) x = 0 := fun x t hxt ↦ by
    by_cases htx : t ∈ Kt
    · have hs : tsupport (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, t))) ⊆ Kx :=
        closure_minimal (fun y hy ↦ ⟨(y, t), ⟨_, subset_tsupport _ hy, rfl⟩, rfl⟩) hKx.isClosed
      exact image_eq_zero_of_notMem_tsupport fun h ↦
        hxt ⟨hs (TauCeti.tsupport_laplacian_subset _ h), htx⟩
    · rw [show (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, t))) = fun _ ↦ 0 from
        funext fun y ↦ hΦ_s y t fun h ↦ htx h.2]; simp
  have hLt_s : ∀ x t, (x, t) ∉ Kx ×ˢ Kt →
      Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, s))) t = 0 := fun x t hxt ↦ by
    by_cases hxx : x ∈ Kx
    · have hs : tsupport (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, s))) ⊆ Kt :=
        closure_minimal (fun s hs ↦ ⟨(x, s), ⟨_, subset_tsupport _ hs, rfl⟩, rfl⟩) hKt.isClosed
      exact image_eq_zero_of_notMem_tsupport fun h ↦
        hxt ⟨hxx, hs (TauCeti.tsupport_laplacian_subset _ h)⟩
    · rw [show (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, s))) = fun _ ↦ 0 from
        funext fun s ↦ hΦ_s x s fun h ↦ hxx h.1]; simp
  have hΦ2 : ContDiff ℝ 2 (Φ : E₃ → ℝ) := Φ.contDiff.of_le (by simp)
  have hD2 := (hΦ2.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  have hcLx : Continuous
      (fun q : E₂ × ℝ ↦ Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, q.2))) q.1) := by
    rw [show (fun q : E₂ × ℝ ↦ Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, q.2))) q.1) =
        fun q ↦ ∑ i, fderiv ℝ (fderiv ℝ (Φ : E₃ → ℝ)) (WithLp.toLp 2 q)
          (inlL (stdOrthonormalBasis ℝ E₂ i)) (inlL (stdOrthonormalBasis ℝ E₂ i)) from
      funext fun ⟨x, t⟩ ↦ laplacian_slice_x_eq hΦ2 x t]; fun_prop
  have hcLt : Continuous
      (fun q : E₂ × ℝ ↦ Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (q.1, s))) q.2) := by
    rw [show (fun q : E₂ × ℝ ↦ Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (q.1, s))) q.2) =
        fun q ↦ Δ (Φ : E₃ → ℝ) (WithLp.toLp 2 q) -
          Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, q.2))) q.1 from
      funext fun ⟨x, t⟩ ↦ by linarith [laplacian_withLp_prod_eq hΦ2 x t]]
    exact (hΦ2.continuous_laplacian.comp prodCLE.symm.continuous).sub hcLx
  have hg2c : Continuous (fun t ↦ deriv (deriv g) t) := by
    rw [show (fun t ↦ deriv (deriv g) t) = Δ g from funext fun t ↦ (laplacian_real_eq_dd g t).symm]
    exact hg.continuous_laplacian
  have hix : Integrable (fun q : E₂ × ℝ ↦
      (Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, q.2))) q.1 * g q.2) • v q.1)
      (volume.prod volume) :=
    integrable_prod_box_smul hKx hKt hvK (hcLx.mul (hg.continuous.comp continuous_snd))
      fun x t h ↦ by dsimp; rw [hLx_s x t h, zero_mul]
  have hit : Integrable (fun q : E₂ × ℝ ↦
      (Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (q.1, s))) q.2 * g q.2) • v q.1)
      (volume.prod volume) :=
    integrable_prod_box_smul hKx hKt hvK (hcLt.mul (hg.continuous.comp continuous_snd))
      fun x t h ↦ by dsimp; rw [hLt_s x t h, zero_mul]
  have hig : Integrable (fun q : E₂ × ℝ ↦
      ((Φ : E₃ → ℝ) (WithLp.toLp 2 q) * deriv (deriv g) q.2) • v q.1) (volume.prod volume) :=
    integrable_prod_box_smul hKx hKt hvK
      ((Φ.contDiff.continuous.comp prodCLE.symm.continuous).mul (hg2c.comp continuous_snd))
      fun x t h ↦ by dsimp; rw [hΦ_s x t h, zero_mul]
  have hsmX : ∀ t : ℝ, ∫ x : E₂,
      (Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, t))) x * g t) • v x =
      g t • ∫ x : E₂, Δ (sliceTestX Φ t : E₂ → ℝ) x • v x := fun _ ↦ by
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; rw [mul_comm, mul_smul]; rfl)
  have hsmG : ∀ t : ℝ, ∫ x : E₂,
      ((Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t)) * deriv (deriv g) t) • v x =
      deriv (deriv g) t • ∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • v x := fun _ ↦ by
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; rw [mul_comm, mul_smul]; rfl)
  rw [← (WithLp.volume_preserving_toLp E₂ ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (E₂ × ℝ)).measurableEmbedding
    (fun p : E₃ ↦ Δ (Φ : E₃ → ℝ) p • (g (WithLp.ofLp p).2 • v (WithLp.ofLp p).1)),
    Measure.volume_eq_prod,
    show (fun q : E₂ × ℝ ↦ Δ (Φ : E₃ → ℝ) (WithLp.toLp 2 q) • (g q.2 • v q.1)) =
      fun q ↦ (Δ (fun y ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (y, q.2))) q.1 * g q.2) • v q.1 +
        (Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (q.1, s))) q.2 * g q.2) • v q.1 from by
      ext ⟨x, t⟩; dsimp; rw [laplacian_withLp_prod_eq hΦ2 x t, smul_smul, add_mul, add_smul],
    integral_add hix hit, integral_prod_symm _ hix, integral_congr_ae (ae_of_all _ hsmX)]
  have hB : ∫ q : E₂ × ℝ, (Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (q.1, s))) q.2 * g q.2) • v q.1
      ∂(volume.prod volume) =
      ∫ t : ℝ, deriv (deriv g) t • ∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • v x := by
    rw [integral_prod _ hit]
    have hibp : ∀ x : E₂,
        ∫ t : ℝ, (Δ (fun s ↦ (Φ : E₃ → ℝ) (WithLp.toLp 2 (x, s))) t * g t) • v x =
        ∫ t : ℝ, ((Φ : E₃ → ℝ) (WithLp.toLp 2 (x, t)) * deriv (deriv g) t) • v x := fun x ↦ by
      rw [integral_smul_const, integral_smul_const]; congr 1
      have hgr := hg.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := volume) (Ω := ⊤) (sliceTestT Φ x)
      simpa only [sliceTestT_coe, smul_eq_mul, laplacian_real_eq_dd g] using hgr
    rw [integral_congr_ae (ae_of_all _ hibp), ← integral_prod _ hig, integral_prod_symm _ hig]
    exact integral_congr_ae (ae_of_all _ hsmG)
  rw [hB, ← integral_add (hix.integral_prod_right.congr (ae_of_all _ hsmX))
    (hig.integral_prod_right.congr (ae_of_all _ hsmG))]

private theorem weaklyHarmonicOn_helmholtzLift [CompleteSpace F] {c : ℝ} {Ω : Opens E₂}
    {u : E₂ → F} (hu : IsWeakHelmholtzOn c Ω u) : TauCeti.WeaklyHarmonicOn volume (prodCylinder Ω)
      (fun p : E₃ ↦ helmholtzLiftFactor c (WithLp.ofLp p).2 • u (WithLp.ofLp p).1) := by
  have hg := (contDiff_helmholtzLiftFactor c).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  rw [TauCeti.weaklyHarmonicOn_iff]
  refine ⟨locallyIntegrableOn_prod_smul hu.1 hg.continuous, fun Φ ↦ ?_⟩
  rw [integral_laplacian_smul_prod_eq hu.1 hg Φ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_); dsimp only [Pi.zero_apply]
  rw [deriv_deriv_helmholtzLiftFactor c t, mul_comm c, mul_smul, ← smul_add]
  set φ := sliceTestX Φ t
  have h2' : Integrable (fun x : E₂ ↦ c • ((φ : E₂ → ℝ) x • u x)) volume :=
    (TestFunction.integrable_smul φ hu.1).smul c
  rw [← integral_smul, ← integral_add (int_lap_smul hu.1 φ) h2',
    show (fun x : E₂ ↦ Δ (φ : E₂ → ℝ) x • u x + c • ((φ : E₂ → ℝ) x • u x)) =
      fun x ↦ (Δ (φ : E₂ → ℝ) x + c * φ x) • u x from
      funext fun _ ↦ by rw [add_smul, mul_smul], hu.2 φ, smul_zero]

/-- **Petrowsky real-analyticity for weak 2D Helmholtz solutions (a.e. representative).** -/
theorem IsWeakHelmholtzOn.exists_analyticOnNhd_ae_eq [FiniteDimensional ℝ F] {c : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → F}
    (hu : IsWeakHelmholtzOn c Ω u) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → F, AnalyticOnNhd ℝ v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨H, hH_harm, hH_ae⟩ := (weaklyHarmonicOn_helmholtzLift hu).exists_harmonicOnNhd_ae_eq
  have hprod : ∀ᵐ q : E₂ × ℝ ∂((volume : Measure E₂).prod volume),
      q.1 ∈ (Ω : Set E₂) → helmholtzLiftFactor c q.2 • u q.1 = H (WithLp.toLp 2 q) := by
    have h1 := (ae_restrict_iff' (prodCylinder Ω).isOpen.measurableSet).1 hH_ae
    filter_upwards [(WithLp.volume_preserving_toLp E₂ ℝ).quasiMeasurePreserving.ae h1]
      with q hq hm using hq (by simpa [prodCylinder] using hm)
  have hslice : ∀ᵐ t : ℝ, ∀ᵐ x : E₂,
      x ∈ (Ω : Set E₂) → helmholtzLiftFactor c t • u x = H (WithLp.toLp 2 (x, t)) :=
    Measure.ae_ae_of_ae_prod <| (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure E₂))).quasiMeasurePreserving.ae hprod
  obtain ⟨δ, hδ, hδ_nz⟩ := Metric.eventually_nhds_iff.1 <|
    (contDiff_helmholtzLiftFactor c).continuous.continuousAt.eventually
      (by rw [helmholtzLiftFactor_zero]; exact isOpen_ne.mem_nhds one_ne_zero)
  have hex : ∃ t₀ ∈ Ioo (-δ) δ, ∀ᵐ x : E₂,
      x ∈ (Ω : Set E₂) → helmholtzLiftFactor c t₀ • u x = H (WithLp.toLp 2 (x, t₀)) := by
    by_contra hno
    have hs : Ioo (-δ) δ ⊆ {t : ℝ | ¬ ∀ᵐ x : E₂, x ∈ (Ω : Set E₂) →
        helmholtzLiftFactor c t • u x = H (WithLp.toLp 2 (x, t))} := fun t ht hok ↦ hno ⟨t, ht, hok⟩
    exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith) :
      (0 : ENNReal) < volume (Ioo (-δ) δ)).ne'
      (measure_mono_null hs (by simpa only [ae_iff] using hslice))
  obtain ⟨t₀, ht₀, ht₀_ae⟩ := hex
  have hg₀ := hδ_nz (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht₀)
  refine ⟨fun x ↦ (helmholtzLiftFactor c t₀)⁻¹ • H (WithLp.toLp 2 (x, t₀)), fun x hx ↦ ?_, ?_⟩
  · have haff : AnalyticAt ℝ (fun y : E₂ ↦ WithLp.toLp 2 (y, t₀)) x := by
      rw [show (fun y : E₂ ↦ WithLp.toLp 2 (y, t₀)) = fun y ↦ inlL y + WithLp.toLp 2 ((0 : E₂), t₀)
        from funext fun y ↦ toLp_eq_inlL_add y t₀]; exact (inlL.analyticAt x).add analyticAt_const
    exact analyticAt_const.smul <| (hH_harm.analyticOnNhd (WithLp.toLp 2 (x, t₀))
      (by simpa [prodCylinder] using hx)).comp (f := fun y : E₂ ↦ WithLp.toLp 2 (y, t₀)) haff
  · rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [ht₀_ae] with x hx hxΩ; rw [← hx hxΩ, inv_smul_smul₀ hg₀]

/-- **Petrowsky real-analyticity for continuous weak 2D Helmholtz solutions.** -/
theorem IsWeakHelmholtzOn.analyticOnNhd [FiniteDimensional ℝ F] {c : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → F}
    (hu : IsWeakHelmholtzOn c Ω u) (hcont : ContinuousOn u Ω) : AnalyticOnNhd ℝ u Ω := by
  obtain ⟨v, hv, huv⟩ := hu.exists_analyticOnNhd_ae_eq
  have heq := Measure.eqOn_open_of_ae_eq huv Ω.isOpen hcont hv.continuousOn
  exact fun x hx ↦
    (hv x hx).congr (eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ (heq hy).symm)

/-- **Unique continuation for weak 2D Helmholtz solutions** on preconnected open `Ω ⊆ ℝ²`. -/
theorem IsWeakHelmholtzOn.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball [FiniteDimensional ℝ F]
    {c : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → F}
    (hu : IsWeakHelmholtzOn c Ω u) (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) (hball : u =ᵐ[volume.restrict (ball x₀ r)] 0) :
    u =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨v, hv, huv⟩ := hu.exists_analyticOnNhd_ae_eq
  set U : Set E₂ := ball x₀ r ∩ (Ω : Set E₂)
  have h1 : u =ᵐ[volume.restrict U] v :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right huv
  have h2 : u =ᵐ[volume.restrict U] 0 :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hball
  have hv_eq := Measure.eqOn_open_of_ae_eq (h1.symm.trans h2) (isOpen_ball.inter Ω.isOpen)
    (hv.continuousOn.mono inter_subset_right) continuousOn_const
  have hv_zero := hv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx₀
    (eventually_of_mem ((isOpen_ball.inter Ω.isOpen).mem_nhds ⟨mem_ball_self hr, hx₀⟩) hv_eq)
  refine huv.trans ?_; rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  exact ae_of_all _ fun _ hx ↦ hv_zero hx

/-- **Weak Poisson / biharmonic slice lift.** If `u` is continuous, `h` is harmonic on `Ω`, and
`Δ u = h` weakly, then `U(x, t) = u x - (t² / 2) • h x` is weakly harmonic on `Ω × ℝ`, hence `u` is
real-analytic on `Ω`. -/
theorem analyticOnNhd_of_weak_laplacian_eq_harmonic [FiniteDimensional ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u h : EuclideanSpace ℝ (Fin 2) → F}
    (hu_cont : ContinuousOn u Ω) (hh_harm : HarmonicOnNhd h Ω)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • h x) : AnalyticOnNhd ℝ u Ω := by
  set g₂ : ℝ → ℝ := fun t ↦ -((1 / 2 : ℝ) * t ^ 2)
  have hg₂ : ContDiff ℝ 2 g₂ := (contDiff_const.mul (contDiff_id.pow 2)).neg
  have hg₂'' : ∀ t, deriv (deriv g₂) t = -1 := fun t ↦ by
    have hd1 : ∀ s, HasDerivAt g₂ (-s) s := fun s ↦ by
      convert ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).fun_neg using 1; ring
    rw [show deriv g₂ = fun s ↦ -s from funext fun s ↦ (hd1 s).deriv]
    exact (hasDerivAt_id t).fun_neg.deriv
  set U : E₃ → F := fun p ↦
    u (WithLp.ofLp p).1 - ((1 / 2 : ℝ) * (WithLp.ofLp p).2 ^ 2) • h (WithLp.ofLp p).1
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hh_cont := hh_harm.contDiffOn.continuousOn
  have hh_loc : LocallyIntegrableOn h Ω volume :=
    hh_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hU_cont : ContinuousOn U (prodCylinder Ω) :=
    (hu_cont.comp (WithLp.fstL 2 ℝ E₂ ℝ).continuous.continuousOn fun _ hp ↦ hp).sub
      ((continuousOn_const.mul ((WithLp.sndL 2 ℝ E₂ ℝ).continuous.continuousOn.pow 2)).smul
        (hh_cont.comp (WithLp.fstL 2 ℝ E₂ ℝ).continuous.continuousOn fun _ hp ↦ hp))
  have hU_weak : TauCeti.WeaklyHarmonicOn volume (prodCylinder Ω) U := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hU_cont.locallyIntegrableOn (prodCylinder Ω).isOpen.measurableSet, fun Φ ↦ ?_⟩
    have hi : ∀ {v : E₂ → F} {g : ℝ → ℝ}, LocallyIntegrableOn v Ω volume → Continuous g →
        Integrable (fun p : E₃ ↦ Δ (Φ : E₃ → ℝ) p • (g (WithLp.ofLp p).2 • v (WithLp.ofLp p).1))
          volume := fun hv hg ↦ by
      simpa only [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E₃ (𝓓(prodCylinder Ω, ℝ)) Φ)
          (locallyIntegrableOn_prod_smul hv hg)
    rw [show (fun p : E₃ ↦ Δ (Φ : E₃ → ℝ) p • U p) =
        fun p ↦ Δ (Φ : E₃ → ℝ) p • ((1 : ℝ) • u (WithLp.ofLp p).1) +
          Δ (Φ : E₃ → ℝ) p • (g₂ (WithLp.ofLp p).2 • h (WithLp.ofLp p).1) from
      funext fun p ↦ by simp [U, g₂, sub_eq_add_neg, smul_add],
      integral_add (hi hu_loc continuous_const) (hi hh_loc hg₂.continuous),
      integral_laplacian_smul_prod_eq hu_loc (contDiff_const (c := (1 : ℝ))) Φ,
      integral_laplacian_smul_prod_eq hh_loc hg₂ Φ]
    have h1 : ∀ t, (1 : ℝ) • (∫ x : E₂, Δ (sliceTestX Φ t : E₂ → ℝ) x • u x) +
        deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) t • (∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • u x) =
        ∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • h x := fun _ ↦ by simp [hweak]
    have h2 : ∀ t, g₂ t • (∫ x : E₂, Δ (sliceTestX Φ t : E₂ → ℝ) x • h x) +
        deriv (deriv g₂) t • (∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • h x) =
        -(∫ x : E₂, (sliceTestX Φ t : E₂ → ℝ) x • h x) := fun t ↦ by
      rw [hh_harm.integral_laplacian_smul_eq_zero (μ := volume) (sliceTestX Φ t), hg₂'']; simp
    simp_rw [h1, h2, integral_neg, add_neg_cancel]
  have hU_an := ((TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn hU_cont).mpr hU_weak).analyticOnNhd
  exact fun x hx ↦ ((hU_an (inlL x) (by simpa [prodCylinder, inlL] using hx)).comp
    (f := fun y : E₂ ↦ inlL y) (inlL.analyticAt x)).congr
      (Eventually.of_forall fun _ ↦ by simp [U, inlL])

end HarmonicLift

/-! ### Non-Vacuity Witnesses -/
section Witnesses

/-- Positive non-vacuity witness: `x ↦ Real.cos (x 0)` is a weak solution of `Δ u + 1 • u = 0`
on `⊤ : Opens (EuclideanSpace ℝ (Fin 2))`. -/
theorem isWeakHelmholtzOn_cos_coord_zero :
    IsWeakHelmholtzOn (1 : ℝ) ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0)) := by
  set p₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hcos : ContDiff ℝ 2 (fun x : E₂ ↦ Real.cos (x 0)) := Real.contDiff_cos.comp p₀.contDiff
  refine IsWeakHelmholtzOn.of_contDiffOn hcos.contDiffOn fun x _ ↦ ?_
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    ((hcos.fderiv_right (by norm_num)).differentiable one_ne_zero x), Fin.sum_univ_two]
  have hfd1 : ∀ y : E₂, fderiv ℝ (fun z : E₂ ↦ Real.cos (z 0)) y = (-Real.sin (y 0)) • p₀ :=
    fun y ↦ by simpa [Function.comp_def, p₀, neg_smul] using
      ((Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y p₀.hasFDerivAt).fderiv
  have hb0 : p₀ (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp [p₀]
  have hb1 : p₀ (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by simp [p₀]
  rw [show (fun y : E₂ ↦ fderiv ℝ (fun z : E₂ ↦ Real.cos (z 0)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = fun y ↦ -Real.sin (y 0) from
      funext fun y ↦ by rw [hfd1 y]; simp only [smul_apply, hb0, smul_eq_mul, mul_one],
    show (fun y : E₂ ↦ fderiv ℝ (fun z : E₂ ↦ Real.cos (z 0)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = fun _ ↦ 0 from
      funext fun y ↦ by rw [hfd1 y]; simp only [smul_apply, hb1, smul_eq_mul, mul_zero],
    show fderiv ℝ (fun y : E₂ ↦ -Real.sin (y 0)) x = (-Real.cos (x 0)) • p₀ by
      simpa [Function.comp_def, p₀, neg_smul] using
        (((Real.hasDerivAt_sin (x 0)).fun_neg).comp_hasFDerivAt x p₀.hasFDerivAt).fderiv]
  simp only [smul_apply, fderiv_const_apply, zero_apply, hb0, smul_eq_mul, mul_one, add_zero,
    one_mul, neg_add_cancel]

/-- Negative non-vacuity witness: the constant function `1` fails `IsWeakHelmholtzOn 1 ⊤`. -/
theorem not_isWeakHelmholtzOn_const_one :
    ¬ IsWeakHelmholtzOn (1 : ℝ) ⊤ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := by
  intro h
  let β : ContDiffBump (0 : E₂) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens E₂), ℝ) :=
    ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, subset_univ _⟩
  have h0 := h.integral_eq_zero φ
  have hΔ : Integrable (Δ (φ : E₂ → ℝ)) volume :=
    ((φ.contDiff.of_le (by simp)).continuous_laplacian).integrable_of_hasCompactSupport
      φ.hasCompactSupport.laplacian
  have hφ : Integrable (φ : E₂ → ℝ) volume := β.integrable_normed
  simp only [one_mul, smul_eq_mul, mul_one] at h0
  rw [integral_add hΔ hφ, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, zero_add] at h0
  linarith [show ∫ x : E₂, (φ : E₂ → ℝ) x = 1 from β.integral_normed]

end Witnesses

end Elasticity
