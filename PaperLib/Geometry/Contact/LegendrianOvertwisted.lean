module

public import PaperLib.Geometry.Contact.Submanifold
public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.Geometry.Contact.Sphere

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Legendrian Projections, Curve Invariants, and Overtwisted vs. Tight Contact 3-Manifolds

Develops front and Lagrangian projections in standard Darboux contact space, classical Legendrian
curve invariants in `(ℝ³, dz - y dx)` (`innerProductContactForm ℝ`), and the dichotomy between
overtwisted and tight three-dimensional contact manifolds, proved under standard Lean axioms
except for the registered Bennequin–Eliashberg tightness pillar on `S³` and its
`@[megatheorem_corollary]` consequences.

## Main declarations

- `PaperLib.Geometry.Contact.frontProjection`, `PaperLib.Geometry.Contact.lagrangianProjection`,
  `PaperLib.Geometry.Contact.frontLift3D`,
  `PaperLib.Geometry.Contact.deriv_snd_snd_of_isHorizontalMap_darboux3D`,
  `PaperLib.Geometry.Contact.snd_fst_eq_div_deriv_of_isHorizontalMap_darboux3D`,
  `PaperLib.Geometry.Contact.integral_inner_lagrangianProjection_eq_zero_of_eq`:
  front and Lagrangian projections on `V × V × ℝ`, 3D front differential equation and slope
  recovery, generic smooth Legendrian front lift, exactness and vanishing closed-loop symplectic
  area of the Lagrangian projection, non-Legendrianity of planar circles, and Lagrangian immersion
  of projected Legendrian immersions.
- `PaperLib.Geometry.Contact.lagrangianTangentVector`,
  `PaperLib.Geometry.Contact.legendrianGaussMap`,
  `PaperLib.Geometry.Contact.legendrianRotationNumber`,
  `PaperLib.Geometry.Contact.legendrianFigureEightUnknot`,
  `PaperLib.Geometry.Contact.reebPushOff`, `PaperLib.Geometry.Contact.transversePushOff3D`:
  nonvanishing projected velocity, Gauss map and integer rotation number of Legendrian immersions
  of `Circle`, the embedded Legendrian figure-eight unknot with rotation number `0` and Reeb chord
  classification `ε ∈ {0, 4 / 3, -4 / 3}`, and transverse push-offs.
- `PaperLib.Geometry.Contact.IsOvertwistedDisk`, `PaperLib.Geometry.Contact.IsOvertwisted`,
  `PaperLib.Geometry.Contact.IsTight`, `PaperLib.Geometry.Contact.overtwistedContactForm`,
  `PaperLib.Geometry.Contact.bennequin_eliashberg_isTight_sphereContactForm`:
  overtwisted disks, overtwisted and tight 3-manifolds, open-embedding and contactomorphism
  invariance, an unconditional polynomial overtwisted contact form on `ℝ³`, and the
  Bennequin–Eliashberg tightness theorem on `(S³, σ.sphereContactForm 3)` with exotic `ℝ³`
  corollaries.

## References

- D. Bennequin (1983), *Entrelacements et équations de Pfaff*, Astérisque **107–108**, 87–161.
- Y. Eliashberg (1992), *Contact 3-manifolds twenty years since J. Martinet's work*,
  Ann. Inst. Fourier (Grenoble) **42**(1–2), 165–192.
- H. Geiges (2008), *An Introduction to Contact Topology*, Cambridge University Press.
-/

public section

public section

noncomputable section

open Bundle Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open PaperLib.Geometry.Symplectic.HamiltonianCircle
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Contact

/-! ### 1. Front and Lagrangian projections in standard Darboux contact space -/

section Projections

variable (V : Type*)

/-- The **front projection** `(q, p, z) ↦ (q, z)` on Darboux contact space `V × V × ℝ`. -/
def frontProjection (p : V × V × ℝ) : V × ℝ := (p.1, p.2.2)

/-- Definitional formula for `PaperLib.Geometry.Contact.frontProjection`. -/
theorem frontProjection_def : frontProjection V = fun p ↦ (p.1, p.2.2) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.frontProjection`. -/
@[simp, grind =]
theorem frontProjection_apply (p : V × V × ℝ) : frontProjection V p = (p.1, p.2.2) := by rfl

/-- First coordinate of `PaperLib.Geometry.Contact.frontProjection`. -/
theorem frontProjection_fst (p : V × V × ℝ) : (frontProjection V p).1 = p.1 := by rfl

/-- Second coordinate of `PaperLib.Geometry.Contact.frontProjection`. -/
theorem frontProjection_snd (p : V × V × ℝ) : (frontProjection V p).2 = p.2.2 := by rfl

/-- The **Lagrangian projection** `(q, p, z) ↦ (q, p)` on Darboux contact space `V × V × ℝ`. -/
def lagrangianProjection (p : V × V × ℝ) : V × V := (p.1, p.2.1)

/-- Definitional formula for `PaperLib.Geometry.Contact.lagrangianProjection`. -/
theorem lagrangianProjection_def : lagrangianProjection V = fun p ↦ (p.1, p.2.1) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.lagrangianProjection`. -/
@[simp, grind =]
theorem lagrangianProjection_apply (p : V × V × ℝ) :
    lagrangianProjection V p = (p.1, p.2.1) := by rfl

/-- First coordinate of `PaperLib.Geometry.Contact.lagrangianProjection`. -/
theorem lagrangianProjection_fst (p : V × V × ℝ) : (lagrangianProjection V p).1 = p.1 := by rfl

/-- Second coordinate of `PaperLib.Geometry.Contact.lagrangianProjection`. -/
theorem lagrangianProjection_snd (p : V × V × ℝ) : (lagrangianProjection V p).2 = p.2.1 := by rfl

section Normed

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

private def frontProjectionCLM : (V × V × ℝ) →L[ℝ] V × ℝ :=
  (ContinuousLinearMap.fst ℝ V (V × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ)))

private def lagrangianProjectionCLM : (V × V × ℝ) →L[ℝ] V × V :=
  (ContinuousLinearMap.fst ℝ V (V × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ)))

private theorem coe_lagrangianProjectionCLM :
    ⇑(lagrangianProjectionCLM V) = lagrangianProjection V := rfl

/-- Smoothness (`ContDiff`) of `PaperLib.Geometry.Contact.frontProjection`. -/
theorem contDiff_frontProjection {n : WithTop ℕ∞} : ContDiff ℝ n (frontProjection V) :=
  (frontProjectionCLM V).contDiff

/-- Manifold smoothness (`ContMDiff`) of `PaperLib.Geometry.Contact.frontProjection`. -/
theorem contMDiff_frontProjection {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, V × V × ℝ) 𝓘(ℝ, V × ℝ) n (frontProjection V) :=
  (frontProjectionCLM V).contMDiff

/-- Smoothness (`ContDiff`) of `PaperLib.Geometry.Contact.lagrangianProjection`. -/
theorem contDiff_lagrangianProjection {n : WithTop ℕ∞} : ContDiff ℝ n (lagrangianProjection V) :=
  (lagrangianProjectionCLM V).contDiff

/-- Manifold smoothness (`ContMDiff`) of `PaperLib.Geometry.Contact.lagrangianProjection`. -/
theorem contMDiff_lagrangianProjection {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, V × V × ℝ) 𝓘(ℝ, V × V) n (lagrangianProjection V) :=
  (lagrangianProjectionCLM V).contMDiff

end Normed

end Projections

section FrontAndLagrangianTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem deriv_coord_of_differentiableAt {W₁ W₂ W₃ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] {γ : ℝ → W₁ × W₂ × W₃} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ (γ s).1) t = (deriv γ t).1 ∧
      deriv (fun s ↦ (γ s).2.1) t = (deriv γ t).2.1 ∧
      deriv (fun s ↦ (γ s).2.2) t = (deriv γ t).2.2 :=
  ⟨((ContinuousLinearMap.fst ℝ W₁ (W₂ × W₃)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv,
    (((ContinuousLinearMap.fst ℝ W₂ W₃).comp
      (ContinuousLinearMap.snd ℝ W₁ (W₂ × W₃))).hasFDerivAt.comp_hasDerivAt t
        hγ.hasDerivAt).deriv,
    (((ContinuousLinearMap.snd ℝ W₂ W₃).comp
      (ContinuousLinearMap.snd ℝ W₁ (W₂ × W₃))).hasFDerivAt.comp_hasDerivAt t
        hγ.hasDerivAt).deriv⟩

private theorem mfderiv_curve_apply_eq_smul_deriv {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {γ : ℝ → W} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, W) γ t u : W) = (NormedSpace.fromTangentSpace t u) • deriv γ t := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ γ t (NormedSpace.fromTangentSpace t u) =
    (NormedSpace.fromTangentSpace t u) • deriv γ t
  rw [hγ.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]

private theorem mfderiv_curve_one_eq_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, W) γ t ((NormedSpace.fromTangentSpace t).symm 1) : W) = deriv γ t := by
  rw [mfderiv_curve_apply_eq_smul_deriv hγ, ContinuousLinearEquiv.apply_symm_apply, one_smul]

/-- **Front differential equation for horizontal curves in Darboux contact space.** -/
theorem isHorizontalMap_innerProductContactForm_iff_deriv {γ : ℝ → V × V × ℝ}
    (hγ : Differentiable ℝ γ) :
    IsHorizontalMap 𝓘(ℝ) (innerProductContactForm V).kerDistribution γ ↔
      ∀ t, deriv (fun s ↦ (γ s).2.2) t = ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ := by
  refine ⟨fun h t ↦ ?_, fun h ↦ isHorizontalMap_iff.mpr fun t u ↦ ?_⟩
  · have hmem := h.mfderiv_mem t ((NormedSpace.fromTangentSpace t).symm 1)
    rw [mem_kerDistribution_innerProductContactForm] at hmem
    obtain ⟨hd1, -, hd3⟩ := deriv_coord_of_differentiableAt (hγ t)
    rwa [hd3, hd1, ← mfderiv_curve_one_eq_deriv (hγ t)]
  · have hu : u = (NormedSpace.fromTangentSpace t u) •
        (NormedSpace.fromTangentSpace t).symm 1 :=
      (NormedSpace.fromTangentSpace t).injective (by simp)
    rw [hu, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_kerDistribution_innerProductContactForm]
    obtain ⟨hd1, -, hd3⟩ := deriv_coord_of_differentiableAt (hγ t)
    rw [mfderiv_curve_one_eq_deriv (hγ t), ← hd3, ← hd1]
    exact h t

/-- Pointwise front equation along a horizontal curve for `innerProductContactForm V`. -/
theorem deriv_snd_snd_of_isHorizontalMap_innerProductContactForm {γ : ℝ → V × V × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm V).kerDistribution γ) :
    deriv (fun s ↦ (γ s).2.2) t = ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ := by
  have hmem := hhor.mfderiv_mem t ((NormedSpace.fromTangentSpace t).symm 1)
  rw [mem_kerDistribution_innerProductContactForm] at hmem
  obtain ⟨hd1, -, hd3⟩ := deriv_coord_of_differentiableAt hγ
  rwa [hd3, hd1, ← mfderiv_curve_one_eq_deriv hγ]

/-- **3D front differential equation (`dz - y dx = 0`).** -/
theorem deriv_snd_snd_of_isHorizontalMap_darboux3D {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution γ) :
    deriv (fun s ↦ (γ s).2.2) t = (γ t).2.1 * deriv (fun s ↦ (γ s).1) t := by
  simpa [mul_comm] using deriv_snd_snd_of_isHorizontalMap_innerProductContactForm hγ hhor

/-- **3D front slope recovery (`y(t) = z'(t) / x'(t)` when `x'(t) ≠ 0`).** -/
theorem snd_fst_eq_div_deriv_of_isHorizontalMap_darboux3D {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution γ)
    (hx' : deriv (fun s ↦ (γ s).1) t ≠ 0) :
    (γ t).2.1 = deriv (fun s ↦ (γ s).2.2) t / deriv (fun s ↦ (γ s).1) t := by
  rw [deriv_snd_snd_of_isHorizontalMap_darboux3D hγ hhor, mul_div_cancel_right₀ _ hx']

/-- **Generic 3D Legendrian front lift** `t ↦ (x t, z'(t) / x'(t), z t)`. -/
def frontLift3D (x z : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x t, deriv z t / deriv x t, z t)

/-- Definitional formula for `PaperLib.Geometry.Contact.frontLift3D`. -/
theorem frontLift3D_def (x z : ℝ → ℝ) :
    frontLift3D x z = fun t ↦ (x t, deriv z t / deriv x t, z t) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.frontLift3D`. -/
@[simp, grind =]
theorem frontLift3D_apply (x z : ℝ → ℝ) (t : ℝ) :
    frontLift3D x z t = (x t, deriv z t / deriv x t, z t) := by rfl

/-- Recovering the front curve from `PaperLib.Geometry.Contact.frontLift3D`. -/
@[simp, grind =]
theorem frontProjection_comp_frontLift3D (x z : ℝ → ℝ) :
    frontProjection ℝ ∘ frontLift3D x z = fun t ↦ (x t, z t) := by rfl

/-- Smoothness of `PaperLib.Geometry.Contact.frontLift3D` when `x, z` are smooth and `deriv x`
never vanishes. -/
theorem contDiff_frontLift3D {x z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hz : ContDiff ℝ ∞ z)
    (hx' : ∀ t, deriv x t ≠ 0) : ContDiff ℝ ∞ (frontLift3D x z) := by
  rw [frontLift3D_def]
  have hdx : ContDiff ℝ ∞ (deriv x) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hx.fderiv_right (m := ∞) (by simp))
  have hdz : ContDiff ℝ ∞ (deriv z) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hz.fderiv_right (m := ∞) (by simp))
  exact hx.prodMk ((hdz.div hdx hx').prodMk hz)

/-- **Legendrian front lift theorem.** -/
theorem isLegendrianImmersion_frontLift3D {x z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hz : ContDiff ℝ ∞ z) (hx' : ∀ t, deriv x t ≠ 0) :
    IsLegendrianImmersion 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution (frontLift3D x z) := by
  have hcd : ContDiff ℝ ∞ (frontLift3D x z) := contDiff_frontLift3D hx hz hx'
  have hdiff : Differentiable ℝ (frontLift3D x z) := hcd.differentiable (by simp)
  have hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution
      (frontLift3D x z) := by
    rw [isHorizontalMap_innerProductContactForm_iff_deriv hdiff]
    intro t
    change deriv z t = ⟪deriv z t / deriv x t, deriv x t⟫_ℝ
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial]
    exact (div_mul_cancel₀ (deriv z t) (hx' t)).symm
  have hinj : ∀ t, Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (frontLift3D x z) t) := by
    intro t u v huv
    have hsub :
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (frontLift3D x z) t (u - v) : ℝ × ℝ × ℝ) = 0 := by
      rw [map_sub, huv, sub_self]
    have hsmul : (NormedSpace.fromTangentSpace t (u - v)) • deriv (frontLift3D x z) t = 0 :=
      (mfderiv_curve_apply_eq_smul_deriv (hdiff t) (u - v)).symm.trans hsub
    have hd_ne : deriv (frontLift3D x z) t ≠ 0 := fun hd0 ↦ by
      have hd1 := (deriv_coord_of_differentiableAt (hdiff t)).1
      change deriv x t = (deriv (frontLift3D x z) t).1 at hd1
      exact hx' t (hd1.trans (congrArg Prod.fst hd0))
    have hc0 := (smul_eq_zero.mp hsmul).resolve_right hd_ne
    exact sub_eq_zero.mp
      ((NormedSpace.fromTangentSpace t).injective (hc0.trans (map_zero _).symm))
  exact ⟨(isContactForm_innerProductContactForm ℝ).isContactDistribution_kerDistribution,
    hcd.contMDiff.isImmersion_of_injective_mfderiv (by simp) hinj, hhor, by simp⟩

/-- **Exactness of the Lagrangian projection along horizontal curves.** -/
theorem integral_inner_lagrangianProjection_eq_sub {γ : ℝ → V × V × ℝ} (hγ : ContDiff ℝ 1 γ)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm V).kerDistribution γ) (a b : ℝ) :
    ∫ t in a..b, ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ = (γ b).2.2 - (γ a).2.2 := by
  have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hz_cd : ContDiff ℝ 1 (fun s ↦ (γ s).2.2) := contDiff_snd.comp (contDiff_snd.comp hγ)
  have hderiv : ∀ t, HasDerivAt (fun s ↦ (γ s).2.2)
      ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ t := fun t ↦ by
    rw [← deriv_snd_snd_of_isHorizontalMap_innerProductContactForm (hdiff t) hhor]
    exact (hz_cd.differentiable one_ne_zero t).hasDerivAt
  have hcont : Continuous (fun t ↦ ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ) := by
    have heq : (fun t ↦ ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ) = deriv (fun s ↦ (γ s).2.2) :=
      funext fun t ↦
        (deriv_snd_snd_of_isHorizontalMap_innerProductContactForm (hdiff t) hhor).symm
    exact heq ▸ hz_cd.continuous_deriv le_rfl
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable a b)

/-- **Zero enclosed symplectic area for closed Legendrian curves.** -/
theorem integral_inner_lagrangianProjection_eq_zero_of_eq {γ : ℝ → V × V × ℝ}
    (hγ : ContDiff ℝ 1 γ)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm V).kerDistribution γ)
    {a T : ℝ} (hper : γ (a + T) = γ a) :
    ∫ t in a..(a + T), ⟪(γ t).2.1, deriv (fun s ↦ (γ s).1) t⟫_ℝ = 0 := by
  rw [integral_inner_lagrangianProjection_eq_sub hγ hhor, hper, sub_self]

/-- **Non-Legendrianity of planar circles in `(ℝ³, dz - y dx)`.** -/
theorem not_isHorizontalMap_planarCircle_darboux3D {R : ℝ} (hR : R ≠ 0) (z₀ : ℝ) :
    ¬ IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution
      (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) := by
  intro hhor
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀))
      (Real.pi / 2) := by fun_prop
  have hd := deriv_snd_snd_of_isHorizontalMap_darboux3D hdiff hhor
  have hdz : deriv (fun _ : ℝ ↦ z₀) (Real.pi / 2) = 0 := deriv_const _ _
  have hdx : deriv (fun s : ℝ ↦ R * Real.cos s) (Real.pi / 2) = -R := by
    have h1 := (Real.hasDerivAt_cos (Real.pi / 2)).const_mul R
    rw [h1.deriv, Real.sin_pi_div_two]
    ring
  dsimp only at hd
  rw [hdz, hdx, Real.sin_pi_div_two] at hd
  exact hR (by nlinarith)

/-- **Non-Legendrianity of planar circles in `(ℝ³, dz - x dy)`.** -/
theorem not_isHorizontalMap_planarCircle_standardContactForm {R : ℝ} (hR : R ≠ 0) (z₀ : ℝ) :
    ¬ IsHorizontalMap 𝓘(ℝ) standardContactForm.kerDistribution
      (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) := by
  intro hhor
  let u₀ : TangentSpace 𝓘(ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
  have hmem := hhor.mfderiv_mem (0 : ℝ) u₀
  rw [SmoothForm.mem_kerDistribution, standardContactForm_apply] at hmem
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) 0 := by
    fun_prop
  have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) 0 u₀ : ℝ × ℝ × ℝ) =
      deriv (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) 0 :=
    mfderiv_curve_one_eq_deriv hdiff
  obtain ⟨-, hd2, hd3⟩ := deriv_coord_of_differentiableAt hdiff
  have hdz : deriv (fun _ : ℝ ↦ z₀) 0 = 0 := deriv_const _ _
  have hdy : deriv (fun s : ℝ ↦ R * Real.sin s) 0 = R := by
    rw [((Real.hasDerivAt_sin 0).const_mul R).deriv, Real.cos_zero, mul_one]
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) 0
    u₀).2.2 - (R * Real.cos 0) *
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t : ℝ ↦ (R * Real.cos t, R * Real.sin t, z₀)) 0
      u₀).2.1 = 0 at hmem
  rw [h1, ← hd3, ← hd2, hdz, hdy, Real.cos_zero, mul_one] at hmem
  exact hR (by nlinarith)

/-- **Lagrangian projection of a Legendrian immersion.**
For any finite-dimensional real inner product space `V` and boundaryless smooth manifold `N`, if
`f : N → V × V × ℝ` is a smooth Legendrian immersion for `innerProductContactForm V`, then
`lagrangianProjection V ∘ f` is a smooth Lagrangian immersion for `stdSymplecticForm`. -/
theorem isLagrangianImmersion_lagrangianProjection_comp [FiniteDimensional ℝ V]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : N → V × V × ℝ}
    (hf : IsLegendrianImmersion J (innerProductContactForm V).kerDistribution f) :
    (stdSymplecticForm (V := V)).isNondegenerate_constSmooth.IsLagrangianImmersion J
      (lagrangianProjection V ∘ f) := by
  have hf_smooth : ContMDiff J 𝓘(ℝ, V × V × ℝ) ∞ f := hf.isImmersion.contMDiff
  have hproj_smooth : ContMDiff J 𝓘(ℝ, V × V) ∞ (lagrangianProjection V ∘ f) :=
    (contMDiff_lagrangianProjection V).comp hf_smooth
  have hmf_eq : ∀ (y : N) (u : TangentSpace J y),
      (mfderiv J 𝓘(ℝ, V × V) (lagrangianProjection V ∘ f) y u : V × V) =
        ((mfderiv J 𝓘(ℝ, V × V × ℝ) f y u).1, (mfderiv J 𝓘(ℝ, V × V × ℝ) f y u).2.1) := by
    intro y u
    have hc := mfderiv_comp y
      ((lagrangianProjectionCLM V).contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
      (hf_smooth.mdifferentiableAt (by simp))
    rw [← coe_lagrangianProjectionCLM V, hc, ContinuousLinearMap.comp_apply,
      (lagrangianProjectionCLM V).mfderiv_eq]
    rfl
  have hinj : ∀ y : N, Injective (mfderiv J 𝓘(ℝ, V × V) (lagrangianProjection V ∘ f) y) := by
    intro y u₁ u₂ hu
    have hsub : (mfderiv J 𝓘(ℝ, V × V) (lagrangianProjection V ∘ f) y (u₁ - u₂) : V × V) = 0 := by
      rw [map_sub, hu, sub_self]
    let w := mfderiv J 𝓘(ℝ, V × V × ℝ) f y (u₁ - u₂)
    have hw12 : (w.1, w.2.1) = (0, 0) := (hmf_eq y (u₁ - u₂)).symm.trans hsub
    have hw1 : w.1 = 0 := congrArg Prod.fst hw12
    have hw2 : w.2.1 = 0 := congrArg Prod.snd hw12
    have hw_ker : w ∈ (innerProductContactForm V).kerDistribution (f y) :=
      hf.isHorizontalMap.mfderiv_mem y (u₁ - u₂)
    rw [mem_kerDistribution_innerProductContactForm, hw1, inner_zero_right] at hw_ker
    have hw0 : w = 0 := Prod.ext hw1 (Prod.ext hw2 hw_ker)
    exact sub_eq_zero.mp (hf.isImmersion.mfderiv_injective (by simp) y
      (hw0.trans (map_zero _).symm))
  have himm : IsImmersion J 𝓘(ℝ, V × V) ∞ (lagrangianProjection V ∘ f) :=
    hproj_smooth.isImmersion_of_injective_mfderiv (by simp) hinj
  have hiso : (stdSymplecticForm (V := V)).isNondegenerate_constSmooth.IsIsotropicMap J
      (lagrangianProjection V ∘ f) := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
    intro y u₁ u₂
    rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq]
    have hpb := SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap hf_smooth
      hf.isHorizontalMap
    have heval := congrArg (fun θ : SmoothForm J N ℝ 2 ↦ θ.1 y ![u₁, u₂]) hpb
    simp only [SmoothForm.mpullback_apply, TauCeti.mextDerivₗ_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at heval
    have hvec : (fun i : Fin 2 ↦ mfderiv J 𝓘(ℝ, V × V × ℝ) f y (![u₁, u₂] i)) =
        ![mfderiv J 𝓘(ℝ, V × V × ℝ) f y u₁, mfderiv J 𝓘(ℝ, V × V × ℝ) f y u₂] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, mextDeriv_innerProductContactForm_apply] at heval
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      hmf_eq y u₁, hmf_eq y u₂]
    exact heval
  have hdim : 2 * finrank ℝ E' = finrank ℝ (V × V) := by
    have h := hf.two_mul_finrank_add_one
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    rw [Module.finrank_prod]; omega
  exact ⟨himm, hiso, hdim⟩

end FrontAndLagrangianTheory

/-! ### 2. Classical Legendrian curve invariants in `(ℝ³, dz - y dx)` -/

section LegendrianCurveInvariants

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finrank_real_complex_fact'

private theorem circleIntegralVectorField_ne_zero (z : Circle) :
    circleIntegralVectorField (𝓡 1) Circle z ≠ 0 := by
  intro h0
  rw [circleIntegralVectorField_apply, ← mulInvariantExp_smul_smul_eq_iff (I := 𝓡 1) (I' := 𝓡 1)]
    at h0
  have hpi := h0 (1 / 2 : ℝ)
  rw [mulInvariantExp_circleIntegralGenerator, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
    at hpi
  exact Circle.exp_pi_ne_one (mul_right_cancel (hpi.trans (one_mul z).symm))

private theorem circleUnitVectorField_circleExp_eq (θ : ℝ) :
    circleUnitVectorField (𝓡 1) Circle (Circle.exp θ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1 := by
  have hcurve := isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := 𝓡 1)
    (G := Circle) (M := Circle) circleUnitGenerator (1 : Circle) θ
  have heq : (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle)
      (t • circleUnitGenerator) • (1 : Circle)) = Circle.exp := by
    funext t
    have h := lieExp_circleExpGenerator t
    rw [lieExp_eq_mulInvariantExp, map_smul] at h
    exact (mul_one _).trans h
  have hmf := DFunLike.congr_fun hcurve.mfderiv (1 : ℝ)
  rw [heq] at hmf
  have h1 : (1 : ℝ) • fundamentalVectorField (I := 𝓡 1) (𝓡 1) circleUnitGenerator
      (Circle.exp θ) = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1 := hmf.symm
  rwa [one_smul] at h1

private theorem mfderiv_apply_circleIntegralVectorField_circleExp
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Circle → W} {θ : ℝ}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, W) f (Circle.exp θ)) :
    (mfderiv (𝓡 1) 𝓘(ℝ, W) f (Circle.exp θ)
        (circleIntegralVectorField (𝓡 1) Circle (Circle.exp θ)) : W) =
      (2 * Real.pi) • deriv (f ∘ Circle.exp) θ := by
  have hsmul : circleIntegralVectorField (𝓡 1) Circle (Circle.exp θ) =
      (2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle (Circle.exp θ) :=
    congrArg (fun X ↦ X (Circle.exp θ)) (circleIntegralVectorField_eq_smul (𝓡 1) Circle)
  rw [hsmul, circleUnitVectorField_circleExp_eq, map_smul]
  have hD := congrArg (fun L : ℝ →L[ℝ] W ↦ L 1) (toSpanSingleton_deriv_comp_circleExp hf)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hD
  exact congrArg ((2 * Real.pi) • ·) hD.symm

/-- Projected Lagrangian velocity `(x'(z), y'(z)) ∈ ℝ × ℝ` along `circleIntegralVectorField`. -/
def lagrangianTangentVector (γ : Circle → ℝ × ℝ × ℝ) (z : Circle) : ℝ × ℝ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) (lagrangianProjection ℝ ∘ γ) z
    (circleIntegralVectorField (𝓡 1) Circle z)

/-- Definitional formula for `PaperLib.Geometry.Contact.lagrangianTangentVector`. -/
theorem lagrangianTangentVector_def (γ : Circle → ℝ × ℝ × ℝ) :
    lagrangianTangentVector γ = fun z ↦
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) (lagrangianProjection ℝ ∘ γ) z
        (circleIntegralVectorField (𝓡 1) Circle z) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.lagrangianTangentVector`. -/
@[simp, grind =]
theorem lagrangianTangentVector_apply (γ : Circle → ℝ × ℝ × ℝ) (z : Circle) :
    lagrangianTangentVector γ z =
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) (lagrangianProjection ℝ ∘ γ) z
        (circleIntegralVectorField (𝓡 1) Circle z) := by rfl

/-- **Nonvanishing of projected Lagrangian velocity.** -/
theorem lagrangianTangentVector_ne_zero {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ)
    (z : Circle) : lagrangianTangentVector γ z ≠ 0 := by
  have hinj := (isLagrangianImmersion_lagrangianProjection_comp hγ).isImmersion.mfderiv_injective
    (by simp) z
  exact fun h0 ↦ circleIntegralVectorField_ne_zero z (hinj (h0.trans (map_zero _).symm))

private theorem lagrangianTangentVector_circleExp {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ) (θ : ℝ) :
    lagrangianTangentVector γ (Circle.exp θ) =
      (2 * Real.pi) • deriv ((lagrangianProjection ℝ ∘ γ) ∘ Circle.exp) θ :=
  mfderiv_apply_circleIntegralVectorField_circleExp
    (((contMDiff_lagrangianProjection ℝ).comp hγ).mdifferentiableAt one_ne_zero)

private theorem continuous_lagrangianTangentVector {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ γ) :
    Continuous (lagrangianTangentVector γ) := by
  rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
  have hcomp : lagrangianTangentVector γ ∘ Circle.exp =
      fun θ ↦ (2 * Real.pi) • deriv ((lagrangianProjection ℝ ∘ γ) ∘ Circle.exp) θ :=
    funext fun θ ↦ lagrangianTangentVector_circleExp (hγ.of_le (by simp)) θ
  rw [hcomp]
  have hcd : ContDiff ℝ ∞ ((lagrangianProjection ℝ ∘ γ) ∘ Circle.exp) :=
    contMDiff_iff_contDiff.mp
      (((contMDiff_lagrangianProjection ℝ).comp hγ).comp contMDiff_circleExp)
  exact Continuous.smul (continuous_const (y := (2 * Real.pi : ℝ)))
    (hcd.continuous_deriv (by simp))

private theorem complex_lagrangianTangentVector_ne_zero {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ)
    (z : Circle) :
    ((lagrangianTangentVector γ z).1 : ℂ) +
      ((lagrangianTangentVector γ z).2 : ℂ) * Complex.I ≠ 0 := fun h0 ↦
  lagrangianTangentVector_ne_zero hγ z <|
    Prod.ext (by simpa using congrArg Complex.re h0) (by simpa using congrArg Complex.im h0)

/-- The normalized **Lagrangian tangent Gauss map** `C(Circle, Circle)` of `γ`. -/
def legendrianGaussMap {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ) :
    C(Circle, Circle) where
  toFun z := ⟨NormedSpace.normalize (((lagrangianTangentVector γ z).1 : ℂ) +
      ((lagrangianTangentVector γ z).2 : ℂ) * Complex.I),
    mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize_eq_one_iff.mpr (complex_lagrangianTangentVector_ne_zero hγ z))⟩
  continuous_toFun := by
    have hcont_v := continuous_lagrangianTangentVector hγ.isImmersion.contMDiff
    have hcont_c : Continuous (fun z : Circle ↦
        (((lagrangianTangentVector γ z).1 : ℂ) +
          ((lagrangianTangentVector γ z).2 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_fst.comp hcont_v)).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp hcont_v)).mul continuous_const)
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z ↦ ?_) _
    simp only [NormedSpace.normalize]
    exact (hcont_c.continuousAt.norm.inv₀
      (norm_ne_zero_iff.mpr (complex_lagrangianTangentVector_ne_zero hγ z))).smul
        hcont_c.continuousAt

/-- Complex evaluation of `PaperLib.Geometry.Contact.legendrianGaussMap`. -/
@[simp, grind =]
theorem coe_legendrianGaussMap_apply {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ)
    (z : Circle) :
    (legendrianGaussMap hγ z : ℂ) =
      NormedSpace.normalize (((lagrangianTangentVector γ z).1 : ℂ) +
        ((lagrangianTangentVector γ z).2 : ℂ) * Complex.I) := by rfl

/-- The integer **Legendrian rotation number** `rot(γ) ∈ ℤ` of a smooth Legendrian immersion. -/
def legendrianRotationNumber {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ) : ℤ :=
  (legendrianGaussMap hγ).circleDegree

/-- Definitional formula for `PaperLib.Geometry.Contact.legendrianRotationNumber`. -/
theorem legendrianRotationNumber_def {γ : Circle → ℝ × ℝ × ℝ}
    (hγ : IsLegendrianImmersion (𝓡 1) (innerProductContactForm ℝ).kerDistribution γ) :
    legendrianRotationNumber hγ = (legendrianGaussMap hγ).circleDegree := by rfl

/-- **The standard Legendrian figure-eight unknot** in `(ℝ³, dz - y dx)`. -/
def legendrianFigureEightUnknot (z : Circle) : ℝ × ℝ × ℝ :=
  ((z : ℂ).re, 2 * (z : ℂ).re * (z : ℂ).im, -(2 / 3 : ℝ) * (z : ℂ).im ^ 3)

/-- Definitional formula for `PaperLib.Geometry.Contact.legendrianFigureEightUnknot`. -/
theorem legendrianFigureEightUnknot_def :
    legendrianFigureEightUnknot = fun z : Circle ↦
      ((z : ℂ).re, 2 * (z : ℂ).re * (z : ℂ).im, -(2 / 3 : ℝ) * (z : ℂ).im ^ 3) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.legendrianFigureEightUnknot`. -/
@[simp, grind =]
theorem legendrianFigureEightUnknot_apply (z : Circle) :
    legendrianFigureEightUnknot z =
      ((z : ℂ).re, 2 * (z : ℂ).re * (z : ℂ).im, -(2 / 3 : ℝ) * (z : ℂ).im ^ 3) := by rfl

/-- Smoothness of `PaperLib.Geometry.Contact.legendrianFigureEightUnknot`. -/
theorem contMDiff_legendrianFigureEightUnknot {m : ℕ∞ω} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) m legendrianFigureEightUnknot := by
  have hp : ContDiff ℝ ω (fun w : ℂ ↦
      (Complex.reCLM w, 2 * Complex.reCLM w * Complex.imCLM w,
        -(2 / 3 : ℝ) * Complex.imCLM w ^ 3)) := by fun_prop
  exact (hp.contMDiff.of_le le_top).comp contMDiff_coe_sphere

private theorem hasDerivAt_legendrianFigureEightUnknot_comp_exp (θ : ℝ) :
    HasDerivAt (legendrianFigureEightUnknot ∘ Circle.exp)
      (-Real.sin θ, 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2), -2 * Real.sin θ ^ 2 * Real.cos θ)
      θ := by
  have hfun : legendrianFigureEightUnknot ∘ Circle.exp =
      fun s : ℝ ↦ (Real.cos s, 2 * Real.cos s * Real.sin s, -(2 / 3 : ℝ) * Real.sin s ^ 3) := by
    funext s
    simp [legendrianFigureEightUnknot, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [hfun]
  have h1 : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have h2 : HasDerivAt (fun s ↦ 2 * Real.cos s * Real.sin s)
      (2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ :=
    (((Real.hasDerivAt_cos θ).const_mul 2).mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s ↦ -(2 / 3 : ℝ) * Real.sin s ^ 3)
      (-2 * Real.sin θ ^ 2 * Real.cos θ) θ :=
    (((Real.hasDerivAt_sin θ).pow 3).const_mul (-(2 / 3 : ℝ))).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- **Legendrian figure-eight unknot is a smooth Legendrian embedding in `(ℝ³, dz - y dx)`.** -/
theorem isLegendrianEmbedding_legendrianFigureEightUnknot :
    IsLegendrianEmbedding (𝓡 1) (innerProductContactForm ℝ).kerDistribution
      legendrianFigureEightUnknot := by
  have hinj_map : Injective legendrianFigureEightUnknot := fun z₁ z₂ h ↦ by
    have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := congrArg Prod.fst h
    have him3 : -(2 / 3 : ℝ) * (z₁ : ℂ).im ^ 3 = -(2 / 3 : ℝ) * (z₂ : ℂ).im ^ 3 :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h
    have him : (z₁ : ℂ).im = (z₂ : ℂ).im :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith)
    exact Circle.ext (Complex.ext hre him)
  have hemb : Topology.IsEmbedding legendrianFigureEightUnknot :=
    ((contMDiff_legendrianFigureEightUnknot (m := ∞)).continuous.isClosedEmbedding
      hinj_map).isEmbedding
  have hinj_mf : ∀ z : Circle,
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) legendrianFigureEightUnknot z) := fun z ↦ by
    rw [← Circle.exp_arg z]
    refine TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero
      ((contMDiff_legendrianFigureEightUnknot (m := 1)).mdifferentiableAt one_ne_zero) ?_
    rw [(hasDerivAt_legendrianFigureEightUnknot_comp_exp (Complex.arg z)).deriv]
    intro h0
    have hs : -Real.sin (Complex.arg z) = 0 := congrArg Prod.fst h0
    have hc : 2 * (Real.cos (Complex.arg z) ^ 2 - Real.sin (Complex.arg z) ^ 2) = 0 :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h0
    nlinarith [Real.sin_sq_add_cos_sq (Complex.arg z)]
  have himm : IsImmersion (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ legendrianFigureEightUnknot :=
    contMDiff_legendrianFigureEightUnknot.isImmersion_of_injective_mfderiv (by simp) hinj_mf
  have hhor : IsHorizontalMap (𝓡 1) (innerProductContactForm ℝ).kerDistribution
      legendrianFigureEightUnknot := by
    rw [isHorizontalMap_iff]
    intro z
    rw [← Circle.exp_arg z]
    set θ := Complex.arg z
    intro u
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ s = u :=
      surjective_mfderiv_circleExp θ u
    have hD := congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ × ℝ ↦ L s)
      (toSpanSingleton_deriv_comp_circleExp
        ((contMDiff_legendrianFigureEightUnknot (m := 1)).mdifferentiableAt
          (x := Circle.exp θ) one_ne_zero))
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at hD
    rw [mem_kerDistribution_innerProductContactForm]
    let v : ℝ × ℝ × ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) legendrianFigureEightUnknot (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ s)
    change v.2.2 = ⟪(legendrianFigureEightUnknot (Circle.exp θ)).2.1, v.1⟫_ℝ
    have hv : v = s • deriv (legendrianFigureEightUnknot ∘ Circle.exp) θ := hD.symm
    rw [hv, (hasDerivAt_legendrianFigureEightUnknot_comp_exp θ).deriv]
    simp only [legendrianFigureEightUnknot_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  have hdim : 2 * finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1 = finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  exact ⟨⟨(isContactForm_innerProductContactForm ℝ).isContactDistribution_kerDistribution,
    himm, hhor, hdim⟩, hemb⟩

/-- **The Legendrian figure-eight unknot has rotation number zero.** -/
theorem legendrianRotationNumber_legendrianFigureEightUnknot :
    legendrianRotationNumber
      isLegendrianEmbedding_legendrianFigureEightUnknot.toIsLegendrianImmersion = 0 := by
  set hL := isLegendrianEmbedding_legendrianFigureEightUnknot.toIsLegendrianImmersion
  have hvel_exp : ∀ θ : ℝ,
      lagrangianTangentVector legendrianFigureEightUnknot (Circle.exp θ) =
        (2 * Real.pi) • (-Real.sin θ, 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) := fun θ ↦ by
    rw [lagrangianTangentVector_circleExp (contMDiff_legendrianFigureEightUnknot (m := 1))]
    have hd_proj :
        HasDerivAt ((lagrangianProjection ℝ ∘ legendrianFigureEightUnknot) ∘ Circle.exp)
          (-Real.sin θ, 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ :=
      (lagrangianProjectionCLM ℝ).hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_legendrianFigureEightUnknot_comp_exp θ)
    rw [hd_proj.deriv]
  let g := legendrianGaussMap hL
  let negI : Circle := Circle.exp (-(Real.pi / 2))
  have hnegI_coe : (negI : ℂ) = -Complex.I := by
    simp [negI, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  have hrot_slit : ∀ z : Circle, ((negI * g z : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [Circle.coe_mul, hnegI_coe, coe_legendrianGaussMap_apply, hvel_exp θ]
    set a : ℝ := -Real.sin θ
    set b : ℝ := 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
    let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have ha0 : a = 0 := by simpa [w] using congrArg Complex.re hw0
      have hb0 : b = 0 := by simpa [w] using congrArg Complex.im hw0
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h2pi_w : (((2 * Real.pi) • (a, b)).1 : ℂ) +
        (((2 * Real.pi) • (a, b)).2 : ℂ) * Complex.I = (2 * Real.pi : ℝ) • w := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, w, Complex.real_smul,
        Complex.ofReal_mul]
      ring
    rw [h2pi_w]
    have hpos : 0 < (2 * Real.pi : ℝ) := Real.two_pi_pos
    have hnorm_smul :
        NormedSpace.normalize ((2 * Real.pi : ℝ) • w) = NormedSpace.normalize w := by
      simp only [NormedSpace.normalize, norm_smul, Real.norm_of_nonneg hpos.le, mul_inv_rev,
        smul_smul]
      congr 1
      field_simp [hpos.ne']
    rw [hnorm_smul]
    change (-Complex.I) * (‖w‖⁻¹ • w) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
    have hmul_eq : (-Complex.I) * (‖w‖⁻¹ • w) =
        ((‖w‖⁻¹ * b : ℝ) : ℂ) + ((‖w‖⁻¹ * (-a) : ℝ) : ℂ) * Complex.I := by
      simp only [w, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination (-(‖w‖⁻¹ * b : ℂ)) * Complex.I_sq
    rw [hmul_eq]
    by_cases hs : Real.sin θ = 0
    · left
      have hc2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hb2 : b = 2 := by dsimp only [b]; rw [hc2, hs]; ring
      simp only [hb2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
      positivity
    · right
      have hna : -a ≠ 0 := by dsimp only [a]; simpa using hs
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
      exact mul_ne_zero hinv_pos.ne' hna
  let F : ℝ → ℝ := fun θ ↦
    Complex.arg ((negI * g (Circle.exp θ) : Circle) : ℂ) + Real.pi / 2
  have hF_cont : Continuous F := by
    refine Continuous.add (continuous_iff_continuousAt.mpr fun θ ↦ ?_) continuous_const
    have h1 : ContinuousAt (fun s : ℝ ↦ ((negI * g (Circle.exp s) : Circle) : ℂ)) θ :=
      (continuous_subtype_val.comp (continuous_const.mul
        (g.continuous.comp Circle.exp.continuous))).continuousAt
    exact ContinuousAt.comp (x := θ) (Complex.continuousAt_arg (hrot_slit (Circle.exp θ))) h1
  have hF_lift : g.IsCircleLift F := by
    rw [ContinuousMap.isCircleLift_iff]
    refine ⟨hF_cont, fun θ ↦ ?_⟩
    apply Circle.ext
    rw [Circle.coe_exp]
    dsimp only [F]
    have hexp_add : Complex.exp (((Complex.arg ((negI * g (Circle.exp θ) : Circle) : ℂ) +
        Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg ((negI * g (Circle.exp θ) : Circle) : ℂ) : ℂ) * Complex.I) *
          Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have harg := Complex.norm_mul_exp_arg_mul_I ((negI * g (Circle.exp θ) : Circle) : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at harg
    rw [hexp_add, harg, Complex.exp_pi_div_two_mul_I, Circle.coe_mul, hnegI_coe]
    change (-Complex.I * (g (Circle.exp θ) : ℂ)) * Complex.I = (g (Circle.exp θ) : ℂ)
    ring_nf; simp
  have hF_per : F (2 * Real.pi) - F 0 = (0 : ℤ) * (2 * Real.pi) := by
    have heq : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
      rw [Circle.exp_two_pi, Circle.exp_zero]
    simp [F, heq]
  exact ContinuousMap.circleDegree_eq_of_isCircleLift hF_lift hF_per

/-- The vertical **Reeb push-off** `x ↦ (q(x), p(x), z(x) + ε)` along `∂_z`. -/
def reebPushOff {X V : Type*} (γ : X → V × V × ℝ) (ε : ℝ) (x : X) : V × V × ℝ :=
  ((γ x).1, (γ x).2.1, (γ x).2.2 + ε)

/-- Definitional formula for `PaperLib.Geometry.Contact.reebPushOff`. -/
theorem reebPushOff_def {X V : Type*} (γ : X → V × V × ℝ) (ε : ℝ) :
    reebPushOff γ ε = fun x ↦ ((γ x).1, (γ x).2.1, (γ x).2.2 + ε) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.reebPushOff`. -/
@[simp, grind =]
theorem reebPushOff_apply {X V : Type*} (γ : X → V × V × ℝ) (ε : ℝ) (x : X) :
    reebPushOff γ ε x = ((γ x).1, (γ x).2.1, (γ x).2.2 + ε) := by rfl

/-- **Reeb chord classification for the Legendrian figure-eight unknot.** -/
theorem disjoint_range_reebPushOff_legendrianFigureEightUnknot_iff (ε : ℝ) :
    Disjoint (Set.range legendrianFigureEightUnknot)
        (Set.range (reebPushOff legendrianFigureEightUnknot ε)) ↔
      ε ∉ ({0, 4 / 3, -4 / 3} : Set ℝ) := by
  rw [Set.disjoint_iff_forall_ne]
  let zPlus : Circle := Circle.exp (Real.pi / 2)
  let zMinus : Circle := Circle.exp (-(Real.pi / 2))
  have hzP : (zPlus : ℂ) = Complex.I := by
    simp [zPlus, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  have hzM : (zMinus : ℂ) = -Complex.I := by
    simp [zMinus, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  constructor
  · intro hdisj hmem
    rcases hmem with rfl | rfl | hneg
    · exact hdisj ⟨1, rfl⟩ ⟨1, by simp [reebPushOff]⟩ rfl
    · refine hdisj ⟨zMinus, rfl⟩ ⟨zPlus, rfl⟩ ?_
      rw [reebPushOff_apply, legendrianFigureEightUnknot_apply, legendrianFigureEightUnknot_apply,
        hzP, hzM]
      norm_num
    · have hε : ε = -4 / 3 := hneg
      subst hε
      refine hdisj ⟨zPlus, rfl⟩ ⟨zMinus, rfl⟩ ?_
      rw [reebPushOff_apply, legendrianFigureEightUnknot_apply, legendrianFigureEightUnknot_apply,
        hzP, hzM]
      norm_num
  · rintro hnot _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ heq
    apply hnot
    have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := congrArg Prod.fst heq
    have hxy : 2 * (z₁ : ℂ).re * (z₁ : ℂ).im = 2 * (z₂ : ℂ).re * (z₂ : ℂ).im :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
    have hz : -(2 / 3 : ℝ) * (z₁ : ℂ).im ^ 3 = -(2 / 3 : ℝ) * (z₂ : ℂ).im ^ 3 + ε :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
    have hn1 : (z₁ : ℂ).re * (z₁ : ℂ).re + (z₁ : ℂ).im * (z₁ : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using Circle.normSq_coe z₁
    have hn2 : (z₂ : ℂ).re * (z₂ : ℂ).re + (z₂ : ℂ).im * (z₂ : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using Circle.normSq_coe z₂
    by_cases hc : (z₁ : ℂ).re = 0
    · have hc2 : (z₂ : ℂ).re = 0 := hre.symm.trans hc
      have hs1_sq : (z₁ : ℂ).im ^ 2 = 1 := by nlinarith
      have hs2_sq : (z₂ : ℂ).im ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hs1_sq with hs1 | hs1 <;>
        rcases sq_eq_one_iff.mp hs2_sq with hs2 | hs2
      · left; rw [hs1, hs2] at hz; linarith
      · right; right; change ε = -4 / 3; rw [hs1, hs2] at hz; linarith
      · right; left; rw [hs1, hs2] at hz; linarith
      · left; rw [hs1, hs2] at hz; linarith
    · rw [← hre] at hxy
      have him : (z₁ : ℂ).im = (z₂ : ℂ).im :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hc) hxy
      left; rw [him] at hz; linarith

/-- Momentum-shifted **transverse push-off** `t ↦ (x(t), y(t) - ε, z(t))` in `(ℝ³, dz - y dx)`. -/
def transversePushOff3D (γ : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((γ t).1, (γ t).2.1 - ε, (γ t).2.2)

/-- Definitional formula for `PaperLib.Geometry.Contact.transversePushOff3D`. -/
theorem transversePushOff3D_def (γ : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) :
    transversePushOff3D γ ε = fun t ↦ ((γ t).1, (γ t).2.1 - ε, (γ t).2.2) := by rfl

/-- Pointwise evaluation of `PaperLib.Geometry.Contact.transversePushOff3D`. -/
@[simp, grind =]
theorem transversePushOff3D_apply (γ : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) (t : ℝ) :
    transversePushOff3D γ ε t = ((γ t).1, (γ t).2.1 - ε, (γ t).2.2) := by rfl

/-- **Positive transversality of the momentum push-off.** -/
theorem isPosTransverseCurve_transversePushOff3D {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 1 γ)
    (hhor : IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution γ)
    (hx' : ∀ t, 0 < deriv (fun s ↦ (γ s).1) t) {ε : ℝ} (hε : 0 < ε) :
    (innerProductContactForm ℝ).IsPosTransverseCurve (transversePushOff3D γ ε) := by
  rw [SmoothForm.isPosTransverseCurve_iff]
  intro t
  have hdiff_γ : DifferentiableAt ℝ γ t := hγ.differentiable one_ne_zero t
  have hp_cd : ContDiff ℝ 1 (transversePushOff3D γ ε) :=
    (contDiff_fst.comp hγ).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp hγ)).sub contDiff_const).prodMk
        (contDiff_snd.comp (contDiff_snd.comp hγ)))
  have hdiff_p : DifferentiableAt ℝ (transversePushOff3D γ ε) t :=
    hp_cd.differentiable one_ne_zero t
  rw [innerProductContactForm_apply]
  have hvel : (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (transversePushOff3D γ ε) t : ℝ × ℝ × ℝ) =
      deriv (transversePushOff3D γ ε) t := by
    rw [Manifold.curveVelocity_apply]
    exact mfderiv_curve_one_eq_deriv hdiff_p
  obtain ⟨hd1, -, hd3⟩ := deriv_coord_of_differentiableAt hdiff_p
  change 0 < (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (transversePushOff3D γ ε) t).2.2 -
    ⟪(transversePushOff3D γ ε t).2.1,
      (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (transversePushOff3D γ ε) t).1⟫_ℝ
  rw [hvel, ← hd3, ← hd1]
  change 0 < deriv (fun s ↦ (γ s).2.2) t - ⟪(γ t).2.1 - ε, deriv (fun s ↦ (γ s).1) t⟫_ℝ
  rw [deriv_snd_snd_of_isHorizontalMap_darboux3D hdiff_γ hhor, RCLike.inner_apply, conj_trivial]
  have hpos : 0 < ε * deriv (fun s ↦ (γ s).1) t := mul_pos hε (hx' t)
  linarith

end LegendrianCurveInvariants

/-! ### 3. 3D overtwisted vs. tight contact manifolds and Bennequin–Eliashberg tightness -/

section OvertwistedAndTight

section Defs

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- An **overtwisted disk** `f : ℝ × ℝ → Y` in a three-dimensional contact manifold `(Y, α)`. -/
def IsOvertwistedDisk (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) (f : ℝ × ℝ → Y) : Prop :=
  Module.finrank ℝ E = 3 ∧
    α.IsContactForm ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U ∧
      ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) ∧
    Set.InjOn f {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap = α.kerDistribution (f p)) ∧
    LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f 0).toLinearMap = α.kerDistribution (f 0) ∧
    ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f p p ∈ α.kerDistribution (f p) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap ≠ α.kerDistribution (f p)

/-- Definitional formula for `PaperLib.Geometry.Contact.IsOvertwistedDisk`. -/
theorem isOvertwistedDisk_def (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) (f : ℝ × ℝ → Y) :
    IsOvertwistedDisk I α f =
      (Module.finrank ℝ E = 3 ∧ α.IsContactForm ∧
        (∃ U : Set (ℝ × ℝ), IsOpen U ∧ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U ∧ ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) ∧
        Set.InjOn f {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
        (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
          LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap = α.kerDistribution (f p)) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f 0).toLinearMap = α.kerDistribution (f 0) ∧
        ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
          mfderiv 𝓘(ℝ, ℝ × ℝ) I f p p ∈ α.kerDistribution (f p) ∧
            LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap ≠
              α.kerDistribution (f p)) := by rfl

/-- Logical characterization of `PaperLib.Geometry.Contact.IsOvertwistedDisk`. -/
@[grind =]
theorem isOvertwistedDisk_iff {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] {α : SmoothForm I Y ℝ 1} {f : ℝ × ℝ → Y} :
    IsOvertwistedDisk I α f ↔
      Module.finrank ℝ E = 3 ∧ α.IsContactForm ∧
        (∃ U : Set (ℝ × ℝ), IsOpen U ∧ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U ∧ ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) ∧
        Set.InjOn f {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
        (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
          LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap = α.kerDistribution (f p)) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f 0).toLinearMap = α.kerDistribution (f 0) ∧
        ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
          mfderiv 𝓘(ℝ, ℝ × ℝ) I f p p ∈ α.kerDistribution (f p) ∧
            LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap ≠
              α.kerDistribution (f p) := by rfl

/-- A 3-manifold `(Y, α)` is **overtwisted** if it admits an overtwisted disk. -/
def IsOvertwisted (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) : Prop :=
  ∃ f : ℝ × ℝ → Y, IsOvertwistedDisk I α f

/-- Definitional formula for `PaperLib.Geometry.Contact.IsOvertwisted`. -/
theorem isOvertwisted_def (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) :
    IsOvertwisted I α = (∃ f : ℝ × ℝ → Y, IsOvertwistedDisk I α f) := by rfl

/-- Logical characterization of `PaperLib.Geometry.Contact.IsOvertwisted`. -/
@[grind =]
theorem isOvertwisted_iff {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] {α : SmoothForm I Y ℝ 1} :
    IsOvertwisted I α ↔ ∃ f : ℝ × ℝ → Y, IsOvertwistedDisk I α f := by rfl

/-- A three-dimensional contact manifold `(Y, α)` is **tight** if it admits no overtwisted
disk. -/
def IsTight (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) : Prop :=
  α.IsContactForm ∧ Module.finrank ℝ E = 3 ∧ ¬ IsOvertwisted I α

/-- Definitional formula for `PaperLib.Geometry.Contact.IsTight`. -/
theorem isTight_def (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) :
    IsTight I α = (α.IsContactForm ∧ Module.finrank ℝ E = 3 ∧ ¬ IsOvertwisted I α) := by rfl

/-- Logical characterization of `PaperLib.Geometry.Contact.IsTight`. -/
@[grind =]
theorem isTight_iff {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] {α : SmoothForm I Y ℝ 1} :
    IsTight I α ↔ α.IsContactForm ∧ Module.finrank ℝ E = 3 ∧ ¬ IsOvertwisted I α := by rfl

end Defs

section Invariance

variable {E H Y E' H' Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y'] [ChartedSpace H' Y'] [IsManifold J ∞ Y']

/-- **Pushforward of an overtwisted disk along an open-type contact embedding.** -/
theorem IsOvertwistedDisk.comp_of_injective_bijective_mfderiv
    {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1} {f : ℝ × ℝ → Y} {g : Y → Y'}
    (hf : IsOvertwistedDisk I α f) (hβ : β.IsContactForm)
    (hg : ContMDiff I J ∞ g) (hg_inj : Injective g)
    (hg_bij : ∀ y, Bijective (mfderiv I J g y))
    (hg_ker : (SmoothForm.mpullback g hg β).kerDistribution = α.kerDistribution) :
    IsOvertwistedDisk J β (g ∘ f) := by
  rw [isOvertwistedDisk_iff] at hf ⊢
  obtain ⟨hdim, -, ⟨U, hU_open, hDU, hf_smooth, hf_injU⟩, hf_injD, hbdry, h0, hint⟩ := hf
  have hdim' : Module.finrank ℝ E' = 3 := by
    let eqv := LinearEquiv.ofBijective (mfderiv I J g (f 0)).toLinearMap (hg_bij (f 0))
    have heq := LinearEquiv.finrank_eq eqv
    rw [finrank_tangentSpace, finrank_tangentSpace] at heq
    exact heq.symm.trans hdim
  have hmf_comp : ∀ p ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) J (g ∘ f) p =
      (mfderiv I J g (f p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p) := fun p hp ↦
    mfderiv_comp p (hg.mdifferentiableAt (by simp))
      (((hf_smooth p hp).contMDiffAt (hU_open.mem_nhds hp)).mdifferentiableAt (by simp))
  have hmap_ker : ∀ y : Y,
      (α.kerDistribution y).map (mfderiv I J g y).toLinearMap = β.kerDistribution (g y) := by
    intro y
    have hc : α.kerDistribution y =
        (β.kerDistribution (g y)).comap (mfderiv I J g y).toLinearMap := by
      rw [← hg_ker, SmoothForm.kerDistribution_mpullback]
    rw [hc]; exact Submodule.map_comap_eq_of_surjective (hg_bij y).2 _
  have hrange_comp : ∀ p ∈ U, LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) J (g ∘ f) p).toLinearMap =
      (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap).map
        (mfderiv I J g (f p)).toLinearMap := fun p hp ↦ by
    rw [hmf_comp p hp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  refine ⟨hdim', hβ, ⟨U, hU_open, hDU, hg.comp_contMDiffOn hf_smooth, fun p hp ↦ ?_⟩,
    hg_inj.comp_injOn hf_injD, fun p hp ↦ ?_, ?_, fun p hp0 hp1 ↦ ?_⟩
  · rw [hmf_comp p hp, ContinuousLinearMap.coe_comp]
    exact (hg_bij (f p)).1.comp (hf_injU p hp)
  · rw [hrange_comp p (hDU (by simp [hp])), hbdry p hp, hmap_ker (f p)]; rfl
  · rw [hrange_comp 0 (hDU (by simp)), h0, hmap_ker (f 0)]; rfl
  · have hpU : p ∈ U := hDU (le_of_lt hp1)
    obtain ⟨hmem_p, hne_p⟩ := hint p hp0 hp1
    refine ⟨?_, fun heq ↦ hne_p (Submodule.map_injective_of_injective (hg_bij (f p)).1 ?_)⟩
    · have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) J (g ∘ f) p) p =
          (mfderiv I J g (f p)) ((mfderiv 𝓘(ℝ, ℝ × ℝ) I f p) p) := by
        rw [hmf_comp p hpU]; rfl
      rw [h1]
      change (mfderiv I J g (f p)) ((mfderiv 𝓘(ℝ, ℝ × ℝ) I f p) p) ∈ β.kerDistribution (g (f p))
      rw [← hmap_ker (f p)]
      exact Submodule.mem_map_of_mem hmem_p
    · rw [hrange_comp p hpU] at heq
      exact heq.trans (hmap_ker (f p)).symm

/-- **Monotonicity of `IsOvertwisted` under open contact embeddings.** -/
theorem IsOvertwisted.of_openContactEmbedding
    {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1} {g : Y → Y'}
    (hα : IsOvertwisted I α) (hβ : β.IsContactForm) (hg : ContMDiff I J ∞ g)
    (hg_inj : Injective g) (hg_bij : ∀ y, Bijective (mfderiv I J g y))
    (hg_ker : (SmoothForm.mpullback g hg β).kerDistribution = α.kerDistribution) :
    IsOvertwisted J β :=
  let ⟨f, hf⟩ := hα
  ⟨g ∘ f, hf.comp_of_injective_bijective_mfderiv hβ hg hg_inj hg_bij hg_ker⟩

/-- **Pullback of tightness along an injective local diffeomorphism.** -/
theorem IsTight.mpullback_of_injective_bijective_mfderiv [Nonempty Y]
    {β : SmoothForm J Y' ℝ 1} {g : Y → Y'} (hβ : IsTight J β) (hg : ContMDiff I J ∞ g)
    (hg_inj : Injective g) (hg_bij : ∀ y, Bijective (mfderiv I J g y)) :
    IsTight I (SmoothForm.mpullback g hg β) := by
  rw [isTight_iff] at hβ ⊢
  obtain ⟨hβ_cf, hdim', hnot_ot⟩ := hβ
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hdim : Module.finrank ℝ E = 3 := by
    have heq := LinearEquiv.finrank_eq
      (LinearEquiv.ofBijective (mfderiv I J g y₀).toLinearMap (hg_bij y₀))
    rw [finrank_tangentSpace, finrank_tangentSpace] at heq
    exact heq.trans hdim'
  exact ⟨hβ_cf.mpullback g hg hg_bij, hdim,
    fun hot ↦ hnot_ot (hot.of_openContactEmbedding hβ_cf hg hg_inj hg_bij rfl)⟩

private theorem kerDistribution_mpullback_of_isContactomorphism
    {e : Y ≃ₘ⟮I, J⟯ Y'} {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1}
    (he : e.IsContactomorphism α β) :
    (SmoothForm.mpullback e e.contMDiff β).kerDistribution = α.kerDistribution := by
  ext x v
  rw [SmoothForm.kerDistribution_mpullback, Submodule.mem_comap]
  exact (Diffeomorph.isContactomorphism_iff.mp he) x v

/-- **Contactomorphism invariance of `IsOvertwistedDisk`.** -/
theorem isOvertwistedDisk_comp_contactomorphism_iff
    {e : Y ≃ₘ⟮I, J⟯ Y'} {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1}
    (he : e.IsContactomorphism α β) {f : ℝ × ℝ → Y} :
    IsOvertwistedDisk J β (e ∘ f) ↔ IsOvertwistedDisk I α f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_of_injective_bijective_mfderiv
    (he.isContactForm_iff.mp (isOvertwistedDisk_iff.mp h).2.1) e.contMDiff e.injective
    (fun _ ↦ (e.isInvertible_mfderiv (by simp)).bijective)
    (kerDistribution_mpullback_of_isContactomorphism he)⟩
  have hcomp : e.symm ∘ (e ∘ f) = f := funext fun p ↦ e.symm_apply_apply (f p)
  rw [← hcomp]
  exact h.comp_of_injective_bijective_mfderiv
    (he.isContactForm_iff.mpr (isOvertwistedDisk_iff.mp h).2.1) e.symm.contMDiff e.symm.injective
    (fun _ ↦ (e.symm.isInvertible_mfderiv (by simp)).bijective)
    (kerDistribution_mpullback_of_isContactomorphism he.symm)

/-- **Contactomorphism invariance of `IsOvertwisted`.** -/
theorem isOvertwisted_contactomorphism_iff
    {e : Y ≃ₘ⟮I, J⟯ Y'} {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1}
    (he : e.IsContactomorphism α β) :
    IsOvertwisted I α ↔ IsOvertwisted J β :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨e ∘ f, (isOvertwistedDisk_comp_contactomorphism_iff he).mpr hf⟩,
    fun ⟨f', hf'⟩ ↦ ⟨e.symm ∘ f', (isOvertwistedDisk_comp_contactomorphism_iff he.symm).mpr hf'⟩⟩

/-- **Contactomorphism invariance of `IsTight`.** -/
theorem isTight_contactomorphism_iff [Nonempty Y]
    {e : Y ≃ₘ⟮I, J⟯ Y'} {α : SmoothForm I Y ℝ 1} {β : SmoothForm J Y' ℝ 1}
    (he : e.IsContactomorphism α β) :
    IsTight I α ↔ IsTight J β := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hdim_eq : Module.finrank ℝ E = Module.finrank ℝ E' := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (mfderiv I J e y₀).toLinearMap
      (e.isInvertible_mfderiv (by simp)).bijective)
    rwa [finrank_tangentSpace, finrank_tangentSpace] at heq
  rw [isTight_iff, isTight_iff, he.isContactForm_iff, hdim_eq,
    isOvertwisted_contactomorphism_iff he]

/-- **Rescaling invariance of `IsOvertwistedDisk`.** -/
theorem isOvertwistedDisk_of_eq_smul_iff {α β : SmoothForm I Y ℝ 1} {g : Y → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 1 g) (hg₀ : ∀ y, g y ≠ 0) (hβ : ∀ y, β.1 y = g y • α.1 y)
    {f : ℝ × ℝ → Y} :
    IsOvertwistedDisk I β f ↔ IsOvertwistedDisk I α f := by
  simp only [isOvertwistedDisk_iff, SmoothForm.kerDistribution_of_eq_smul hg₀ hβ,
    SmoothForm.isContactForm_iff_of_eq_smul hg hg₀ hβ]

/-- **Rescaling invariance of `IsOvertwisted` under `SmoothForm.funSMulₗ`.** -/
theorem isOvertwisted_funSMulₗ_iff (g : C^∞⟮I, Y; ℝ⟯) (hg₀ : ∀ y, g y ≠ 0)
    (α : SmoothForm I Y ℝ 1) :
    IsOvertwisted I (SmoothForm.funSMulₗ g α) ↔ IsOvertwisted I α :=
  exists_congr fun _ ↦ isOvertwistedDisk_of_eq_smul_iff (g.contMDiff.of_le (by simp)) hg₀
    fun y ↦ congrFun (SmoothForm.coe_funSMulₗ g α) y

/-- **Rescaling invariance of `IsTight` under `SmoothForm.funSMulₗ`.** -/
theorem isTight_funSMulₗ_iff (g : C^∞⟮I, Y; ℝ⟯) (hg₀ : ∀ y, g y ≠ 0) (α : SmoothForm I Y ℝ 1) :
    IsTight I (SmoothForm.funSMulₗ g α) ↔ IsTight I α := by
  have hcf := SmoothForm.isContactForm_iff_of_eq_smul (g.contMDiff.of_le (by simp)) hg₀
    (β := SmoothForm.funSMulₗ g α) (α := α) fun y ↦ congrFun (SmoothForm.coe_funSMulₗ g α) y
  rw [isTight_iff, isTight_iff, hcf, isOvertwisted_funSMulₗ_iff g hg₀ α]

end Invariance

/-! ### Concrete polynomial overtwisted contact structure on `ℝ³` -/

section PolynomialOvertwisted

private def otDx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def otDy : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def otDz : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def overtwistedCovectorCLM (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-(1 - (p.1 ^ 2 + p.2.1 ^ 2)) * p.2.1) • otDx +
    ((1 - (p.1 ^ 2 + p.2.1 ^ 2)) * p.1) • otDy +
    (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) • otDz

private def overtwistedContactFormFun (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1) (overtwistedCovectorCLM p)

private theorem contDiff_overtwistedContactFormFun : ContDiff ℝ ∞ overtwistedContactFormFun := by
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp ?_
  unfold overtwistedCovectorCLM; fun_prop

/-- **Explicit polynomial overtwisted contact one-form on `ℝ³`**:
`α_ot(x, y, z) = (1 - 2(x^2 + y^2)) dz + (1 - (x^2 + y^2))(x dy - y dx)`. -/
def overtwistedContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  ⟨overtwistedContactFormFun,
    (isSmoothForm_modelSpace_iff.mpr contDiff_overtwistedContactFormFun).mem_smoothBundleForms⟩

private theorem coe_overtwistedContactForm :
    (overtwistedContactForm.1 : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) =
      overtwistedContactFormFun := rfl

/-- Pointwise coordinate evaluation of `PaperLib.Geometry.Contact.overtwistedContactForm`. -/
@[simp, grind =]
theorem overtwistedContactForm_apply (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    overtwistedContactForm.1 p ![v] =
      (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) * v.2.2 +
        (1 - (p.1 ^ 2 + p.2.1 ^ 2)) * (p.1 * v.2.1 - p.2.1 * v.1) := by
  change overtwistedContactFormFun p ![v] = _
  simp only [overtwistedContactFormFun, overtwistedCovectorCLM, otDx, otDy, otDz,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  change (-(1 - (p.1 ^ 2 + p.2.1 ^ 2)) * p.2.1) * v.1 +
      ((1 - (p.1 ^ 2 + p.2.1 ^ 2)) * p.1) * v.2.1 +
      (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) * v.2.2 = _
  ring

private theorem hasFDerivAt_overtwistedContactFormFun_apply
    (u : Fin 1 → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ overtwistedContactFormFun q u)
      (((-4 * p.1 * (u 0).2.2 + (1 - 3 * p.1 ^ 2 - p.2.1 ^ 2) * (u 0).2.1 +
          2 * p.1 * p.2.1 * (u 0).1)) • otDx +
        ((-4 * p.2.1 * (u 0).2.2 - 2 * p.1 * p.2.1 * (u 0).2.1 +
          (p.1 ^ 2 + 3 * p.2.1 ^ 2 - 1) * (u 0).1)) • otDy) p := by
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ overtwistedContactFormFun q u) =
      fun q ↦ (1 - 2 * (otDx q ^ 2 + otDy q ^ 2)) * (u 0).2.2 +
        (1 - (otDx q ^ 2 + otDy q ^ 2)) * (otDx q * (u 0).2.1 - otDy q * (u 0).1) := by
    funext q
    simp only [overtwistedContactFormFun, overtwistedCovectorCLM, otDx, otDy, otDz,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  rw [hfun]
  have hx : HasFDerivAt otDx otDx p := otDx.hasFDerivAt
  have hy : HasFDerivAt otDy otDy p := otDy.hasFDerivAt
  have hs : HasFDerivAt (fun q ↦ otDx q ^ 2 + otDy q ^ 2)
      ((2 * p.1) • otDx + (2 * p.2.1) • otDy) p := by
    have hx2 : HasFDerivAt (fun q ↦ otDx q ^ 2) ((2 * p.1) • otDx) p :=
      (hx.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun w ↦ by
        simp only [otDx, smul_apply, ContinuousLinearMap.coe_fst', nsmul_eq_mul, smul_eq_mul]
        ring
    have hy2 : HasFDerivAt (fun q ↦ otDy q ^ 2) ((2 * p.2.1) • otDy) p :=
      (hy.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun w ↦ by
        simp only [otDy, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', nsmul_eq_mul, smul_eq_mul]
        ring
    exact hx2.add hy2
  have h1 : HasFDerivAt (fun q ↦ (1 - 2 * (otDx q ^ 2 + otDy q ^ 2)) * (u 0).2.2)
      ((-(2 : ℝ) * (u 0).2.2) • ((2 * p.1) • otDx + (2 * p.2.1) • otDy)) p :=
    (((hasFDerivAt_const (1 : ℝ) p).sub (hs.const_mul 2)).mul_const (u 0).2.2).congr_fderiv <|
      ContinuousLinearMap.ext fun w ↦ by simp [otDx, otDy, smul_eq_mul]; ring
  have h2a : HasFDerivAt (fun q ↦ 1 - (otDx q ^ 2 + otDy q ^ 2))
      (-((2 * p.1) • otDx + (2 * p.2.1) • otDy)) p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub hs).congr_fderiv (by simp)
  have h2b : HasFDerivAt (fun q ↦ otDx q * (u 0).2.1 - otDy q * (u 0).1)
      ((u 0).2.1 • otDx - (u 0).1 • otDy) p :=
    (hx.mul_const (u 0).2.1).sub (hy.mul_const (u 0).1)
  refine (h1.add (h2a.mul h2b)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [otDx, otDy, add_apply, smul_apply, neg_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private theorem fderiv_overtwistedContactFormFun_apply (p u v : ℝ × ℝ × ℝ) :
    (fderiv ℝ (fun q ↦ overtwistedContactFormFun q ![u]) p) v =
      (-4 * p.1 * u.2.2 + (1 - 3 * p.1 ^ 2 - p.2.1 ^ 2) * u.2.1 +
          2 * p.1 * p.2.1 * u.1) * v.1 +
        (-4 * p.2.1 * u.2.2 - 2 * p.1 * p.2.1 * u.2.1 +
          (p.1 ^ 2 + 3 * p.2.1 ^ 2 - 1) * u.1) * v.2.1 := by
  rw [(hasFDerivAt_overtwistedContactFormFun_apply ![u] p).fderiv]
  simp only [Matrix.cons_val_zero, add_apply, smul_apply, otDx, otDy,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]

/-- Exterior derivative of `PaperLib.Geometry.Contact.overtwistedContactForm` in coordinates. -/
theorem mextDeriv_overtwistedContactForm_apply (p : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mextDeriv overtwistedContactForm.1 p ![v, w] =
      2 * (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) * (v.1 * w.2.1 - v.2.1 * w.1) -
        4 * (p.1 * v.1 + p.2.1 * v.2.1) * w.2.2 +
        4 * (p.1 * w.1 + p.2.1 * w.2.1) * v.2.2 := by
  let v' : ℝ × ℝ × ℝ := v
  let w' : ℝ × ℝ × ℝ := w
  have heq : mextDeriv overtwistedContactForm.1 p ![v, w] =
      extDeriv overtwistedContactFormFun p ![v', w'] :=
    congrArg (fun A ↦ A ![v, w]) (mextDeriv_eq_extDeriv overtwistedContactForm.1 p)
  have hr0 : Fin.removeNth 0 ![v', w'] = ![w'] := by funext i; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 ![v', w'] = ![v'] := by funext i; fin_cases i; rfl
  rw [heq, extDeriv_apply (contDiff_overtwistedContactFormFun.differentiable (by simp) p),
    Fin.sum_univ_two]
  change (-1 : ℤ) ^ (0 : ℕ) •
      fderiv ℝ (fun q ↦ overtwistedContactFormFun q (Fin.removeNth 0 ![v', w'])) p v' +
      (-1 : ℤ) ^ (1 : ℕ) •
      fderiv ℝ (fun q ↦ overtwistedContactFormFun q (Fin.removeNth 1 ![v', w'])) p w' =
    2 * (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) * (v'.1 * w'.2.1 - v'.2.1 * w'.1) -
      4 * (p.1 * v'.1 + p.2.1 * v'.2.1) * w'.2.2 +
      4 * (p.1 * w'.1 + p.2.1 * w'.2.1) * v'.2.2
  rw [hr0, hr1, fderiv_overtwistedContactFormFun_apply p w' v',
    fderiv_overtwistedContactFormFun_apply p v' w']
  simp only [one_smul, neg_smul, pow_zero, pow_one]
  ring

/-- **The polynomial one-form `overtwistedContactForm` is globally a contact form on `ℝ³`.** -/
theorem isContactForm_overtwistedContactForm : overtwistedContactForm.IsContactForm := by
  refine SmoothForm.isContactForm_iff.mpr fun p ↦ ⟨?_, fun v hv hvw ↦ ?_⟩
  · set s := p.1 ^ 2 + p.2.1 ^ 2
    let e : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := (-4 * p.2.1, 4 * p.1, 2 * (1 - 2 * s))
    refine ⟨e, ?_⟩
    rw [overtwistedContactForm_apply]
    have hpos : (1 - 2 * s) * e.2.2 + (1 - s) * (p.1 * e.2.1 - p.2.1 * e.1) =
        (2 * s - 1) ^ 2 + 1 := by dsimp only [e, s]; ring
    rw [hpos]; positivity
  · rw [overtwistedContactForm_apply] at hv
    set s := p.1 ^ 2 + p.2.1 ^ 2
    set a₁ := -(1 - s) * p.2.1; set a₂ := (1 - s) * p.1; set a₃ := 1 - 2 * s
    let w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
      (v.2.1 * a₃ - v.2.2 * a₂, v.2.2 * a₁ - v.1 * a₃, v.1 * a₂ - v.2.1 * a₁)
    have hw_ker : overtwistedContactForm.1 p ![w] = 0 := by
      rw [overtwistedContactForm_apply]; dsimp only [w, a₁, a₂, a₃, s]; ring
    have hd := hvw w hw_ker
    rw [mextDeriv_overtwistedContactForm_apply] at hd
    have hlag : 2 * (1 - 2 * (p.1 ^ 2 + p.2.1 ^ 2)) * (v.1 * w.2.1 - v.2.1 * w.1) -
        4 * (p.1 * v.1 + p.2.1 * v.2.1) * w.2.2 + 4 * (p.1 * w.1 + p.2.1 * w.2.1) * v.2.2 =
        (-4 * p.2.1 * v.1 + 4 * p.1 * v.2.1 + 2 * (1 - 2 * s) * v.2.2) *
          ((1 - 2 * s) * v.2.2 + (1 - s) * (p.1 * v.2.1 - p.2.1 * v.1)) -
        ((2 * s - 1) ^ 2 + 1) * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
      dsimp only [w, a₁, a₂, a₃, s]; ring
    rw [hlag, hv, mul_zero, zero_sub, neg_eq_zero] at hd
    have hsq0 : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 0 :=
      (mul_eq_zero.mp hd).resolve_left (by positivity)
    have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
    have hv2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
    have hv3 : v.2.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
    exact Prod.ext hv1 (Prod.ext hv2 hv3)

private def planarDiskCLM : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

private theorem coe_planarDiskCLM : ⇑planarDiskCLM = fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ)) := rfl

private theorem mem_range_mfderiv_planarDiskCLM (p : ℝ × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (planarDiskCLM p)) :
    w ∈ LinearMap.range
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) planarDiskCLM p).toLinearMap ↔
      (w : ℝ × ℝ × ℝ).2.2 = 0 := by
  rw [ContinuousLinearMap.mfderiv_eq]
  change (∃ u : ℝ × ℝ, planarDiskCLM u = w) ↔ (w : ℝ × ℝ × ℝ).2.2 = 0
  refine ⟨?_, fun hw ↦ ⟨((w : ℝ × ℝ × ℝ).1, (w : ℝ × ℝ × ℝ).2.1),
    Prod.ext rfl (Prod.ext rfl hw.symm)⟩⟩
  rintro ⟨u, hu⟩
  exact (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hu).symm

/-- **The planar unit disk `(x, y) ↦ (x, y, 0)` is an overtwisted disk for
`overtwistedContactForm`.** -/
theorem isOvertwistedDisk_planarDisk :
    IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ) overtwistedContactForm
      (fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ))) := by
  rw [← coe_planarDiskCLM, isOvertwistedDisk_iff]
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hmf : ∀ p : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) planarDiskCLM p = planarDiskCLM :=
    fun _ ↦ planarDiskCLM.mfderiv_eq
  refine ⟨hdim, isContactForm_overtwistedContactForm,
    ⟨Set.univ, isOpen_univ, subset_univ _, planarDiskCLM.contMDiff.contMDiffOn,
      fun p _ u₁ u₂ h ↦ ?_⟩,
    fun p₁ _ p₂ _ h ↦ ?_, fun p hp ↦ ?_, ?_, fun p hp0 hp1 ↦ ?_⟩
  · rw [hmf p] at h
    exact Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.1) h) (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h)
  · exact Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.1) h) (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h)
  · refine Submodule.ext fun w ↦ ?_
    rw [mem_range_mfderiv_planarDiskCLM p w]
    change (w : ℝ × ℝ × ℝ).2.2 = 0 ↔ w ∈ overtwistedContactForm.kerDistribution (planarDiskCLM p)
    rw [SmoothForm.mem_kerDistribution, overtwistedContactForm_apply]
    have hp_val : (planarDiskCLM p).1 ^ 2 + (planarDiskCLM p).2.1 ^ 2 = 1 := hp
    rw [hp_val]
    constructor <;> intro hw <;> linarith
  · refine Submodule.ext fun w ↦ ?_
    rw [mem_range_mfderiv_planarDiskCLM 0 w]
    change (w : ℝ × ℝ × ℝ).2.2 = 0 ↔ w ∈ overtwistedContactForm.kerDistribution (planarDiskCLM 0)
    rw [SmoothForm.mem_kerDistribution, overtwistedContactForm_apply]
    have h0_val : (planarDiskCLM 0).1 = 0 ∧ (planarDiskCLM 0).2.1 = 0 := ⟨rfl, rfl⟩
    rw [h0_val.1, h0_val.2]
    constructor <;> intro hw <;> linarith
  · refine ⟨?_, fun heq ↦ ?_⟩
    · let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (planarDiskCLM p) :=
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) planarDiskCLM p) p
      change v ∈ overtwistedContactForm.kerDistribution (planarDiskCLM p)
      rw [SmoothForm.mem_kerDistribution, overtwistedContactForm_apply]
      have hv_eq : v = (p.1, p.2, 0) := by dsimp only [v]; rw [hmf p]; rfl
      rw [hv_eq]
      change (1 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (0 : ℝ) +
        (1 - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 * p.2 - p.2 * p.1) = 0
      ring
    · let u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (planarDiskCLM p) := (-p.2, p.1, 0)
      have hu_rng : u ∈ LinearMap.range
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) planarDiskCLM p).toLinearMap :=
        (mem_range_mfderiv_planarDiskCLM p u).mpr rfl
      rw [heq] at hu_rng
      have hu_ker : u ∈ overtwistedContactForm.kerDistribution (planarDiskCLM p) := hu_rng
      rw [SmoothForm.mem_kerDistribution, overtwistedContactForm_apply] at hu_ker
      dsimp only [u] at hu_ker
      change (1 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (0 : ℝ) +
        (1 - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 * p.1 - p.2 * (-p.2)) = 0 at hu_ker
      nlinarith

/-- **`(ℝ³, overtwistedContactForm)` is overtwisted.** -/
theorem isOvertwisted_overtwistedContactForm :
    IsOvertwisted 𝓘(ℝ, ℝ × ℝ × ℝ) overtwistedContactForm :=
  ⟨_, isOvertwistedDisk_planarDisk⟩

/-- **Sharpness witness: `(ℝ³, overtwistedContactForm)` is not tight.** -/
theorem not_isTight_overtwistedContactForm :
    ¬ IsTight 𝓘(ℝ, ℝ × ℝ × ℝ) overtwistedContactForm :=
  fun h ↦ (isTight_iff.mp h).2.2 isOvertwisted_overtwistedContactForm

/-! ### Bennequin–Eliashberg tightness pillar on `S³` and exotic `ℝ³` corollaries -/

/-- **Bennequin–Eliashberg Tightness Theorem on the 3-Sphere.**
For every 4-dimensional real inner product space `E` and every linear symplectic form
`σ : SymplecticForm E`, the induced contact 3-sphere `(sphere (0 : E) 1, σ.sphereContactForm 3)`
is tight (`IsTight (𝓡 3) (σ.sphereContactForm 3)`).

References:
- D. Bennequin (1983), *Entrelacements et équations de Pfaff*, Astérisque **107–108**, 87–161,
  Théorème 1.
- Y. Eliashberg (1992), *Contact 3-manifolds twenty years since J. Martinet's work*, Ann. Inst.
  Fourier (Grenoble) **42**(1–2), 165–192, Theorem 2.1.1.
- H. Geiges (2008), *An Introduction to Contact Topology*, Cambridge University Press,
  Theorem 4.6.30 and Corollary 6.5.10. -/
megatheorem bennequin_eliashberg_isTight_sphereContactForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3 + 1)] (σ : SymplecticForm E) :
    IsTight (𝓡 3) (σ.sphereContactForm 3)

section SphereCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3 + 1)] (σ : SymplecticForm E)

/-- **Non-contactomorphism from any overtwisted 3-manifold to `(S³, σ.sphereContactForm)`.** -/
@[megatheorem_corollary]
theorem not_isContactomorphism_overtwisted_sphereContactForm
    {E₀ H₀ Y₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀]
    [IsManifold I₀ ∞ Y₀] {α : SmoothForm I₀ Y₀ ℝ 1} (hα : IsOvertwisted I₀ α)
    (e : Y₀ ≃ₘ⟮I₀, 𝓡 3⟯ sphere (0 : E) 1) :
    ¬ e.IsContactomorphism α (σ.sphereContactForm 3) := fun he ↦
  (isTight_iff.mp (bennequin_eliashberg_isTight_sphereContactForm σ)).2.2
    ((isOvertwisted_contactomorphism_iff he).mp hα)

/-- **Non-embeddability of `(ℝ³, overtwistedContactForm)` into `(S³, σ.sphereContactForm 3)`.** -/
@[megatheorem_corollary]
theorem not_openContactEmbedding_overtwistedContactForm_sphere
    {g : ℝ × ℝ × ℝ → sphere (0 : E) 1} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ g)
    (hg_inj : Injective g) (hg_bij : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) g p)) :
    (SmoothForm.mpullback g hg (σ.sphereContactForm 3)).kerDistribution ≠
      overtwistedContactForm.kerDistribution := fun hker ↦
  (isTight_iff.mp (bennequin_eliashberg_isTight_sphereContactForm σ)).2.2
    (isOvertwisted_overtwistedContactForm.of_openContactEmbedding
      σ.isContactForm_sphereContactForm hg hg_inj hg_bij hker)

/-- **Tightness of the stereographically pulled-back contact structure on `ℝ³`.** -/
@[megatheorem_corollary]
theorem isTight_mpullback_stereographic_sphereContactForm (v : sphere (0 : E) 1) :
    IsTight (𝓡 3)
      (SmoothForm.mpullback (stereographic' 3 v).symm
        (isSmoothEmbedding_stereographic'_symm v).isImmersion.contMDiff
        (σ.sphereContactForm 3)) := by
  have hse := isSmoothEmbedding_stereographic'_symm (n := 3) (k := ∞) v
  have hinj_mf : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (stereographic' 3 v).symm x) :=
    hse.isImmersion.mfderiv_injective (by simp)
  have hbij_mf : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) (stereographic' 3 v).symm x) := fun x ↦
    ⟨hinj_mf x, LinearMap.injective_iff_surjective.mp (hinj_mf x)⟩
  exact
    (bennequin_eliashberg_isTight_sphereContactForm σ).mpullback_of_injective_bijective_mfderiv
      hse.isImmersion.contMDiff hse.isEmbedding.injective hbij_mf

/-- **Bennequin's exotic contact structure corollary on `ℝ³`.** -/
@[megatheorem_corollary]
theorem not_isContactomorphism_overtwistedContactForm_stereographic (v : sphere (0 : E) 1)
    (e : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    ¬ e.IsContactomorphism overtwistedContactForm
      (SmoothForm.mpullback (stereographic' 3 v).symm
        (isSmoothEmbedding_stereographic'_symm v).isImmersion.contMDiff
        (σ.sphereContactForm 3)) := fun he ↦
  not_isTight_overtwistedContactForm
    ((isTight_contactomorphism_iff he).mpr
      (isTight_mpullback_stereographic_sphereContactForm σ v))

end SphereCorollaries

section SphereGroundWitness
local instance instFinrankFin4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def prodFin2EquivFin4 :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun u := (WithLp.toLp 2 ![u 0, u 1], WithLp.toLp 2 ![u 2, u 3])
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl

private theorem stdSymplecticForm4_ground_witness :
    let σ4 := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).transport prodFin2EquivFin4
    σ4 (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) = 1 ∧
      (σ4.sphereContactForm 3).IsContactForm ∧ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨by rw [SymplecticForm.transport_apply, stdSymplecticForm_apply, PiLp.inner_apply,
        PiLp.inner_apply]; simp [prodFin2EquivFin4, EuclideanSpace.single],
    SymplecticForm.isContactForm_sphereContactForm _,
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩⟩

@[megatheorem_corollary] private theorem isTight_stdSymplecticForm4_sphere : IsTight (𝓡 3)
    (((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).transport
      prodFin2EquivFin4).sphereContactForm 3) :=
  bennequin_eliashberg_isTight_sphereContactForm _
end SphereGroundWitness
end PolynomialOvertwisted
end OvertwistedAndTight
end PaperLib.Geometry.Contact
