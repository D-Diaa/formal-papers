module

public import PaperLib.Geometry.Contact.BoothbyWang
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Closed Reeb Orbits: Foundational APIs, Base Cases, and Sharpness Counterexamples

A contact form $\alpha \in \Omega^1(M)$ determines a nowhere-vanishing Reeb vector field $R_\alpha$
via $\alpha(R_\alpha) = 1$ and $\iota_{R_\alpha} d\alpha = 0$. A **closed Reeb orbit** of $\alpha$
is a positive-period global integral curve $\gamma \colon \mathbb{R} \to M$ of $R_\alpha$
(`TauCeti.SmoothForm.HasClosedReebOrbit`), always nonconstant with action $\int_0^T \gamma^*\alpha
= T$. This module collects the standard Lean axioms foundational Reeb-orbit APIs (scaling,
global-flow characterization, diffeomorphism pullback invariance, canonical orientation), base cases
($S^3$, $\mathbb{T}^3$, circle contactizations), and sharpness counterexamples ($\mathbb{R}^3$,
irrational linear flow on $\mathbb{T}^3$).

## Main declarations

- Foundational APIs (under standard Lean axioms): `HasClosedReebOrbit`, `hasClosedReebOrbit_def`,
  `hasClosedReebOrbit_iff`,
  `IsContactForm.not_const_of_isMIntegralCurve_reebVectorField`,
  `IsContactForm.pathIntegral_of_isMIntegralCurve_reebVectorField`,
  `IsContactForm.hasClosedReebOrbit_iff_exists_pos_globalFlow_eq`,
  `IsContactForm.hasClosedReebOrbit_smul_iff`, `IsContactForm.hasClosedReebOrbit_neg_iff`,
  `IsContactForm.hasClosedReebOrbit_mpullback_iff`, `IsContactForm.nonempty_orientation_three`.
- Base cases (under standard Lean axioms):
  `SymplecticForm.hasClosedReebOrbit_sphereContactForm_of_compatible`,
  `sphereThreeSymplecticForm`, `hasClosedReebOrbit_sphereThreeContactForm`,
  `torusThreeContactForm`, `isContactForm_torusThreeContactForm`,
  `reebVectorField_torusThreeContactForm`, `hasClosedReebOrbit_torusThreeContactForm`,
  `hasClosedReebOrbit_circleContactization`.
- Sharpness counterexamples (under standard Lean axioms):
  `not_hasClosedReebOrbit_standardContactForm`,
  `torusThreeClosedForm`, `torusThreeIrrationalField`, `not_isContactForm_torusThreeClosedForm`,
  `torusThreeClosedForm_apply_torusThreeIrrationalField`,
  `mextDeriv_torusThreeClosedForm_torusThreeIrrationalField`,
  `not_exists_closedOrbit_torusThreeIrrationalField`.
-/

public section
noncomputable section

open Function Metric Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Foundational Reeb Orbit Definitions and APIs (under standard Lean axioms) -/

namespace SmoothForm
section BasicAPI

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- A smooth one-form $\alpha \in \Omega^1(M)$ **admits a closed Reeb orbit** if there exist a
positive period $T > 0$ and a global integral curve $\gamma \colon \mathbb{R} \to M$ of its Reeb
vector field $R_\alpha$ satisfying $\gamma(t + T) = \gamma(t)$ for all $t \in \mathbb{R}$. -/
def HasClosedReebOrbit (α : SmoothForm I M ℝ 1) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T

/-- Definitional unfolding of `HasClosedReebOrbit`. -/
theorem hasClosedReebOrbit_def (α : SmoothForm I M ℝ 1) :
    α.HasClosedReebOrbit ↔
      ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧
        Function.Periodic γ T := Iff.rfl

/-- Characterization of `HasClosedReebOrbit` as existence of a positive-period Reeb orbit. -/
@[simp, grind =]
theorem hasClosedReebOrbit_iff {α : SmoothForm I M ℝ 1} :
    α.HasClosedReebOrbit ↔
      ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧
        Function.Periodic γ T := Iff.rfl

/-- Every integral curve of the Reeb vector field of a contact form is nonconstant, because
$R_\alpha$ vanishes nowhere. -/
theorem IsContactForm.not_const_of_isMIntegralCurve_reebVectorField [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) : ¬ ∀ t, γ t = γ 0 := fun hconst ↦
  hα.reebVectorField_ne_zero (γ 0) (isMIntegralCurve_const_iff.1 (by rwa [← funext hconst]))

/-- Along any integral curve $\gamma$ of the Reeb vector field $R_\alpha$ of a contact form
$\alpha$, the line integral $\int_a^b \gamma^*\alpha$ equals the elapsed time $b - a$. -/
theorem IsContactForm.pathIntegral_of_isMIntegralCurve_reebVectorField [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) (a b : ℝ) :
    pathIntegral α.1 γ a b = b - a := by
  rw [pathIntegral_def]
  have hint (t : ℝ) : α.1 (γ t) (fun _ ↦ Manifold.curveVelocity I γ t) = (1 : ℝ) := by
    have hvel : Manifold.curveVelocity I γ t = α.reebVectorField (γ t) := by
      simpa only [Manifold.curveVelocityWithin_univ] using
        Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hγ t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    rw [hvel, show (fun _ : Fin 1 ↦ α.reebVectorField (γ t)) = ![α.reebVectorField (γ t)] by
      ext i; fin_cases i; rfl, hα.apply_reebVectorField (γ t)]
  simp_rw [hint]
  exact (intervalIntegral.integral_const (1 : ℝ)).trans (by simp)

private theorem IsContactForm.hasClosedReebOrbit_smul {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0) (h : α.HasClosedReebOrbit) :
    (c • α).HasClosedReebOrbit := by
  obtain ⟨T, γ, hT, hγ, hper⟩ := h
  refine ⟨|c| * T, γ ∘ (· * c⁻¹), mul_pos (abs_pos.2 hc) hT, ?_, fun t ↦ ?_⟩
  · rw [show (c • α).reebVectorField = c⁻¹ • α.reebVectorField from
      funext (hα.reebVectorField_smul hc)]
    exact hγ.comp_mul c⁻¹
  · simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · rw [show (t + |c| * T) * c⁻¹ = t * c⁻¹ - T by rw [abs_of_neg hcneg]; field_simp [hc]; ring]
      exact hper.sub_eq (t * c⁻¹)
    · rw [show (t + |c| * T) * c⁻¹ = t * c⁻¹ + T by rw [abs_of_pos hcpos]; field_simp [hc]]
      exact hper (t * c⁻¹)

/-- Nonzero constant rescaling preserves and reflects the existence of a closed Reeb orbit. -/
theorem IsContactForm.hasClosedReebOrbit_smul_iff {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0) :
    (c • α).HasClosedReebOrbit ↔ α.HasClosedReebOrbit := by
  refine ⟨fun h ↦ ?_, hα.hasClosedReebOrbit_smul hc⟩
  have h1 := ((isContactForm_smul_iff hc).2 hα).hasClosedReebOrbit_smul (inv_ne_zero hc) h
  rwa [inv_smul_smul₀ hc] at h1

/-- Negating a contact form preserves and reflects the existence of a closed Reeb orbit. -/
theorem IsContactForm.hasClosedReebOrbit_neg_iff {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) : (-α).HasClosedReebOrbit ↔ α.HasClosedReebOrbit := by
  rw [← neg_one_smul ℝ α]; exact hα.hasClosedReebOrbit_smul_iff (by norm_num)

/-- Every smooth $3$-manifold carrying a contact form is canonically orientable via
$\alpha \wedge d\alpha$. -/
theorem IsContactForm.nonempty_orientation_three [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    Nonempty (Manifold.Orientation I M (Fin 3)) :=
  ⟨hα.volumeOrientation (n := 1) hdim⟩

end BasicAPI

section GlobalFlowAPI

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- On a compact boundaryless Hausdorff smooth manifold, a contact form admits a closed Reeb
orbit iff its complete global Reeb flow has a fixed point at some time $T > 0$. -/
theorem IsContactForm.hasClosedReebOrbit_iff_exists_pos_globalFlow_eq
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    α.HasClosedReebOrbit ↔
      ∃ (T : ℝ) (x : M), 0 < T ∧
        globalFlow α.reebVectorField (hα.contMDiff_reebVectorField.of_le (by simp))
          (isCompleteVectorField_of_compactSpace (hα.contMDiff_reebVectorField.of_le (by simp)))
          T x = x := by
  have hv := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  let hc := isCompleteVectorField_of_compactSpace hv
  refine ⟨fun ⟨T, γ, hT, hγ, hper⟩ ↦ ⟨T, γ 0, hT, ?_⟩, fun ⟨T, x, hT, hfix⟩ ↦
    ⟨T, fun t ↦ globalFlow α.reebVectorField hv hc t x, hT, isMIntegralCurve_globalFlow hv hc x,
      fun t ↦ by dsimp only; rw [Flow.map_add, hfix]⟩⟩
  rw [globalFlow_eq_of_isMIntegralCurve hv hc hγ T]
  simpa only [zero_add] using hper 0

end GlobalFlowAPI

section PullbackInvariance

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']

omit [FiniteDimensional ℝ E'] in
private theorem IsContactForm.hasClosedReebOrbit_of_mpullback (ψ : M ≃ₘ⟮I, I'⟯ M')
    {α : SmoothForm I' M' ℝ 1} (hα : α.IsContactForm)
    (h : (SmoothForm.mpullback ψ ψ.contMDiff α).HasClosedReebOrbit) :
    α.HasClosedReebOrbit := by
  obtain ⟨T, γ, hT, hγ, hper⟩ := h
  refine ⟨T, ψ ∘ γ, hT, ?_, fun t ↦ congrArg ψ (hper t)⟩
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hγ.map_of_mfderiv_eq (fun t _ ↦ (ψ.contMDiff (γ t)).mdifferentiableAt (by simp))
    (fun t _ ↦ hα.mfderiv_reebVectorField_mpullback ψ ψ.contMDiff
      (fun _ ↦ (ψ.isInvertible_mfderiv (by simp)).bijective) (γ t))

/-- Pulling back along a smooth diffeomorphism preserves and reflects closed Reeb orbits. -/
theorem IsContactForm.hasClosedReebOrbit_mpullback_iff (ψ : M ≃ₘ⟮I, I'⟯ M')
    {α : SmoothForm I' M' ℝ 1} (hα : α.IsContactForm) :
    (SmoothForm.mpullback ψ ψ.contMDiff α).HasClosedReebOrbit ↔ α.HasClosedReebOrbit := by
  refine ⟨hα.hasClosedReebOrbit_of_mpullback ψ, fun h ↦ ?_⟩
  have hcomp :
      SmoothForm.mpullback ψ.symm ψ.symm.contMDiff (SmoothForm.mpullback ψ ψ.contMDiff α) = α := by
    rw [← LinearMap.comp_apply, ← mpullback_comp]
    exact Subtype.ext <| by
      rw [coe_mpullback, show (ψ : M → M') ∘ ψ.symm = id from funext ψ.apply_symm_apply,
        TauCeti.mpullback_id]
  exact ((ψ.isContactForm_mpullback_iff α).2 hα).hasClosedReebOrbit_of_mpullback ψ.symm
    (hcomp.symm ▸ h)

end PullbackInvariance
end SmoothForm

/-! ### 2. Base Cases (under standard Lean axioms): $S^3$, $\mathbb{T}^3$, and Circle
  Contactizations
-/

namespace SymplecticForm

/-- **Hopf circle Reeb orbit on the unit sphere.** Given a linear symplectic form $\Omega$ on an
$(n+1)$-dimensional inner product space $E$ with compatible complex structure $J$
($J^2 = -\mathrm{id}$, $\Omega(u, Jv) = \langle u, v \rangle$), any unit vector generates a
$\pi$-periodic Hopf circle Reeb orbit of $\Omega.\mathrm{sphereContactForm}\;n$. -/
theorem hasClosedReebOrbit_sphereContactForm_of_compatible
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (Ω : SymplecticForm E) (J : E →ₗ[ℝ] E)
    (hJ2 : ∀ x, J (J x) = -x) (hΩJ : ∀ u v, Ω u (J v) = ⟪u, v⟫_ℝ) :
    (Ω.sphereContactForm n).HasClosedReebOrbit := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos <| by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]; exact Nat.succ_pos n
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let x₀ : E := ‖u‖⁻¹ • u
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have hinner_xJ : ⟪x₀, J x₀⟫_ℝ = 0 := by
    rw [← hΩJ, hJ2]; change Ω.toBilinForm x₀ (-x₀) = 0; rw [map_neg, Ω.isAlt, neg_zero]
  have hJx₀_sq : ⟪J x₀, J x₀⟫_ℝ = 1 := by
    rw [← hΩJ, hJ2]; change Ω.toBilinForm (J x₀) (-x₀) = 1; rw [map_neg]
    change -Ω (J x₀) x₀ = 1
    rw [← Ω.neg_eq, neg_neg, hΩJ, real_inner_self_eq_norm_sq, hx₀, one_pow]
  let γ₀ : ℝ → E := fun t ↦ Real.cos (2 * t) • x₀ + Real.sin (2 * t) • J x₀
  have hmem (t : ℝ) : γ₀ t ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖γ₀ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [γ₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hinner_xJ, real_inner_comm x₀ (J x₀), hJx₀_sq,
        real_inner_self_eq_norm_sq, hx₀, one_pow, mul_one, mul_zero, zero_add]
      nlinarith [Real.cos_sq_add_sin_sq (2 * t)]
    nlinarith [norm_nonneg (γ₀ t)]
  let γ : ℝ → sphere (0 : E) 1 := fun t ↦ ⟨γ₀ t, hmem t⟩
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul
        contDiff_const)).contMDiff.codRestrict_sphere hmem
  have hγ₀_deriv (t : ℝ) : HasDerivAt γ₀ ((2 : ℝ) • J (γ₀ t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hsum : HasDerivAt γ₀ ((-Real.sin (2 * t) * 2) • x₀ + (Real.cos (2 * t) * 2) • J x₀) t :=
      (((Real.hasDerivAt_cos (2 * t)).comp t hlin).smul_const x₀).add
        (((Real.hasDerivAt_sin (2 * t)).comp t hlin).smul_const (J x₀))
    convert hsum using 1
    simp only [γ₀, map_add, map_smul, hJ2, smul_add, smul_smul, smul_neg, neg_mul]; module
  refine ⟨Real.pi, γ, Real.pi_pos, fun t ↦ ?_, fun t ↦ Subtype.ext ?_⟩
  · have hγ_diff := (hγ_smooth t).mdifferentiableAt (by simp)
    have hvel : Manifold.curveVelocity (𝓡 n) γ t = (Ω.sphereContactForm n).reebVectorField (γ t) :=
      injective_mvfderiv_subtypeVal_sphere (n := n) (γ t) <| by
        rw [Ω.mvfderiv_reebVectorField_sphereContactForm hΩJ (γ t)]
        exact (Manifold.hasDerivAt_comp_curve
          ((contMDiff_coe_sphere (m := ∞) (γ t)).mdifferentiableAt (by simp))
          (Manifold.hasMFDerivAt_curveVelocity hγ_diff)).unique (hγ₀_deriv t)
    simpa only [hvel] using Manifold.hasMFDerivAt_curveVelocity hγ_diff
  · change γ₀ (t + Real.pi) = γ₀ t
    have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    simp only [γ₀, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

end SymplecticForm

private def sphereThreeJ : WithLp 2 (ℂ × ℂ) →ₗ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun v := WithLp.toLp 2 (Complex.I * v.ofLp.1, Complex.I * v.ofLp.2)
  map_add' _ _ := (WithLp.equiv 2 (ℂ × ℂ)).injective <| by ext <;> simp [mul_add]
  map_smul' _ _ := (WithLp.equiv 2 (ℂ × ℂ)).injective <| by
    ext <;> simp [Complex.real_smul] <;> ring

private theorem sphereThreeJ_sq (v : WithLp 2 (ℂ × ℂ)) : sphereThreeJ (sphereThreeJ v) = -v :=
  (WithLp.equiv 2 (ℂ × ℂ)).injective <| by ext <;> simp [sphereThreeJ, ← mul_assoc]

private theorem inner_sphereThreeJ_self (v : WithLp 2 (ℂ × ℂ)) : ⟪v, sphereThreeJ v⟫_ℝ = 0 := by
  simp only [WithLp.prod_inner_apply, sphereThreeJ, LinearMap.coe_mk, AddHom.coe_mk, Complex.inner,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private def sphereThreeSymplecticBilin : LinearMap.BilinForm ℝ (WithLp 2 (ℂ × ℂ)) :=
  (innerₗ (WithLp 2 (ℂ × ℂ))).compl₁₂ LinearMap.id (-sphereThreeJ)

private theorem sphereThreeSymplecticBilin_apply (u v : WithLp 2 (ℂ × ℂ)) :
    sphereThreeSymplecticBilin u v = -⟪u, sphereThreeJ v⟫_ℝ := by
  simp [sphereThreeSymplecticBilin]

/-- The standard linear symplectic form on $\mathbb{C}^2$ (carried on `WithLp 2 (ℂ × ℂ)`),
satisfying $\Omega(u, i v) = \langle u, v \rangle_{\mathbb{R}}$. -/
def sphereThreeSymplecticForm : SymplecticForm (WithLp 2 (ℂ × ℂ)) where
  toBilinForm := sphereThreeSymplecticBilin
  isAlt u := by rw [sphereThreeSymplecticBilin_apply, inner_sphereThreeJ_self, neg_zero]
  nondegenerate := by
    have halt : sphereThreeSymplecticBilin.IsAlt := fun u ↦ by
      rw [sphereThreeSymplecticBilin_apply, inner_sphereThreeJ_self, neg_zero]
    refine halt.isRefl.nondegenerate_iff_separatingLeft.2 fun u hu ↦ ?_
    have h := hu (sphereThreeJ u)
    rw [sphereThreeSymplecticBilin_apply, sphereThreeJ_sq, inner_neg_right, neg_neg] at h
    exact inner_self_eq_zero.1 h

section SphereThreeBase

/-- Ambient real dimension witness `finrank ℝ (WithLp 2 (ℂ × ℂ)) = 3 + 1` for $S^3$. -/
local instance instFactFinrankSphereThreeBase :
    Fact (Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) = 3 + 1) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]⟩

/-- **Base case (under standard Lean axioms) 1 ($S^3$).** The standard contact form on the unit
$3$-sphere
$S^3 \subset \mathbb{C}^2$ admits a closed Reeb orbit (the Hopf circle of period $\pi$). -/
theorem hasClosedReebOrbit_sphereThreeContactForm :
    (sphereThreeSymplecticForm.sphereContactForm 3).HasClosedReebOrbit :=
  sphereThreeSymplecticForm.hasClosedReebOrbit_sphereContactForm_of_compatible
    sphereThreeJ sphereThreeJ_sq fun u v ↦ by
      change sphereThreeSymplecticBilin u (sphereThreeJ v) = ⟪u, v⟫_ℝ
      rw [sphereThreeSymplecticBilin_apply, sphereThreeJ_sq, inner_neg_right, neg_neg]

end SphereThreeBase

namespace SmoothForm

private abbrev I3 := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))

private def torusTangentEquiv {p₁ p₂ p₃ : ℝ} [Fact (0 < p₁)] [Fact (0 < p₂)] [Fact (0 < p₃)]
    (p : AddCircle p₁ × AddCircle p₂ × AddCircle p₃) : TangentSpace I3 p ≃L[ℝ] ℝ × ℝ × ℝ :=
  { toFun := id, invFun := id, map_add' _ _ := rfl, map_smul' _ _ := rfl,
    continuous_toFun := continuous_id, continuous_invFun := continuous_id }

section TorusThreeBase

/-- Positivity fact `0 < 2 * π` for the first circle factor of $T^3$. -/
local instance instFactTwoPiPosTorusThreeBase : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Positivity fact `0 < 1` for the remaining circle factors of $T^3$. -/
local instance instFactOnePosTorusThreeBase : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private abbrev T3 := AddCircle (2 * Real.pi) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

private theorem contMDiff_periodicLift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hs : ContDiff ℝ ∞ f) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ hf.lift := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl,
    show hf.lift ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = f from funext hf.lift_coe]
  exact hs.contMDiff

private theorem mvfderiv_periodicLift_fst {f f' : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hs : ContDiff ℝ ∞ f)
    (hf' : Function.Periodic f' (2 * Real.pi)) (hd : ∀ t, HasDerivAt f (f' t) t)
    (p : T3) (v : TangentSpace I3 p) :
    mvfderiv I3 (fun q : T3 ↦ hf.lift q.1) p v = hf'.lift p.1 * (torusTangentEquiv p v).1 := by
  rcases p with ⟨θ, x, y⟩; revert v
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ; intro v
  have hc := (((contMDiff_periodicLift hf hs) (t : AddCircle (2 * Real.pi))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp ((t : AddCircle (2 * Real.pi)), x, y)
    (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ))
      (x := ((t : AddCircle (2 * Real.pi)), x, y)))
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) hf.lift (t : AddCircle (2 * Real.pi)) = mfderiv 𝓘(ℝ) 𝓘(ℝ) f t := by
    rw [← AddCircle.mfderiv_comp_coe,
      show hf.lift ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = f from funext hf.lift_coe]
  let u : TangentSpace 𝓘(ℝ) t := (torusTangentEquiv ((t : AddCircle (2 * Real.pi)), x, y) v).1
  have hval : mvfderiv I3 (fun q : T3 ↦ hf.lift q.1) ((t : AddCircle (2 * Real.pi)), x, y) v =
      mvfderiv 𝓘(ℝ) f t u := by
    change mfderiv I3 𝓘(ℝ) (hf.lift ∘ Prod.fst) _ v = _; rw [hc.mfderiv, mvfderiv, hmf]; rfl
  rw [hval, mvfderiv_eq_fderiv, (hd t).hasFDerivAt.fderiv, hf'.lift_coe]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]
  exact mul_comm ((torusTangentEquiv ((t : AddCircle (2 * Real.pi)), x, y) v).1) (f' t)

private def torusThreeDx : SmoothForm I3 T3 ℝ 1 :=
  SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contMDiff_fst.comp contMDiff_snd)
    (AddCircle.timeForm 1)

private def torusThreeDy : SmoothForm I3 T3 ℝ 1 :=
  SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contMDiff_snd.comp contMDiff_snd)
    (AddCircle.timeForm 1)

private def torusThreeCos : C^∞⟮I3, T3; ℝ⟯ :=
  ⟨Real.cos_periodic.lift ∘ Prod.fst,
    (contMDiff_periodicLift Real.cos_periodic Real.contDiff_cos).comp contMDiff_fst⟩

private def torusThreeSin : C^∞⟮I3, T3; ℝ⟯ :=
  ⟨Real.sin_periodic.lift ∘ Prod.fst,
    (contMDiff_periodicLift Real.sin_periodic Real.contDiff_sin).comp contMDiff_fst⟩

/-- The **standard contact form** $\cos\theta\,dx + \sin\theta\,dy$ on
$(\mathbb{R}/2\pi\mathbb{Z}) \times (\mathbb{R}/\mathbb{Z}) \times (\mathbb{R}/\mathbb{Z})$. -/
def torusThreeContactForm :
    SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
      (AddCircle (2 * Real.pi) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ℝ 1 :=
  funSMulₗ torusThreeCos torusThreeDx + funSMulₗ torusThreeSin torusThreeDy

private theorem circleCos_sq_add_sin_sq (θ : AddCircle (2 * Real.pi)) :
    Real.cos_periodic.lift θ ^ 2 + Real.sin_periodic.lift θ ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Real.cos_periodic.lift_coe, Real.sin_periodic.lift_coe]; exact Real.cos_sq_add_sin_sq t

private theorem torusThreeDx_apply (p : T3) (v : TangentSpace I3 p) :
    torusThreeDx.1 p ![v] = (torusTangentEquiv p v).2.1 := by
  have h := (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := p.2)).comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (x := p))
  rw [torusThreeDx, mpullback_apply, AddCircle.timeForm_apply]
  change (mfderiv I3 𝓘(ℝ) (Prod.fst ∘ Prod.snd) p v : ℝ) = _; rw [h.mfderiv]; rfl

private theorem torusThreeDy_apply (p : T3) (v : TangentSpace I3 p) :
    torusThreeDy.1 p ![v] = (torusTangentEquiv p v).2.2 := by
  have h := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := p.2)).comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (x := p))
  rw [torusThreeDy, mpullback_apply, AddCircle.timeForm_apply]
  change (mfderiv I3 𝓘(ℝ) (Prod.snd ∘ Prod.snd) p v : ℝ) = _; rw [h.mfderiv]; rfl

private theorem torusThreeContactForm_apply_eq (p : T3) (v : TangentSpace I3 p) :
    torusThreeContactForm.1 p ![v] =
      Real.cos_periodic.lift p.1 * (torusTangentEquiv p v).2.1 +
        Real.sin_periodic.lift p.1 * (torusTangentEquiv p v).2.2 := by
  simp only [torusThreeContactForm, add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, torusThreeDx_apply, torusThreeDy_apply]
  rfl

private theorem mextDeriv_torusThreeContactForm_apply (p : T3) (v w : TangentSpace I3 p) :
    mextDeriv torusThreeContactForm.1 p ![v, w] =
      Real.sin_periodic.lift p.1 *
          ((torusTangentEquiv p w).1 * (torusTangentEquiv p v).2.1 -
            (torusTangentEquiv p v).1 * (torusTangentEquiv p w).2.1) +
        Real.cos_periodic.lift p.1 *
          ((torusTangentEquiv p v).1 * (torusTangentEquiv p w).2.2 -
            (torusTangentEquiv p w).1 * (torusTangentEquiv p v).2.2) := by
  have hcl (f : T3 → AddCircle (1 : ℝ)) (hf : ContMDiff I3 𝓘(ℝ) ∞ f) :
      mextDeriv (SmoothForm.mpullback f hf (AddCircle.timeForm 1)).1 p = 0 := by
    have h0 : mextDerivₗ I3 1 (SmoothForm.mpullback f hf (AddCircle.timeForm 1)) = 0 := by
      rw [mextDerivₗ_mpullback,
        (isClosed_iff_mextDerivₗ_eq_zero _).1 (AddCircle.isClosed_timeForm 1), map_zero]
    rw [← mextDerivₗ_apply, h0]; rfl
  have hsum : mextDeriv torusThreeContactForm.1 =
      mextDeriv (funSMulₗ torusThreeCos torusThreeDx).1 +
        mextDeriv (funSMulₗ torusThreeSin torusThreeDy).1 := by
    rw [← mextDerivₗ_apply, torusThreeContactForm, map_add, add_toRoughForm,
      mextDerivₗ_apply, mextDerivₗ_apply]
  have hdcos (u : TangentSpace I3 p) :
      mvfderiv I3 (⇑torusThreeCos) p u =
        -Real.sin_periodic.lift p.1 * (torusTangentEquiv p u).1 := by
    have hneg : Function.Periodic (fun t : ℝ ↦ -Real.sin t) (2 * Real.pi) :=
      fun t ↦ congrArg Neg.neg (Real.sin_periodic t)
    have h := mvfderiv_periodicLift_fst Real.cos_periodic Real.contDiff_cos hneg Real.hasDerivAt_cos
      p u
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.1
    rw [← ht, hneg.lift_coe] at h; rw [← ht, Real.sin_periodic.lift_coe]; exact h
  have hdsin (u : TangentSpace I3 p) :
      mvfderiv I3 (⇑torusThreeSin) p u = Real.cos_periodic.lift p.1 * (torusTangentEquiv p u).1 :=
    mvfderiv_periodicLift_fst Real.sin_periodic Real.contDiff_sin Real.cos_periodic
      Real.hasDerivAt_sin p u
  rw [hsum, Pi.add_apply, ContinuousAlternatingMap.add_apply, coe_funSMulₗ, coe_funSMulₗ,
    mextDeriv_fun_smul_apply ((torusThreeCos.contMDiff p).mdifferentiableAt (by simp))
      (torusThreeDx.mdifferentiableAt p),
    mextDeriv_fun_smul_apply ((torusThreeSin.contMDiff p).mdifferentiableAt (by simp))
      (torusThreeDy.mdifferentiableAt p),
    show mextDeriv torusThreeDx.1 p = 0 from hcl _ (contMDiff_fst.comp contMDiff_snd),
    show mextDeriv torusThreeDy.1 p = 0 from hcl _ (contMDiff_snd.comp contMDiff_snd),
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, mul_zero, add_zero, add_zero,
    torusThreeDx_apply, torusThreeDx_apply, torusThreeDy_apply, torusThreeDy_apply,
    hdcos, hdcos, hdsin, hdsin]
  ring

/-- The standard contact form $\cos\theta\,dx + \sin\theta\,dy$ on $\mathbb{T}^3$ is contact. -/
theorem isContactForm_torusThreeContactForm : torusThreeContactForm.IsContactForm := by
  refine isContactForm_iff.2 fun p ↦ ?_
  set c := Real.cos_periodic.lift p.1; set s := Real.sin_periodic.lift p.1
  have hcs : c ^ 2 + s ^ 2 = 1 := circleCos_sq_add_sin_sq p.1
  refine ⟨⟨(torusTangentEquiv p).symm (0, c, s), ?_⟩, fun v hv hvw ↦ ?_⟩
  · rw [torusThreeContactForm_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
    change c * c + s * s ≠ 0; nlinarith
  · rw [torusThreeContactForm_apply_eq] at hv
    have h1 := hvw ((torusTangentEquiv p).symm (1, 0, 0)) (by
      rw [torusThreeContactForm_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
      change c * 0 + s * 0 = 0; ring)
    have h2 := hvw ((torusTangentEquiv p).symm (0, -s, c)) (by
      rw [torusThreeContactForm_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
      change c * (-s) + s * c = 0; ring)
    rw [mextDeriv_torusThreeContactForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    set u := torusTangentEquiv p v
    change c * u.2.1 + s * u.2.2 = 0 at hv
    change s * (1 * u.2.1 - u.1 * 0) + c * (u.1 * 0 - 1 * u.2.2) = 0 at h1
    change s * (0 * u.2.1 - u.1 * (-s)) + c * (u.1 * c - 0 * u.2.2) = 0 at h2
    have hu1 : u.1 = 0 := by linear_combination h2 - u.1 * hcs
    have hu2 : u.2.1 = 0 := by linear_combination c * hv + s * h1 - u.2.1 * hcs
    have hu3 : u.2.2 = 0 := by linear_combination s * hv - c * h1 - u.2.2 * hcs
    exact (torusTangentEquiv p).injective (by rw [map_zero]; exact Prod.ext hu1 (Prod.ext hu2 hu3))

/-- The Reeb vector field of `torusThreeContactForm` is $(0, \cos\theta, \sin\theta)$. -/
theorem reebVectorField_torusThreeContactForm
    (p : AddCircle (2 * Real.pi) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    torusThreeContactForm.reebVectorField p =
      ((0 : ℝ), Real.cos_periodic.lift p.1, Real.sin_periodic.lift p.1) := by
  change torusThreeContactForm.reebVectorField p =
    (torusTangentEquiv p).symm (0, Real.cos_periodic.lift p.1, Real.sin_periodic.lift p.1)
  refine (isContactForm_torusThreeContactForm.eq_reebVectorField_iff.2 ⟨?_, fun w ↦ ?_⟩).symm
  · rw [torusThreeContactForm_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
    have hcs := circleCos_sq_add_sin_sq p.1
    change Real.cos_periodic.lift p.1 * Real.cos_periodic.lift p.1 +
      Real.sin_periodic.lift p.1 * Real.sin_periodic.lift p.1 = 1; nlinarith
  · rw [mextDeriv_torusThreeContactForm_apply, ContinuousLinearEquiv.apply_symm_apply]
    set u := torusTangentEquiv p w
    change Real.sin_periodic.lift p.1 * (u.1 * Real.cos_periodic.lift p.1 - 0 * u.2.1) +
      Real.cos_periodic.lift p.1 * (0 * u.2.2 - u.1 * Real.sin_periodic.lift p.1) = 0; ring

/-- **Base case (under standard Lean axioms) 2 ($\mathbb{T}^3$).** $\cos\theta\,dx + \sin\theta\,dy$
on $\mathbb{T}^3$
admits the $1$-periodic closed Reeb orbit $t \mapsto ([0], [t], [0])$. -/
theorem hasClosedReebOrbit_torusThreeContactForm : torusThreeContactForm.HasClosedReebOrbit := by
  let γ : ℝ → T3 := fun t ↦ (0, (t : AddCircle (1 : ℝ)), 0)
  refine ⟨1, γ, one_pos, fun t ↦ ?_, fun t ↦ by simp [γ]⟩
  have hprod := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ))
      (c := (0 : AddCircle (2 * Real.pi))) t).prodMk
    ((AddCircle.hasMFDerivAt_coe (1 : ℝ) t).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ)) (c := (0 : AddCircle (1 : ℝ))) t))
  have hreeb : torusThreeContactForm.reebVectorField (γ t) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [reebVectorField_torusThreeContactForm,
      show (γ t).1 = ((0 : ℝ) : AddCircle (2 * Real.pi)) from rfl,
      Real.cos_periodic.lift_coe, Real.sin_periodic.lift_coe, Real.cos_zero, Real.sin_zero]
  refine hprod.congr_mfderiv ?_
  rw [hreeb]
  exact ContinuousLinearMap.ext_ring (Prod.ext (by change (0 : ℝ) = (1 : ℝ) • 0; simp)
    (Prod.ext (by change (1 : ℝ) = (1 : ℝ) • 1; simp) (by change (0 : ℝ) = (1 : ℝ) • 0; simp)))

end TorusThreeBase

/-- **Base case (under standard Lean axioms) 3 (circle contactizations).** For any nonempty exact
symplectic
manifold $(W, -d\theta)$ and $T > 0$, the circle contactization $\mathrm{pr}_2^*(dt_T) -
\mathrm{pr}_1^*(\theta)$ on $W \times (\mathbb{R}/T\mathbb{Z})$ has a $T$-periodic Reeb orbit. -/
theorem hasClosedReebOrbit_circleContactization
    {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [Nonempty W]
    (T : ℝ) [Fact (0 < T)] {θ : SmoothForm I W ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) :
    (θ.circleContactization T).HasClosedReebOrbit := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨T, fun t ↦ (w, (t : AddCircle T)), Fact.out,
    isMIntegralCurve_fiberCurve_reebVectorField T hθ w, periodic_fiberCurve T w⟩

end SmoothForm

/-! ### 3. Sharpness Counterexamples (under standard Lean axioms) -/

/-- **Sharpness (under standard Lean axioms) counterexample 1 (dropping compactness).** The standard
contact form
$dz - x\,dy$ on noncompact $\mathbb{R}^3$ has no closed Reeb orbit, since its Reeb field is
$\partial_z$ and $z$ increases at unit speed along every integral curve. -/
theorem not_hasClosedReebOrbit_standardContactForm : ¬ standardContactForm.HasClosedReebOrbit := by
  rintro ⟨T, γ, hT, hγ, hper⟩
  have hz_deriv (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2.2) 1 t := by
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (γ t) :=
      ((contDiff_snd (n := ∞)).comp contDiff_snd).contMDiff.contMDiffAt.mdifferentiableAt
        (by simp)
    have hcomp := Manifold.hasDerivAt_comp_curve hf (hγ t)
    have hmvf : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (γ t)
        (standardContactForm.reebVectorField (γ t)) = 1 := by
      have hfd : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (γ t) :=
        hasFDerivAt_snd.comp (γ t) hasFDerivAt_snd
      rw [mvfderiv_eq_fderiv, hfd.fderiv, reebVectorField_standardContactForm,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
      exact standardReebField_snd_snd (γ t)
    rwa [hmvf] at hcomp
  have hdiff (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2.2 - s) 0 t := by
    convert (hz_deriv t).sub (hasDerivAt_id' t) using 1; norm_num
  have hconst : (γ T).2.2 - T = (γ 0).2.2 - 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hdiff t).differentiableAt) (fun t ↦ (hdiff t).deriv) T 0
  have hper0 : (γ T).2.2 = (γ 0).2.2 :=
    congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (by simpa only [zero_add] using hper 0)
  linarith

namespace SmoothForm
section TorusThreeIrrational

/-- Positivity fact `0 < 1` for the standard unit $3$-torus $(\mathbb{R}/\mathbb{Z})^3$. -/
local instance instFactOnePosTorusThreeIrrational : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private abbrev T3Std := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The closed nowhere-vanishing $1$-form $\mathrm{pr}_1^*(dt_1)$ on $(\mathbb{R}/\mathbb{Z})^3$. -/
def torusThreeClosedForm :
    SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm (1 : ℝ))

/-- The constant vector field $(1, \sqrt{2}, 0)$ on $(\mathbb{R}/\mathbb{Z})^3$. -/
def torusThreeIrrationalField
    (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) p :=
  ((1 : ℝ), Real.sqrt 2, (0 : ℝ))

private theorem mextDeriv_torusThreeClosedForm_eq_zero : mextDeriv torusThreeClosedForm.1 = 0 := by
  have hcl : mextDerivₗ I3 1 torusThreeClosedForm = 0 := by
    rw [torusThreeClosedForm, mextDerivₗ_mpullback,
      (isClosed_iff_mextDerivₗ_eq_zero _).1 (AddCircle.isClosed_timeForm 1), map_zero]
  rw [← mextDerivₗ_apply, hcl]; rfl

/-- The closed $1$-form $\mathrm{pr}_1^*(dt_1)$ on $\mathbb{T}^3$ is not a contact form. -/
theorem not_isContactForm_torusThreeClosedForm : ¬ torusThreeClosedForm.IsContactForm := by
  intro hcont
  let p₀ : T3Std := (0, 0, 0)
  let v₀ : TangentSpace I3 p₀ := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  have hv₀_ker : torusThreeClosedForm.1 p₀ ![v₀] = 0 := by
    rw [torusThreeClosedForm, mpullback_fst_apply, AddCircle.timeForm_apply]
    simp only [Matrix.cons_val_zero, Manifold.tangentSpaceProdEquiv_apply]; rfl
  have hv₀_zero := (isContactForm_iff.1 hcont p₀).2 v₀ hv₀_ker fun _ _ ↦ by
    rw [mextDeriv_torusThreeClosedForm_eq_zero]; rfl
  exact one_ne_zero (congrArg (fun u ↦ (torusTangentEquiv p₀ u).2.1) hv₀_zero)

/-- The vector field $(1, \sqrt{2}, 0)$ satisfies $\alpha(X) = 1$ for $\mathrm{pr}_1^*(dt_1)$. -/
theorem torusThreeClosedForm_apply_torusThreeIrrationalField
    (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    torusThreeClosedForm.1 p ![torusThreeIrrationalField p] = 1 := by
  rw [torusThreeClosedForm, mpullback_fst_apply, AddCircle.timeForm_apply]
  simp only [Matrix.cons_val_zero, Manifold.tangentSpaceProdEquiv_apply]; rfl

/-- The field $(1, \sqrt{2}, 0)$ satisfies $\iota_X d\alpha = 0$ for $\mathrm{pr}_1^*(dt_1)$. -/
theorem mextDeriv_torusThreeClosedForm_torusThreeIrrationalField
    (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    (v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) p) :
    mextDeriv torusThreeClosedForm.1 p ![torusThreeIrrationalField p, v] = 0 := by
  rw [mextDeriv_torusThreeClosedForm_eq_zero]; rfl

private theorem hasMFDerivAt_sub_addCircle (a b : AddCircle (1 : ℝ)) :
    HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 - q.2) (a, b)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective b
  have hcomp_eq : (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 - q.2) ∘
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ)) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ fun z : ℝ × ℝ ↦ z.1 - z.2 := by ext z; simp
  have hsmooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 - q.2) := by
    rw [← (AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) (1 : ℝ) ∞).contMDiff_comp_iff
      (AddCircle.prodMap_coe_surjective (1 : ℝ) (1 : ℝ)) le_rfl, hcomp_eq]
    exact (AddCircle.contMDiff_coe (1 : ℝ) ∞).comp (contDiff_fst.sub contDiff_snd).contMDiff
  have hdiff := (hsmooth ((r : AddCircle (1 : ℝ)), (s : AddCircle (1 : ℝ)))).mdifferentiableAt
    (by simp)
  have hcd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ)
      ((fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 - q.2) ∘
        Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))) (r, s)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [hcomp_eq]
    exact ((AddCircle.hasMFDerivAt_coe (1 : ℝ) (r - s)).comp (r, s)
      (hasFDerivAt_fst.sub hasFDerivAt_snd).hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.id_comp _)
  have heq := (hdiff.hasMFDerivAt.comp (r, s)
    (AddCircle.hasMFDerivAt_prodMap_coe 1 1 (r, s))).mfderiv.symm.trans hcd.mfderiv
  exact (ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun heq z) ▸ hdiff.hasMFDerivAt

private theorem addCircle_eq_add_of_hasMFDerivAt_const {β : ℝ → AddCircle (1 : ℝ)} {c : ℝ}
    (hβ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) β t ((1 : ℝ →L[ℝ] ℝ).smulRight c)) (t : ℝ) :
    β t = β 0 + ((c * t : ℝ) : AddCircle (1 : ℝ)) := by
  let f : ℝ → AddCircle (1 : ℝ) := fun s ↦ β s - ((c * s : ℝ) : AddCircle (1 : ℝ))
  have hf_deriv (s : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) f s 0 := by
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun u : ℝ ↦ ((c * u : ℝ) : AddCircle (1 : ℝ))) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight c) := by
      rw [show (fun u : ℝ ↦ ((c * u : ℝ) : AddCircle (1 : ℝ))) =
          fun u : ℝ ↦ (0 : AddCircle (1 : ℝ)) + ((c * u : ℝ) : AddCircle (1 : ℝ)) from
        funext fun u ↦ (zero_add _).symm]
      exact AddCircle.hasMFDerivAt_add_coe_comp (p := (1 : ℝ))
        (by simpa using (hasDerivAt_id s).const_mul c) (0 : AddCircle (1 : ℝ))
    refine ((hasMFDerivAt_sub_addCircle (β s) ((c * s : ℝ) : AddCircle (1 : ℝ))).comp s
      ((hβ s).prodMk hlin)).congr_mfderiv ?_
    ext; change (1 : ℝ) • c - (1 : ℝ) • c = 0; exact sub_self _
  have hconst := MDifferentiable.apply_eq_of_mfderiv_eq_zero
    (fun s ↦ (hf_deriv s).mdifferentiableAt) (fun s ↦ (hf_deriv s).mfderiv) t 0
  simp only [f, mul_zero, QuotientAddGroup.mk_zero, sub_zero] at hconst
  exact eq_add_of_sub_eq hconst

/-- **Sharpness (under standard Lean axioms) counterexample 2 (dropping the contact condition).** On
closed oriented
$\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$, the irrational field $X = (1, \sqrt{2}, 0)$ satisfies
both Reeb equations for $\mathrm{pr}_1^*(dt_1)$ yet has no positive-period closed orbit. -/
theorem not_exists_closedOrbit_torusThreeIrrationalField :
    ¬ ∃ (T : ℝ) (γ : ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)),
        0 < T ∧ IsMIntegralCurve γ torusThreeIrrationalField ∧ Function.Periodic γ T := by
  rintro ⟨T, γ, hT, hγ, hper⟩
  have hγ1 : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ (γ s).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) := fun t ↦
    ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (x := γ t)).comp t
      (hγ t)).congr_mfderiv (by ext; simp [torusThreeIrrationalField]; rfl)
  have hγ2 : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ (γ s).2.1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.sqrt 2)) := fun t ↦
    (((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := (γ t).2)).comp (γ t)
      (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (x := γ t))).comp t
      (hγ t)).congr_mfderiv (by ext; simp [torusThreeIrrationalField]; rfl)
  have hper0 : γ T = γ 0 := by simpa only [zero_add] using hper 0
  have hT0 : (T : AddCircle (1 : ℝ)) = 0 := by
    have h := addCircle_eq_add_of_hasMFDerivAt_const hγ1 T
    rw [one_mul, hper0] at h; simpa using congrArg (· - (γ 0).1) h.symm
  have hsT0 : ((Real.sqrt 2 * T : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h := addCircle_eq_add_of_hasMFDerivAt_const hγ2 T
    rw [hper0] at h; simpa using congrArg (· - (γ 0).2.1) h.symm
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hT0 hsT0
  obtain ⟨m, hm⟩ := hT0; obtain ⟨n, hn⟩ := hsT0
  simp only [zsmul_eq_mul, mul_one] at hm hn
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  exact irrational_sqrt_two ⟨(n / m : ℚ), by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, hn, ← hm, mul_div_cancel_right₀ _ hm_ne]⟩

end TorusThreeIrrational
end SmoothForm
end TauCeti
