module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Unitary Convolution Operators, Hilbert–Schmidt Traces, and $\mathrm{GL}_2$ Spectral Isolation

On the spectral side of the Arthur–Selberg trace formula, a test function $\phi \in L^1(G, \mu_G)$
acts in a unitary representation $\rho : G \to \mathrm{U}(\mathcal{H})$ via
$\pi_{\mu_G, \rho}(\phi) = \int_G \phi(g)\,\rho(g)\,\mathrm{d}\mu_G(g)$, intertwining
$\phi^*(g) = \overline{\phi(g^{-1})}$ with the Hilbert-space adjoint and group convolution
$\phi_1 * \phi_2$ with composition, while $\mathrm{tr}(\pi(\phi) \circ \pi(\phi)^\dagger) =
\|\pi(\phi)\|_{\mathrm{HS}}^2$ bounds discrete multiplicities. On $\mathrm{GL}_2(F)$, projective
conjugacy $\gamma \sim_Z \gamma'$ partitions invertible matrices into four invariant classes,
Atkin–Lehner elements $w_\varpi$ normalize the upper Iwahori subgroup $\Gamma_0(\varpi\mathcal{O})$,
and restricted-product pseudo-coefficients with two-place alternating differences isolate similarity
classes and cancel logarithmic-derivative Eisenstein traces.

## Main declarations

- `AutomorphicForm.involutiveTestFun`, `AutomorphicForm.groupTestConvolution`,
  `AutomorphicForm.rightHeckeConvolution`, `AutomorphicForm.IsIntegrableUnitaryTest`,
  `AutomorphicForm.integratedUnitaryCLM`, `AutomorphicForm.norm_integratedUnitaryCLM_le`,
  `AutomorphicForm.integratedUnitaryCLM_involutive_eq_adjoint`,
  `AutomorphicForm.integratedUnitaryCLM_conv_eq_comp`.
- `AutomorphicForm.isHilbertSchmidt_iff_hasSummableDiagonalTrace_comp_adjoint`,
  `AutomorphicForm.operatorTrace_comp_adjoint_eq_sq_hilbertSchmidtNorm`,
  `AutomorphicForm.mul_sq_hilbertSchmidtNorm_le_of_tsum_eq`,
  `AutomorphicForm.multiplicity_le_div_sq_hilbertSchmidtNorm`.
- `AutomorphicForm.IsGL2ProjectivelyConjugate`,
  `AutomorphicForm.gl2ProjectiveConjSetoid`, `AutomorphicForm.GL2ProjectiveClasses`,
  `AutomorphicForm.IsGL2CentralScalar`, `AutomorphicForm.IsGL2ParabolicNoncentral`,
  `AutomorphicForm.IsGL2SplitHyperbolic`, `AutomorphicForm.IsGL2IrreducibleElliptic`,
  `AutomorphicForm.isGL2CentralScalar_or_parabolic_or_hyperbolic_or_elliptic`.
- `AutomorphicForm.gl2IwahoriUpperSubgroup`, `AutomorphicForm.gl2AtkinLehner`,
  `AutomorphicForm.gl2AtkinLehner_sq`, `AutomorphicForm.gl2AtkinLehner_conj_map_apply`,
  `AutomorphicForm.gl2AtkinLehner_conj_mem_map_iwahori`.
- `AutomorphicForm.MatchesSimilarityClass`,
  `AutomorphicForm.finprod_localTrace_eq_ite_matchesSimilarityClass`,
  `AutomorphicForm.alternating_eisenstein_logDeriv_sum_eq_zero`.
-/
@[expose] public section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace MatrixGroups

namespace AutomorphicForm

/-! ### 1. Group Convolution, Involutive Adjoint, and Integrated Unitary Operators -/

section ConvolutionAndInvolution
variable {G : Type*} [Group G]

/-- The involutive test adjoint $\phi^*(g) = \overline{\phi(g^{-1})}$ on a group $G$. -/
noncomputable def involutiveTestFun (φ : G → ℂ) (g : G) : ℂ := conj (φ g⁻¹)

/-- Definitional function equality for `involutiveTestFun`. -/
lemma involutiveTestFun_def (φ : G → ℂ) : involutiveTestFun φ = fun g ↦ conj (φ g⁻¹) := rfl

/-- Pointwise evaluation $\phi^*(g) = \overline{\phi(g^{-1})}$ of `involutiveTestFun`. -/
@[simp, grind =] lemma involutiveTestFun_apply (φ : G → ℂ) (g : G) :
    involutiveTestFun φ g = conj (φ g⁻¹) := rfl

/-- Applying `involutiveTestFun` twice recovers $\phi$: $(\phi^*)^* = \phi$. -/
@[simp, grind =] theorem involutiveTestFun_involutive (φ : G → ℂ) :
    involutiveTestFun (involutiveTestFun φ) = φ := by ext g; simp

/-- The involutive test adjoint of the zero function is zero. -/
@[simp] lemma involutiveTestFun_zero : involutiveTestFun (0 : G → ℂ) = 0 := by ext g; simp

/-- Additivity $(\phi_1 + \phi_2)^* = \phi_1^* + \phi_2^*$ of `involutiveTestFun`. -/
theorem involutiveTestFun_add (φ₁ φ₂ : G → ℂ) :
    involutiveTestFun (φ₁ + φ₂) = involutiveTestFun φ₁ + involutiveTestFun φ₂ := by ext g; simp

/-- Conjugate-linearity $(c \cdot \phi)^* = \overline{c} \cdot \phi^*$ of `involutiveTestFun`. -/
theorem involutiveTestFun_smul (c : ℂ) (φ : G → ℂ) :
    involutiveTestFun (c • φ) = conj c • involutiveTestFun φ := by ext g; simp
end ConvolutionAndInvolution

section MeasurableConvolution
variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Group convolution $(\phi_1 * \phi_2)(g) = \int \phi_1(g y^{-1})\phi_2(y)\,d\mu_G(y)$. -/
noncomputable def groupTestConvolution (μG : Measure G) (φ₁ φ₂ : G → ℂ) (g : G) : ℂ :=
  ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG

/-- Definitional function equality for `groupTestConvolution`. -/
lemma groupTestConvolution_def (μG : Measure G) (φ₁ φ₂ : G → ℂ) :
    groupTestConvolution μG φ₁ φ₂ = fun g ↦ ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG := rfl

/-- Pointwise integral formula for `groupTestConvolution`. -/
@[simp, grind =] lemma groupTestConvolution_apply (μG : Measure G) (φ₁ φ₂ : G → ℂ) (g : G) :
    groupTestConvolution μG φ₁ φ₂ g = ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG := rfl

/-- Left zero absorption $0 * \phi_2 = 0$ for `groupTestConvolution`. -/
@[simp] lemma groupTestConvolution_zero_left (μG : Measure G) (φ₂ : G → ℂ) :
    groupTestConvolution μG 0 φ₂ = 0 := by ext g; simp

/-- Right zero absorption $\phi_1 * 0 = 0$ for `groupTestConvolution`. -/
@[simp] lemma groupTestConvolution_zero_right (μG : Measure G) (φ₁ : G → ℂ) :
    groupTestConvolution μG φ₁ 0 = 0 := by ext g; simp

/-- Right Hecke convolution $(R(f)\varphi)(x) = \int_G \varphi(x y)\,f(y)\,\mathrm{d}\mu_G(y)$. -/
noncomputable def rightHeckeConvolution (μG : Measure G) (f φ : G → ℂ) (x : G) : ℂ :=
  ∫ y, φ (x * y) * f y ∂μG

/-- Definitional function equality for `rightHeckeConvolution`. -/
lemma rightHeckeConvolution_def (μG : Measure G) (f φ : G → ℂ) :
    rightHeckeConvolution μG f φ = fun x ↦ ∫ y, φ (x * y) * f y ∂μG := rfl

/-- Pointwise integral formula for `rightHeckeConvolution`. -/
@[simp, grind =] lemma rightHeckeConvolution_apply (μG : Measure G) (f φ : G → ℂ) (x : G) :
    rightHeckeConvolution μG f φ x = ∫ y, φ (x * y) * f y ∂μG := rfl

/-- Left zero absorption $R(0)\varphi = 0$ for `rightHeckeConvolution`. -/
@[simp] lemma rightHeckeConvolution_zero_left (μG : Measure G) (φ : G → ℂ) :
    rightHeckeConvolution μG 0 φ = 0 := by ext x; simp

/-- Right zero absorption $R(f)0 = 0$ for `rightHeckeConvolution`. -/
@[simp] lemma rightHeckeConvolution_zero_right (μG : Measure G) (f : G → ℂ) :
    rightHeckeConvolution μG f 0 = 0 := by ext x; simp

/-- At $1 \in G$, right Hecke convolution agrees with group convolution at $1$ after inverting $f$
on an inversion-invariant measure space. -/
theorem rightHeckeConvolution_one_eq_groupTestConvolution_one [MeasurableInv G]
    (μG : Measure G) [μG.IsInvInvariant] (f φ : G → ℂ) :
    rightHeckeConvolution μG (fun y ↦ f y⁻¹) φ 1 = groupTestConvolution μG φ f 1 := by
  rw [rightHeckeConvolution_apply, groupTestConvolution_apply]
  simpa only [one_mul, inv_inv] using integral_inv_eq_self (fun y : G ↦ φ y⁻¹ * f y) μG
end MeasurableConvolution

section IntegratedUnitaryOperators
variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Predicate that $\phi : G \to \mathbb{C}$ is $\mu_G$-integrable with Bochner $\mu_G$-integrable
orbit maps $g \mapsto \phi(g) \cdot \rho(g) v$ for all $v \in H$. -/
def IsIntegrableUnitaryTest (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) : Prop :=
  Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG

/-- Definitional equality for `IsIntegrableUnitaryTest`. -/
lemma isIntegrableUnitaryTest_def (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    IsIntegrableUnitaryTest μG ρ φ =
      (Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG) := rfl

/-- Unfolding equivalence for `IsIntegrableUnitaryTest`. -/
@[grind =] lemma isIntegrableUnitaryTest_iff (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (φ : G → ℂ) :
    IsIntegrableUnitaryTest μG ρ φ ↔
      Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG := Iff.rfl

/-- The identically zero test function satisfies `IsIntegrableUnitaryTest`. -/
@[simp] lemma isIntegrableUnitaryTest_zero (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsIntegrableUnitaryTest μG ρ 0 := by simp [isIntegrableUnitaryTest_iff]

/-- Positive witness: on any measurable group $G$ with measurable singletons, the nonzero
constant-$1$ function satisfies `IsIntegrableUnitaryTest` for `Measure.dirac 1`. -/
theorem exists_isIntegrableUnitaryTest [MeasurableSingletonClass G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    ∃ φ : G → ℂ, φ ≠ 0 ∧ IsIntegrableUnitaryTest (Measure.dirac (1 : G)) ρ φ :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 1),
    integrable_dirac (by simp), fun _ ↦ integrable_dirac (by simp)⟩

/-- Negative witness: on any infinite group $G$ with measurable singletons, the constant-$1$
function fails `IsIntegrableUnitaryTest` for `Measure.count`. -/
theorem exists_not_isIntegrableUnitaryTest [Infinite G] [MeasurableSingletonClass G]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    ∃ φ : G → ℂ, ¬ IsIntegrableUnitaryTest (Measure.count : Measure G) ρ φ := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 : Filter.Tendsto (fun _ : G ↦ (1 : ℝ)) Filter.cofinite (nhds 0) := by
    simpa using (integrable_count_iff.mp h.1).tendsto_cofinite_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Concrete positive and negative witnesses on `Multiplicative ℤ` acting on $\mathbb{C}$. -/
theorem exists_isIntegrableUnitaryTest_multiplicative_int :
    let mG : MeasurableSpace (Multiplicative ℤ) := ⊤
    (∃ φ : Multiplicative ℤ → ℂ, φ ≠ 0 ∧ @IsIntegrableUnitaryTest (Multiplicative ℤ) ℂ _ mG _ _
      (@Measure.dirac (Multiplicative ℤ) mG 1) (1 : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) φ) ∧
    (∃ φ : Multiplicative ℤ → ℂ, ¬ @IsIntegrableUnitaryTest (Multiplicative ℤ) ℂ _ mG _ _
      (@Measure.count (Multiplicative ℤ) mG) (1 : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) φ) := by
  let _ : MeasurableSpace (Multiplicative ℤ) := ⊤
  exact ⟨exists_isIntegrableUnitaryTest _, exists_not_isIntegrableUnitaryTest _⟩

/-- Bounded $\mathbb{C}$-linear operator $\int_G \phi(g)\,\rho(g)\,\mathrm{d}\mu_G(g)$ from an
`IsIntegrableUnitaryTest` witness. -/
noncomputable def IsIntegrableUnitaryTest.toCLM {μG : Measure G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)}
    {φ : G → ℂ} (h : IsIntegrableUnitaryTest μG ρ φ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ g, φ g • (ρ g v) ∂μG
      map_add' := fun u v ↦ by simp only [map_add, smul_add]; exact integral_add (h.2 u) (h.2 v)
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        have hpt : (fun g ↦ φ g • c • (ρ g v)) = fun g ↦ c • (φ g • (ρ g v)) := by
          ext g; exact smul_comm (φ g) c (ρ g v)
        rw [hpt, integral_smul] }
    (∫ g, ‖φ g‖ ∂μG) fun v ↦ by
      calc ‖∫ g, φ g • (ρ g v) ∂μG‖
          ≤ ∫ g, ‖φ g • (ρ g v)‖ ∂μG := norm_integral_le_integral_norm _
        _ = ∫ g, ‖φ g‖ * ‖v‖ ∂μG :=
            integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
              dsimp only; rw [norm_smul, LinearIsometryEquiv.norm_map])
        _ = (∫ g, ‖φ g‖ ∂μG) * ‖v‖ := integral_mul_const _ _

/-- Pointwise Bochner-integral evaluation of `IsIntegrableUnitaryTest.toCLM`. -/
@[simp, grind =] lemma IsIntegrableUnitaryTest.toCLM_apply
    {μG : Measure G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {φ : G → ℂ}
    (h : IsIntegrableUnitaryTest μG ρ φ) (v : H) :
    h.toCLM v = ∫ g, φ g • (ρ g v) ∂μG := rfl

/-- The Bochner-integrated unitary operator $\pi_{\mu_G, \rho}(\phi) \in \mathcal{B}(H)$ sending
$v \in H$ to $\int_G \phi(g)\,\rho(g) v\,\mathrm{d}\mu_G(g)$ when $\phi$ satisfies
`IsIntegrableUnitaryTest`, and $0$ otherwise. -/
noncomputable def integratedUnitaryCLM
    (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) : H →L[ℂ] H :=
  by classical exact if h : IsIntegrableUnitaryTest μG ρ φ then h.toCLM else 0

/-- Definitional branch expansion of `integratedUnitaryCLM` for any `Decidable` instance. -/
lemma integratedUnitaryCLM_def (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ)
    [Decidable (IsIntegrableUnitaryTest μG ρ φ)] :
    integratedUnitaryCLM μG ρ φ =
      if h : IsIntegrableUnitaryTest μG ρ φ then h.toCLM else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Integrating the zero test function yields the zero operator. -/
@[simp] lemma integratedUnitaryCLM_zero (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    integratedUnitaryCLM μG ρ 0 = 0 := by
  classical rw [integratedUnitaryCLM_def]; split_ifs with h
  · ext v; simp
  · rfl

/-- Integrating any test function against the zero measure yields the zero operator. -/
@[simp] lemma integratedUnitaryCLM_zero_measure (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    integratedUnitaryCLM (0 : Measure G) ρ φ = 0 := by
  classical rw [integratedUnitaryCLM_def]; split_ifs with h
  · ext v; simp
  · rfl

/-- Pointwise Bochner-integral formula for `integratedUnitaryCLM` on `IsIntegrableUnitaryTest`. -/
theorem integratedUnitaryCLM_apply_of_isIntegrable (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    {φ : G → ℂ} (h : IsIntegrableUnitaryTest μG ρ φ) (v : H) :
    integratedUnitaryCLM μG ρ φ v = ∫ g, φ g • (ρ g v) ∂μG := by
  classical
  have heq : integratedUnitaryCLM μG ρ φ = h.toCLM := by
    rw [integratedUnitaryCLM_def]; exact dite_eq_left h
  rw [heq, IsIntegrableUnitaryTest.toCLM_apply]

/-- Operator-norm bound $\|\pi_{\mu_G, \rho}(\phi)\| \le \int_G \|\phi(g)\|\,\mathrm{d}\mu_G(g)$. -/
theorem norm_integratedUnitaryCLM_le (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    ‖integratedUnitaryCLM μG ρ φ‖ ≤ ∫ g, ‖φ g‖ ∂μG := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun v ↦ ?_
  by_cases h : IsIntegrableUnitaryTest μG ρ φ
  · rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ h v]
    calc ‖∫ g, φ g • (ρ g v) ∂μG‖
        ≤ ∫ g, ‖φ g • (ρ g v)‖ ∂μG := norm_integral_le_integral_norm _
      _ = ∫ g, ‖φ g‖ * ‖v‖ ∂μG :=
          integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
            dsimp only; rw [norm_smul, LinearIsometryEquiv.norm_map])
      _ = (∫ g, ‖φ g‖ ∂μG) * ‖v‖ := integral_mul_const _ _
  · have h0 : integratedUnitaryCLM μG ρ φ = 0 := by
      rw [integratedUnitaryCLM_def]; exact dite_eq_right h
    rw [h0, zero_apply, norm_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg v)
end IntegratedUnitaryOperators

section AdjointAndConvolutionHom
variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Adjoint Intertwining**: when group inversion is measurable and preserves $\mu_G$, and both
$\phi$ and $\phi^*$ satisfy `IsIntegrableUnitaryTest`, $\pi_{\mu_G, \rho}(\phi^*) =
\pi_{\mu_G, \rho}(\phi)^\dagger$. -/
theorem integratedUnitaryCLM_involutive_eq_adjoint [MeasurableInv G]
    (μG : Measure G) [μG.IsInvInvariant] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {φ : G → ℂ}
    (h : IsIntegrableUnitaryTest μG ρ φ)
    (hStar : IsIntegrableUnitaryTest μG ρ (involutiveTestFun φ)) :
    integratedUnitaryCLM μG ρ (involutiveTestFun φ) = (integratedUnitaryCLM μG ρ φ).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro u w
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hStar u,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h w,
    ← integral_inner_left (hStar.2 u) w, ← integral_inner (h.2 w) u]
  have hpt : (fun g ↦ ⟪involutiveTestFun φ g • (ρ g u), w⟫_ℂ) =
      fun g ↦ ⟪u, φ g⁻¹ • (ρ g⁻¹ w)⟫_ℂ := by
    ext g
    rw [inner_smul_left, inner_smul_right, involutiveTestFun_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply, show ρ g⁻¹ w = (ρ g).symm w from
        congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e w) (map_inv ρ g),
      LinearIsometryEquiv.inner_map_eq_flip]
  rw [hpt]; exact integral_inv_eq_self (fun x ↦ ⟪u, φ x • (ρ x w)⟫_ℂ) μG

/-- **Convolution-to-Composition Homomorphism**: on a $\sigma$-finite right-invariant measurable
group $(G, \mu_G)$ with measurable multiplication, $\pi_{\mu_G, \rho}(\phi_1 * \phi_2) =
\pi_{\mu_G, \rho}(\phi_1) \circ \pi_{\mu_G, \rho}(\phi_2)$. -/
theorem integratedUnitaryCLM_conv_eq_comp [MeasurableMul G] (μG : Measure G) [SFinite μG]
    [μG.IsMulRightInvariant] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {φ₁ φ₂ : G → ℂ}
    (h₁ : IsIntegrableUnitaryTest μG ρ φ₁) (h₂ : IsIntegrableUnitaryTest μG ρ φ₂)
    (hconv : IsIntegrableUnitaryTest μG ρ (groupTestConvolution μG φ₁ φ₂))
    (hprod₁ : ∀ u : H,
      Integrable (Function.uncurry fun g y ↦ (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u)) (μG.prod μG))
    (hprod₂ : ∀ u : H,
      Integrable (Function.uncurry fun x y ↦ (φ₁ x * φ₂ y) • (ρ (x * y) u)) (μG.prod μG)) :
    integratedUnitaryCLM μG ρ (groupTestConvolution μG φ₁ φ₂) =
      (integratedUnitaryCLM μG ρ φ₁).comp (integratedUnitaryCLM μG ρ φ₂) := by
  ext u
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hconv u, ContinuousLinearMap.comp_apply,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₁ _,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₂ u]
  have hlhs : (∫ g, groupTestConvolution μG φ₁ φ₂ g • (ρ g u) ∂μG) =
      ∫ g, ∫ y, (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u) ∂μG ∂μG :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only; rw [groupTestConvolution_apply, ← integral_smul_const])
  rw [hlhs, integral_integral_swap (hprod₁ u)]
  have htrans : (∫ y, ∫ g, (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u) ∂μG ∂μG) =
      ∫ y, ∫ x, (φ₁ x * φ₂ y) • (ρ (x * y) u) ∂μG ∂μG :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; simpa only [mul_inv_cancel_right] using
        (integral_mul_right_eq_self (fun g : G ↦ (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u)) (μ := μG) y).symm)
  rw [htrans, ← integral_integral_swap (hprod₂ u)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let L : H →L[ℝ] H := (ρ x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hLx : ρ x (∫ y, φ₂ y • (ρ y u) ∂μG) = ∫ y, ρ x (φ₂ y • (ρ y u)) ∂μG :=
    (L.integral_comp_comm (h₂.2 u)).symm
  rw [hLx, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [map_smul, smul_smul]; congr 1
  exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e u) (map_mul ρ x y)
end AdjointAndConvolutionHom

/-! ### 2. Hilbert–Schmidt Diagonal Traces and Anisotropic Multiplicity Bounds -/

section HilbertSchmidtBounds
variable {H ι I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hilbert–Schmidt Diagonal-Trace Criterion**: on a complete complex Hilbert space $H$,
$T : H \to_L H$ is Hilbert–Schmidt iff $T \circ T^\dagger$ has summable diagonal trace in $b$. -/
theorem isHilbertSchmidt_iff_hasSummableDiagonalTrace_comp_adjoint
    (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    T.IsHilbertSchmidt ↔ (T.comp T.adjoint).HasSummableDiagonalTrace b := by
  refine ⟨fun hT ↦ ?_, fun htr ↦ ?_⟩
  · simpa [ContinuousLinearMap.adjoint_adjoint] using
      hT.adjoint.hasSummableDiagonalTrace_adjoint_comp hT.adjoint b
  · rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at htr
    have htr' : Summable fun i : ι ↦ ((‖T.adjoint (b i)‖ ^ 2 : ℝ) : ℂ) := htr.congr fun i ↦ by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K]; norm_cast
    have hne : T.adjoint.hilbertSchmidtEnergy b ≠ ∞ :=
      (T.adjoint.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr (Complex.summable_ofReal.mp htr')
    exact (ContinuousLinearMap.isHilbertSchmidt_adjoint_iff T).mp
      ((T.adjoint.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr hne)

/-- Diagonal sum $\sum_i \langle b_i, (T \circ T^\dagger) b_i \rangle = \|T\|_{\mathrm{HS}}^2$ for
Hilbert–Schmidt $T$. -/
theorem tsum_inner_comp_adjoint_eq_sq_hilbertSchmidtNorm
    {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι ℂ H) :
    (∑' i : ι, ⟪b i, (T.comp T.adjoint) (b i)⟫_ℂ) = ((T.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
  rw [show T.comp T.adjoint = (ContinuousLinearMap.adjoint T.adjoint).comp T.adjoint by
      rw [ContinuousLinearMap.adjoint_adjoint],
    ContinuousLinearMap.tsum_inner_adjoint_comp_eq_hilbertSchmidtInner hT.adjoint hT.adjoint b,
    ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    ContinuousLinearMap.hilbertSchmidtNorm_adjoint]; norm_cast

/-- **Canonical Operator Trace of $T \circ T^\dagger$**: $\mathrm{tr}(T \circ T^\dagger) =
\|T\|_{\mathrm{HS}}^2$ for Hilbert–Schmidt $T$. -/
theorem operatorTrace_comp_adjoint_eq_sq_hilbertSchmidtNorm
    {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) :
    (T.comp T.adjoint).operatorTrace = ((T.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) :=
  (ContinuousLinearMap.operatorTrace_def _).trans
    (tsum_inner_comp_adjoint_eq_sq_hilbertSchmidtNorm hT _)

/-- **Single-Term Spectral Positivity Bound**: if
$\sum_{\pi \in I} m(\pi)\,\|T_\pi\|_{\mathrm{HS}}^2 = B$ is summable with $m : I \to \mathbb{N}$,
then $m(\pi_0)\,\|T_{\pi_0}\|_{\mathrm{HS}}^2 \le B$. -/
theorem mul_sq_hilbertSchmidtNorm_le_of_tsum_eq
    {m : I → ℕ} {T : I → H →L[ℂ] H} {B : ℝ}
    (hsum : Summable fun π : I ↦ (m π : ℝ) * (T π).hilbertSchmidtNorm ^ 2)
    (hB : (∑' π : I, (m π : ℝ) * (T π).hilbertSchmidtNorm ^ 2) = B) (π₀ : I) :
    (m π₀ : ℝ) * (T π₀).hilbertSchmidtNorm ^ 2 ≤ B := by
  rw [← hB]; exact hsum.le_tsum π₀ fun π _ ↦ by positivity

/-- **Anisotropic Hilbert–Schmidt Multiplicity Bound**: if
$\sum_{\pi \in I} m(\pi)\,\|T_\pi\|_{\mathrm{HS}}^2 = B$ is summable and
$\|T_{\pi_0}\|_{\mathrm{HS}} > 0$, then $m(\pi_0) \le B / \|T_{\pi_0}\|_{\mathrm{HS}}^2$. -/
theorem multiplicity_le_div_sq_hilbertSchmidtNorm
    {m : I → ℕ} {T : I → H →L[ℂ] H} {B : ℝ}
    (hsum : Summable fun π : I ↦ (m π : ℝ) * (T π).hilbertSchmidtNorm ^ 2)
    (hB : (∑' π : I, (m π : ℝ) * (T π).hilbertSchmidtNorm ^ 2) = B)
    {π₀ : I} (hpos : 0 < (T π₀).hilbertSchmidtNorm) :
    (m π₀ : ℝ) ≤ B / (T π₀).hilbertSchmidtNorm ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hpos)]; exact mul_sq_hilbertSchmidtNorm_le_of_tsum_eq hsum hB π₀
end HilbertSchmidtBounds

/-! ### 3. Projective Conjugacy and Four-Fold Classification on $\mathrm{GL}_2(F)$ -/

section GL2ScalarAndSetoid

/-- Projective conjugacy $\gamma \sim_Z \gamma'$ on $\mathrm{GL}_2(F)$: $\mathrm{diag}(z, z)\,\gamma
= g^{-1}\gamma' g$ for some $z \in F^\times$ and $g \in \mathrm{GL}_2(F)$. -/
def IsGL2ProjectivelyConjugate {F : Type*} [CommRing F] (γ γ' : GL (Fin 2) F) : Prop :=
  ∃ (z : Fˣ) (g : GL (Fin 2) F), Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ = g⁻¹ * γ' * g

/-- Definitional equality for `IsGL2ProjectivelyConjugate`. -/
lemma isGL2ProjectivelyConjugate_def {F : Type*} [CommRing F] (γ γ' : GL (Fin 2) F) :
    IsGL2ProjectivelyConjugate γ γ' = ∃ (z : Fˣ) (g : GL (Fin 2) F),
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ = g⁻¹ * γ' * g := rfl

/-- Unfolding equivalence for `IsGL2ProjectivelyConjugate`. -/
@[simp, grind =] lemma isGL2ProjectivelyConjugate_iff {F : Type*} [CommRing F]
    (γ γ' : GL (Fin 2) F) :
    IsGL2ProjectivelyConjugate γ γ' ↔ ∃ (z : Fˣ) (g : GL (Fin 2) F),
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ = g⁻¹ * γ' * g := Iff.rfl

/-- Reflexivity of projective conjugacy on $\mathrm{GL}_2(F)$. -/
theorem IsGL2ProjectivelyConjugate.refl {F : Type*} [CommRing F] (γ : GL (Fin 2) F) :
    IsGL2ProjectivelyConjugate γ γ := ⟨1, 1, by simp⟩

/-- Symmetry of projective conjugacy on $\mathrm{GL}_2(F)$. -/
theorem IsGL2ProjectivelyConjugate.symm {F : Type*} [CommRing F] {γ γ' : GL (Fin 2) F}
    (h : IsGL2ProjectivelyConjugate γ γ') : IsGL2ProjectivelyConjugate γ' γ := by
  rcases h with ⟨z, g, hzg⟩; refine ⟨z⁻¹, g⁻¹, ?_⟩
  rw [show γ' = g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ) * g⁻¹ by rw [hzg]; group]
  calc Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹ *
          (g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ) * g⁻¹)
      = g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ)) * g⁻¹ := by
          simp only [← mul_assoc]; rw [Matrix.GeneralLinearGroup.scalar_commute z⁻¹ g]
    _ = (g⁻¹)⁻¹ * γ * g⁻¹ := by
          rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹), ← map_mul,
            inv_mul_cancel, map_one, one_mul, inv_inv]

/-- Transitivity of projective conjugacy on $\mathrm{GL}_2(F)$. -/
theorem IsGL2ProjectivelyConjugate.trans {F : Type*} [CommRing F] {γ₁ γ₂ γ₃ : GL (Fin 2) F}
    (h₁₂ : IsGL2ProjectivelyConjugate γ₁ γ₂) (h₂₃ : IsGL2ProjectivelyConjugate γ₂ γ₃) :
    IsGL2ProjectivelyConjugate γ₁ γ₃ := by
  rcases h₁₂ with ⟨z₁, g₁, h1⟩; rcases h₂₃ with ⟨z₂, g₂, h2⟩
  refine ⟨z₂ * z₁, g₂ * g₁, ?_⟩; rw [map_mul, mul_assoc, h1]
  calc Matrix.GeneralLinearGroup.scalar (Fin 2) z₂ * (g₁⁻¹ * γ₂ * g₁)
      = g₁⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂ * γ₂) * g₁ := by
          simp only [← mul_assoc]; rw [Matrix.GeneralLinearGroup.scalar_commute z₂ g₁⁻¹]
    _ = (g₂ * g₁)⁻¹ * γ₃ * (g₂ * g₁) := by rw [h2]; group

/-- Projective conjugacy `Setoid` on $\mathrm{GL}_2(F)$. -/
def gl2ProjectiveConjSetoid (F : Type*) [CommRing F] : Setoid (GL (Fin 2) F) where
  r := IsGL2ProjectivelyConjugate
  iseqv := ⟨IsGL2ProjectivelyConjugate.refl, IsGL2ProjectivelyConjugate.symm,
    IsGL2ProjectivelyConjugate.trans⟩

/-- Definitional relation equality for `gl2ProjectiveConjSetoid`. -/
lemma gl2ProjectiveConjSetoid_def (F : Type*) [CommRing F] :
    (gl2ProjectiveConjSetoid F).r = IsGL2ProjectivelyConjugate := rfl

/-- Relation characterization for `gl2ProjectiveConjSetoid`. -/
@[simp, grind =] lemma gl2ProjectiveConjSetoid_r {F : Type*} [CommRing F] (γ γ' : GL (Fin 2) F) :
    (gl2ProjectiveConjSetoid F).r γ γ' ↔ IsGL2ProjectivelyConjugate γ γ' := Iff.rfl

/-- Quotient type of projective conjugacy classes in $\mathrm{GL}_2(F)$. -/
abbrev GL2ProjectiveClasses (F : Type*) [CommRing F] : Type _ :=
  Quotient (gl2ProjectiveConjSetoid F)

/-- Projection equivalence in `GL2ProjectiveClasses`. -/
@[simp, grind =] theorem mk_gl2ProjectiveClasses_eq_iff {F : Type*} [CommRing F]
    (γ γ' : GL (Fin 2) F) :
    (Quotient.mk (gl2ProjectiveConjSetoid F) γ : GL2ProjectiveClasses F) =
      Quotient.mk (gl2ProjectiveConjSetoid F) γ' ↔ IsGL2ProjectivelyConjugate γ γ' :=
  Quotient.eq
end GL2ScalarAndSetoid

section GL2ProjectiveCommRing
variable {F : Type*} [CommRing F]

/-- Predicate that $\gamma \in \mathrm{GL}_2(F)$ is a central scalar $\mathrm{diag}(z, z)$. -/
def IsGL2CentralScalar (γ : GL (Fin 2) F) : Prop :=
  ∃ z : Fˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) z

/-- Definitional equality for `IsGL2CentralScalar`. -/
lemma isGL2CentralScalar_def (γ : GL (Fin 2) F) :
    IsGL2CentralScalar γ = ∃ z : Fˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) z := rfl

/-- Unfolding equivalence for `IsGL2CentralScalar`. -/
@[simp, grind =] lemma isGL2CentralScalar_iff (γ : GL (Fin 2) F) :
    IsGL2CentralScalar γ ↔ ∃ z : Fˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) z := Iff.rfl

/-- Predicate that $\gamma \in \mathrm{GL}_2(F)$ is non-central parabolic: not central scalar, with
$\mathrm{tr}(\gamma) = 2\alpha$ and $\det(\gamma) = \alpha^2$ in $F$. -/
def IsGL2ParabolicNoncentral (γ : GL (Fin 2) F) : Prop :=
  ¬ IsGL2CentralScalar γ ∧ ∃ α : F, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = 2 * α ∧
    Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α ^ 2

/-- Definitional equality for `IsGL2ParabolicNoncentral`. -/
lemma isGL2ParabolicNoncentral_def (γ : GL (Fin 2) F) :
    IsGL2ParabolicNoncentral γ = (¬ IsGL2CentralScalar γ ∧
      ∃ α : F, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = 2 * α ∧
        Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α ^ 2) := rfl

/-- Unfolding equivalence for `IsGL2ParabolicNoncentral`. -/
@[simp, grind =] lemma isGL2ParabolicNoncentral_iff (γ : GL (Fin 2) F) :
    IsGL2ParabolicNoncentral γ ↔ ¬ IsGL2CentralScalar γ ∧
      ∃ α : F, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = 2 * α ∧
        Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α ^ 2 := Iff.rfl

/-- Predicate that $\gamma \in \mathrm{GL}_2(F)$ is split hyperbolic: $\mathrm{tr}(\gamma) =
\alpha + \beta$ and $\det(\gamma) = \alpha\beta$ for distinct $\alpha \ne \beta$ in $F$. -/
def IsGL2SplitHyperbolic (γ : GL (Fin 2) F) : Prop :=
  ∃ α β : F, α ≠ β ∧ Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = α + β ∧
    Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α * β

/-- Definitional equality for `IsGL2SplitHyperbolic`. -/
lemma isGL2SplitHyperbolic_def (γ : GL (Fin 2) F) :
    IsGL2SplitHyperbolic γ = ∃ α β : F, α ≠ β ∧
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = α + β ∧
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α * β := rfl

/-- Unfolding equivalence for `IsGL2SplitHyperbolic`. -/
@[simp, grind =] lemma isGL2SplitHyperbolic_iff (γ : GL (Fin 2) F) :
    IsGL2SplitHyperbolic γ ↔ ∃ α β : F, α ≠ β ∧
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = α + β ∧
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α * β := Iff.rfl

/-- Predicate that $\gamma \in \mathrm{GL}_2(F)$ is irreducible elliptic over $F$:
$x^2 - \mathrm{tr}(\gamma)x + \det(\gamma) \ne 0$ for all $x \in F$. -/
def IsGL2IrreducibleElliptic (γ : GL (Fin 2) F) : Prop :=
  ∀ x : F, x ^ 2 - Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * x +
    Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) ≠ 0

/-- Definitional equality for `IsGL2IrreducibleElliptic`. -/
lemma isGL2IrreducibleElliptic_def (γ : GL (Fin 2) F) :
    IsGL2IrreducibleElliptic γ = ∀ x : F, x ^ 2 - Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * x +
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) ≠ 0 := rfl

/-- Unfolding equivalence for `IsGL2IrreducibleElliptic`. -/
@[simp, grind =] lemma isGL2IrreducibleElliptic_iff (γ : GL (Fin 2) F) :
    IsGL2IrreducibleElliptic γ ↔ ∀ x : F, x ^ 2 - Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * x +
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) ≠ 0 := Iff.rfl

private lemma trace_and_det_proj_conj {γ γ' : GL (Fin 2) F} {z : Fˣ} {g : GL (Fin 2) F}
    (h : Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ = g⁻¹ * γ' * g) :
    Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F) =
      (z : F) * Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) ∧
    Matrix.det (γ' : Matrix (Fin 2) (Fin 2) F) =
      (z : F) ^ 2 * Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) := by
  have hγ' : γ' = g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * γ) * g⁻¹ := by rw [h]; group
  have hmat : (γ' : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F) * ((z : F) • (γ : Matrix (Fin 2) (Fin 2) F)) *
        (g⁻¹ : GL (Fin 2) F).val := by
    simpa only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_mul, Matrix.smul_eq_diagonal_mul] using congrArg Units.val hγ'
  refine ⟨by rw [hmat, Matrix.trace_mul_cycle, Units.inv_mul_of_eq rfl, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul], ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
  have hg : (g : Matrix (Fin 2) (Fin 2) F).det *
      ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  linear_combination (z : F) ^ 2 * (γ : Matrix (Fin 2) (Fin 2) F).det * hg

/-- Invariance of `IsGL2CentralScalar` under projective conjugacy. -/
theorem IsGL2CentralScalar.of_projectivelyConjugate {γ γ' : GL (Fin 2) F}
    (h : IsGL2ProjectivelyConjugate γ γ') (hγ : IsGL2CentralScalar γ) : IsGL2CentralScalar γ' := by
  rcases h with ⟨z, g, hzg⟩; rcases hγ with ⟨w, rfl⟩; refine ⟨z * w, ?_⟩
  have h1 : γ' = g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w) * g⁻¹ := by rw [hzg]; group
  rw [h1, ← map_mul, ← Matrix.GeneralLinearGroup.scalar_commute (z * w) g]; group

/-- Invariance of `IsGL2ParabolicNoncentral` under projective conjugacy. -/
theorem IsGL2ParabolicNoncentral.of_projectivelyConjugate {γ γ' : GL (Fin 2) F}
    (h : IsGL2ProjectivelyConjugate γ γ') (hγ : IsGL2ParabolicNoncentral γ) :
    IsGL2ParabolicNoncentral γ' := by
  rcases hγ with ⟨hnot, α, htr, hdet⟩
  refine ⟨fun hsc ↦ hnot (hsc.of_projectivelyConjugate h.symm), ?_⟩
  rcases h with ⟨z, g, hzg⟩; rcases trace_and_det_proj_conj hzg with ⟨htr', hdet'⟩
  exact ⟨(z : F) * α, by rw [htr', htr]; ring, by rw [hdet', hdet]; ring⟩

/-- Invariance of `IsGL2SplitHyperbolic` under projective conjugacy. -/
theorem IsGL2SplitHyperbolic.of_projectivelyConjugate {γ γ' : GL (Fin 2) F}
    (h : IsGL2ProjectivelyConjugate γ γ') (hγ : IsGL2SplitHyperbolic γ) :
    IsGL2SplitHyperbolic γ' := by
  rcases h with ⟨z, g, hzg⟩; rcases hγ with ⟨α, β, hne, htr, hdet⟩
  rcases trace_and_det_proj_conj hzg with ⟨htr', hdet'⟩
  exact ⟨(z : F) * α, (z : F) * β, fun heq ↦ hne (z.mul_right_inj.mp heq),
    by rw [htr', htr]; ring, by rw [hdet', hdet]; ring⟩

/-- Invariance of `IsGL2IrreducibleElliptic` under projective conjugacy. -/
theorem IsGL2IrreducibleElliptic.of_projectivelyConjugate {γ γ' : GL (Fin 2) F}
    (h : IsGL2ProjectivelyConjugate γ γ') (hγ : IsGL2IrreducibleElliptic γ) :
    IsGL2IrreducibleElliptic γ' := by
  rcases h with ⟨z, g, hzg⟩; rcases trace_and_det_proj_conj hzg with ⟨htr', hdet'⟩
  intro x hx; apply hγ ((↑z⁻¹ : F) * x)
  have hz : (↑z⁻¹ : F) * (z : F) = 1 := z.inv_mul
  have ht1 : (↑z⁻¹ : F) ^ 2 * ((z : F) * Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * x) =
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * ((↑z⁻¹ : F) * x) := by
    linear_combination (↑z⁻¹ : F) * Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * x * hz
  have hd1 : (↑z⁻¹ : F) ^ 2 * ((z : F) ^ 2 * Matrix.det (γ : Matrix (Fin 2) (Fin 2) F)) =
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) := by
    linear_combination ((↑z⁻¹ : F) * (z : F) + 1) * Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) * hz
  have hscale : ((↑z⁻¹ : F) * x) ^ 2 -
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) * ((↑z⁻¹ : F) * x) +
      Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) =
      (↑z⁻¹ : F) ^ 2 * (x ^ 2 - Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F) * x +
        Matrix.det (γ' : Matrix (Fin 2) (Fin 2) F)) := by
    rw [htr', hdet']; linear_combination ht1 - hd1
  rw [hscale, hx, mul_zero]

private lemma trace_and_det_gl2Scalar (z : Fˣ) :
    Matrix.trace (Matrix.GeneralLinearGroup.scalar (Fin 2) z : Matrix (Fin 2) (Fin 2) F) =
      2 * (z : F) ∧
      Matrix.det (Matrix.GeneralLinearGroup.scalar (Fin 2) z : Matrix (Fin 2) (Fin 2) F) =
        (z : F) ^ 2 :=
  ⟨by rw [Matrix.trace_fin_two]; change (z : F) + (z : F) = 2 * (z : F); ring,
    by rw [Matrix.det_fin_two]; change (z : F) * (z : F) - 0 * 0 = (z : F) ^ 2; ring⟩

/-- Disjointness of central scalar and non-central parabolic classes in $\mathrm{GL}_2(F)$. -/
theorem disjoint_isGL2CentralScalar_isGL2ParabolicNoncentral :
    Disjoint {γ : GL (Fin 2) F | IsGL2CentralScalar γ}
      {γ : GL (Fin 2) F | IsGL2ParabolicNoncentral γ} :=
  Set.disjoint_left.mpr fun _ hsc hpar ↦ hpar.1 hsc

/-- Disjointness of central scalar and irreducible elliptic classes in $\mathrm{GL}_2(F)$. -/
theorem disjoint_isGL2CentralScalar_isGL2IrreducibleElliptic :
    Disjoint {γ : GL (Fin 2) F | IsGL2CentralScalar γ}
      {γ : GL (Fin 2) F | IsGL2IrreducibleElliptic γ} := by
  refine Set.disjoint_left.mpr fun γ hsc hell ↦ ?_
  rcases hsc with ⟨z, rfl⟩; rcases trace_and_det_gl2Scalar z with ⟨htr0, hdet0⟩
  exact hell (z : F) (by rw [htr0, hdet0]; ring)

/-- Disjointness of non-central parabolic and irreducible elliptic classes in $\mathrm{GL}_2(F)$. -/
theorem disjoint_isGL2ParabolicNoncentral_isGL2IrreducibleElliptic :
    Disjoint {γ : GL (Fin 2) F | IsGL2ParabolicNoncentral γ}
      {γ : GL (Fin 2) F | IsGL2IrreducibleElliptic γ} :=
  Set.disjoint_left.mpr fun _ ⟨_, α, htr, hdet⟩ hell ↦ hell α (by rw [htr, hdet]; ring)

/-- Disjointness of split hyperbolic and irreducible elliptic classes in $\mathrm{GL}_2(F)$. -/
theorem disjoint_isGL2SplitHyperbolic_isGL2IrreducibleElliptic :
    Disjoint {γ : GL (Fin 2) F | IsGL2SplitHyperbolic γ}
      {γ : GL (Fin 2) F | IsGL2IrreducibleElliptic γ} :=
  Set.disjoint_left.mpr fun _ ⟨α, _, _, htr, hdet⟩ hell ↦ hell α (by rw [htr, hdet]; ring)
end GL2ProjectiveCommRing

section GL2ProjectiveDomainAndField
private lemma eq_of_repeated_charPoly_roots {F : Type*} [CommRing F] [IsDomain F] {t d α β c : F}
    (htr : t = 2 * c) (hdet : d = c ^ 2)
    (hα : α ^ 2 - t * α + d = 0) (hβ : β ^ 2 - t * β + d = 0) : α = β := by
  have hcα : (α - c) * (α - c) = 0 := by rw [htr, hdet] at hα; linear_combination hα
  have hcβ : (β - c) * (β - c) = 0 := by rw [htr, hdet] at hβ; linear_combination hβ
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp hcα)).trans
    (sub_eq_zero.mp (mul_self_eq_zero.mp hcβ)).symm

/-- Disjointness of central scalar and split hyperbolic classes in $\mathrm{GL}_2(F)$ over a
domain. -/
theorem disjoint_isGL2CentralScalar_isGL2SplitHyperbolic {F : Type*} [CommRing F] [IsDomain F] :
    Disjoint {γ : GL (Fin 2) F | IsGL2CentralScalar γ}
      {γ : GL (Fin 2) F | IsGL2SplitHyperbolic γ} := by
  refine Set.disjoint_left.mpr fun γ ⟨z, hγ⟩ ⟨α, β, hne, htr, hdet⟩ ↦ ?_
  subst hγ; rcases trace_and_det_gl2Scalar z with ⟨htr0, hdet0⟩
  exact hne (eq_of_repeated_charPoly_roots htr0 hdet0
    (by rw [htr, hdet]; ring) (by rw [htr, hdet]; ring))

/-- Disjointness of non-central parabolic and split hyperbolic classes in $\mathrm{GL}_2(F)$. -/
theorem disjoint_isGL2ParabolicNoncentral_isGL2SplitHyperbolic {F : Type*} [CommRing F]
    [IsDomain F] :
    Disjoint {γ : GL (Fin 2) F | IsGL2ParabolicNoncentral γ}
      {γ : GL (Fin 2) F | IsGL2SplitHyperbolic γ} :=
  Set.disjoint_left.mpr fun _ ⟨_, c, htr0, hdet0⟩ ⟨_, _, hne, htr, hdet⟩ ↦
    hne (eq_of_repeated_charPoly_roots htr0 hdet0
      (by rw [htr, hdet]; ring) (by rw [htr, hdet]; ring))

/-- **Four-Fold Projective Partition of $\mathrm{GL}_2(F)$**: over any field $F$ (in arbitrary
characteristic), every invertible matrix $\gamma \in \mathrm{GL}_2(F)$ is central scalar,
non-central parabolic, split hyperbolic, or irreducible elliptic. -/
theorem isGL2CentralScalar_or_parabolic_or_hyperbolic_or_elliptic {F : Type*} [Field F]
    (γ : GL (Fin 2) F) :
    IsGL2CentralScalar γ ∨ IsGL2ParabolicNoncentral γ ∨
      IsGL2SplitHyperbolic γ ∨ IsGL2IrreducibleElliptic γ := by
  by_cases hell : IsGL2IrreducibleElliptic γ
  · exact Or.inr (Or.inr (Or.inr hell))
  · rw [isGL2IrreducibleElliptic_iff] at hell; push Not at hell
    rcases hell with ⟨α, hα⟩
    let β : F := Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) - α
    have htr : Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = α + β := by simp [β]
    have hdet : Matrix.det (γ : Matrix (Fin 2) (Fin 2) F) = α * β := by
      have h1 : α * β = α * Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) - α ^ 2 := by simp [β]; ring
      linear_combination h1 + hα
    by_cases hab : α = β
    · by_cases hsc : IsGL2CentralScalar γ
      · exact Or.inl hsc
      · exact Or.inr (Or.inl ⟨hsc, α, by rw [htr, ← hab]; ring, by rw [hdet, ← hab]; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨α, β, hab, htr, hdet⟩))

private lemma mkGL2CommRing_check {R : Type*} [CommRing R] {a b c d a' b' c' d' : R}
    (h1 : a * a' + b * c' = 1) (h2 : a * b' + b * d' = 0)
    (h3 : c * a' + d * c' = 0) (h4 : c * b' + d * d' = 1) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![a', b'], ![c', d']] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

/-- Unipotent shear matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Q})$. -/
def gl2ShearRat : GL (Fin 2) ℚ :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
    by exact mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring),
    by exact mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring)⟩

/-- Underlying $2 \times 2$ rational matrix of `gl2ShearRat`. -/
@[simp, grind =] lemma coe_gl2ShearRat :
    (gl2ShearRat : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![![1, 1], ![0, 1]] := rfl

private def gl2SplitDiagRat : GL (Fin 2) ℚ :=
  ⟨Matrix.of ![![2, 0], ![0, 1]], Matrix.of ![![2⁻¹, 0], ![0, 1]],
    mkGL2CommRing_check (by norm_num) (by ring) (by ring) (by ring),
    mkGL2CommRing_check (by norm_num) (by ring) (by ring) (by ring)⟩

private def gl2RotRat : GL (Fin 2) ℚ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], Matrix.of ![![0, 1], ![-1, 0]],
    mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring),
    mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring)⟩

private lemma isGL2CentralScalar_one_rat : IsGL2CentralScalar (1 : GL (Fin 2) ℚ) :=
  ⟨1, (map_one _).symm⟩

private lemma isGL2ParabolicNoncentral_shear_rat : IsGL2ParabolicNoncentral gl2ShearRat := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, 1,
    by rw [Matrix.trace_fin_two]; change (1 : ℚ) + 1 = 2 * 1; ring,
    by rw [Matrix.det_fin_two]; change (1 : ℚ) * 1 - 1 * 0 = 1 ^ 2; ring⟩
  have h01 : (gl2ShearRat : Matrix (Fin 2) (Fin 2) ℚ) 0 1 =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z : Matrix (Fin 2) (Fin 2) ℚ) 0 1 := by rw [hz]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
  simp [gl2ShearRat] at h01

private lemma isGL2SplitHyperbolic_splitDiag_rat : IsGL2SplitHyperbolic gl2SplitDiagRat :=
  ⟨2, 1, by norm_num,
    by rw [Matrix.trace_fin_two]; change (2 : ℚ) + 1 = 2 + 1; rfl,
    by rw [Matrix.det_fin_two]; change (2 : ℚ) * 1 - 0 * 0 = 2 * 1; ring⟩

private lemma isGL2IrreducibleElliptic_rot_rat : IsGL2IrreducibleElliptic gl2RotRat := by
  intro x hx
  have htr : Matrix.trace (gl2RotRat : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
    rw [Matrix.trace_fin_two]; change (0 : ℚ) + 0 = 0; ring
  have hdet : Matrix.det (gl2RotRat : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    rw [Matrix.det_fin_two]; change (0 : ℚ) * 0 - (-1) * 1 = 1; ring
  rw [htr, hdet] at hx; linarith [sq_nonneg x]

/-- Concrete negative witness over $\mathbb{Q}$: $1$ and `gl2ShearRat` are not projectively
conjugate in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem not_isGL2ProjectivelyConjugate_one_shearRat :
    ¬ IsGL2ProjectivelyConjugate (1 : GL (Fin 2) ℚ) gl2ShearRat :=
  fun h ↦ isGL2ParabolicNoncentral_shear_rat.1
    (isGL2CentralScalar_one_rat.of_projectivelyConjugate h)

/-- Concrete existential negative witness over $\mathbb{Q}$ for `IsGL2ProjectivelyConjugate`,
establishing that `GL2ProjectiveClasses ℚ` is nontrivial. -/
theorem exists_not_isGL2ProjectivelyConjugate_rat :
    ∃ γ γ' : GL (Fin 2) ℚ, ¬ IsGL2ProjectivelyConjugate γ γ' :=
  ⟨1, gl2ShearRat, not_isGL2ProjectivelyConjugate_one_shearRat⟩

/-- Concrete witness over $\mathbb{Q}$ for `IsGL2CentralScalar`. -/
theorem exists_isGL2CentralScalar_rat : ∃ γ : GL (Fin 2) ℚ, IsGL2CentralScalar γ :=
  ⟨1, isGL2CentralScalar_one_rat⟩

/-- Concrete negative witness over $\mathbb{Q}$ for `IsGL2CentralScalar`. -/
theorem exists_not_isGL2CentralScalar_rat : ∃ γ : GL (Fin 2) ℚ, ¬ IsGL2CentralScalar γ :=
  ⟨gl2ShearRat, isGL2ParabolicNoncentral_shear_rat.1⟩

/-- Concrete witness over $\mathbb{Q}$ for `IsGL2ParabolicNoncentral`. -/
theorem exists_isGL2ParabolicNoncentral_rat : ∃ γ : GL (Fin 2) ℚ, IsGL2ParabolicNoncentral γ :=
  ⟨gl2ShearRat, isGL2ParabolicNoncentral_shear_rat⟩

/-- Concrete negative witness over $\mathbb{Q}$ for `IsGL2ParabolicNoncentral`. -/
theorem exists_not_isGL2ParabolicNoncentral_rat :
    ∃ γ : GL (Fin 2) ℚ, ¬ IsGL2ParabolicNoncentral γ := ⟨1, fun h ↦ h.1 isGL2CentralScalar_one_rat⟩

/-- Concrete witness over $\mathbb{Q}$ for `IsGL2SplitHyperbolic`. -/
theorem exists_isGL2SplitHyperbolic_rat : ∃ γ : GL (Fin 2) ℚ, IsGL2SplitHyperbolic γ :=
  ⟨gl2SplitDiagRat, isGL2SplitHyperbolic_splitDiag_rat⟩

/-- Concrete negative witness over $\mathbb{Q}$ for `IsGL2SplitHyperbolic`. -/
theorem exists_not_isGL2SplitHyperbolic_rat : ∃ γ : GL (Fin 2) ℚ, ¬ IsGL2SplitHyperbolic γ :=
  ⟨1, Set.disjoint_left.mp disjoint_isGL2CentralScalar_isGL2SplitHyperbolic
    isGL2CentralScalar_one_rat⟩

/-- Concrete witness over $\mathbb{Q}$ for `IsGL2IrreducibleElliptic`. -/
theorem exists_isGL2IrreducibleElliptic_rat : ∃ γ : GL (Fin 2) ℚ, IsGL2IrreducibleElliptic γ :=
  ⟨gl2RotRat, isGL2IrreducibleElliptic_rot_rat⟩

/-- Concrete negative witness over $\mathbb{Q}$ for `IsGL2IrreducibleElliptic`. -/
theorem exists_not_isGL2IrreducibleElliptic_rat :
    ∃ γ : GL (Fin 2) ℚ, ¬ IsGL2IrreducibleElliptic γ :=
  ⟨1, Set.disjoint_left.mp disjoint_isGL2CentralScalar_isGL2IrreducibleElliptic
    isGL2CentralScalar_one_rat⟩
end GL2ProjectiveDomainAndField

/-! ### 4. Upper Iwahori Subgroups and Atkin–Lehner Normalization -/

section IwahoriAndAtkinLehner
variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K]

/-- The upper Iwahori congruence subgroup $\Gamma_0(\mathfrak{p}) =
\{g \in \mathrm{GL}_2(\mathcal{O}) : g_{1, 0} \in \mathfrak{p}\}$. -/
def gl2IwahoriUpperSubgroup (pIdeal : Ideal 𝒪) : Subgroup (GL (Fin 2) 𝒪) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 0 ∈ pIdeal}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a : Matrix (Fin 2) (Fin 2) 𝒪) * (b : Matrix (Fin 2) (Fin 2) 𝒪)) 1 0 ∈ pIdeal
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact pIdeal.add_mem (pIdeal.mul_mem_right _ ha) (pIdeal.mul_mem_left _ hb)
  inv_mem' {a} ha := by
    have hmul : (a⁻¹ : GL (Fin 2) 𝒪).val * a.val = 1 := Units.inv_mul a
    have h10 : (a⁻¹ : GL (Fin 2) 𝒪).val 1 0 * a.val 0 0 +
        (a⁻¹ : GL (Fin 2) 𝒪).val 1 1 * a.val 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
    have h11 : (a⁻¹ : GL (Fin 2) 𝒪).val 1 0 * a.val 0 1 +
        (a⁻¹ : GL (Fin 2) 𝒪).val 1 1 * a.val 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
    have hunit : Matrix.det a.val * (↑a.det⁻¹ : 𝒪) = 1 := Units.mul_inv a.det
    have hisu : (a⁻¹ : GL (Fin 2) 𝒪).val 1 0 = (-a.val 1 0) * (↑a.det⁻¹ : 𝒪) := by
      have hd : Matrix.det a.val = a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0 :=
        Matrix.det_fin_two _
      linear_combination -(a⁻¹ : GL (Fin 2) 𝒪).val 1 0 * hunit +
        (a⁻¹ : GL (Fin 2) 𝒪).val 1 0 * (↑a.det⁻¹ : 𝒪) * hd +
        a.val 1 1 * (↑a.det⁻¹ : 𝒪) * h10 - a.val 1 0 * (↑a.det⁻¹ : 𝒪) * h11
    change (a⁻¹ : GL (Fin 2) 𝒪).val 1 0 ∈ pIdeal
    rw [hisu]; exact pIdeal.mul_mem_right _ (pIdeal.neg_mem ha)

/-- Definitional carrier equality for `gl2IwahoriUpperSubgroup`. -/
lemma gl2IwahoriUpperSubgroup_def (pIdeal : Ideal 𝒪) :
    (gl2IwahoriUpperSubgroup pIdeal : Set (GL (Fin 2) 𝒪)) =
      {g : GL (Fin 2) 𝒪 | (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 0 ∈ pIdeal} := rfl

/-- Membership characterization for `gl2IwahoriUpperSubgroup pIdeal`. -/
@[simp, grind =] lemma mem_gl2IwahoriUpperSubgroup_iff (pIdeal : Ideal 𝒪) (g : GL (Fin 2) 𝒪) :
    g ∈ gl2IwahoriUpperSubgroup pIdeal ↔ (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 0 ∈ pIdeal := Iff.rfl

/-- The Atkin–Lehner matrix $w_{\varpi_K} = \begin{pmatrix} 0 & 1 \\ \varpi_K & 0 \end{pmatrix}
\in \mathrm{GL}_2(K)$ associated to a unit $\varpi_K \in K^\times$. -/
def gl2AtkinLehner (ϖK : Kˣ) : GL (Fin 2) K :=
  ⟨Matrix.of ![![(0 : K), 1], ![(ϖK : K), 0]], Matrix.of ![![(0 : K), (↑ϖK⁻¹ : K)], ![1, 0]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Underlying $2 \times 2$ matrix of `gl2AtkinLehner ϖK`. -/
@[simp, grind =] lemma coe_gl2AtkinLehner (ϖK : Kˣ) :
    (gl2AtkinLehner ϖK : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![(0 : K), 1], ![(ϖK : K), 0]] := rfl

/-- Underlying $2 \times 2$ matrix of `(gl2AtkinLehner ϖK)⁻¹`. -/
@[simp, grind =] lemma coe_inv_gl2AtkinLehner (ϖK : Kˣ) :
    ((gl2AtkinLehner ϖK)⁻¹ : GL (Fin 2) K).val =
      Matrix.of ![![(0 : K), (↑ϖK⁻¹ : K)], ![1, 0]] := rfl

/-- Squaring $w_{\varpi_K}$ lands in the scalar center:
$w_{\varpi_K}^2 = \mathrm{diag}(\varpi_K, \varpi_K)$. -/
@[simp, grind =] theorem gl2AtkinLehner_sq (ϖK : Kˣ) :
    gl2AtkinLehner ϖK * gl2AtkinLehner ϖK = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖK := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Two-ring matrix formula $w_{\varpi_K}\,\iota(g)\,w_{\varpi_K}^{-1} =
\begin{pmatrix} \iota(g_{1, 1}) & \iota(c) \\ \varpi_K\,\iota(g_{0, 1}) & \iota(g_{0, 0})
\end{pmatrix}$ in $\mathrm{GL}_2(K)$ when $\varpi_K = \iota(\varpi)$ and $g_{1, 0} = \varpi c$. -/
theorem gl2AtkinLehner_conj_map_apply (ι : 𝒪 →+* K) {ϖ : 𝒪} (ϖK : Kˣ) (hϖ : (ϖK : K) = ι ϖ)
    (g : GL (Fin 2) 𝒪) {c : 𝒪} (hc : (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 0 = ϖ * c) :
    ((gl2AtkinLehner ϖK * Matrix.GeneralLinearGroup.map ι g *
        (gl2AtkinLehner ϖK)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![ι ((g : Matrix (Fin 2) (Fin 2) 𝒪) 1 1), ι c],
        ![(ϖK : K) * ι ((g : Matrix (Fin 2) (Fin 2) 𝒪) 0 1),
          ι ((g : Matrix (Fin 2) (Fin 2) 𝒪) 0 0)]] := by
  ext i j
  rw [Units.val_mul, Units.val_mul, coe_gl2AtkinLehner, coe_inv_gl2AtkinLehner,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [Matrix.GeneralLinearGroup.map_apply]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add,
      Matrix.GeneralLinearGroup.map_apply, hc, map_mul, ← hϖ]
    linear_combination ι c * ϖK.mul_inv
  · simp [Matrix.GeneralLinearGroup.map_apply]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_zero, add_zero,
      Matrix.GeneralLinearGroup.map_apply]
    linear_combination ι (g 0 0) * ϖK.mul_inv

/-- **Two-Ring Atkin–Lehner Normalization of $\Gamma_0(\varpi\mathcal{O})$**: for any ring
homomorphism $\iota : \mathcal{O} \to K$, $\varpi \in \mathcal{O}$, and $\varpi_K \in K^\times$
with $\varpi_K = \iota(\varpi)$, conjugation by $w_{\varpi_K}$ in $\mathrm{GL}_2(K)$ preserves the
embedded upper Iwahori subgroup $\iota(\Gamma_0(\varpi\mathcal{O}))$. -/
theorem gl2AtkinLehner_conj_mem_map_iwahori (ι : 𝒪 →+* K) {ϖ : 𝒪} (ϖK : Kˣ)
    (hϖ : (ϖK : K) = ι ϖ) {g : GL (Fin 2) 𝒪}
    (hg : g ∈ gl2IwahoriUpperSubgroup (Ideal.span {ϖ})) :
    gl2AtkinLehner ϖK * Matrix.GeneralLinearGroup.map ι g * (gl2AtkinLehner ϖK)⁻¹ ∈
      (gl2IwahoriUpperSubgroup (Ideal.span {ϖ})).map (Matrix.GeneralLinearGroup.map ι) := by
  rw [mem_gl2IwahoriUpperSubgroup_iff, Ideal.mem_span_singleton] at hg
  rcases hg with ⟨c, hdiv⟩
  have hc : (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 0 = ϖ * c := hdiv
  let a := (g : Matrix (Fin 2) (Fin 2) 𝒪) 0 0
  let b := (g : Matrix (Fin 2) (Fin 2) 𝒪) 0 1
  let d := (g : Matrix (Fin 2) (Fin 2) 𝒪) 1 1
  let u : 𝒪 := ↑g.det⁻¹
  have hdet : a * d - b * (ϖ * c) = (g.det : 𝒪) := by
    simpa [a, b, d, hc] using (Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) 𝒪)).symm
  have hu : (g.det : 𝒪) * u = 1 := Units.mul_inv g.det
  have hdet' : (d * a - c * (ϖ * b)) * u = 1 := by linear_combination u * hdet + hu
  let g' : GL (Fin 2) 𝒪 :=
    ⟨Matrix.of ![![d, c], ![ϖ * b, a]],
      Matrix.of ![![u * a, -(u * c)], ![-(u * (ϖ * b)), u * d]],
      mkGL2CommRing_check (by linear_combination hdet') (by ring) (by ring)
        (by linear_combination hdet'),
      mkGL2CommRing_check (by linear_combination hdet') (by ring) (by ring)
        (by linear_combination hdet')⟩
  refine Subgroup.mem_map.mpr ⟨g', ?_, ?_⟩
  · rw [mem_gl2IwahoriUpperSubgroup_iff, Ideal.mem_span_singleton]
    exact ⟨b, rfl⟩
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [gl2AtkinLehner_conj_map_apply ι ϖK hϖ g hc]
    fin_cases i <;> fin_cases j <;> simp [g', a, b, d, hϖ, map_mul]

/-- Non-tautology witness on $\mathcal{O} = \mathbb{Z}, K = \mathbb{Q}, \varpi = 2$:
$\Gamma_0(2\mathbb{Z}) \subsetneq \mathrm{GL}_2(\mathbb{Z})$ is a proper subgroup, and
$\begin{pmatrix} 1 & 1 \\ 2 & 3 \end{pmatrix} \in \Gamma_0(2\mathbb{Z})$ is a non-scalar element
normalized in $\mathrm{GL}_2(\mathbb{Q})$ by $w_2$. -/
theorem gl2IwahoriUpperSubgroup_span_two_int_ne_top_and_normalized :
    gl2IwahoriUpperSubgroup (Ideal.span {(2 : ℤ)}) ≠ ⊤ ∧
      ∃ g ∈ gl2IwahoriUpperSubgroup (Ideal.span {(2 : ℤ)}),
        ¬ IsGL2CentralScalar g ∧
          gl2AtkinLehner (Units.mk0 (2 : ℚ) two_ne_zero) *
            Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g *
            (gl2AtkinLehner (Units.mk0 (2 : ℚ) two_ne_zero))⁻¹ ∈
            (gl2IwahoriUpperSubgroup (Ideal.span {(2 : ℤ)})).map
              (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)) := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · let h : GL (Fin 2) ℤ :=
      ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
        mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring),
        mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring)⟩
    have hmem : h ∈ gl2IwahoriUpperSubgroup (Ideal.span {(2 : ℤ)}) := htop ▸ Subgroup.mem_top h
    rcases Ideal.mem_span_singleton.mp (mem_gl2IwahoriUpperSubgroup_iff _ _ |>.mp hmem) with ⟨k, hk⟩
    change (1 : ℤ) = 2 * k at hk; omega
  · let g : GL (Fin 2) ℤ :=
      ⟨Matrix.of ![![1, 1], ![2, 3]], Matrix.of ![![3, -1], ![-2, 1]],
        mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring),
        mkGL2CommRing_check (by ring) (by ring) (by ring) (by ring)⟩
    have hg : g ∈ gl2IwahoriUpperSubgroup (Ideal.span {(2 : ℤ)}) := by
      rw [mem_gl2IwahoriUpperSubgroup_iff, Ideal.mem_span_singleton]
      exact ⟨1, by simp [g]⟩
    have hnot : ¬ IsGL2CentralScalar g := fun ⟨z, hz⟩ ↦ by
      have h01 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by rw [hz]
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
      simp [g] at h01
    exact ⟨g, hg, hnot, gl2AtkinLehner_conj_mem_map_iwahori (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero) (by simp) hg⟩
end IwahoriAndAtkinLehner

/-! ### 5. Similarity-Class Restricted-Product Collapse and Alternating Hypercube Cancellation -/

section SimilarityIsolationAndCancellation

/-- Predicate asserting that $\pi \in C$ matches the local similarity class: $(\pi, v) \in
M_{\mathrm{sq}}$ on $S_{\mathrm{sq}}$, $(\pi, v) \in M_{\mathrm{ps}}$ on $S_{\mathrm{ps}}$, and
$(\pi, v) \in M_{\mathrm{unr}}$ outside $S_{\mathrm{sq}} \cup S_{\mathrm{ps}}$. -/
def MatchesSimilarityClass {V C : Type*} (S_sq S_ps : Finset V)
    (M_sq M_ps M_unr : Set (C × V)) (π : C) : Prop :=
  (∀ v ∈ S_sq, (π, v) ∈ M_sq) ∧ (∀ v ∈ S_ps, (π, v) ∈ M_ps) ∧
    (∀ v : V, v ∉ S_sq → v ∉ S_ps → (π, v) ∈ M_unr)

/-- Definitional equality for `MatchesSimilarityClass`. -/
lemma matchesSimilarityClass_def {V C : Type*} (S_sq S_ps : Finset V)
    (M_sq M_ps M_unr : Set (C × V)) (π : C) :
    MatchesSimilarityClass S_sq S_ps M_sq M_ps M_unr π =
      ((∀ v ∈ S_sq, (π, v) ∈ M_sq) ∧ (∀ v ∈ S_ps, (π, v) ∈ M_ps) ∧
        (∀ v : V, v ∉ S_sq → v ∉ S_ps → (π, v) ∈ M_unr)) := rfl

/-- Unfolding equivalence for `MatchesSimilarityClass`. -/
@[simp, grind =] lemma matchesSimilarityClass_iff {V C : Type*} (S_sq S_ps : Finset V)
    (M_sq M_ps M_unr : Set (C × V)) (π : C) :
    MatchesSimilarityClass S_sq S_ps M_sq M_ps M_unr π ↔
      (∀ v ∈ S_sq, (π, v) ∈ M_sq) ∧ (∀ v ∈ S_ps, (π, v) ∈ M_ps) ∧
        (∀ v : V, v ∉ S_sq → v ∉ S_ps → (π, v) ∈ M_unr) := Iff.rfl

/-- Concrete positive witness over $\mathbb{Z}$ for `MatchesSimilarityClass`. -/
theorem exists_matchesSimilarityClass :
    ∃ M : Set (ℤ × ℤ), MatchesSimilarityClass ({0} : Finset ℤ) ({1} : Finset ℤ) M M M 0 :=
  ⟨Set.univ, ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩

/-- Concrete negative witness over $\mathbb{Z}$ for `MatchesSimilarityClass`. -/
theorem exists_not_matchesSimilarityClass :
    ∃ M : Set (ℤ × ℤ), ¬ MatchesSimilarityClass ({0} : Finset ℤ) ({1} : Finset ℤ) M M M 0 :=
  ⟨∅, fun h ↦ h.1 0 (by simp)⟩

/-- **Restricted-Product Similarity Isolation**: for disjoint $S_{\mathrm{sq}}, S_{\mathrm{ps}}$
and local traces $t : V \to \mathbb{C}$ with finite multiplicative support, equal to $1$ on matching
square-integrable and unramified places, equal to $0$ at mismatched places in $S_{\mathrm{sq}}$ or
$S_{\mathrm{ps}}$, and admitting at least one vanishing unramified test place $v_0 \notin
S_{\mathrm{sq}} \cup S_{\mathrm{ps}}$ whenever $\pi$ fails $M_{\mathrm{unr}}$ outside
$S_{\mathrm{sq}} \cup S_{\mathrm{ps}}$, $\prod_{v \in V}^{\mathrm{fin}} t(v)$ collapses to
$\prod_{v \in S_{\mathrm{ps}}} t(v)$ under `MatchesSimilarityClass` and vanishes otherwise. -/
theorem finprod_localTrace_eq_ite_matchesSimilarityClass
    {V C : Type*} {S_sq S_ps : Finset V} {M_sq M_ps M_unr : Set (C × V)} {π : C}
    [Decidable (MatchesSimilarityClass S_sq S_ps M_sq M_ps M_unr π)] {t : V → ℂ}
    (hdisj : Disjoint S_sq S_ps) (hsupp : Function.HasFiniteMulSupport t)
    (hsq_one : ∀ v ∈ S_sq, v ∉ S_ps → (π, v) ∈ M_sq → t v = 1)
    (hsq_zero : ∀ v ∈ S_sq, (π, v) ∉ M_sq → t v = 0)
    (hps_zero : ∀ v ∈ S_ps, (π, v) ∉ M_ps → t v = 0)
    (hunr_one : ∀ v : V, v ∉ S_sq → v ∉ S_ps → (π, v) ∈ M_unr → t v = 1)
    (hunr_zero : (∃ v : V, v ∉ S_sq ∧ v ∉ S_ps ∧ (π, v) ∉ M_unr) →
      ∃ v₀ : V, v₀ ∉ S_sq ∧ v₀ ∉ S_ps ∧ t v₀ = 0) :
    (∏ᶠ v : V, t v) =
      if MatchesSimilarityClass S_sq S_ps M_sq M_ps M_unr π then ∏ v ∈ S_ps, t v else 0 := by
  by_cases hmatch : MatchesSimilarityClass S_sq S_ps M_sq M_ps M_unr π
  · rw [ite_eq_left hmatch]; rcases hmatch with ⟨hsq, _, hunr⟩
    refine finprod_eq_prod_of_mulSupport_subset t (s := S_ps) fun v hv ↦ ?_
    by_contra hv_ps; apply hv
    by_cases hv_sq : v ∈ S_sq
    · exact hsq_one v hv_sq (Finset.disjoint_left.mp hdisj hv_sq) (hsq v hv_sq)
    · exact hunr_one v hv_sq hv_ps (hunr v hv_sq hv_ps)
  · rw [ite_eq_right hmatch]; rw [matchesSimilarityClass_iff] at hmatch; push Not at hmatch
    have hex_zero : ∃ v₀ : V, t v₀ = 0 := by
      by_cases h1 : ∀ v ∈ S_sq, (π, v) ∈ M_sq
      · by_cases h2 : ∀ v ∈ S_ps, (π, v) ∈ M_ps
        · rcases hunr_zero (hmatch h1 h2) with ⟨v₀, _, _, ht₀⟩
          exact ⟨v₀, ht₀⟩
        · push Not at h2; rcases h2 with ⟨v, hv, hn⟩
          exact ⟨v, hps_zero v hv hn⟩
      · push Not at h1; rcases h1 with ⟨v, hv, hn⟩
        exact ⟨v, hsq_zero v hv hn⟩
    rcases hex_zero with ⟨v₀, hv₀⟩; exact finprod_eq_zero t v₀ hv₀ hsupp

/-- Active non-vacuity witness on infinite $V = \mathbb{Z}$ with $M_{\mathrm{unr}} = \emptyset$
($\forall v, (0, v) \notin M_{\mathrm{unr}}$) and finitely supported multiplicative trace
($t(2) = 0$ and $t(v) = 1$ for $v \ne 2$) satisfying every hypothesis of
`finprod_localTrace_eq_ite_matchesSimilarityClass` simultaneously. -/
theorem exists_finprod_localTrace_unramified_mismatch_int :
    ∃ (t : ℤ → ℂ),
      Disjoint ({0} : Finset ℤ) ({1} : Finset ℤ) ∧
      Function.HasFiniteMulSupport t ∧
      (∀ v ∈ ({0} : Finset ℤ), v ∉ ({1} : Finset ℤ) → (0, v) ∈ (Set.univ : Set (ℤ × ℤ)) → t v = 1) ∧
      (∀ v ∈ ({0} : Finset ℤ), (0, v) ∉ (Set.univ : Set (ℤ × ℤ)) → t v = 0) ∧
      (∀ v ∈ ({1} : Finset ℤ), (0, v) ∉ (Set.univ : Set (ℤ × ℤ)) → t v = 0) ∧
      (∀ v : ℤ, v ∉ ({0} : Finset ℤ) → v ∉ ({1} : Finset ℤ) →
        (0, v) ∈ (∅ : Set (ℤ × ℤ)) → t v = 1) ∧
      ((∃ v : ℤ, v ∉ ({0} : Finset ℤ) ∧ v ∉ ({1} : Finset ℤ) ∧ (0, v) ∉ (∅ : Set (ℤ × ℤ))) →
        ∃ v₀ : ℤ, v₀ ∉ ({0} : Finset ℤ) ∧ v₀ ∉ ({1} : Finset ℤ) ∧ t v₀ = 0) ∧
      ¬ MatchesSimilarityClass ({0} : Finset ℤ) ({1} : Finset ℤ)
        Set.univ Set.univ (∅ : Set (ℤ × ℤ)) 0 ∧
      (∏ᶠ v : ℤ, t v) = 0 := by
  classical
  let t : ℤ → ℂ := fun v ↦ if v = 2 then 0 else 1
  have hsupp : Function.HasFiniteMulSupport t :=
    (Set.finite_singleton (2 : ℤ)).subset fun v hv ↦ by
      by_contra hne; exact hv (ite_eq_right hne)
  have hdisj : Disjoint ({0} : Finset ℤ) ({1} : Finset ℤ) := by decide
  have hsq_one : ∀ v ∈ ({0} : Finset ℤ), v ∉ ({1} : Finset ℤ) →
      (0, v) ∈ (Set.univ : Set (ℤ × ℤ)) → t v = 1 := by
    intro v hv _ _; simp only [Finset.mem_singleton] at hv; subst hv; simp [t]
  have hsq_zero : ∀ v ∈ ({0} : Finset ℤ), (0, v) ∉ (Set.univ : Set (ℤ × ℤ)) → t v = 0 :=
    fun _ _ h ↦ False.elim (h trivial)
  have hps_zero : ∀ v ∈ ({1} : Finset ℤ), (0, v) ∉ (Set.univ : Set (ℤ × ℤ)) → t v = 0 :=
    fun _ _ h ↦ False.elim (h trivial)
  have hunr_one : ∀ v : ℤ, v ∉ ({0} : Finset ℤ) → v ∉ ({1} : Finset ℤ) →
      (0, v) ∈ (∅ : Set (ℤ × ℤ)) → t v = 1 :=
    fun _ _ _ h ↦ False.elim h
  have hunr_zero : (∃ v : ℤ, v ∉ ({0} : Finset ℤ) ∧ v ∉ ({1} : Finset ℤ) ∧
      (0, v) ∉ (∅ : Set (ℤ × ℤ))) →
      ∃ v₀ : ℤ, v₀ ∉ ({0} : Finset ℤ) ∧ v₀ ∉ ({1} : Finset ℤ) ∧ t v₀ = 0 :=
    fun _ ↦ ⟨2, by decide, by decide, by simp [t]⟩
  have hnot : ¬ MatchesSimilarityClass ({0} : Finset ℤ) ({1} : Finset ℤ)
      Set.univ Set.univ (∅ : Set (ℤ × ℤ)) 0 :=
    fun hm ↦ hm.2.2 2 (by decide) (by decide)
  have hprod := finprod_localTrace_eq_ite_matchesSimilarityClass
    (M_sq := Set.univ) (M_ps := Set.univ) (M_unr := ∅) (π := (0 : ℤ))
    hdisj hsupp hsq_one hsq_zero hps_zero hunr_one hunr_zero
  rw [ite_eq_right hnot] at hprod
  exact ⟨t, hdisj, hsupp, hsq_one, hsq_zero, hps_zero, hunr_one, hunr_zero, hnot, hprod⟩

private lemma sum_alternating_single_place {V : Type*} [DecidableEq V]
    (S : Finset V) (hcard : 2 ≤ S.card) (u : V) (F : (S → Bool) → ℂ)
    (hindep : ∀ ε₁ ε₂ : S → Bool, (∀ h : u ∈ S, ε₁ ⟨u, h⟩ = ε₂ ⟨u, h⟩) → F ε₁ = F ε₂) :
    (∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε) = 0 := by
  have hsub : (S.erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hc : (S.erase u).card = 0 := by rw [hemp]; rfl
    by_cases huS : u ∈ S
    · rw [Finset.card_erase_of_mem huS] at hc; omega
    · rw [Finset.erase_eq_of_notMem huS] at hc; omega
  rcases hsub with ⟨w₀, hw₀⟩
  let w : S := ⟨w₀, Finset.mem_of_mem_erase hw₀⟩
  have hw_ne : (w : V) ≠ u := (Finset.mem_erase.mp hw₀).1
  let flip : (S → Bool) ≃ (S → Bool) :=
    { toFun := fun ε v ↦ if v = w then !ε v else ε v
      invFun := fun ε v ↦ if v = w then !ε v else ε v
      left_inv := fun ε ↦ by ext v; by_cases hv : v = w <;> simp [hv]
      right_inv := fun ε ↦ by ext v; by_cases hv : v = w <;> simp [hv] }
  have hneg : ∀ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ flip ε v = true).card) * F (flip ε) =
      - (((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε) := by
    intro ε
    rw [hindep (flip ε) ε fun huS ↦ by
      have hne_sub : (⟨u, huS⟩ : S) ≠ w := fun heq ↦ hw_ne (congrArg Subtype.val heq).symm
      simp [flip, hne_sub]]
    set A₀ := Finset.univ.filter fun v : S ↦ ε v = true
    by_cases hw_true : ε w = true
    · have hfilt : (Finset.univ.filter fun v : S ↦ flip ε v = true) = A₀.erase w := by
        ext v; by_cases hvw : v = w <;> simp [A₀, flip, hvw, hw_true]
      rw [hfilt, (Finset.card_erase_add_one (by simp [A₀, hw_true] : w ∈ A₀)).symm, pow_succ]; ring
    · have hw_false : ε w = false := Bool.eq_false_iff.mpr hw_true
      have hfilt : (Finset.univ.filter fun v : S ↦ flip ε v = true) = insert w A₀ := by
        ext v; by_cases hvw : v = w <;> simp [A₀, flip, hvw, hw_false]
      rw [hfilt, Finset.card_insert_of_notMem (by simp [A₀, hw_false]), pow_succ]; ring
  have hsum_flip : (∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε) =
    ∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ flip ε v = true).card) * F (flip ε) :=
    (Equiv.sum_comp flip _).symm
  have h2 : (2 : ℂ) * (∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε) = 0 := by
    calc (2 : ℂ) * (∑ ε : (S → Bool),
            ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε)
        = ∑ ε : (S → Bool), (((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * F ε +
            ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ flip ε v = true).card) * F (flip ε)) := by
          rw [Finset.sum_add_distrib, ← hsum_flip]; ring
      _ = 0 := Finset.sum_eq_zero fun ε _ ↦ by rw [hneg ε]; ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Two-Place Alternating Cancellation of Logarithmic-Derivative Eisenstein Terms**: when a finite
set $S$ of places satisfies $|S| \ge 2$ and each local term $L(u, \varepsilon)$ depends on
$\varepsilon : S \to \mathrm{Bool}$ at most through the coordinate at $u$ (when $u \in S$, and is
constant in $\varepsilon$ when $u \notin S$), the alternating hypercube sum over all $2^{|S|}$ sign
tuples vanishes identically. -/
theorem alternating_eisenstein_logDeriv_sum_eq_zero
    {V : Type*} [DecidableEq V] (S U : Finset V) (hcard : 2 ≤ S.card)
    (T_Eis : ℂ) (L : V → (S → Bool) → ℂ)
    (hlocal_indep : ∀ (u : V) (ε₁ ε₂ : S → Bool),
      (∀ h : u ∈ S, ε₁ ⟨u, h⟩ = ε₂ ⟨u, h⟩) → L u ε₁ = L u ε₂) :
    (∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) *
        (∑ u ∈ U, L u ε) * T_Eis) = 0 := by
  rw [← Finset.sum_mul]
  have hsum : (∑ ε : (S → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun v : S ↦ ε v = true).card) * (∑ u ∈ U, L u ε)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun u _ ↦
      sum_alternating_single_place S hcard u (L u) (hlocal_indep u)
  rw [hsum, zero_mul]
end SimilarityIsolationAndCancellation

end AutomorphicForm
