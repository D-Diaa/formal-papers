module

public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.SiegelIntertwiningOperator
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

/-!
# Local Doubling Zeta Integrals, Functional Equations, and Meromorphic Continuation

Establishes the local doubling zeta integral formalism of Piatetski-Shapiro--Rallis and
Lapid--Rallis for unitary groups $U(W, H)$:

* matrix coefficients, contragredient representations, and central scalar action of $-1 \in U(W)$;
* the local doubling zeta integral $Z(s, f, \varphi)$ and its exact $(U(W) \times U(W))$- and
  diagonal $U(W)$-equivariance;
* explicit open-orbit good sections in $I(s, \chi)$ whose doubling zeta integrals are nonzero
  constants independent of $s \in \mathbb{C}$;
* $(U(W) \times U(W))$-equivariance preservation under the normalized Siegel intertwining operator
  $M^*(s, \chi, \psi)$ via $(\chi^c)^{-1}(\det h) = \chi(\det h)$ for $h \in U(W)$,
  multiplicity-one proportionality, extraction of the local doubling gamma factor, and the
  functional equation $\gamma_2 \gamma_1 = 1$ from involutivity of $M^*$;
* rationality in $q^{-s}$, uniqueness of meromorphic continuation from a right half-plane,
  meromorphicity on $\mathbb{C}$, and concrete non-vacuity witnesses over $\mathbb{Q}_3$,
  proved strictly under standard Lean axioms.

## Main declarations

* `UnitaryDoubling.matrixCoeff`, `UnitaryDoubling.HasCentralChar`,
  `UnitaryDoubling.HasUnitaryNegOneScalar`,
  `UnitaryDoubling.hasUnitaryNegOneScalar_sq_eq_one`.
* `UnitaryDoubling.doublingZetaIntegral`, `UnitaryDoubling.doublingZetaIntegral_equivariant`,
  `UnitaryDoubling.doublingZetaIntegral_diag_equivariant`, `UnitaryDoubling.openOrbitSection`,
  `UnitaryDoubling.exists_siegelIndSection_doublingZeta_ne_zero`.
* `UnitaryDoubling.conjInvChar_det_unitary_eq`, `UnitaryDoubling.DoublingBilinearSpace`,
  `UnitaryDoubling.existsUnique_proportionality_of_finrank_le_one`,
  `UnitaryDoubling.doublingPairing_comp_intertwining`,
  `UnitaryDoubling.local_doubling_functional_eq`,
  `UnitaryDoubling.doublingGamma_mul_inv_of_involutive`.
* `UnitaryDoubling.IsRationalInQPow`, `UnitaryDoubling.isRationalInQPow_tateGammaFactor`,
  `UnitaryDoubling.eq_of_isRationalInQPow_eq_on_halfPlane`,
  `UnitaryDoubling.isRationalInQPow_doublingGamma`,
  `UnitaryDoubling.meromorphicOn_of_isRationalInQPow`.
* `UnitaryDoubling.openOrbitSection_rat_nonvanishing_witness`,
  `UnitaryDoubling.tateGamma_rational_continuation_witness`.
-/

public section

namespace UnitaryDoubling

open ClassicalGroups.WittTower TauCeti
open scoped MeasureTheory ValuativeRel Topology ENNReal

universe u v w

/-! ### 1. Matrix Coefficients, Contragredient Representation, and Central Character -/

section MatrixCoefficients

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Matrix coefficient $c_{v, \ell}(g) = \ell(\pi(g) v)$ of a complex representation $\pi$. -/
def matrixCoeff (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) (g : G) : ℂ :=
  ℓ (π g v)

/-- Evaluation of `matrixCoeff`. -/
@[simp, grind =]
theorem matrixCoeff_apply (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) (g : G) :
    matrixCoeff π v ℓ g = ℓ (π g v) := by rfl

/-- Evaluation of a matrix coefficient at the identity element. -/
theorem matrixCoeff_one (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) :
    matrixCoeff π v ℓ 1 = ℓ v := by simp [matrixCoeff]

/-- Right translation of a matrix coefficient shifts the vector $v$. -/
theorem matrixCoeff_mul_right (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) (g h : G) :
    matrixCoeff π v ℓ (g * h) = matrixCoeff π (π h v) ℓ g := by simp [matrixCoeff, map_mul]

/-- Left translation of a matrix coefficient composes the linear functional $\ell$. -/
theorem matrixCoeff_mul_left (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) (h g : G) :
    matrixCoeff π v ℓ (h * g) = matrixCoeff π v (ℓ.comp (π h)) g := by simp [matrixCoeff, map_mul]

/-- Additivity of `matrixCoeff` in the vector argument. -/
theorem matrixCoeff_add_left (π : Representation ℂ G V) (v₁ v₂ : V) (ℓ : Module.Dual ℂ V) (g : G) :
    matrixCoeff π (v₁ + v₂) ℓ g = matrixCoeff π v₁ ℓ g + matrixCoeff π v₂ ℓ g := by
  simp [matrixCoeff, map_add]

/-- Scalar homogeneity of `matrixCoeff` in the vector argument. -/
theorem matrixCoeff_smul_left (π : Representation ℂ G V) (c : ℂ) (v : V) (ℓ : Module.Dual ℂ V)
    (g : G) : matrixCoeff π (c • v) ℓ g = c * matrixCoeff π v ℓ g := by
  simp [matrixCoeff, map_smul, smul_eq_mul]

/-- Additivity of `matrixCoeff` in the linear functional argument. -/
theorem matrixCoeff_add_right (π : Representation ℂ G V) (v : V) (ℓ₁ ℓ₂ : Module.Dual ℂ V)
    (g : G) : matrixCoeff π v (ℓ₁ + ℓ₂) g = matrixCoeff π v ℓ₁ g + matrixCoeff π v ℓ₂ g := by
  simp [matrixCoeff]

/-- Scalar homogeneity of `matrixCoeff` in the linear functional argument. -/
theorem matrixCoeff_smul_right (π : Representation ℂ G V) (c : ℂ) (v : V) (ℓ : Module.Dual ℂ V)
    (g : G) : matrixCoeff π v (c • ℓ) g = c * matrixCoeff π v ℓ g := by
  simp [matrixCoeff, smul_eq_mul]

/-- A matrix coefficient of the contragredient representation `π.dual` evaluates to the inverted
argument. -/
theorem matrixCoeff_dual_inv (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V) (g : G) :
    matrixCoeff π.dual ℓ (Module.Dual.eval ℂ V v) g = matrixCoeff π v ℓ g⁻¹ := by
  rfl

/-- Combined left and right translation formula for matrix coefficients. -/
theorem matrixCoeff_action_both (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V)
    (h₁ h₂ g : G) :
    matrixCoeff π (π h₁ v) (π.dual h₂ ℓ) g = matrixCoeff π v ℓ (h₂⁻¹ * g * h₁) := by
  simp [matrixCoeff, Representation.dual_apply, Module.Dual.transpose_apply, map_mul]

/-- Inverse-action form of the combined translation formula for matrix coefficients. -/
theorem matrixCoeff_action_both_inv (π : Representation ℂ G V) (v : V) (ℓ : Module.Dual ℂ V)
    (h₁ h₂ g : G) :
    matrixCoeff π (π h₁⁻¹ v) (π.dual h₂⁻¹ ℓ) g =
      matrixCoeff π v ℓ (h₂ * g * h₁⁻¹) := by
  rw [matrixCoeff_action_both, inv_inv]

section CentralCharacter

variable {E : Type u} [CommRing E] {W : Type v} [AddCommGroup W] [Module E W]
  {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
  {V' : Type w} [AddCommGroup V'] [Module ℂ V']

/-- A representation $\pi$ of $U(W, H)$ has central character
$\omega : Z(U(W, H)) \to \mathbb{C}^\times$ if every central element $z \in Z(U(W, H))$ acts by
the scalar $\omega(z)$. -/
def HasCentralChar (π : Representation ℂ (UnitaryGroup σ H) V')
    (ω : Subgroup.center (UnitaryGroup σ H) →* ℂˣ) : Prop :=
  ∀ z : Subgroup.center (UnitaryGroup σ H), ∀ v : V', π z.1 v = (ω z : ℂ) • v

/-- Unfolding lemma for `HasCentralChar`. -/
theorem hasCentralChar_iff (π : Representation ℂ (UnitaryGroup σ H) V')
    (ω : Subgroup.center (UnitaryGroup σ H) →* ℂˣ) :
    HasCentralChar π ω ↔
      ∀ z : Subgroup.center (UnitaryGroup σ H), ∀ v : V', π z.1 v = (ω z : ℂ) • v := Iff.rfl

/-- A representation $\pi$ of $U(W, H)$ acts by the scalar $c \in \mathbb{C}$ on the central
involution $-1 \in U(W, H)$. -/
def HasUnitaryNegOneScalar (π : Representation ℂ (UnitaryGroup σ H) V') (c : ℂ) : Prop :=
  ∀ v : V', π (unitaryNegOne σ H) v = c • v

/-- Unfolding lemma for `HasUnitaryNegOneScalar`. -/
theorem hasUnitaryNegOneScalar_iff (π : Representation ℂ (UnitaryGroup σ H) V') (c : ℂ) :
    HasUnitaryNegOneScalar π c ↔ ∀ v : V', π (unitaryNegOne σ H) v = c • v := Iff.rfl

/-- Any representation with central character $\omega : Z(U(W, H)) \to \mathbb{C}^\times$ acts by
$\omega(-1)$ on $-1 \in Z(U(W, H))$. -/
theorem hasUnitaryNegOneScalar_of_hasCentralChar
    {π : Representation ℂ (UnitaryGroup σ H) V'}
    {ω : Subgroup.center (UnitaryGroup σ H) →* ℂˣ}
    (hω : HasCentralChar π ω) :
    HasUnitaryNegOneScalar π (ω ⟨unitaryNegOne σ H, unitaryNegOne_mem_center σ H⟩ : ℂ) :=
  hω ⟨unitaryNegOne σ H, unitaryNegOne_mem_center σ H⟩

/-- On any nonzero representation, the central scalar $c_\pi(-1)$ satisfies $c_\pi(-1)^2 = 1$. -/
theorem hasUnitaryNegOneScalar_sq_eq_one {π : Representation ℂ (UnitaryGroup σ H) V'} {c : ℂ}
    (hV : ∃ v : V', v ≠ 0) (hc : HasUnitaryNegOneScalar π c) :
    c ^ 2 = 1 := by
  rcases hV with ⟨v, hv⟩
  have h1 : π (unitaryNegOne σ H * unitaryNegOne σ H) v = v := by
    rw [unitaryNegOne_mul_self, map_one]; rfl
  have h2 : π (unitaryNegOne σ H * unitaryNegOne σ H) v = (c ^ 2) • v := by
    rw [map_mul, mul_apply_eq_comp, hc v, map_smul, hc v, smul_smul, sq]
  have h3 : (c ^ 2 - 1) • v = 0 := by rw [sub_smul, one_smul, ← h2, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hv)

/-- On any nonzero representation, the central scalar $c_\pi(-1)$ equals $1$ or $-1$. -/
theorem hasUnitaryNegOneScalar_eq_one_or_neg_one {π : Representation ℂ (UnitaryGroup σ H) V'}
    {c : ℂ} (hV : ∃ v : V', v ≠ 0) (hc : HasUnitaryNegOneScalar π c) :
    c = 1 ∨ c = -1 :=
  sq_eq_one_iff.mp (hasUnitaryNegOneScalar_sq_eq_one hV hc)

/-- On any nonzero representation, the central scalar $c_\pi(-1)$ is nonzero. -/
theorem hasUnitaryNegOneScalar_ne_zero {π : Representation ℂ (UnitaryGroup σ H) V'} {c : ℂ}
    (hV : ∃ v : V', v ≠ 0) (hc : HasUnitaryNegOneScalar π c) :
    c ≠ 0 := by
  rcases hasUnitaryNegOneScalar_eq_one_or_neg_one hV hc with rfl | rfl <;> norm_num

/-- Right multiplication by $-1 \in U(W, H)$ scales every matrix coefficient by $c_\pi(-1)$. -/
theorem matrixCoeff_mul_negOne {π : Representation ℂ (UnitaryGroup σ H) V'} {c : ℂ}
    (hc : HasUnitaryNegOneScalar π c) (v : V') (ℓ : Module.Dual ℂ V') (g : UnitaryGroup σ H) :
    matrixCoeff π v ℓ (g * unitaryNegOne σ H) = c * matrixCoeff π v ℓ g := by
  rw [matrixCoeff_mul_right, hc v, matrixCoeff_smul_left]

end CentralCharacter

end MatrixCoefficients

/-! ### 2. Local Doubling Zeta Integral, Equivariance, and Open-Orbit Good Sections -/

section DoublingZetaIntegral

section BasicAlgebra

variable {E : Type u} [CommRing E] {W : Type v} [AddCommGroup W] [Module E W]
  {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- The local doubling zeta integral
$Z(f, \varphi) = \int_{U(W)} f(\iota(g, 1)) \, \varphi(g) \, d\mu(g)$. -/
noncomputable def doublingZetaIntegral [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ)
    (φ : UnitaryGroup σ H → ℂ) : ℂ :=
  ∫ g : UnitaryGroup σ H, f (doublingLeftEmbed σ H g) * φ g ∂μ

/-- Unfolding lemma for `doublingZetaIntegral`. -/
theorem doublingZetaIntegral_def [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) (φ : UnitaryGroup σ H → ℂ) :
    doublingZetaIntegral μ f φ =
      ∫ g : UnitaryGroup σ H, f (doublingLeftEmbed σ H g) * φ g ∂μ := by rfl

/-- `doublingZetaIntegral` vanishes when the section is zero. -/
@[simp]
theorem doublingZetaIntegral_zero_left [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H)) (φ : UnitaryGroup σ H → ℂ) :
    doublingZetaIntegral μ (0 : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) φ = 0 := by
  simp [doublingZetaIntegral]

/-- `doublingZetaIntegral` vanishes when the matrix coefficient is zero. -/
@[simp]
theorem doublingZetaIntegral_zero_right [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) :
    doublingZetaIntegral μ f (0 : UnitaryGroup σ H → ℂ) = 0 := by simp [doublingZetaIntegral]

/-- Left scalar linearity of `doublingZetaIntegral`. -/
theorem doublingZetaIntegral_smul_left [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (c : ℂ) (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) (φ : UnitaryGroup σ H → ℂ) :
    doublingZetaIntegral μ (c • f) φ = c * doublingZetaIntegral μ f φ := by
  simp only [doublingZetaIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

/-- Right scalar linearity of `doublingZetaIntegral`. -/
theorem doublingZetaIntegral_smul_right [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (c : ℂ) (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) (φ : UnitaryGroup σ H → ℂ) :
    doublingZetaIntegral μ f (c • φ) = c * doublingZetaIntegral μ f φ := by
  simp only [doublingZetaIntegral, Pi.smul_apply, smul_eq_mul]
  rw [show (fun g : UnitaryGroup σ H ↦ f (doublingLeftEmbed σ H g) * (c * φ g)) =
      fun g ↦ c * (f (doublingLeftEmbed σ H g) * φ g) from funext fun _ ↦ by ring]
  exact MeasureTheory.integral_const_mul c _

/-- Left additivity of `doublingZetaIntegral` under integrability. -/
theorem doublingZetaIntegral_add_left [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    {f₁ f₂ : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ} {φ : UnitaryGroup σ H → ℂ}
    (hf₁ : MeasureTheory.Integrable (fun g ↦ f₁ (doublingLeftEmbed σ H g) * φ g) μ)
    (hf₂ : MeasureTheory.Integrable (fun g ↦ f₂ (doublingLeftEmbed σ H g) * φ g) μ) :
    doublingZetaIntegral μ (f₁ + f₂) φ =
      doublingZetaIntegral μ f₁ φ + doublingZetaIntegral μ f₂ φ := by
  simp only [doublingZetaIntegral, Pi.add_apply, add_mul]; exact MeasureTheory.integral_add hf₁ hf₂

/-- Right additivity of `doublingZetaIntegral` under integrability. -/
theorem doublingZetaIntegral_add_right [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    {f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ} {φ₁ φ₂ : UnitaryGroup σ H → ℂ}
    (hφ₁ : MeasureTheory.Integrable (fun g ↦ f (doublingLeftEmbed σ H g) * φ₁ g) μ)
    (hφ₂ : MeasureTheory.Integrable (fun g ↦ f (doublingLeftEmbed σ H g) * φ₂ g) μ) :
    doublingZetaIntegral μ f (φ₁ + φ₂) =
      doublingZetaIntegral μ f φ₁ + doublingZetaIntegral μ f φ₂ := by
  simp only [doublingZetaIntegral, Pi.add_apply, mul_add]; exact MeasureTheory.integral_add hφ₁ hφ₂

/-- Any function agreeing with $\Phi$ on $\iota(U(W) \times \{1\})$ has doubling zeta integral
equal to $\int_{U(W)} \Phi(g) c_{v, \ell}(g) \, d\mu(g)$. -/
theorem openCellGoodSection_integral [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    {f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ} {Φ : UnitaryGroup σ H → ℂ}
    (hf : ∀ g : UnitaryGroup σ H, f (doublingLeftEmbed σ H g) = Φ g)
    (π : Representation ℂ (UnitaryGroup σ H) V) (v : V) (ℓ : Module.Dual ℂ V) :
    doublingZetaIntegral μ f (matrixCoeff π v ℓ) =
      ∫ g : UnitaryGroup σ H, Φ g * matrixCoeff π v ℓ g ∂μ := by
  rw [doublingZetaIntegral_def]; congr 1; ext g; rw [hf g]

/-- Piatetski-Shapiro--Rallis nonvanishing integral on a measurable stabilizer neighborhood $K_0$:
the indicator function $\mathbf{1}_{K_0}$ produces $\mu_{\mathbb{R}}(K_0) \cdot \ell(v) \ne 0$. -/
theorem exists_goodSection_doublingZeta_ne_zero [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    {K₀ : Set (UnitaryGroup σ H)} (hK₀_meas : MeasurableSet K₀)
    (hK₀_pos : 0 < μ K₀) (hK₀_fin : μ K₀ ≠ ⊤)
    (π : Representation ℂ (UnitaryGroup σ H) V) {v : V} {ℓ : Module.Dual ℂ V}
    (hfix : ∀ g ∈ K₀, π g v = v) (hℓv : ℓ v ≠ 0) :
    ∫ g : UnitaryGroup σ H,
        K₀.indicator (fun _ ↦ (1 : ℂ)) g * matrixCoeff π v ℓ g ∂μ =
      (μ.real K₀ : ℂ) * ℓ v ∧ (μ.real K₀ : ℂ) * ℓ v ≠ 0 := by
  have hint :
      (fun g : UnitaryGroup σ H ↦
        K₀.indicator (fun _ ↦ (1 : ℂ)) g * matrixCoeff π v ℓ g) =
      K₀.indicator (fun _ ↦ ℓ v) := by
    ext g
    by_cases hg : g ∈ K₀
    · simp only [Set.indicator_of_mem hg, one_mul, matrixCoeff_apply, hfix g hg]
    · simp only [Set.indicator_of_notMem hg, zero_mul]
  rw [hint, MeasureTheory.integral_indicator_const (ℓ v) hK₀_meas, Complex.real_smul]
  refine ⟨rfl, mul_ne_zero ?_ hℓv⟩
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hK₀_pos.ne' hK₀_fin).ne'

/-- The multiplication map $P(W^\square) \times U(W) \to U(W^\square)$,
$(p, g) \mapsto p \cdot \iota(g, 1)$, is injective because
$P(W^\square) \cap \iota(U(W) \times \{1\}) = \{1\}$. -/
theorem siegelParabolic_mul_doublingLeftEmbed_injective (σ : E ≃+* E)
    (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Function.Injective (fun pg : siegelParabolic σ H × UnitaryGroup σ H ↦
      pg.1.1 * doublingLeftEmbed σ H pg.2) := by
  intro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ heq
  dsimp only at heq
  have hmul : (p₂⁻¹ * p₁).1 = doublingLeftEmbed σ H (g₂ * g₁⁻¹) := by
    calc (p₂⁻¹ * p₁).1
        = p₂.1⁻¹ * (p₁.1 * doublingLeftEmbed σ H g₁) * (doublingLeftEmbed σ H g₁)⁻¹ := by
          simp [mul_assoc]
      _ = p₂.1⁻¹ * (p₂.1 * doublingLeftEmbed σ H g₂) * (doublingLeftEmbed σ H g₁)⁻¹ := by
          rw [heq]
      _ = doublingLeftEmbed σ H g₂ * (doublingLeftEmbed σ H g₁)⁻¹ := by simp
      _ = doublingLeftEmbed σ H (g₂ * g₁⁻¹) := by rw [map_mul, map_inv]
  have hmem : doublingLeftEmbed σ H (g₂ * g₁⁻¹) ∈ siegelParabolic σ H := by
    rw [← hmul]; exact (p₂⁻¹ * p₁).2
  have hg : g₁ = g₂ :=
    (mul_inv_eq_one.mp ((doublingLeftEmbed_mem_siegelParabolic_iff σ H _).mp hmem)).symm
  subst hg
  exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl

end BasicAlgebra

section LocalFieldEquivariance

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  {W : Type v} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Exact $(U(W) \times U(W))$-equivariance of the local doubling zeta integral with respect to
any bi-invariant Haar measure $\mu$ on $U(W)$:
$$Z(\rho(\iota(h_1, h_2)) f, c_{v, \ell}) = \chi(\det h_2) \,
  Z(f, c_{\pi(h_1^{-1}) v, \pi^\vee(h_2^{-1}) \ell}).$$ -/
theorem doublingZetaIntegral_equivariant
    [MeasurableSpace (UnitaryGroup σ H)] [MeasurableMul₂ (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hσ : Function.Involutive σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (f : SiegelIndSection σ H s χ)
    (π : Representation ℂ (UnitaryGroup σ H) V) (v : V) (ℓ : Module.Dual ℂ V)
    (h₁ h₂ : UnitaryGroup σ H) :
    doublingZetaIntegral μ (siegelIndRep σ H s χ (doublingEmbed σ H (h₁, h₂)) f).1
        (matrixCoeff π v ℓ) =
      (χ (linearEquivDetUnit h₂.1) : ℂ) *
        doublingZetaIntegral μ f.1
          (matrixCoeff π (π h₁⁻¹ v) (π.dual h₂⁻¹ ℓ)) := by
  have hstep1 :
      doublingZetaIntegral μ (siegelIndRep σ H s χ (doublingEmbed σ H (h₁, h₂)) f).1
          (matrixCoeff π v ℓ) =
        (χ (linearEquivDetUnit h₂.1) : ℂ) *
          ∫ g : UnitaryGroup σ H,
            f.1 (doublingLeftEmbed σ H (h₂⁻¹ * g * h₁)) * matrixCoeff π v ℓ g ∂μ := by
    rw [doublingZetaIntegral_def, ← MeasureTheory.integral_const_mul]
    congr 1; ext g
    rw [siegelIndRep_apply, doublingLeftEmbed_mul_doublingEmbed]
    have hsec := (mem_siegelIndSection_iff.mp f.2)
      ⟨doublingDiagEmbed σ H h₂, doublingDiagEmbed_mem_siegelParabolic σ H h₂⟩
      (doublingLeftEmbed σ H (h₂⁻¹ * g * h₁))
    rw [hsec, siegelParabolicChar_doublingDiagEmbed hσ hσ_abs hH hnd s χ h₂, mul_assoc]
  rw [hstep1, doublingZetaIntegral_def]
  congr 1
  calc ∫ g : UnitaryGroup σ H,
          f.1 (doublingLeftEmbed σ H (h₂⁻¹ * g * h₁)) * matrixCoeff π v ℓ g ∂μ
      = ∫ g : UnitaryGroup σ H,
          f.1 (doublingLeftEmbed σ H (h₂⁻¹ * (h₂ * g) * h₁)) *
            matrixCoeff π v ℓ (h₂ * g) ∂μ :=
        (MeasureTheory.integral_mul_left_eq_self
          (fun g : UnitaryGroup σ H ↦
            f.1 (doublingLeftEmbed σ H (h₂⁻¹ * g * h₁)) * matrixCoeff π v ℓ g) h₂).symm
    _ = ∫ g : UnitaryGroup σ H,
          f.1 (doublingLeftEmbed σ H (g * h₁)) * matrixCoeff π v ℓ (h₂ * g) ∂μ := by
        congr 1; ext g; simp
    _ = ∫ g : UnitaryGroup σ H,
          f.1 (doublingLeftEmbed σ H (g * h₁⁻¹ * h₁)) *
            matrixCoeff π v ℓ (h₂ * (g * h₁⁻¹)) ∂μ :=
        (MeasureTheory.integral_mul_right_eq_self
          (fun g : UnitaryGroup σ H ↦
            f.1 (doublingLeftEmbed σ H (g * h₁)) * matrixCoeff π v ℓ (h₂ * g)) h₁⁻¹).symm
    _ = ∫ g : UnitaryGroup σ H,
          f.1 (doublingLeftEmbed σ H g) *
            matrixCoeff π (π h₁⁻¹ v) (π.dual h₂⁻¹ ℓ) g ∂μ := by
        congr 1; ext g
        rw [inv_mul_cancel_right, ← mul_assoc, matrixCoeff_action_both_inv]

/-- Diagonal $U(W)$-equivariance of the local doubling zeta integral:
$Z(\rho(\iota(h, h)) f, c_{v, \ell}) = \chi(\det h) \,
Z(f, c_{\pi(h^{-1}) v, \pi^\vee(h^{-1}) \ell})$. -/
theorem doublingZetaIntegral_diag_equivariant
    [MeasurableSpace (UnitaryGroup σ H)] [MeasurableMul₂ (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hσ : Function.Involutive σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (f : SiegelIndSection σ H s χ)
    (π : Representation ℂ (UnitaryGroup σ H) V) (v : V) (ℓ : Module.Dual ℂ V)
    (h : UnitaryGroup σ H) :
    doublingZetaIntegral μ (siegelIndRep σ H s χ (doublingDiagEmbed σ H h) f).1
        (matrixCoeff π v ℓ) =
      (χ (linearEquivDetUnit h.1) : ℂ) *
        doublingZetaIntegral μ f.1
          (matrixCoeff π (π h⁻¹ v) (π.dual h⁻¹ ℓ)) := by
  have hdiag : doublingDiagEmbed σ H h = doublingEmbed σ H (h, h) := by
    apply Subtype.ext; ext ⟨x, y⟩ <;> simp [doublingDiagEmbed_apply, doublingEmbed_apply]
  rw [hdiag]
  exact doublingZetaIntegral_equivariant μ hσ hσ_abs hH hnd s χ f π v ℓ h h

/-- Underlying function of the open-orbit section supported on $P(W^\square) \cdot \iota(U(W), 1)$
extending any function $\Phi : U(W) \to \mathbb{C}$ by left $P(W^\square)$-equivariance. -/
noncomputable def openOrbitSectionFun (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (Φ : UnitaryGroup σ H → ℂ)
    (x : UnitaryGroup σ (doubledHermitianForm σ H)) : ℂ := by
  classical
  exact if h : ∃ (p : siegelParabolic σ H) (g : UnitaryGroup σ H),
      x = p.1 * doublingLeftEmbed σ H g then
    siegelParabolicChar σ H s χ h.choose * Φ h.choose_spec.choose
  else 0

omit [FiniteDimensional E W] in
private theorem openOrbitSectionFun_apply_mul (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (Φ : UnitaryGroup σ H → ℂ)
    (p : siegelParabolic σ H) (g : UnitaryGroup σ H) :
    openOrbitSectionFun σ H s χ Φ (p.1 * doublingLeftEmbed σ H g) =
      siegelParabolicChar σ H s χ p * Φ g := by
  classical
  rw [openOrbitSectionFun]
  split_ifs with hex
  · have heq : (hex.choose, hex.choose_spec.choose) = (p, g) :=
      siegelParabolic_mul_doublingLeftEmbed_injective σ H hex.choose_spec.choose_spec.symm
    congr 1
    · exact congrArg (siegelParabolicChar σ H s χ) (congrArg Prod.fst heq)
    · exact congrArg Φ (congrArg Prod.snd heq)
  · exact absurd ⟨p, g, rfl⟩ hex

omit [FiniteDimensional E W] in
/-- The open-orbit extension of any $\Phi : U(W) \to \mathbb{C}$ is an exact section in the
degenerate principal series $I(s, \chi)$ for every $s \in \mathbb{C}$. -/
noncomputable def openOrbitSection (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (Φ : UnitaryGroup σ H → ℂ) :
    SiegelIndSection σ H s χ :=
  ⟨openOrbitSectionFun σ H s χ Φ, mem_siegelIndSection_iff.mpr fun p x ↦ by
    classical
    by_cases hx : ∃ (q : siegelParabolic σ H) (g : UnitaryGroup σ H),
        x = q.1 * doublingLeftEmbed σ H g
    · rcases hx with ⟨q, g, rfl⟩
      have hmul : p.1 * (q.1 * doublingLeftEmbed σ H g) =
          (p * q).1 * doublingLeftEmbed σ H g := by simp [mul_assoc]
      rw [hmul, openOrbitSectionFun_apply_mul, openOrbitSectionFun_apply_mul,
        siegelParabolicChar_mul, mul_assoc]
    · have hpx : ¬ ∃ (q : siegelParabolic σ H) (g : UnitaryGroup σ H),
          p.1 * x = q.1 * doublingLeftEmbed σ H g := by
        rintro ⟨q, g, hEq⟩
        refine hx ⟨p⁻¹ * q, g, ?_⟩
        calc x = p.1⁻¹ * (p.1 * x) := by simp
          _ = p.1⁻¹ * (q.1 * doublingLeftEmbed σ H g) := by rw [hEq]
          _ = (p⁻¹ * q).1 * doublingLeftEmbed σ H g := by simp [mul_assoc]
      rw [openOrbitSectionFun, dite_eq_right_iff.mpr fun h ↦ absurd h hpx,
        openOrbitSectionFun, dite_eq_right_iff.mpr fun h ↦ absurd h hx, mul_zero]⟩

omit [FiniteDimensional E W] in
/-- Evaluation of `openOrbitSection` on the open orbit $P(W^\square) \cdot \iota(U(W), 1)$. -/
@[simp, grind =]
theorem openOrbitSection_apply_mul (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (Φ : UnitaryGroup σ H → ℂ)
    (p : siegelParabolic σ H) (g : UnitaryGroup σ H) :
    (openOrbitSection σ H s χ Φ).1 (p.1 * doublingLeftEmbed σ H g) =
      siegelParabolicChar σ H s χ p * Φ g :=
  openOrbitSectionFun_apply_mul σ H s χ Φ p g

omit [FiniteDimensional E W] in
/-- Restriction of `openOrbitSection` to $\iota(U(W) \times \{1\})$ recovers $\Phi$ identically,
independent of $s$ and $\chi$. -/
@[simp, grind =]
theorem openOrbitSection_apply_doublingLeftEmbed (σ : E ≃+* E)
    (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) (s : ℂ) (χ : Eˣ →* ℂˣ)
    (Φ : UnitaryGroup σ H → ℂ) (g : UnitaryGroup σ H) :
    (openOrbitSection σ H s χ Φ).1 (doublingLeftEmbed σ H g) = Φ g := by
  have h := openOrbitSection_apply_mul σ H s χ Φ 1 g
  simpa only [OneMemClass.coe_one, one_mul, siegelParabolicChar_one] using h

omit [FiniteDimensional E W] in
/-- The doubling zeta integral of `openOrbitSection σ H s χ Φ` is identically independent of $s$
and $\chi$. -/
theorem openOrbitSection_doublingZeta_eq [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    (s : ℂ) (χ : Eˣ →* ℂˣ) (Φ φ : UnitaryGroup σ H → ℂ) :
    doublingZetaIntegral μ (openOrbitSection σ H s χ Φ).1 φ =
      ∫ g : UnitaryGroup σ H, Φ g * φ g ∂μ := by
  rw [doublingZetaIntegral_def]
  congr 1; ext g; rw [openOrbitSection_apply_doublingLeftEmbed]

omit [FiniteDimensional E W] in
/-- Nonvanishing of good sections at every $s \in \mathbb{C}$: for every $s \in \mathbb{C}$ and
$\chi : E^\times \to \mathbb{C}^\times$, there exists an explicit section $f_s \in I(s, \chi)$
whose doubling zeta integral equals the nonzero $s$-independent constant
$\mu_{\mathbb{R}}(K_0) \cdot \ell(v)$. -/
theorem exists_siegelIndSection_doublingZeta_ne_zero [MeasurableSpace (UnitaryGroup σ H)]
    (μ : MeasureTheory.Measure (UnitaryGroup σ H))
    {K₀ : Set (UnitaryGroup σ H)} (hK₀_meas : MeasurableSet K₀)
    (hK₀_pos : 0 < μ K₀) (hK₀_fin : μ K₀ ≠ ⊤)
    (π : Representation ℂ (UnitaryGroup σ H) V) {v : V} {ℓ : Module.Dual ℂ V}
    (hfix : ∀ g ∈ K₀, π g v = v) (hℓv : ℓ v ≠ 0) (s : ℂ) (χ : Eˣ →* ℂˣ) :
    ∃ f : SiegelIndSection σ H s χ,
      doublingZetaIntegral μ f.1 (matrixCoeff π v ℓ) = (μ.real K₀ : ℂ) * ℓ v ∧
        doublingZetaIntegral μ f.1 (matrixCoeff π v ℓ) ≠ 0 := by
  refine ⟨openOrbitSection σ H s χ (K₀.indicator (fun _ ↦ (1 : ℂ))), ?_⟩
  rw [openOrbitSection_doublingZeta_eq]
  have h := exists_goodSection_doublingZeta_ne_zero μ hK₀_meas hK₀_pos hK₀_fin π hfix hℓv
  exact ⟨h.1, h.1.symm ▸ h.2⟩

end LocalFieldEquivariance

end DoublingZetaIntegral

/-! ### 3. Uniqueness of Equivariant Pairings and Local Functional Equation -/

section LocalFunctionalEquation

section UnitaryDetChar

variable {E : Type u} [Field E] {W : Type v} [AddCommGroup W] [Module E W]
  [FiniteDimensional E W]

/-- For every unitary element $h \in U(W, H)$, the conjugate-inverse character $(\chi^c)^{-1}$
evaluates identically to $\chi$ on $\det h$, because $\det(h)\,\sigma(\det h) = 1$. -/
theorem conjInvChar_det_unitary_eq
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) (χ : Eˣ →* ℂˣ) (h : UnitaryGroup σ H) :
    conjInvChar σ χ (linearEquivDetUnit h.1) = χ (linearEquivDetUnit h.1) := by
  have hmul : linearEquivDetUnit h.1 * Units.map σ.toMonoidHom (linearEquivDetUnit h.1) = 1 := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map, coe_linearEquivDetUnit, Units.val_one]
    exact det_unitary_mul_sigma_eq_one hσ hH hnd h
  have hsig : Units.map σ.toMonoidHom (linearEquivDetUnit h.1) = (linearEquivDetUnit h.1)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  rw [conjInvChar_apply, hsig, map_inv, inv_inv]

/-- The $(U(W) \times U(W))$-twist character $(h_1, h_2) \mapsto \chi(\det h_2)$ appearing in the
equivariance law of the local doubling zeta integral. -/
noncomputable def siegelDoublingTwist (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (χ : Eˣ →* ℂˣ) : UnitaryGroup σ H × UnitaryGroup σ H →* ℂˣ where
  toFun p := χ (linearEquivDetUnit p.2.1)
  map_one' := by simp
  map_mul' _ _ := by simp [linearEquivDetUnit_mul, map_mul]

omit [FiniteDimensional E W] in
/-- Evaluation of `siegelDoublingTwist`. -/
@[simp, grind =]
theorem siegelDoublingTwist_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (χ : Eˣ →* ℂˣ) (h₁ h₂ : UnitaryGroup σ H) :
    siegelDoublingTwist σ H χ (h₁, h₂) = χ (linearEquivDetUnit h₂.1) := by rfl

/-- The $(U(W) \times U(W))$-twist character is invariant under $\chi \mapsto (\chi^c)^{-1}$. -/
theorem siegelDoublingTwist_conjInvChar
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) (χ : Eˣ →* ℂˣ) :
    siegelDoublingTwist σ H (conjInvChar σ χ) = siegelDoublingTwist σ H χ := by
  ext ⟨_, h₂⟩
  exact congrArg Units.val (conjInvChar_det_unitary_eq hσ hH hnd χ h₂)

end UnitaryDetChar

section EquivariantPairings

/-- The $\mathbb{C}$-vector space of $(G \times G)$-equivariant bilinear pairings
$Z : I \to_{\mathbb{C}} M \to_{\mathbb{C}} \mathbb{C}$ twisted by a character
$\eta : G \times G \to \mathbb{C}^\times$, satisfying
$Z(\rho_I(g) f, c) = \eta(g) \, Z(f, \rho_M(g^{-1}) c)$. -/
def DoublingBilinearSpace {G : Type u} [Group G]
    {I : Type v} [AddCommGroup I] [Module ℂ I]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (ρI : Representation ℂ (G × G) I) (ρM : Representation ℂ (G × G) M)
    (η : G × G →* ℂˣ) : Submodule ℂ (I →ₗ[ℂ] M →ₗ[ℂ] ℂ) where
  carrier := {Z | ∀ (g : G × G) (f : I) (c : M), Z (ρI g f) c = (η g : ℂ) * Z f (ρM g⁻¹ c)}
  add_mem' {Z₁ Z₂} h₁ h₂ g f c := by
    simp only [LinearMap.add_apply, h₁ g f c, h₂ g f c]; ring
  zero_mem' _ _ _ := by simp
  smul_mem' _ {_} hZ g f c := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hZ g f c]; ring

/-- Membership criterion for `DoublingBilinearSpace`. -/
@[simp, grind =]
theorem mem_doublingBilinearSpace_iff {G : Type u} [Group G]
    {I : Type v} [AddCommGroup I] [Module ℂ I]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    {ρI : Representation ℂ (G × G) I} {ρM : Representation ℂ (G × G) M}
    {η : G × G →* ℂˣ} {Z : I →ₗ[ℂ] M →ₗ[ℂ] ℂ} :
    Z ∈ DoublingBilinearSpace ρI ρM η ↔
      ∀ (g : G × G) (f : I) (c : M), Z (ρI g f) c = (η g : ℂ) * Z f (ρM g⁻¹ c) := by rfl

/-- Proportionality predicate between two bilinear pairings $Z_1, Z_2 : I \times M \to \mathbb{C}$
with proportionality scalar $\gamma \in \mathbb{C}$. -/
def IsDoublingProportional {I : Type v} [AddCommGroup I] [Module ℂ I]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (Z₁ Z₂ : I →ₗ[ℂ] M →ₗ[ℂ] ℂ) (γ : ℂ) : Prop :=
  ∀ (f : I) (c : M), Z₂ f c = γ * Z₁ f c

/-- Unfolding lemma for `IsDoublingProportional`. -/
theorem isDoublingProportional_iff {I : Type v} [AddCommGroup I] [Module ℂ I]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (Z₁ Z₂ : I →ₗ[ℂ] M →ₗ[ℂ] ℂ) (γ : ℂ) :
    IsDoublingProportional Z₁ Z₂ γ ↔ ∀ (f : I) (c : M), Z₂ f c = γ * Z₁ f c := Iff.rfl

/-- Multiplicity-one proportionality (rank formulation): in any $\mathbb{C}$-subspace $S$ of rank
at most $1$, any element $Z_2 \in S$ is a unique scalar multiple of any nonzero $Z_1 \in S$. -/
theorem existsUnique_proportionality_of_rank_le_one {B : Type u} [AddCommGroup B] [Module ℂ B]
    (S : Submodule ℂ B) (hrank : Module.rank ℂ S ≤ 1) {Z₁ Z₂ : S} (hZ₁ : Z₁ ≠ 0) :
    ∃! Γ : ℂ, Z₂ = Γ • Z₁ := by
  have hfin : Module.Finite ℂ S := by
    rw [← Module.rank_lt_aleph0_iff]
    exact lt_of_le_of_lt hrank Cardinal.one_lt_aleph0
  have hfr : Module.finrank ℂ S ≤ 1 := by
    have hcard : (Module.finrank ℂ S : Cardinal) ≤ (1 : ℕ) := by
      rw [Module.finrank_eq_rank ℂ S, Nat.cast_one]; exact hrank
    exact_mod_cast hcard
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℂ) (V := S)).mp hfr
  obtain ⟨c₁, hc₁⟩ := hv Z₁
  obtain ⟨c₂, hc₂⟩ := hv Z₂
  have hc₁_ne : c₁ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc₁; exact hZ₁ hc₁.symm
  refine ⟨c₂ * c₁⁻¹, ?_, ?_⟩
  · calc Z₂ = c₂ • v := hc₂.symm
      _ = (c₂ * c₁⁻¹ * c₁) • v := by rw [mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
      _ = (c₂ * c₁⁻¹) • (c₁ • v) := by rw [smul_smul]
      _ = (c₂ * c₁⁻¹) • Z₁ := by rw [hc₁]
  · intro Γ hΓ
    have hdiff : (Γ - c₂ * c₁⁻¹) • Z₁ = 0 := by
      rw [sub_smul, ← hΓ, ← hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one, hc₂,
        sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hZ₁)

/-- Multiplicity-one proportionality (`finrank` formulation): in any finite-dimensional
$\mathbb{C}$-subspace $S$ with $\dim_{\mathbb{C}} S \le 1$, every $Z_2 \in S$ is a unique scalar
multiple of any nonzero $Z_1 \in S$. -/
theorem existsUnique_proportionality_of_finrank_le_one {B : Type u} [AddCommGroup B] [Module ℂ B]
    (S : Submodule ℂ B) [Module.Finite ℂ S] (hdim : Module.finrank ℂ S ≤ 1)
    {Z₁ Z₂ : S} (hZ₁ : Z₁ ≠ 0) :
    ∃! Γ : ℂ, Z₂ = Γ • Z₁ := by
  have hrank : Module.rank ℂ S ≤ 1 := by
    rw [← Module.finrank_eq_rank ℂ S]; exact_mod_cast hdim
  exact existsUnique_proportionality_of_rank_le_one S hrank hZ₁

/-- Equivariance preservation under the Siegel intertwining operator $M^*$: if
$M^* : I(s, \chi) \to I(-s, (\chi^c)^{-1})$ is $U(W^\square)$-equivariant and $Z_{-}$ is
$(U(W) \times U(W))$-equivariant on $I(-s, (\chi^c)^{-1})$, then $Z_{-} \circ M^*$ lies in the
exact same $(U(W) \times U(W))$-equivariant pairing space on $I(s, \chi)$ with the same twist
character $\chi \circ \det_2$. -/
theorem doublingPairing_comp_intertwining
    {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {W : Type v} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H)
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (ρM : Representation ℂ (UnitaryGroup σ H × UnitaryGroup σ H) M)
    (s : ℂ) (χ : Eˣ →* ℂˣ)
    (Mstar : SiegelIndSection σ H s χ →ₗ[ℂ] SiegelIndSection σ H (-s) (conjInvChar σ χ))
    (hM : ∀ (g : UnitaryGroup σ (doubledHermitianForm σ H)) (f : SiegelIndSection σ H s χ),
      Mstar (siegelIndRep σ H s χ g f) =
        siegelIndRep σ H (-s) (conjInvChar σ χ) g (Mstar f))
    {Z_neg : SiegelIndSection σ H (-s) (conjInvChar σ χ) →ₗ[ℂ] M →ₗ[ℂ] ℂ}
    (hZ : Z_neg ∈ DoublingBilinearSpace
      ((siegelIndRep σ H (-s) (conjInvChar σ χ)).comp (doublingEmbed σ H))
      ρM (siegelDoublingTwist σ H (conjInvChar σ χ))) :
    Z_neg.comp Mstar ∈ DoublingBilinearSpace
      ((siegelIndRep σ H s χ).comp (doublingEmbed σ H))
      ρM (siegelDoublingTwist σ H χ) := by
  rw [mem_doublingBilinearSpace_iff] at hZ ⊢
  intro g f c
  change Z_neg (Mstar (siegelIndRep σ H s χ (doublingEmbed σ H g) f)) c =
    (siegelDoublingTwist σ H χ g : ℂ) * Z_neg (Mstar f) (ρM g⁻¹ c)
  rw [hM (doublingEmbed σ H g) f]
  have hstep := hZ g (Mstar f) c
  rw [siegelDoublingTwist_conjInvChar hσ hH hnd χ] at hstep
  exact hstep

/-- Extraction of the local doubling gamma factor $\gamma = c_\pi(-1)^{-1} \Gamma$ from the
proportionality scalar $\Gamma$ and the central sign $c_\pi(-1)$. -/
noncomputable def localDoublingGammaFromProp (c_neg1 Γ : ℂ) : ℂ :=
  c_neg1⁻¹ * Γ

/-- Unfolding lemma for `localDoublingGammaFromProp`. -/
@[simp, grind =]
theorem localDoublingGammaFromProp_def (c_neg1 Γ : ℂ) :
    localDoublingGammaFromProp c_neg1 Γ = c_neg1⁻¹ * Γ := by rfl

/-- Local doubling functional equation: given proportionality $Z_{-} \circ M^* = \Gamma \cdot Z_{+}$
and nonzero central scalar $c_\pi(-1)$, the extracted gamma factor
$\gamma = c_\pi(-1)^{-1} \Gamma$ satisfies
$Z_{-}(M^* f, c) = c_\pi(-1) \cdot \gamma \cdot Z_{+}(f, c)$. -/
theorem local_doubling_functional_eq
    {I₁ : Type u} [AddCommGroup I₁] [Module ℂ I₁]
    {I₂ : Type v} [AddCommGroup I₂] [Module ℂ I₂]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (Z_pos : I₁ →ₗ[ℂ] M →ₗ[ℂ] ℂ) (Z_neg : I₂ →ₗ[ℂ] M →ₗ[ℂ] ℂ) (Mstar : I₁ →ₗ[ℂ] I₂)
    {c_neg1 Γ : ℂ} (hc : c_neg1 ≠ 0)
    (hprop : IsDoublingProportional Z_pos (Z_neg.comp Mstar) Γ) (f : I₁) (c : M) :
    Z_neg (Mstar f) c = c_neg1 * localDoublingGammaFromProp c_neg1 Γ * Z_pos f c := by
  have h : Z_neg (Mstar f) c = Γ * Z_pos f c := hprop f c
  rw [h, localDoublingGammaFromProp_def, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Existence and uniqueness of the local doubling gamma factor from multiplicity-one of
$(U(W) \times U(W))$-equivariant pairings and $U(W^\square)$-equivariance of $M^*$. -/
theorem existsUnique_local_doubling_functional_eq
    {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {W : Type v} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H)
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (ρM : Representation ℂ (UnitaryGroup σ H × UnitaryGroup σ H) M)
    (s : ℂ) (χ : Eˣ →* ℂˣ)
    (Mstar : SiegelIndSection σ H s χ →ₗ[ℂ] SiegelIndSection σ H (-s) (conjInvChar σ χ))
    (hM : ∀ (g : UnitaryGroup σ (doubledHermitianForm σ H)) (f : SiegelIndSection σ H s χ),
      Mstar (siegelIndRep σ H s χ g f) =
        siegelIndRep σ H (-s) (conjInvChar σ χ) g (Mstar f))
    (Z_pos : SiegelIndSection σ H s χ →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (hZ_pos_mem : Z_pos ∈ DoublingBilinearSpace
      ((siegelIndRep σ H s χ).comp (doublingEmbed σ H)) ρM (siegelDoublingTwist σ H χ))
    (hZ_pos_ne : Z_pos ≠ 0)
    (Z_neg : SiegelIndSection σ H (-s) (conjInvChar σ χ) →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (hZ_neg_mem : Z_neg ∈ DoublingBilinearSpace
      ((siegelIndRep σ H (-s) (conjInvChar σ χ)).comp (doublingEmbed σ H))
      ρM (siegelDoublingTwist σ H (conjInvChar σ χ)))
    (hrank : Module.rank ℂ (DoublingBilinearSpace
      ((siegelIndRep σ H s χ).comp (doublingEmbed σ H)) ρM (siegelDoublingTwist σ H χ)) ≤ 1)
    {c_neg1 : ℂ} (hc : c_neg1 ≠ 0) :
    ∃! γ : ℂ, ∀ (f : SiegelIndSection σ H s χ) (c : M),
      Z_neg (Mstar f) c = c_neg1 * γ * Z_pos f c := by
  set S := DoublingBilinearSpace
    ((siegelIndRep σ H s χ).comp (doublingEmbed σ H)) ρM (siegelDoublingTwist σ H χ)
  have hcomp_mem : Z_neg.comp Mstar ∈ S :=
    doublingPairing_comp_intertwining hσ hH hnd ρM s χ Mstar hM hZ_neg_mem
  have hZ₁_ne : (⟨Z_pos, hZ_pos_mem⟩ : S) ≠ 0 := fun h0 ↦ hZ_pos_ne (congrArg Subtype.val h0)
  obtain ⟨Γ, hΓ, hΓ_uniq⟩ := existsUnique_proportionality_of_rank_le_one S hrank
    (Z₁ := ⟨Z_pos, hZ_pos_mem⟩) (Z₂ := ⟨Z_neg.comp Mstar, hcomp_mem⟩) hZ₁_ne
  refine ⟨localDoublingGammaFromProp c_neg1 Γ, fun f c ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hprop : IsDoublingProportional Z_pos (Z_neg.comp Mstar) Γ := fun f' c' ↦ by
      have heq := congrArg (fun x : S ↦ (x.1 f') c') hΓ
      simpa only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul] using heq
    exact local_doubling_functional_eq Z_pos Z_neg Mstar hc hprop f c
  · have hsmul : (⟨Z_neg.comp Mstar, hcomp_mem⟩ : S) = (c_neg1 * γ) • ⟨Z_pos, hZ_pos_mem⟩ := by
      apply Subtype.ext; ext f c
      simpa only [LinearMap.comp_apply, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
        using hγ f c
    rw [localDoublingGammaFromProp_def, ← hΓ_uniq (c_neg1 * γ) hsmul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]

/-- Involutivity of the normalized Siegel intertwining operator ($M^*_2 \circ M^*_1 = \mathrm{id}$)
together with $c_\pi(-1)^2 = 1$ and a nonvanishing good section implies the local functional
equation $\gamma_2 \cdot \gamma_1 = 1$. -/
theorem doublingGamma_mul_inv_of_involutive
    {I₁ : Type u} [AddCommGroup I₁] [Module ℂ I₁]
    {I₂ : Type v} [AddCommGroup I₂] [Module ℂ I₂]
    {M : Type w} [AddCommGroup M] [Module ℂ M]
    (M₁ : I₁ →ₗ[ℂ] I₂) (M₂ : I₂ →ₗ[ℂ] I₁) (hinv : M₂.comp M₁ = LinearMap.id)
    (Z₁ : I₁ →ₗ[ℂ] M →ₗ[ℂ] ℂ) (Z₂ : I₂ →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    {c_neg1 γ₁ γ₂ : ℂ} (hcsq : c_neg1 ^ 2 = 1)
    (hfe₁ : ∀ (f : I₁) (c : M), Z₂ (M₁ f) c = c_neg1 * γ₁ * Z₁ f c)
    (hfe₂ : ∀ (f : I₂) (c : M), Z₁ (M₂ f) c = c_neg1 * γ₂ * Z₂ f c)
    (hne : ∃ (f : I₁) (c : M), Z₁ f c ≠ 0) :
    γ₂ * γ₁ = 1 := by
  rcases hne with ⟨f, c, hfc⟩
  have hcomp : M₂ (M₁ f) = f := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg (fun T : I₁ →ₗ[ℂ] I₁ ↦ T f) hinv
  have heq : Z₁ f c = (γ₂ * γ₁) * Z₁ f c := by
    calc Z₁ f c = Z₁ (M₂ (M₁ f)) c := by rw [hcomp]
      _ = c_neg1 * γ₂ * Z₂ (M₁ f) c := hfe₂ (M₁ f) c
      _ = c_neg1 * γ₂ * (c_neg1 * γ₁ * Z₁ f c) := by rw [hfe₁ f c]
      _ = c_neg1 ^ 2 * (γ₂ * γ₁) * Z₁ f c := by ring
      _ = (γ₂ * γ₁) * Z₁ f c := by rw [hcsq, one_mul]
  have hdiff : (γ₂ * γ₁ - 1) * Z₁ f c = 0 := by
    calc (γ₂ * γ₁ - 1) * Z₁ f c = (γ₂ * γ₁) * Z₁ f c - Z₁ f c := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfc)

end EquivariantPairings

end LocalFunctionalEquation

/-! ### 4. Rationality in $q^{-s}$ and Meromorphic Continuation -/

section RationalityAndMeromorphy

/-- A function $F : \mathbb{C} \to \mathbb{C}$ is rational in $q^{-s}$ if there exist polynomials
$P, Q \in \mathbb{C}[X]$ with $Q \ne 0$ such that $F(s) = P(q^{-s}) / Q(q^{-s})$ whenever
$Q(q^{-s}) \ne 0$. -/
def IsRationalInQPow (q : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    ∀ s : ℂ, Q.eval ((q : ℂ) ^ (-s)) ≠ 0 →
      F s = P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))

/-- Unfolding lemma for `IsRationalInQPow`. -/
theorem isRationalInQPow_iff (q : ℝ) (F : ℂ → ℂ) :
    IsRationalInQPow q F ↔
      ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
        ∀ s : ℂ, Q.eval ((q : ℂ) ^ (-s)) ≠ 0 →
          F s = P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s)) := Iff.rfl

private lemma cpow_ofReal_ne_zero {q : ℝ} (hq : 0 < q) (z : ℂ) : (q : ℂ) ^ z ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')]; exact Complex.exp_ne_zero _

private lemma cpow_neg_pow_nat {q : ℝ} (hq : 0 < q) (s : ℂ) (k : ℕ) :
    ((q : ℂ) ^ (-s)) ^ k = (q : ℂ) ^ (-(k : ℂ) * s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
    congr 1; push_cast; ring

private lemma cpow_neg_zpow_real_strictAnti {q : ℝ} (hq : 1 < q) (σ₀ : ℝ) :
    Function.Injective (fun n : ℕ ↦ (q : ℂ) ^ (-((σ₀ + 1 + (n : ℝ) : ℝ) : ℂ))) := by
  intro m n hmn; dsimp only at hmn
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq
  have hcast : ∀ k : ℕ, (q : ℂ) ^ (-((σ₀ + 1 + (k : ℝ) : ℝ) : ℂ)) =
      ((q ^ (-(σ₀ + 1 + (k : ℝ))) : ℝ) : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hq_pos.le]
  rw [hcast m, hcast n] at hmn
  have hexp := (Real.rpow_right_inj hq_pos hq.ne').mp (Complex.ofReal_injective hmn)
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))

private lemma exists_eval_ne_zero_on_halfPlane {q : ℝ} (hq : 1 < q) (σ₀ : ℝ)
    {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    ∃ s : ℂ, σ₀ < s.re ∧ Q.eval ((q : ℂ) ^ (-s)) ≠ 0 := by
  let f : ℕ → ℂ := fun n ↦ (q : ℂ) ^ (-((σ₀ + 1 + (n : ℝ) : ℝ) : ℂ))
  have hinf : (Set.range f).Infinite :=
    Set.infinite_range_of_injective (cpow_neg_zpow_real_strictAnti hq σ₀)
  have hfin : {z : ℂ | Q.eval z = 0}.Finite :=
    (Q.roots.toFinset.finite_toSet).subset fun z hz ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ]; exact hz
  obtain ⟨z, ⟨n, rfl⟩, hz⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨((σ₀ + 1 + (n : ℝ) : ℝ) : ℂ), ?_, hz⟩
  simp only [Complex.ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Every constant function is rational in $q^{-s}$. -/
theorem isRationalInQPow_const (q : ℝ) (c : ℂ) : IsRationalInQPow q (fun _ ↦ c) :=
  ⟨Polynomial.C c, 1, one_ne_zero, fun _ _ ↦ by simp⟩

/-- Every natural power $s \mapsto q^{-ks}$ is rational in $q^{-s}$. -/
theorem isRationalInQPow_qPow {q : ℝ} (hq : 0 < q) (k : ℕ) :
    IsRationalInQPow q (fun s ↦ (q : ℂ) ^ (-(k : ℂ) * s)) :=
  ⟨Polynomial.X ^ k, 1, one_ne_zero, fun s _ ↦ by simp [cpow_neg_pow_nat hq s k]⟩

/-- Every integer power $s \mapsto q^{-ks}$ ($k \in \mathbb{Z}$) is rational in $q^{-s}$. -/
theorem isRationalInQPow_qPow_zpow {q : ℝ} (hq : 0 < q) (k : ℤ) :
    IsRationalInQPow q (fun s ↦ (q : ℂ) ^ (-(k : ℂ) * s)) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using isRationalInQPow_qPow hq m
  · refine ⟨1, Polynomial.X ^ m, pow_ne_zero m Polynomial.X_ne_zero, fun s _ ↦ ?_⟩
    simp only [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      cpow_neg_pow_nat hq s m, one_div, ← Complex.cpow_neg]
    congr 1; push_cast; ring

/-- The sum of two functions rational in $q^{-s}$ is rational in $q^{-s}$. -/
theorem isRationalInQPow_add {q : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRationalInQPow q F₁) (h₂ : IsRationalInQPow q F₂) :
    IsRationalInQPow q (fun s ↦ F₁ s + F₂ s) := by
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hF₁⟩; rcases h₂ with ⟨P₂, Q₂, hQ₂, hF₂⟩
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun s hs ↦ ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add] at hs ⊢
  have hs₁ := left_ne_zero_of_mul hs; have hs₂ := right_ne_zero_of_mul hs
  rw [hF₁ s hs₁, hF₂ s hs₂]; field_simp

/-- The product of two functions rational in $q^{-s}$ is rational in $q^{-s}$. -/
theorem isRationalInQPow_mul {q : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRationalInQPow q F₁) (h₂ : IsRationalInQPow q F₂) :
    IsRationalInQPow q (fun s ↦ F₁ s * F₂ s) := by
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hF₁⟩; rcases h₂ with ⟨P₂, Q₂, hQ₂, hF₂⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun s hs ↦ ?_⟩
  simp only [Polynomial.eval_mul] at hs ⊢
  rw [hF₁ s (left_ne_zero_of_mul hs), hF₂ s (right_ne_zero_of_mul hs)]; ring

/-- The difference of two functions rational in $q^{-s}$ is rational in $q^{-s}$. -/
theorem isRationalInQPow_sub {q : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRationalInQPow q F₁) (h₂ : IsRationalInQPow q F₂) :
    IsRationalInQPow q (fun s ↦ F₁ s - F₂ s) := by
  have hsum := isRationalInQPow_add h₁
    (isRationalInQPow_mul (isRationalInQPow_const q (-1)) h₂)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hsum

/-- The quotient of two functions rational in $q^{-s}$ (with $1 < q$) is rational in $q^{-s}$
whenever the denominator is nonvanishing on some right half-plane $\mathrm{Re}(s) > \sigma_0$. -/
theorem isRationalInQPow_div {q : ℝ} (hq : 1 < q) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRationalInQPow q F₁) (h₂ : IsRationalInQPow q F₂)
    (hF₂_ne : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → F₂ s ≠ 0) :
    IsRationalInQPow q (fun s ↦ F₁ s / F₂ s) := by
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hF₁⟩
  rcases h₂ with ⟨P₂, Q₂, hQ₂, hF₂⟩
  rcases hF₂_ne with ⟨σ₀, hσ₀⟩
  obtain ⟨s₀, hs₀_re, hs₀_Q₂⟩ := exists_eval_ne_zero_on_halfPlane hq σ₀ hQ₂
  have hP₂ : P₂ ≠ 0 := by
    intro h0
    have hval := hF₂ s₀ hs₀_Q₂
    rw [h0, Polynomial.eval_zero, zero_div] at hval
    exact hσ₀ s₀ hs₀_re hval
  refine ⟨P₁ * Q₂ * Q₂, Q₁ * P₂ * Q₂, mul_ne_zero (mul_ne_zero hQ₁ hP₂) hQ₂, fun s hs ↦ ?_⟩
  simp only [Polynomial.eval_mul] at hs ⊢
  have hs₁₂ := left_ne_zero_of_mul hs
  rw [hF₁ s (left_ne_zero_of_mul hs₁₂), hF₂ s (right_ne_zero_of_mul hs)]
  have hP₂s := right_ne_zero_of_mul hs₁₂
  field_simp

/-- Rationality in $q^{-s}$ is preserved under complex shifts $s \mapsto s + a$. -/
theorem isRationalInQPow_shift {q : ℝ} (hq : 0 < q) {F : ℂ → ℂ}
    (hF : IsRationalInQPow q F) (a : ℂ) :
    IsRationalInQPow q (fun s ↦ F (s + a)) := by
  rcases hF with ⟨P, Q, hQ, hPQ⟩
  set c : ℂ := (q : ℂ) ^ (-a)
  have hc : c ≠ 0 := cpow_ofReal_ne_zero hq (-a)
  let L : Polynomial ℂ := Polynomial.C c * Polynomial.X
  have hQ' : Q.comp L ≠ 0 := by
    intro h0
    apply hQ
    apply Polynomial.eq_of_infinite_eval_eq Q 0
    refine Set.infinite_univ.mono fun x _ ↦ ?_
    have hev := congrArg (fun R : Polynomial ℂ ↦ R.eval (c⁻¹ * x)) h0
    simp only [Polynomial.eval_comp, L, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, Polynomial.eval_zero] at hev
    change Q.eval x = (0 : Polynomial ℂ).eval x
    rwa [Polynomial.eval_zero]
  refine ⟨P.comp L, Q.comp L, hQ', fun s hs ↦ ?_⟩
  have hpow : (q : ℂ) ^ (-(s + a)) = c * (q : ℂ) ^ (-s) := by
    rw [show -(s + a) = -a + (-s) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
  have hL : L.eval ((q : ℂ) ^ (-s)) = (q : ℂ) ^ (-(s + a)) := by
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hpow]
  rw [Polynomial.eval_comp, hL] at hs ⊢
  rw [Polynomial.eval_comp, hL]
  exact hPQ (s + a) hs

private noncomputable def recipPoly (d : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)

private lemma eval_recipPoly {d : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ d) {z : ℂ}
    (hz : z ≠ 0) :
    (recipPoly d P).eval z = z ^ d * P.eval z⁻¹ := by
  rw [recipPoly, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  change Polynomial.evalRingHom z (∑ i ∈ Finset.range (d + 1),
    Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : z ^ d * (z⁻¹) ^ i = z ^ (d - i) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hz), ← pow_add, Nat.sub_add_cancel hid]
  calc P.coeff i * z ^ (d - i) = P.coeff i * (z ^ d * (z⁻¹) ^ i) := by rw [hpow]
    _ = z ^ d * (P.coeff i * (z⁻¹) ^ i) := by ring

private lemma recipPoly_ne_zero {d : ℕ} {Q : Polynomial ℂ} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ d) :
    recipPoly d Q ≠ 0 := by
  intro h0
  have hcoeff : (recipPoly d Q).coeff (d - Q.natDegree) = 0 := by rw [h0, Polynomial.coeff_zero]
  rw [recipPoly] at hcoeff
  change Polynomial.lcoeff ℂ (d - Q.natDegree) (∑ i ∈ Finset.range (d + 1),
    Polynomial.C (Q.coeff i) * Polynomial.X ^ (d - i)) = 0 at hcoeff
  rw [map_sum] at hcoeff
  have hsum : ∑ i ∈ Finset.range (d + 1),
      Polynomial.lcoeff ℂ (d - Q.natDegree)
        (Polynomial.C (Q.coeff i) * Polynomial.X ^ (d - i)) =
      Q.coeff Q.natDegree := by
    rw [Finset.sum_eq_single Q.natDegree]
    · simp
    · intro i hi hne
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with heq
      · exact absurd (by omega) hne
      · simp
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg)) hmem
  rw [hsum] at hcoeff
  exact Polynomial.leadingCoeff_ne_zero.mpr hQ hcoeff

/-- Rationality in $q^{-s}$ is preserved under negation $s \mapsto -s$. -/
theorem isRationalInQPow_neg {q : ℝ} (hq : 0 < q) {F : ℂ → ℂ}
    (hF : IsRationalInQPow q F) :
    IsRationalInQPow q (fun s ↦ F (-s)) := by
  rcases hF with ⟨P, Q, hQ, hPQ⟩
  set d := max P.natDegree Q.natDegree
  have hPdeg : P.natDegree ≤ d := le_max_left _ _
  have hQdeg : Q.natDegree ≤ d := le_max_right _ _
  refine ⟨recipPoly d P, recipPoly d Q, recipPoly_ne_zero hQ hQdeg, fun s hs ↦ ?_⟩
  set z : ℂ := (q : ℂ) ^ (-s)
  have hz : z ≠ 0 := cpow_ofReal_ne_zero hq (-s)
  have hz_inv : z⁻¹ = (q : ℂ) ^ (-(-s)) := by
    simp only [z, ← Complex.cpow_neg]
  rw [eval_recipPoly hQdeg hz, hz_inv] at hs
  have hQ_ne : Q.eval ((q : ℂ) ^ (-(-s))) ≠ 0 := right_ne_zero_of_mul hs
  rw [eval_recipPoly hPdeg hz, eval_recipPoly hQdeg hz, hz_inv,
    mul_div_mul_left _ _ (pow_ne_zero d hz)]
  exact hPQ (-s) hQ_ne

/-- Rationality in $q^{-s}$ is preserved under the functional-equation reflection
$s \mapsto 1 - s$. -/
theorem isRationalInQPow_one_sub {q : ℝ} (hq : 0 < q) {F : ℂ → ℂ}
    (hF : IsRationalInQPow q F) :
    IsRationalInQPow q (fun s ↦ F (1 - s)) := by
  have h := isRationalInQPow_shift hq (isRationalInQPow_neg hq hF) (-1)
  have heq : (fun s : ℂ ↦ F (-(s + (-1)))) = fun s : ℂ ↦ F (1 - s) := by ext s; congr 1; ring
  rwa [heq] at h

section LocalTateRationality

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every local Tate Euler factor $s \mapsto L_F(s, \chi)$ is rational in $q_F^{-s}$. -/
theorem isRationalInQPow_tateEulerFactor (χ : PontryaginDual Fˣ) :
    IsRationalInQPow (Nat.card 𝓀[F] : ℝ) (tateEulerFactor χ) := by
  by_cases hχ : IsUnramifiedChar χ
  · refine ⟨1, 1 - Polynomial.C (frobEigenval χ) * Polynomial.X, ?_, fun s _ ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun R : Polynomial ℂ ↦ R.eval 0) h0
      simp at h1
    · rw [tateEulerFactor_of_isUnramified hχ s]; simp [one_div]
  · have heq : tateEulerFactor χ = fun _ ↦ (1 : ℂ) := by
      ext s; exact tateEulerFactor_of_not_isUnramified hχ s
    rw [heq]; exact isRationalInQPow_const _ 1

/-- Every local Tate epsilon factor $s \mapsto \varepsilon_F(s, \chi, \psi)$ is rational in
$q_F^{-s}$. -/
theorem isRationalInQPow_tateEpsilonFactor (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) :
    IsRationalInQPow (Nat.card 𝓀[F] : ℝ) (tateEpsilonFactor ψ χ) := by
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one one_lt_residueCard_real
  have hq_ne : ((Nat.card 𝓀[F] : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hq_pos.ne'
  by_cases hχ : IsUnramifiedChar χ
  · set c : ℂ := (frobEigenval χ) ^ (-addCharCond ψ) *
      ((Nat.card 𝓀[F] : ℕ) : ℂ) ^ (-(addCharCond ψ : ℂ) / 2)
    have hfun : tateEpsilonFactor ψ χ =
        fun s ↦ c * ((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-((-addCharCond ψ : ℤ) : ℂ) * s) := by
      ext s
      rw [tateEpsilonFactor_of_isUnramified ψ hχ s]
      simp only [c, mul_assoc, Complex.ofReal_natCast]
      congr 1
      rw [← Complex.cpow_add _ _ hq_ne]
      congr 1; push_cast; ring
    rw [hfun]
    exact isRationalInQPow_mul (isRationalInQPow_const _ c)
      (isRationalInQPow_qPow_zpow hq_pos (-addCharCond ψ))
  · have hf : 1 ≤ charConductor χ := by
      have h0 : charConductor χ ≠ 0 := fun h0 ↦ hχ ((charConductor_eq_zero_iff χ).mp h0)
      omega
    set m : ℤ := (charConductor χ : ℤ) - addCharCond ψ
    set c : ℂ := ((Nat.card 𝓀[F] : ℕ) : ℂ) ^ ((m : ℂ) / 2) * tateGaussSum ψ χ
    have hfun : tateEpsilonFactor ψ χ =
        fun s ↦ c * ((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(m : ℂ) * s) := by
      ext s
      rw [tateEpsilonFactor_of_ramified ψ hf s]
      simp only [c, m, Complex.ofReal_natCast]
      have hcpow :
          ((Nat.card 𝓀[F] : ℕ) : ℂ) ^
            ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s)) =
          ((Nat.card 𝓀[F] : ℕ) : ℂ) ^
            ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) / 2) *
          ((Nat.card 𝓀[F] : ℕ) : ℂ) ^
            (-(((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * s) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      rw [hcpow]; ring
    rw [hfun]
    exact isRationalInQPow_mul (isRationalInQPow_const _ c) (isRationalInQPow_qPow_zpow hq_pos m)

/-- Every local Tate gamma factor $s \mapsto \gamma_F(s, \chi, \psi)$ is rational in $q_F^{-s}$. -/
theorem isRationalInQPow_tateGammaFactor (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) :
    IsRationalInQPow (Nat.card 𝓀[F] : ℝ) (tateGammaFactor ψ χ) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := one_lt_residueCard_real
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one hq
  have hfun : tateGammaFactor ψ χ =
      fun s ↦ (tateEpsilonFactor ψ χ s * tateEulerFactor χ⁻¹ (1 - s)) /
        tateEulerFactor χ s := by
    ext s; exact tateGammaFactor_def ψ χ s
  rw [hfun]
  exact isRationalInQPow_div hq
    (isRationalInQPow_mul (isRationalInQPow_tateEpsilonFactor ψ χ)
      (isRationalInQPow_one_sub hq_pos (isRationalInQPow_tateEulerFactor χ⁻¹)))
    (isRationalInQPow_tateEulerFactor χ)
    ⟨0, fun s hs ↦ tateEulerFactor_ne_zero_of_re_pos χ hs⟩

end LocalTateRationality

/-- Identity principle / uniqueness of meromorphic continuation for rational functions in $q^{-s}$:
if two rational representations $P_1/Q_1$ and $P_2/Q_2$ agree on a right half-plane
$\mathrm{Re}(s) > \sigma_0$ (for $1 < q$), then $P_1 Q_2 = P_2 Q_1$ and they agree at every
$s \in \mathbb{C}$ where both denominators are nonzero. -/
theorem eq_of_isRationalInQPow_eq_on_halfPlane {q : ℝ} (hq : 1 < q) {F₁ F₂ : ℂ → ℂ}
    {P₁ Q₁ P₂ Q₂ : Polynomial ℂ} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hF₁ : ∀ s : ℂ, Q₁.eval ((q : ℂ) ^ (-s)) ≠ 0 →
      F₁ s = P₁.eval ((q : ℂ) ^ (-s)) / Q₁.eval ((q : ℂ) ^ (-s)))
    (hF₂ : ∀ s : ℂ, Q₂.eval ((q : ℂ) ^ (-s)) ≠ 0 →
      F₂ s = P₂.eval ((q : ℂ) ^ (-s)) / Q₂.eval ((q : ℂ) ^ (-s)))
    (σ₀ : ℝ) (heq : ∀ s : ℂ, σ₀ < s.re → F₁ s = F₂ s) :
    P₁ * Q₂ = P₂ * Q₁ ∧
      ∀ s : ℂ, Q₁.eval ((q : ℂ) ^ (-s)) ≠ 0 → Q₂.eval ((q : ℂ) ^ (-s)) ≠ 0 → F₁ s = F₂ s := by
  let f : ℕ → ℂ := fun n ↦ (q : ℂ) ^ (-((σ₀ + 1 + (n : ℝ) : ℝ) : ℂ))
  have hinf_range : (Set.range f).Infinite :=
    Set.infinite_range_of_injective (cpow_neg_zpow_real_strictAnti hq σ₀)
  have hQ₁₂ : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hfin_roots : {z : ℂ | (Q₁ * Q₂).eval z = 0}.Finite := by
    refine ((Q₁ * Q₂).roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ₁₂]
    exact hz
  have hinf_eq : Set.Infinite {z : ℂ | (P₁ * Q₂).eval z = (P₂ * Q₁).eval z} := by
    refine (hinf_range.sdiff hfin_roots).mono ?_
    rintro z ⟨⟨n, rfl⟩, hz⟩
    simp only [Polynomial.eval_mul] at hz ⊢
    have h1 : Q₁.eval (f n) ≠ 0 := left_ne_zero_of_mul hz
    have h2 : Q₂.eval (f n) ≠ 0 := right_ne_zero_of_mul hz
    set sn : ℂ := ((σ₀ + 1 + (n : ℝ) : ℝ) : ℂ)
    have hre : σ₀ < sn.re := by
      simp only [sn, Complex.ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hEq := heq sn hre
    rw [hF₁ sn h1, hF₂ sn h2] at hEq
    exact (div_eq_div_iff h1 h2).mp hEq
  have hpoly : P₁ * Q₂ = P₂ * Q₁ := Polynomial.eq_of_infinite_eval_eq (P₁ * Q₂) (P₂ * Q₁) hinf_eq
  refine ⟨hpoly, fun s hs₁ hs₂ ↦ ?_⟩
  rw [hF₁ s hs₁, hF₂ s hs₂, div_eq_div_iff hs₁ hs₂]
  simpa only [Polynomial.eval_mul] using
    congrArg (fun R : Polynomial ℂ ↦ R.eval ((q : ℂ) ^ (-s))) hpoly

/-- Existential form of uniqueness of meromorphic continuation for two `IsRationalInQPow` functions
agreeing on a right half-plane. -/
theorem exists_eq_of_isRationalInQPow_eq_on_halfPlane {q : ℝ} (hq : 1 < q) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsRationalInQPow q F₁) (h₂ : IsRationalInQPow q F₂)
    (σ₀ : ℝ) (heq : ∀ s : ℂ, σ₀ < s.re → F₁ s = F₂ s) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ s : ℂ, Q.eval ((q : ℂ) ^ (-s)) ≠ 0 → F₁ s = F₂ s := by
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hF₁⟩
  rcases h₂ with ⟨P₂, Q₂, hQ₂, hF₂⟩
  have hmain := (eq_of_isRationalInQPow_eq_on_halfPlane hq hQ₁ hQ₂ hF₁ hF₂ σ₀ heq).2
  refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun s hs ↦ ?_⟩
  simp only [Polynomial.eval_mul] at hs
  exact hmain s (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs)

/-- Rationality of the local doubling gamma factor $\gamma(s)$ in $q^{-s}$: if the doubling
integrals $s \mapsto Z_{+}(s)$ and $s \mapsto Z_{-}(s)$ are rational in $q^{-s}$, $Z_{+}$ is
nonvanishing on a right half-plane (for instance, constant nonzero via `openOrbitSection`), and
$Z_{-}(s) = c_\pi(-1) \gamma(s) Z_{+}(s)$, then $s \mapsto \gamma(s)$ is rational in $q^{-s}$. -/
theorem isRationalInQPow_doublingGamma {q : ℝ} (hq : 1 < q) {c_neg1 : ℂ} (hc : c_neg1 ≠ 0)
    {Z_pos Z_neg γ : ℂ → ℂ}
    (hZ_pos : IsRationalInQPow q Z_pos) (hZ_neg : IsRationalInQPow q Z_neg)
    (hpos_ne : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → Z_pos s ≠ 0)
    (hfe : ∀ s : ℂ, Z_pos s ≠ 0 → Z_neg s = c_neg1 * γ s * Z_pos s) :
    IsRationalInQPow q γ := by
  rcases hZ_pos with ⟨P₁, Q₁, hQ₁, hF₁⟩
  rcases hZ_neg with ⟨P₂, Q₂, hQ₂, hF₂⟩
  rcases hpos_ne with ⟨σ₀, hσ₀⟩
  obtain ⟨s₀, hs₀_re, hs₀_Q₁⟩ := exists_eval_ne_zero_on_halfPlane hq σ₀ hQ₁
  have hP₁ : P₁ ≠ 0 := by
    intro h0
    have hval := hF₁ s₀ hs₀_Q₁
    rw [h0, Polynomial.eval_zero, zero_div] at hval
    exact hσ₀ s₀ hs₀_re hval
  refine ⟨Polynomial.C c_neg1⁻¹ * P₂ * Q₁ * Q₁, Q₁ * P₁ * Q₂,
    mul_ne_zero (mul_ne_zero hQ₁ hP₁) hQ₂, fun s hs ↦ ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hs ⊢
  have h12 := left_ne_zero_of_mul hs
  have hQ₁s := left_ne_zero_of_mul h12
  have hP₁s := right_ne_zero_of_mul h12
  have hQ₂s := right_ne_zero_of_mul hs
  have hZpos_ne : Z_pos s ≠ 0 := by rw [hF₁ s hQ₁s]; exact div_ne_zero hP₁s hQ₁s
  have hγ : γ s = c_neg1⁻¹ * (Z_neg s / Z_pos s) := by
    calc γ s = c_neg1⁻¹ * ((c_neg1 * γ s * Z_pos s) / Z_pos s) := by field_simp
      _ = c_neg1⁻¹ * (Z_neg s / Z_pos s) := by rw [← hfe s hZpos_ne]
  rw [hγ, hF₁ s hQ₁s, hF₂ s hQ₂s]
  field_simp

private lemma analyticAt_qPow {q : ℝ} (hq : 0 < q) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) s₀ := by
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ ↦ (q : ℂ) ^ (-s)) =
        fun s : ℂ ↦ Complex.exp (Complex.log (q : ℂ) * (-s)) := by
      ext s; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') (-s)
    rw [heq]
    exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id.neg)
  exact hdiff.analyticAt s₀

private lemma analyticAt_poly_eval_qPow {q : ℝ} (hq : 0 < q) (P : Polynomial ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ P.eval ((q : ℂ) ^ (-s))) s₀ := by
  induction P using Polynomial.induction_on' with
  | add p r ihp ihr =>
    have heq : (fun s : ℂ ↦ (p + r).eval ((q : ℂ) ^ (-s))) =
        fun s : ℂ ↦ p.eval ((q : ℂ) ^ (-s)) + r.eval ((q : ℂ) ^ (-s)) := by
      ext s; exact Polynomial.eval_add
    rw [heq]; exact ihp.add ihr
  | monomial n a =>
    have heq : (fun s : ℂ ↦ (Polynomial.monomial n a).eval ((q : ℂ) ^ (-s))) =
        fun s : ℂ ↦ a * ((q : ℂ) ^ (-s)) ^ n := by
      ext s; simp [Polynomial.eval_monomial]
    rw [heq]; exact analyticAt_const.mul ((analyticAt_qPow hq s₀).pow n)

private lemma eventually_poly_eval_qPow_ne_zero {q : ℝ} (hq : 1 < q) {Q : Polynomial ℂ}
    (hQ : Q ≠ 0) (s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, Q.eval ((q : ℂ) ^ (-s)) ≠ 0 := by
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq
  rcases (analyticAt_poly_eval_qPow hq_pos Q s₀).eventually_eq_zero_or_eventually_ne_zero with
    heq0 | hne0
  · exfalso
    rw [Metric.eventually_nhds_iff] at heq0
    rcases heq0 with ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let f : ℕ → ℂ := fun n ↦
      (q : ℂ) ^ (-(s₀ + (((1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) : ℝ) : ℂ)))
    have hinj : Function.Injective f := by
      intro m n hmn
      have hfactor : ∀ k : ℕ, f k =
          (q : ℂ) ^ (-s₀) * ((q ^ (-((1 : ℝ) / ((k + N + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := fun k ↦ by
        simp only [f]
        rw [neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
          ← Complex.ofReal_neg, Complex.ofReal_cpow hq_pos.le]
      rw [hfactor m, hfactor n] at hmn
      have hreal := Complex.ofReal_injective
        (mul_left_cancel₀ (cpow_ofReal_ne_zero hq_pos (-s₀)) hmn)
      have hexp := (Real.rpow_right_inj hq_pos hq.ne').mp hreal
      have hdiv : (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) := by
        linarith
      rw [one_div, one_div, inv_inj] at hdiv
      have hnat : m + N + 1 = n + N + 1 := by exact_mod_cast hdiv
      omega
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hroots : Set.range f ⊆ {z : ℂ | Q.eval z = (0 : Polynomial ℂ).eval z} := by
      rintro z ⟨n, rfl⟩
      simp only [Polynomial.eval_zero]
      apply hball
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hNlt : 1 / ε < ((n + N + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + N + 1)
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ))).mpr
        ((div_lt_iff₀ hε).mp hNlt |>.trans_eq (mul_comm _ _))
    exact hQ (Polynomial.eq_of_infinite_eval_eq Q 0 (hinf.mono hroots))
  · exact hne0

/-- Every function rational in $q^{-s}$ (for $1 < q$) is meromorphic at every $s_0 \in \mathbb{C}$.
-/
theorem meromorphicAt_of_isRationalInQPow {q : ℝ} (hq : 1 < q) {F : ℂ → ℂ}
    (hF : IsRationalInQPow q F) (s₀ : ℂ) :
    MeromorphicAt F s₀ := by
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq
  rcases hF with ⟨P, Q, hQ, hPQ⟩
  have hmer : MeromorphicAt (fun s : ℂ ↦ P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))) s₀ :=
    (analyticAt_poly_eval_qPow hq_pos P s₀).meromorphicAt.div
      (analyticAt_poly_eval_qPow hq_pos Q s₀).meromorphicAt
  refine hmer.congr ?_
  filter_upwards [eventually_poly_eval_qPow_ne_zero hq hQ s₀] with s hs
  exact (hPQ s hs).symm

/-- Every function rational in $q^{-s}$ (for $1 < q$) is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_of_isRationalInQPow {q : ℝ} (hq : 1 < q) {F : ℂ → ℂ}
    (hF : IsRationalInQPow q F) :
    MeromorphicOn F Set.univ :=
  fun s₀ _ ↦ meromorphicAt_of_isRationalInQPow hq hF s₀

end RationalityAndMeromorphy

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for open-orbit good sections and nonvanishing doubling zeta
integrals on $U(1)$ over $\mathbb{Q}_3$: for every $s \in \mathbb{C}$, `openOrbitSection`
produces an explicit section in $I(s, 1)$ whose doubling zeta integral against the trivial
representation equals $1 \ne 0$. -/
theorem openOrbitSection_rat_nonvanishing_witness :
    let σ : ℚ_[3] ≃+* ℚ_[3] := RingEquiv.refl ℚ_[3]
    let H : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3] →ₛₗ[σ.toRingHom] ℚ_[3] := LinearMap.mul ℚ_[3] ℚ_[3]
    let _ : MeasurableSpace (UnitaryGroup σ H) := ⊤
    IsHermitianForm σ H ∧ IsNondegenerateHermitian σ H ∧
      ∀ s : ℂ,
        doublingZetaIntegral MeasureTheory.Measure.count
          (openOrbitSection σ H s 1
            (({(1 : UnitaryGroup σ H)} : Set (UnitaryGroup σ H)).indicator (fun _ ↦ (1 : ℂ)))).1
          (matrixCoeff (1 : Representation ℂ (UnitaryGroup σ H) ℂ) (1 : ℂ) LinearMap.id) = 1 := by
  intro σ H _
  refine ⟨(isHermitianForm_iff σ H).mpr fun x y ↦ mul_comm y x,
    fun x hx ↦ by have h1 := hx 1; change x * 1 = 0 at h1; simpa using h1,
    fun s ↦ ?_⟩
  rw [openOrbitSection_doublingZeta_eq]
  have hK₀_meas : MeasurableSet ({(1 : UnitaryGroup σ H)} : Set (UnitaryGroup σ H)) := trivial
  have hK₀_pos : (0 : ℝ≥0∞) <
      MeasureTheory.Measure.count ({(1 : UnitaryGroup σ H)} : Set (UnitaryGroup σ H)) := by
    rw [MeasureTheory.Measure.count_singleton]; exact zero_lt_one
  have hK₀_fin :
      MeasureTheory.Measure.count ({(1 : UnitaryGroup σ H)} : Set (UnitaryGroup σ H)) ≠ ⊤ := by
    rw [MeasureTheory.Measure.count_singleton]; exact ENNReal.one_ne_top
  have hres := (exists_goodSection_doublingZeta_ne_zero MeasureTheory.Measure.count hK₀_meas
    hK₀_pos hK₀_fin (1 : Representation ℂ (UnitaryGroup σ H) ℂ)
    (v := (1 : ℂ)) (ℓ := LinearMap.id) (fun _ _ ↦ by simp) (by simp)).1
  rw [hres]
  simp [MeasureTheory.measureReal_def]

private lemma tateGamma_padic_three_formula (s : ℂ) (hs : (3 : ℂ) ^ (-s) - (3 : ℂ)⁻¹ ≠ 0) :
    tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ) s =
      ((3 : ℂ) ^ (-s) - ((3 : ℂ) ^ (-s)) ^ 2) / ((3 : ℂ) ^ (-s) - (3 : ℂ)⁻¹) := by
  rw [tateGammaFactor_of_isUnramified_cond_zero (addCharCond_padicStdAddChar 3)
    isUnramifiedChar_one s, inv_one, tateEulerFactor_padic_one, tateEulerFactor_padic_one]
  simp only [Nat.cast_ofNat]
  set X : ℂ := (3 : ℂ) ^ (-s)
  have hX : X ≠ 0 := cpow_ofReal_ne_zero (by norm_num : (0 : ℝ) < 3) (-s)
  have h1ms : (3 : ℂ) ^ (-(1 - s)) = (3 : ℂ)⁻¹ * X⁻¹ := by
    have h3ne : (3 : ℂ) ≠ 0 := by norm_num
    calc (3 : ℂ) ^ (-(1 - s))
        = (3 : ℂ) ^ ((-1 : ℂ) + s) := by congr 1; ring
      _ = (3 : ℂ) ^ (-1 : ℂ) * (3 : ℂ) ^ s := Complex.cpow_add _ _ h3ne
      _ = (3 : ℂ)⁻¹ * X⁻¹ := by
        rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg_one,
          show X⁻¹ = (3 : ℂ) ^ s by rw [← Complex.cpow_neg, neg_neg]]
  rw [h1ms]
  have hden : 1 - (3 : ℂ)⁻¹ * X⁻¹ ≠ 0 := by
    intro h0; apply hs
    have hm := congrArg (fun w : ℂ ↦ X * w) h0
    simp only [mul_sub, mul_one, mul_zero] at hm
    have hmul : X * ((3 : ℂ)⁻¹ * X⁻¹) = (3 : ℂ)⁻¹ := by
      rw [mul_left_comm, mul_inv_cancel₀ hX, mul_one]
    rwa [hmul] at hm
  field_simp

private lemma tateGamma_padic_three_isRational :
    IsRationalInQPow (3 : ℝ)
      (tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ)) := by
  have h := isRationalInQPow_tateGammaFactor (F := ℚ_[3]) (padicStdAddChar 3) 1
  rwa [Padic.natCard_residueField, Nat.cast_ofNat] at h

/-- Concrete witness of rationality in $3^{-s}$, meromorphic continuation on $\mathbb{C}$, explicit
polynomial formula $(X - X^2) / (X - 3^{-1})$, and self-duality at $s = 1/2$ for the local Tate
gamma factor $\gamma_{\mathbb{Q}_3}(s, 1, \psi_3)$. -/
theorem tateGamma_rational_continuation_witness :
    IsRationalInQPow (3 : ℝ) (tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ)) ∧
      MeromorphicOn (tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ)) Set.univ ∧
      (∀ s : ℂ, (Polynomial.X - Polynomial.C ((3 : ℂ)⁻¹)).eval ((3 : ℂ) ^ (-s)) ≠ 0 →
        tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ) s =
          ((Polynomial.X - Polynomial.X ^ 2 : Polynomial ℂ).eval ((3 : ℂ) ^ (-s))) /
            (Polynomial.X - Polynomial.C ((3 : ℂ)⁻¹)).eval ((3 : ℂ) ^ (-s))) ∧
      tateGammaFactor (padicStdAddChar 3) (1 : PontryaginDual ℚ_[3]ˣ) (1 / 2) = 1 := by
  refine ⟨tateGamma_padic_three_isRational,
    meromorphicOn_of_isRationalInQPow (by norm_num : (1 : ℝ) < 3) tateGamma_padic_three_isRational,
    fun s hs ↦ ?_, ?_⟩
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C]
      at hs ⊢
    exact tateGamma_padic_three_formula s hs
  · rw [tateGammaFactor_of_isUnramified_cond_zero (addCharCond_padicStdAddChar 3)
      isUnramifiedChar_one (1 / 2), inv_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    exact div_self (tateEulerFactor_ne_zero_of_re_pos (1 : PontryaginDual ℚ_[3]ˣ) (by norm_num))

/-- Concrete rank-two unitary witness: the defining representation of $U(\mathbb{C}^2, H_0)$ on
$\mathbb{C}^2$ (where $H_0((x_1, x_2), (y_1, y_2)) = x_1 y_1 + x_2 y_2$ with $\sigma = \mathrm{id}$)
admits a central character $\omega : Z(U(\mathbb{C}^2, H_0)) \to \mathbb{C}^\times$ satisfying
$\omega(-1) = -1$, proving `HasCentralChar` is inhabited on even-rank unitary representations with
central sign $-1$. -/
theorem hasCentralChar_rankTwo_neg_one_witness :
    let σ : ℂ ≃+* ℂ := RingEquiv.refl ℂ
    let H : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₛₗ[σ.toRingHom] ℂ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ x.1 * y.1 + x.2 * y.2
            map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
            map_smul' := fun a y ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, RingEquiv.toRingHom_eq_coe,
                RingHom.coe_coe, smul_eq_mul]
              change x.1 * (a * y.1) + x.2 * (a * y.2) = a * (x.1 * y.1 + x.2 * y.2); ring }
        map_add' := fun x₁ x₂ ↦ by
          ext y
          change (x₁.1 + x₂.1) * y.1 + (x₁.2 + x₂.2) * y.2 =
            (x₁.1 * y.1 + x₁.2 * y.2) + (x₂.1 * y.1 + x₂.2 * y.2); ring
        map_smul' := fun a x ↦ by
          ext y
          change (a * x.1) * y.1 + (a * x.2) * y.2 = a * (x.1 * y.1 + x.2 * y.2); ring }
    let π : Representation ℂ (UnitaryGroup σ H) (ℂ × ℂ) :=
      { toFun := fun g ↦ g.1.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    ∃ ω : Subgroup.center (UnitaryGroup σ H) →* ℂˣ,
      HasCentralChar π ω ∧
      (ω ⟨unitaryNegOne σ H, unitaryNegOne_mem_center σ H⟩ : ℂ) = -1 := by
  intro σ H π
  let eA : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    LinearEquiv.ofLinearMap
      { toFun := fun v ↦ (v.1, -v.2)
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp }
      { toFun := fun v ↦ (v.1, -v.2)
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp }
      (by ext <;> simp) (by ext <;> simp)
  let gA : UnitaryGroup σ H := ⟨eA, (mem_hermitianIsometryGroup_iff σ H eA).mpr fun x y ↦ by
    change x.1 * y.1 + (-x.2) * (-y.2) = x.1 * y.1 + x.2 * y.2; ring⟩
  let eB : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    LinearEquiv.ofLinearMap
      { toFun := fun v ↦ (v.2, -v.1)
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp }
      { toFun := fun v ↦ (-v.2, v.1)
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp }
      (by ext <;> simp) (by ext <;> simp)
  let gB : UnitaryGroup σ H := ⟨eB, (mem_hermitianIsometryGroup_iff σ H eB).mpr fun x y ↦ by
    change x.2 * y.2 + (-x.1) * (-y.1) = x.1 * y.1 + x.2 * y.2; ring⟩
  have hscalar : ∀ z : Subgroup.center (UnitaryGroup σ H),
      ∀ v : ℂ × ℂ, z.1.1 v = (z.1.1 (1, 0)).1 • v := by
    intro z v
    have hczA : (z.1 * gA).1 (1, 0) = (gA * z.1).1 (1, 0) :=
      congrArg (fun u : UnitaryGroup σ H ↦ u.1 (1, 0)) (z.2.comm gA)
    have hczB : (z.1 * gB).1 (0, 1) = (gB * z.1).1 (0, 1) :=
      congrArg (fun u : UnitaryGroup σ H ↦ u.1 (0, 1)) (z.2.comm gB)
    have hczB2 : (z.1 * gB).1 (1, 0) = (gB * z.1).1 (1, 0) :=
      congrArg (fun u : UnitaryGroup σ H ↦ u.1 (1, 0)) (z.2.comm gB)
    have hz10_2 : (z.1.1 (1, 0)).2 = 0 := by
      have h2 := congrArg Prod.snd hczA
      change (z.1.1 (1, -0)).2 = -(z.1.1 (1, 0)).2 at h2
      rw [neg_zero] at h2
      linear_combination h2 / 2
    have hz01_1 : (z.1.1 (0, 1)).1 = 0 := by
      have h1 := congrArg Prod.fst hczB2
      change (z.1.1 (0, -1)).1 = (z.1.1 (1, 0)).2 at h1
      rw [hz10_2] at h1
      have hneg : z.1.1 (0, -1) = -z.1.1 (0, 1) := by
        rw [show ((0 : ℂ), (-1 : ℂ)) = -((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_neg]
      rw [hneg, Prod.fst_neg, neg_eq_zero] at h1; exact h1
    have hz01_2 : (z.1.1 (0, 1)).2 = (z.1.1 (1, 0)).1 := by
      have h1 := congrArg Prod.fst hczB
      change (z.1.1 (1, -0)).1 = (z.1.1 (0, 1)).2 at h1
      rw [neg_zero] at h1; exact h1.symm
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [hz10_2, hz01_1, hz01_2, mul_comm]
  have hne : ∀ z : Subgroup.center (UnitaryGroup σ H), (z.1.1 (1, 0)).1 ≠ 0 := by
    intro z h0
    have hz1 := hscalar z (z.1.1.symm (1, 0))
    rw [LinearEquiv.apply_symm_apply, h0, zero_smul] at hz1
    have h1 := congrArg Prod.fst hz1; norm_num at h1
  let ω : Subgroup.center (UnitaryGroup σ H) →* ℂˣ :=
    { toFun := fun z ↦ Units.mk0 (z.1.1 (1, 0)).1 (hne z)
      map_one' := by ext; rfl
      map_mul' := fun z₁ z₂ ↦ by
        ext
        change (z₁.1.1 (z₂.1.1 (1, 0))).1 = (z₁.1.1 (1, 0)).1 * (z₂.1.1 (1, 0)).1
        rw [hscalar z₁ (z₂.1.1 (1, 0))]; simp }
  refine ⟨ω, fun z v ↦ hscalar z v, ?_⟩
  change (unitaryNegOne σ H |>.1 (1, 0)).1 = -1
  simp [unitaryNegOne_apply]

end Witnesses

end UnitaryDoubling
