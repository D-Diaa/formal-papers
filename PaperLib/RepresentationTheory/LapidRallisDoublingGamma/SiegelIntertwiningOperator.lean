module

public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.LocalTateFactor
public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.DoubledHermitianSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Normalized Siegel Intertwining Operators and Gindikin--Karpelevich Factors

Establishes the local-analytic theory of the unitary doubling degenerate principal series
$I(s, \chi) = \mathrm{Ind}_{P(W^\square)}^{U(W^\square)}(\chi \circ \det \cdot |\det|_E^s)$,
the standard Siegel intertwining integral $M(s, \chi)$ and its exact Levi/unipotent/right
equivariance into $I(-s, (\chi^c)^{-1})$, the Gindikin--Karpelevich root-product telescoping
theorem for all ranks $n \in \mathbb{N}$, the exact normalizing factor $c_n(s, \chi, \psi)$,
involutivity of the normalized operator $M^*(s, \chi, \psi)$, and direct Bochner-integral
evaluation for rank-one $U(1, 1)$ over arbitrary non-archimedean local fields, proved strictly
under standard Lean axioms.

## Main declarations

* `UnitaryDoubling.conjChar`, `UnitaryDoubling.conjInvChar`,
  `UnitaryDoubling.linearEquivDetUnit`, `UnitaryDoubling.siegelParabolicChar`,
  `UnitaryDoubling.normalizedAbsoluteValue_det_unitary_eq_one`,
  `UnitaryDoubling.SiegelIndSection`, `UnitaryDoubling.siegelIndRep`,
  `UnitaryDoubling.siegelIntertwiningIntegral`,
  `UnitaryDoubling.siegelIntertwiningIntegral_mul_levi`.
* `UnitaryDoubling.siegelEulerNumer`, `UnitaryDoubling.siegelEulerDenom`,
  `UnitaryDoubling.siegelNormalizingFactor`,
  `UnitaryDoubling.gindikinKarpelevich_root_product_general`,
  `UnitaryDoubling.gindikinKarpelevich_root_product_eq_div`,
  `UnitaryDoubling.unramified_normalized_eigenvalue_eq_b_ratio`,
  `UnitaryDoubling.unramifiedNormalizedEigenvalue`,
  `UnitaryDoubling.unramifiedNormalizedEigenvalue_mul_inv`,
  `UnitaryDoubling.normalizedIntertwiningOp`,
  `UnitaryDoubling.normalizedIntertwiningOp_comp_id`.
* `UnitaryDoubling.u11SphericalKernel`,
  `UnitaryDoubling.u11_intertwining_spherical_integral_eq_euler_ratio`,
  `UnitaryDoubling.u11_normalized_intertwining_involutive`,
  `UnitaryDoubling.u11_spherical_integral_padic_three_witness`,
  `UnitaryDoubling.doubled_hermitian_polarization_rat_witness`.
-/

public section

namespace UnitaryDoubling

open ClassicalGroups.WittTower TauCeti
open scoped MeasureTheory ValuativeRel

/-! ### 4. Degenerate Principal Series $I(s, \chi)$ and Siegel Intertwining Integral -/

section DegeneratePrincipalSeries

universe u v

/-- Galois-conjugate character $\chi^c(x) = \chi(\sigma(x))$. -/
def conjChar {E : Type u} [CommRing E] (σ : E ≃+* E) (χ : Eˣ →* ℂˣ) : Eˣ →* ℂˣ :=
  χ.comp (Units.map σ.toMonoidHom)

/-- Evaluation of `conjChar`. -/
@[simp, grind =]
theorem conjChar_apply {E : Type u} [CommRing E] (σ : E ≃+* E) (χ : Eˣ →* ℂˣ) (x : Eˣ) :
    conjChar σ χ x = χ (Units.map σ.toMonoidHom x) := by rfl

/-- Applying `conjChar` twice with an involution $\sigma$ recovers $\chi$. -/
@[simp]
theorem conjChar_involutive {E : Type u} [CommRing E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (χ : Eˣ →* ℂˣ) :
    conjChar σ (conjChar σ χ) = χ := by
  ext x
  exact congrArg (fun u : Eˣ ↦ (χ u : ℂ)) (Units.ext (hσ (x : E)))

/-- Conjugate-inverse character $(\chi^c)^{-1}(x) = \chi(\sigma(x))^{-1}$. -/
def conjInvChar {E : Type u} [CommRing E] (σ : E ≃+* E) (χ : Eˣ →* ℂˣ) : Eˣ →* ℂˣ :=
  (conjChar σ χ)⁻¹

/-- Evaluation of `conjInvChar`. -/
@[simp, grind =]
theorem conjInvChar_apply {E : Type u} [CommRing E] (σ : E ≃+* E) (χ : Eˣ →* ℂˣ) (x : Eˣ) :
    conjInvChar σ χ x = (χ (Units.map σ.toMonoidHom x))⁻¹ := by rfl

/-- Conjugate-inversion $\chi \mapsto (\chi^c)^{-1}$ is an involution. -/
@[simp]
theorem conjInvChar_involutive {E : Type u} [CommRing E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (χ : Eˣ →* ℂˣ) :
    conjInvChar σ (conjInvChar σ χ) = χ := by
  ext x
  change ((χ (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom x)))⁻¹⁻¹ : ℂˣ).val = (χ x : ℂ)
  rw [inv_inv]
  exact congrArg (fun u : Eˣ ↦ (χ u : ℂ)) (Units.ext (hσ (x : E)))

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  {W : Type v} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- Determinant unit of a linear equivalence $a \in \mathrm{GL}_E(W)$. -/
noncomputable def linearEquivDetUnit (a : W ≃ₗ[E] W) : Eˣ :=
  a.det

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional E W] in
/-- Coercion of `linearEquivDetUnit` to $E$ is `LinearMap.det`. -/
@[simp]
theorem coe_linearEquivDetUnit (a : W ≃ₗ[E] W) :
    (linearEquivDetUnit a : E) = LinearMap.det a.toLinearMap := by
  exact LinearEquiv.coe_det a

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional E W] in
/-- `linearEquivDetUnit` is multiplicative. -/
@[simp]
theorem linearEquivDetUnit_mul (a b : W ≃ₗ[E] W) :
    linearEquivDetUnit (a * b) = linearEquivDetUnit a * linearEquivDetUnit b := by
  ext
  simp only [coe_linearEquivDetUnit, Units.val_mul]
  exact LinearMap.det_comp a.toLinearMap b.toLinearMap

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional E W] in
/-- `linearEquivDetUnit` of the identity is $1$. -/
@[simp]
theorem linearEquivDetUnit_one : linearEquivDetUnit (1 : W ≃ₗ[E] W) = 1 := by
  ext
  simp only [coe_linearEquivDetUnit, Units.val_one]
  exact LinearMap.det_id

/-- The inducing character of the Siegel parabolic $P(W^\square)$ for the degenerate principal
series $I(s, \chi) = \mathrm{Ind}_P^{U(W^\square)}(\chi \circ \det \cdot |\det|_E^s)$:
$p \mapsto \chi(\det \pi_M(p)) \, |\det \pi_M(p)|_E^{s + n/2}$. -/
noncomputable def siegelParabolicChar (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (p : siegelParabolic σ H) : ℂ :=
  (χ (linearEquivDetUnit (siegelLeviProj σ H p)) : ℂ) *
    ((normalizedAbsoluteValue E (LinearMap.det (siegelLeviProj σ H p).toLinearMap) : ℝ) : ℂ) ^
      (s + (Module.finrank E W : ℂ) / 2)

omit [FiniteDimensional E W] in
/-- `siegelParabolicChar` is $1$ at the identity. -/
@[simp]
theorem siegelParabolicChar_one (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) :
    siegelParabolicChar σ H s χ 1 = 1 := by
  simp [siegelParabolicChar]

omit [FiniteDimensional E W] in
/-- `siegelParabolicChar` is multiplicative on $P(W^\square)$. -/
theorem siegelParabolicChar_mul (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (p q : siegelParabolic σ H) :
    siegelParabolicChar σ H s χ (p * q) =
      siegelParabolicChar σ H s χ p * siegelParabolicChar σ H s χ q := by
  simp only [siegelParabolicChar, map_mul, linearEquivDetUnit_mul, Units.val_mul]
  have hdet : LinearMap.det (siegelLeviProj σ H p * siegelLeviProj σ H q).toLinearMap =
      LinearMap.det (siegelLeviProj σ H p).toLinearMap *
        LinearMap.det (siegelLeviProj σ H q).toLinearMap :=
    LinearMap.det_comp _ _
  rw [hdet, map_mul]
  have hp_ne : LinearMap.det (siegelLeviProj σ H p).toLinearMap ≠ 0 := by
    rw [← coe_linearEquivDetUnit]; exact (linearEquivDetUnit (siegelLeviProj σ H p)).ne_zero
  have hq_ne : LinearMap.det (siegelLeviProj σ H q).toLinearMap ≠ 0 := by
    rw [← coe_linearEquivDetUnit]; exact (linearEquivDetUnit (siegelLeviProj σ H q)).ne_zero
  have hp_pos : (0 : ℝ) < (normalizedAbsoluteValue E
      (LinearMap.det (siegelLeviProj σ H p).toLinearMap) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue E).pos hp_ne
  have hq_pos : (0 : ℝ) < (normalizedAbsoluteValue E
      (LinearMap.det (siegelLeviProj σ H q).toLinearMap) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue E).pos hq_ne
  rw [NNRat.cast_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp_pos.le hq_pos.le]
  ring

omit [FiniteDimensional E W] in
/-- `siegelParabolicChar` is trivial on the Siegel unipotent radical $N(W^\square)$. -/
theorem siegelParabolicChar_of_mem_unipotent (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) {u : UnitaryGroup σ (doubledHermitianForm σ H)}
    (hu : u ∈ siegelUnipotent σ H) :
    siegelParabolicChar σ H s χ ⟨u, siegelUnipotent_le_siegelParabolic σ H hu⟩ = 1 := by
  have hker : (⟨u, siegelUnipotent_le_siegelParabolic σ H hu⟩ : siegelParabolic σ H) ∈
      (siegelLeviProj σ H).ker :=
    (mem_ker_siegelLeviProj_iff σ H _).mpr hu
  simp only [siegelParabolicChar, MonoidHom.mem_ker.mp hker, linearEquivDetUnit_one, map_one,
    Units.val_one, one_mul]
  rw [show LinearMap.det (1 : W ≃ₗ[E] W).toLinearMap = 1 from LinearMap.det_id,
    map_one, NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow]

/-- If $\sigma$ preserves the normalized absolute value on $E$, then every unitary element
$g \in U(W)$ satisfies $|\det(g)|_E = 1$. -/
theorem normalizedAbsoluteValue_det_unitary_eq_one
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) (g : UnitaryGroup σ H) :
    normalizedAbsoluteValue E (LinearMap.det g.1.toLinearMap) = 1 := by
  have hmul := congrArg (normalizedAbsoluteValue E) (det_unitary_mul_sigma_eq_one hσ hH hnd g)
  rw [map_mul, map_one, hσ_abs] at hmul
  set r : ℚ≥0 := normalizedAbsoluteValue E (LinearMap.det g.1.toLinearMap)
  have hsq : (r : ℚ) ^ 2 = 1 := by
    have h1 : (r : ℚ) * (r : ℚ) = 1 := by exact_mod_cast hmul
    rwa [sq]
  have hr_nonneg : (0 : ℚ) ≤ (r : ℚ) := r.coe_nonneg
  have hr1 : (r : ℚ) = 1 := by nlinarith
  exact_mod_cast hr1

/-- On diagonal elements $\iota(g, g)$ ($g \in U(W)$), `siegelParabolicChar` evaluates to
$\chi(\det g)$ independent of $s$. -/
theorem siegelParabolicChar_doublingDiagEmbed
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) (s : ℂ) (χ : Eˣ →* ℂˣ) (g : UnitaryGroup σ H) :
    siegelParabolicChar σ H s χ
      ⟨doublingDiagEmbed σ H g, doublingDiagEmbed_mem_siegelParabolic σ H g⟩ =
      (χ (linearEquivDetUnit g.1) : ℂ) := by
  simp only [siegelParabolicChar, siegelLeviProj_doublingDiagEmbed,
    normalizedAbsoluteValue_det_unitary_eq_one hσ hσ_abs hH hnd g,
    NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- The degenerate principal series space
$I(s, \chi) = \mathrm{Ind}_P^{U(W^\square)}(\chi |\cdot|_E^s)$
as the $\mathbb{C}$-vector subspace of left-$P$-equivariant functions on $U(W^\square)$. -/
def SiegelIndSection (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) :
    Submodule ℂ (UnitaryGroup σ (doubledHermitianForm σ H) → ℂ) where
  carrier := {f | ∀ (p : siegelParabolic σ H) (g : UnitaryGroup σ (doubledHermitianForm σ H)),
    f (p.1 * g) = siegelParabolicChar σ H s χ p * f g}
  add_mem' {f₁ f₂} hf₁ hf₂ p g := by
    change f₁ (p.1 * g) + f₂ (p.1 * g) =
      siegelParabolicChar σ H s χ p * (f₁ g + f₂ g)
    rw [hf₁ p g, hf₂ p g]; ring
  zero_mem' p g := by simp
  smul_mem' c {f} hf p g := by
    change c * f (p.1 * g) = siegelParabolicChar σ H s χ p * (c * f g)
    rw [hf p g]; ring

omit [FiniteDimensional E W] in
/-- Membership criterion for `SiegelIndSection`. -/
@[simp, grind =]
theorem mem_siegelIndSection_iff {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    {s : ℂ} {χ : Eˣ →* ℂˣ} {f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ} :
    f ∈ SiegelIndSection σ H s χ ↔
      ∀ (p : siegelParabolic σ H) (g : UnitaryGroup σ (doubledHermitianForm σ H)),
        f (p.1 * g) = siegelParabolicChar σ H s χ p * f g := by rfl

/-- Right translation action of $U(W^\square)$ on the degenerate principal series $I(s, \chi)$. -/
noncomputable def siegelIndRep (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) :
    Representation ℂ (UnitaryGroup σ (doubledHermitianForm σ H))
      (SiegelIndSection σ H s χ) where
  toFun h :=
    { toFun := fun f ↦ ⟨fun g ↦ f.1 (g * h), (mem_siegelIndSection_iff).mpr fun p g ↦ by
        have hf := (mem_siegelIndSection_iff).mp f.2 p (g * h); rwa [← mul_assoc] at hf⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext ⟨f, hf⟩ g; simp
  map_mul' h₁ h₂ := by
    ext ⟨f, hf⟩ g; simp [mul_assoc]

omit [FiniteDimensional E W] in
/-- Evaluation of `siegelIndRep`. -/
@[simp, grind =]
theorem siegelIndRep_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (s : ℂ) (χ : Eˣ →* ℂˣ) (h : UnitaryGroup σ (doubledHermitianForm σ H))
    (f : SiegelIndSection σ H s χ) (g : UnitaryGroup σ (doubledHermitianForm σ H)) :
    (siegelIndRep σ H s χ h f).1 g = f.1 (g * h) := by rfl

/-- Standard unnormalized Siegel intertwining integral
$(M(s, \chi) f)(g) = \int_{N(W^\square)} f(w_0 n g) \, d\mu_N(n)$. -/
noncomputable def siegelIntertwiningIntegral {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    [MeasurableSpace (siegelUnipotent σ H)] (μN : MeasureTheory.Measure (siegelUnipotent σ H))
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ)
    (g : UnitaryGroup σ (doubledHermitianForm σ H)) : ℂ :=
  ∫ n : siegelUnipotent σ H, f (siegelWeylElem σ H * n.1 * g) ∂μN

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional E W] in
/-- Right $U(W^\square)$-equivariance of `siegelIntertwiningIntegral`. -/
theorem siegelIntertwiningIntegral_rightTranslate {σ : E ≃+* E}
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    [MeasurableSpace (siegelUnipotent σ H)] (μN : MeasureTheory.Measure (siegelUnipotent σ H))
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ)
    (g h : UnitaryGroup σ (doubledHermitianForm σ H)) :
    siegelIntertwiningIntegral μN (fun x ↦ f (x * h)) g =
      siegelIntertwiningIntegral μN f (g * h) := by
  simp only [siegelIntertwiningIntegral, mul_assoc]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional E W] in
/-- Left-$N(W^\square)$ invariance of `siegelIntertwiningIntegral` for a right-invariant measure
$\mu_N$ on $N(W^\square)$. -/
theorem siegelIntertwiningIntegral_mul_unipotent {σ : E ≃+* E}
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    [MeasurableSpace (siegelUnipotent σ H)] (μN : MeasureTheory.Measure (siegelUnipotent σ H))
    [MeasureTheory.Measure.IsMulRightInvariant μN] [MeasurableMul₂ (siegelUnipotent σ H)]
    (f : UnitaryGroup σ (doubledHermitianForm σ H) → ℂ)
    (u : siegelUnipotent σ H) (g : UnitaryGroup σ (doubledHermitianForm σ H)) :
    siegelIntertwiningIntegral μN f (u.1 * g) = siegelIntertwiningIntegral μN f g := by
  simp only [siegelIntertwiningIntegral]
  have heq : (fun n : siegelUnipotent σ H ↦ f (siegelWeylElem σ H * n.1 * (u.1 * g))) =
      fun n : siegelUnipotent σ H ↦ f (siegelWeylElem σ H * (n * u).1 * g) := by
    funext n; simp [mul_assoc]
  rw [heq, MeasureTheory.integral_mul_right_eq_self
    (fun n : siegelUnipotent σ H ↦ f (siegelWeylElem σ H * n.1 * g)) u]

/-- Exact Levi transformation law of the Siegel intertwining integral: under conjugation by
$m(a) \in M(W^\square)$ with Jacobian $|\det a|_E^n$, `siegelIntertwiningIntegral` transforms
by the inducing character of $I(-s, (\chi^c)^{-1})$. -/
theorem siegelIntertwiningIntegral_mul_levi
    {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    [MeasurableSpace (siegelUnipotent σ H)] (μN : MeasureTheory.Measure (siegelUnipotent σ H))
    {s : ℂ} {χ : Eˣ →* ℂˣ} (f : SiegelIndSection σ H s χ)
    (a : W ≃ₗ[E] W) (g : UnitaryGroup σ (doubledHermitianForm σ H))
    (hjac : ∫ n : siegelUnipotent σ H,
        f.1 (siegelWeylElem σ H *
          ((siegelLeviEmbed hσ hH hnd h2 a)⁻¹ * n.1 * siegelLeviEmbed hσ hH hnd h2 a) * g) ∂μN =
      ((normalizedAbsoluteValue E (LinearMap.det a.toLinearMap) : ℝ) : ℂ) ^
        (Module.finrank E W : ℂ) *
        ∫ n : siegelUnipotent σ H, f.1 (siegelWeylElem σ H * n.1 * g) ∂μN) :
    siegelIntertwiningIntegral μN f.1 (siegelLeviEmbed hσ hH hnd h2 a * g) =
      siegelParabolicChar σ H (-s) (conjInvChar σ χ)
        ⟨siegelLeviEmbed hσ hH hnd h2 a,
          siegelLeviEmbed_mem_siegelParabolic hσ hH hnd h2 a⟩ *
        siegelIntertwiningIntegral μN f.1 g := by
  set m := siegelLeviEmbed hσ hH hnd h2 a
  set w₀ := siegelWeylElem σ H
  set aConjInv : W ≃ₗ[E] W := (hermitianAdjointEquiv hσ hH hnd a).symm
  have hadj_a : IsHermitianAdjoint σ H a.toLinearMap
      (hermitianAdjointEquiv hσ hH hnd a).toLinearMap := by
    rw [hermitianAdjointEquiv_toLinearMap]
    exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd a.toLinearMap
  have hw_conj := siegelWeylElem_conj_siegelLeviElemOfAdjoint hσ hH h2 a
    (hermitianAdjointEquiv hσ hH hnd a) hadj_a
  have hm_eq : m = siegelLeviElemOfAdjoint hσ hH h2 a
      (hermitianAdjointEquiv hσ hH hnd a) hadj_a := siegelLeviEmbed_apply hσ hH hnd h2 a
  have hp_mem : w₀ * m * w₀⁻¹ ∈ siegelParabolic σ H := by
    rw [hm_eq, hw_conj]
    exact siegelLevi_le_siegelParabolic σ H (siegelLeviElemOfAdjoint_mem_siegelLevi _ _ _ _ _ _)
  have hproj : siegelLeviProj σ H ⟨w₀ * m * w₀⁻¹, hp_mem⟩ = aConjInv := by
    ext w
    rw [siegelLeviProj_apply]
    change ((w₀ * m * w₀⁻¹).1 (w, w)).1 = aConjInv w
    rw [hm_eq, hw_conj]
    exact congrArg Prod.fst (siegelLeviElemOfAdjoint_diag hσ hH h2 aConjInv a.symm _ w)
  have hpoint : ∀ n : siegelUnipotent σ H,
      f.1 (w₀ * n.1 * (m * g)) =
        siegelParabolicChar σ H s χ ⟨w₀ * m * w₀⁻¹, hp_mem⟩ *
          f.1 (w₀ * (m⁻¹ * n.1 * m) * g) := fun n ↦ by
    have hid : w₀ * n.1 * (m * g) = (w₀ * m * w₀⁻¹) * (w₀ * (m⁻¹ * n.1 * m) * g) := by
      group
    rw [hid]
    exact (mem_siegelIndSection_iff).mp f.2 ⟨w₀ * m * w₀⁻¹, hp_mem⟩ _
  simp only [siegelIntertwiningIntegral]
  rw [show (fun n : siegelUnipotent σ H ↦ f.1 (w₀ * n.1 * (m * g))) =
      fun n : siegelUnipotent σ H ↦
        siegelParabolicChar σ H s χ ⟨w₀ * m * w₀⁻¹, hp_mem⟩ *
          f.1 (w₀ * (m⁻¹ * n.1 * m) * g) from funext hpoint,
    MeasureTheory.integral_const_mul, hjac, ← mul_assoc]
  congr 1
  simp only [siegelParabolicChar, hproj, siegelLeviProj_siegelLeviEmbed]
  have hdet_unit : linearEquivDetUnit aConjInv =
      (Units.map σ.toMonoidHom (linearEquivDetUnit a))⁻¹ := by
    ext
    simp only [coe_linearEquivDetUnit, Units.val_inv_eq_inv_val, Units.coe_map]
    exact det_conjInv_eq hσ hH hnd a
  have hdet_abs : (normalizedAbsoluteValue E (LinearMap.det aConjInv.toLinearMap) : ℝ) =
      (normalizedAbsoluteValue E (LinearMap.det a.toLinearMap) : ℝ)⁻¹ := by
    rw [det_conjInv_eq hσ hH hnd a, map_inv₀, hσ_abs]
    simp
  have ha_ne_E : LinearMap.det a.toLinearMap ≠ 0 := by
    rw [← coe_linearEquivDetUnit]; exact (linearEquivDetUnit a).ne_zero
  have ha_pos : (0 : ℝ) < (normalizedAbsoluteValue E (LinearMap.det a.toLinearMap) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue E).pos ha_ne_E
  have ha_ne : ((normalizedAbsoluteValue E (LinearMap.det a.toLinearMap) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ha_pos.ne'
  rw [hdet_unit, map_inv, hdet_abs]
  simp only [conjInvChar_apply, Complex.ofReal_inv]
  rw [Complex.inv_cpow_eq_ite, ite_eq_right (by
    rw [Complex.arg_ofReal_of_nonneg ha_pos.le]; exact Real.pi_ne_zero.symm),
    mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_add _ _ ha_ne]
  congr 2
  ring

end DegeneratePrincipalSeries

/-! ### 5. Gindikin--Karpelevich Normalizing Factor, Telescoping Product, and Involutivity -/

section GindikinKarpelevich

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Numerator Euler product $a_n(s, \chi_F, \omega) = \prod_{j=0}^{n-1}
L_F(2s - n + 1 + j, \chi_F \omega^j)$ of the unramified Siegel intertwining operator on
$U(n, n)$. -/
noncomputable def siegelEulerNumer (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, tateEulerFactor (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ))

/-- Denominator Euler product $b_n(s, \chi_F, \omega) = \prod_{j=0}^{n-1}
L_F(2s + n - j, \chi_F \omega^j)$ of the unramified Siegel intertwining operator on $U(n, n)$. -/
noncomputable def siegelEulerDenom (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, tateEulerFactor (χF * ω ^ j) (2 * s + (n : ℂ) - (j : ℂ))

/-- Exact Gindikin--Karpelevich normalizing factor
$c_n(s, \chi_F, \omega, \psi) = \prod_{j=0}^{n-1} \gamma_F^{\mathrm{Tate}}(2s - n + 1 + j,
\chi_F \omega^j, \psi)^{-1}$ for the unitary Siegel intertwining operator on $U(n, n)$. -/
noncomputable def siegelNormalizingFactor (n : ℕ) (ψ : AddChar F ℂ)
    (χF ω : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n,
    (tateGammaFactor ψ (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ)))⁻¹

/-- Unfolding lemma for `siegelEulerNumer`. -/
theorem siegelEulerNumer_def (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerNumer n χF ω s =
      ∏ j ∈ Finset.range n, tateEulerFactor (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ)) := by
  rfl

/-- Unfolding lemma for `siegelEulerDenom`. -/
theorem siegelEulerDenom_def (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerDenom n χF ω s =
      ∏ j ∈ Finset.range n, tateEulerFactor (χF * ω ^ j) (2 * s + (n : ℂ) - (j : ℂ)) := by
  rfl

/-- Unfolding lemma for `siegelNormalizingFactor`. -/
theorem siegelNormalizingFactor_def (n : ℕ) (ψ : AddChar F ℂ)
    (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelNormalizingFactor n ψ χF ω s =
      ∏ j ∈ Finset.range n,
        (tateGammaFactor ψ (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ)))⁻¹ := by
  rfl

@[simp]
theorem siegelEulerNumer_zero (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerNumer 0 χF ω s = 1 := by simp [siegelEulerNumer]

@[simp]
theorem siegelEulerDenom_zero (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerDenom 0 χF ω s = 1 := by simp [siegelEulerDenom]

@[simp]
theorem siegelEulerNumer_one (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerNumer 1 χF ω s = tateEulerFactor χF (2 * s) := by
  simp [siegelEulerNumer]

@[simp]
theorem siegelEulerDenom_one (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerDenom 1 χF ω s = tateEulerFactor χF (2 * s + 1) := by
  simp [siegelEulerDenom]

/-- Recursive formula for `siegelEulerNumer` at $n + 1$ (shifting $s \mapsto s + 1/2$ and
twisting by $\omega$). -/
private lemma siegelEulerNumer_succ (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerNumer (n + 1) χF ω s =
      tateEulerFactor χF (2 * s - (n : ℂ)) * siegelEulerNumer n (χF * ω) ω s := by
  simp only [siegelEulerNumer, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp [sub_eq_add_neg]; ring_nf
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [pow_succ', mul_assoc]
    · push_cast; ring

/-- Recursive formula for `siegelEulerDenom` at $n + 1$. -/
private lemma siegelEulerDenom_succ (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) :
    siegelEulerDenom (n + 1) χF ω s =
      tateEulerFactor χF (2 * s + (n : ℂ) + 1) * siegelEulerDenom n (χF * ω) ω s := by
  simp only [siegelEulerDenom, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp; ring_nf
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [pow_succ', mul_assoc]
    · push_cast; ring

/-- Auxiliary telescoping identity for $\prod_{k=0}^{n-1} f(z - k) / f(z + 1 - k)$. -/
private lemma prod_ratio_telescope (f : ℂ → ℂ) (z : ℂ) (n : ℕ)
    (hf : ∀ k : ℕ, k ≤ n → f (z + 1 - (k : ℂ)) ≠ 0) :
    (∏ k ∈ Finset.range n, f (z - (k : ℂ)) / f (z + 1 - (k : ℂ))) =
      f (z + 1 - (n : ℂ)) / f (z + 1) := by
  induction n with
  | zero =>
    simp [div_self (by simpa using hf 0 le_rfl)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun k hk ↦ hf k (Nat.le_succ_of_le hk))]
    have hm : f (z + 1 - (m : ℂ)) ≠ 0 := hf m (Nat.le_succ m)
    have hshift : z - (m : ℂ) = z + 1 - ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hshift, div_mul_div_comm, mul_comm (f (z + 1 - (m : ℂ))),
      mul_div_mul_right _ _ hm]

/-- Purely algebraic telescoping root-product identity for the unitary Siegel parabolic
Gindikin--Karpelevich product over all positive roots of $N \subset U(n, n)$:
for any quadratic character $\omega$ ($\omega^2 = 1$) and nonzero Euler factors, the product over
the $n$ diagonal roots $2 e_i$ and $\binom{n}{2}$ off-diagonal roots $e_i + e_j$ telescopes
identically to $a_n / b_n$. -/
theorem gindikinKarpelevich_root_product_general {G : Type*} [CommGroup G]
    (L : G → ℂ → ℂ) (χF ω : G) (hω : ω * ω = 1) (n : ℕ) (s : ℂ)
    (hL : ∀ (k : ℕ) (j : ℕ), j ≤ 2 * n → L (χF * ω ^ k) (2 * s - (n : ℂ) + (j : ℂ)) ≠ 0) :
    (∏ i ∈ Finset.range n,
        L χF (2 * s + (n : ℂ) - 1 - 2 * (i : ℂ)) / L χF (2 * s + (n : ℂ) - 2 * (i : ℂ))) *
      (∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
        (L χF (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ)) *
          L (χF * ω) (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ))) /
        (L χF (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ)) *
          L (χF * ω) (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ)))) =
      (∏ j ∈ Finset.range n, L (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ))) /
        (∏ j ∈ Finset.range n, L (χF * ω ^ j) (2 * s + (n : ℂ) - (j : ℂ))) := by
  have hω_pow_add_two : ∀ k : ℕ, ω ^ (k + 2) = ω ^ k := fun k ↦ by
    rw [pow_add, pow_two, hω, mul_one]
  have hω_even_odd : ∀ k : ℕ, ω ^ k = 1 ∨ ω ^ k = ω := fun k ↦ by
    induction k with
    | zero => left; simp
    | succ m ih =>
      rcases ih with h | h
      · right; rw [pow_succ, h, one_mul]
      · left; rw [pow_succ, h, hω]
  induction n generalizing s with
  | zero => simp
  | succ m ih =>
    have hL_shift : ∀ (k j : ℕ), j ≤ 2 * m →
        L (χF * ω ^ k) (2 * (s + 1 / 2) - (m : ℂ) + (j : ℂ)) ≠ 0 := fun k j hj ↦ by
      have heq : 2 * (s + 1 / 2) - (m : ℂ) + (j : ℂ) =
          2 * s - ((m + 1 : ℕ) : ℂ) + ((j + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [heq]
      exact hL k (j + 2) (by omega)
    have hIH := ih (s + 1 / 2) hL_shift
    have hdiag_split :
        (∏ i ∈ Finset.range (m + 1),
          L χF (2 * s + ((m + 1 : ℕ) : ℂ) - 1 - 2 * (i : ℂ)) /
            L χF (2 * s + ((m + 1 : ℕ) : ℂ) - 2 * (i : ℂ))) =
        (∏ i ∈ Finset.range m,
          L χF (2 * (s + 1 / 2) + (m : ℂ) - 1 - 2 * (i : ℂ)) /
            L χF (2 * (s + 1 / 2) + (m : ℂ) - 2 * (i : ℂ))) *
          (L χF (2 * s - (m : ℂ)) / L χF (2 * s - (m : ℂ) + 1)) := by
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1 <;> congr 1 <;> (push_cast; ring)
      · congr 1 <;> congr 1 <;> (push_cast; ring)
    have hoff_split :
        (∏ j ∈ Finset.range (m + 1), ∏ i ∈ Finset.range j,
          (L χF (2 * s + ((m + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - (j : ℂ)) *
            L (χF * ω) (2 * s + ((m + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - (j : ℂ))) /
          (L χF (2 * s + ((m + 1 : ℕ) : ℂ) - (i : ℂ) - (j : ℂ)) *
            L (χF * ω) (2 * s + ((m + 1 : ℕ) : ℂ) - (i : ℂ) - (j : ℂ)))) =
        (∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j,
          (L χF (2 * (s + 1 / 2) + (m : ℂ) - 1 - (i : ℂ) - (j : ℂ)) *
            L (χF * ω) (2 * (s + 1 / 2) + (m : ℂ) - 1 - (i : ℂ) - (j : ℂ))) /
          (L χF (2 * (s + 1 / 2) + (m : ℂ) - (i : ℂ) - (j : ℂ)) *
            L (χF * ω) (2 * (s + 1 / 2) + (m : ℂ) - (i : ℂ) - (j : ℂ)))) *
          ((L χF (2 * s + 1 - (m : ℂ)) / L χF (2 * s + 1)) *
            (L (χF * ω) (2 * s + 1 - (m : ℂ)) / L (χF * ω) (2 * s + 1))) := by
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        · congr 1 <;> congr 1 <;> (push_cast; ring)
        · congr 1 <;> congr 1 <;> (push_cast; ring)
      · have hsplit_row :
            (∏ i ∈ Finset.range m,
              (L χF (2 * s + ((m + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - (m : ℂ)) *
                L (χF * ω) (2 * s + ((m + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - (m : ℂ))) /
              (L χF (2 * s + ((m + 1 : ℕ) : ℂ) - (i : ℂ) - (m : ℂ)) *
                L (χF * ω) (2 * s + ((m + 1 : ℕ) : ℂ) - (i : ℂ) - (m : ℂ)))) =
            (∏ i ∈ Finset.range m, L χF (2 * s - (i : ℂ)) / L χF (2 * s + 1 - (i : ℂ))) *
              (∏ i ∈ Finset.range m,
                L (χF * ω) (2 * s - (i : ℂ)) / L (χF * ω) (2 * s + 1 - (i : ℂ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [div_mul_div_comm]
          congr 1
          · congr 1 <;> congr 1 <;> (push_cast; ring)
          · congr 1 <;> congr 1 <;> (push_cast; ring)
        rw [hsplit_row]
        have htel1 : (∏ i ∈ Finset.range m,
            L χF (2 * s - (i : ℂ)) / L χF (2 * s + 1 - (i : ℂ))) =
            L χF (2 * s + 1 - (m : ℂ)) / L χF (2 * s + 1) :=
          prod_ratio_telescope (L χF) (2 * s) m fun k hk ↦ by
            have heq : 2 * s + 1 - (k : ℂ) =
                2 * s - ((m + 1 : ℕ) : ℂ) + ((m + 2 - k : ℕ) : ℂ) := by
              have hle : k ≤ m + 2 := by omega
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [heq]; simpa using hL 0 (m + 2 - k) (by omega)
        have htel2 : (∏ i ∈ Finset.range m,
            L (χF * ω) (2 * s - (i : ℂ)) / L (χF * ω) (2 * s + 1 - (i : ℂ))) =
            L (χF * ω) (2 * s + 1 - (m : ℂ)) / L (χF * ω) (2 * s + 1) :=
          prod_ratio_telescope (L (χF * ω)) (2 * s) m fun k hk ↦ by
            have heq : 2 * s + 1 - (k : ℂ) =
                2 * s - ((m + 1 : ℕ) : ℂ) + ((m + 2 - k : ℕ) : ℂ) := by
              have hle : k ≤ m + 2 := by omega
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [heq]; simpa using hL 1 (m + 2 - k) (by omega)
        rw [htel1, htel2]
    rw [hdiag_split, hoff_split]
    have hrearr :
        ((∏ i ∈ Finset.range m,
            L χF (2 * (s + 1 / 2) + (m : ℂ) - 1 - 2 * (i : ℂ)) /
              L χF (2 * (s + 1 / 2) + (m : ℂ) - 2 * (i : ℂ))) *
          (L χF (2 * s - (m : ℂ)) / L χF (2 * s - (m : ℂ) + 1))) *
        ((∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j,
            (L χF (2 * (s + 1 / 2) + (m : ℂ) - 1 - (i : ℂ) - (j : ℂ)) *
              L (χF * ω) (2 * (s + 1 / 2) + (m : ℂ) - 1 - (i : ℂ) - (j : ℂ))) /
            (L χF (2 * (s + 1 / 2) + (m : ℂ) - (i : ℂ) - (j : ℂ)) *
              L (χF * ω) (2 * (s + 1 / 2) + (m : ℂ) - (i : ℂ) - (j : ℂ)))) *
          ((L χF (2 * s + 1 - (m : ℂ)) / L χF (2 * s + 1)) *
            (L (χF * ω) (2 * s + 1 - (m : ℂ)) / L (χF * ω) (2 * s + 1)))) =
        ((∏ j ∈ Finset.range m, L (χF * ω ^ j) (2 * (s + 1 / 2) - (m : ℂ) + 1 + (j : ℂ))) /
          (∏ j ∈ Finset.range m, L (χF * ω ^ j) (2 * (s + 1 / 2) + (m : ℂ) - (j : ℂ)))) *
        (L χF (2 * s - (m : ℂ)) / L χF (2 * s - (m : ℂ) + 1)) *
        ((L χF (2 * s + 1 - (m : ℂ)) / L χF (2 * s + 1)) *
          (L (χF * ω) (2 * s + 1 - (m : ℂ)) / L (χF * ω) (2 * s + 1))) := by
      rw [← hIH]; ring
    rw [hrearr]
    have hden_eq : (∏ j ∈ Finset.range (m + 1),
        L (χF * ω ^ j) (2 * s + ((m + 1 : ℕ) : ℂ) - (j : ℂ))) =
        (∏ j ∈ Finset.range m, L (χF * ω ^ j) (2 * (s + 1 / 2) + (m : ℂ) - (j : ℂ))) *
          L (χF * ω ^ m) (2 * s + 1) := by
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hden_eq]
    have hL1_ne : L χF (2 * s - (m : ℂ) + 1) ≠ 0 := by
      have heq : 2 * s - (m : ℂ) + 1 = 2 * s - ((m + 1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq]; simpa using hL 0 2 (by omega)
    have hL2_ne : L χF (2 * s + 1) ≠ 0 := by
      have heq : 2 * s + 1 = 2 * s - ((m + 1 : ℕ) : ℂ) + ((m + 2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq]; simpa using hL 0 (m + 2) (by omega)
    have hL3_ne : L (χF * ω) (2 * s + 1) ≠ 0 := by
      have heq : 2 * s + 1 = 2 * s - ((m + 1 : ℕ) : ℂ) + ((m + 2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq]; simpa using hL 1 (m + 2) (by omega)
    have hprod_den_ne : (∏ j ∈ Finset.range m,
        L (χF * ω ^ j) (2 * (s + 1 / 2) + (m : ℂ) - (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        have hlt : j < m := Finset.mem_range.mp hj
        have heq : 2 * (s + 1 / 2) + (m : ℂ) - (j : ℂ) =
            2 * s - ((m + 1 : ℕ) : ℂ) + ((2 * m + 2 - j : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [heq]; exact hL j (2 * m + 2 - j) (by omega)
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, sub_zero, zero_add,
        pow_zero, mul_one, Finset.range_one, Finset.prod_singleton, Nat.cast_one, sub_add_cancel,
        add_zero]
      field_simp [hL2_ne, hL3_ne]
    | succ r =>
      have hnum_split_ih :
          (∏ j ∈ Finset.range (r + 1),
            L (χF * ω ^ j) (2 * (s + 1 / 2) - ((r + 1 : ℕ) : ℂ) + 1 + (j : ℂ))) =
          (∏ j ∈ Finset.range r,
            L (χF * ω ^ j) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + ((j + 2 : ℕ) : ℂ))) *
            L (χF * ω ^ r) (2 * s + 1) := by
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; ring
        · congr 1; push_cast; ring
      have hnum_split_target :
          (∏ j ∈ Finset.range (r + 2),
            L (χF * ω ^ j) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + (j : ℂ))) =
          L χF (2 * s - ((r + 1 : ℕ) : ℂ)) *
            (L (χF * ω) (2 * s + 1 - ((r + 1 : ℕ) : ℂ)) *
              ∏ j ∈ Finset.range r,
                L (χF * ω ^ j) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + ((j + 2 : ℕ) : ℂ))) := by
        rw [Finset.prod_range_succ', Finset.prod_range_succ']
        have h0 : L (χF * ω ^ 0) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + (0 : ℕ)) =
            L χF (2 * s - ((r + 1 : ℕ) : ℂ)) := by
          simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
          congr 1; push_cast; ring
        have h1 : L (χF * ω ^ 1) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + ((0 + 1 : ℕ) : ℂ)) =
            L (χF * ω) (2 * s + 1 - ((r + 1 : ℕ) : ℂ)) := by
          simp only [pow_one]
          congr 1; push_cast; ring
        have hrest : (∏ k ∈ Finset.range r,
            L (χF * ω ^ (k + 1 + 1)) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + ((k + 1 + 1 : ℕ) : ℂ))) =
            ∏ j ∈ Finset.range r,
              L (χF * ω ^ j) (2 * s - ((r + 2 : ℕ) : ℂ) + 1 + ((j + 2 : ℕ) : ℂ)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [show k + 1 + 1 = k + 2 by ring, hω_pow_add_two]
        rw [h0, h1, hrest]; ring
      rw [hnum_split_ih, hnum_split_target]
      have harg_eq : 2 * s + 1 - ((r + 1 : ℕ) : ℂ) = 2 * s - ((r + 1 : ℕ) : ℂ) + 1 := by ring
      rw [harg_eq]
      rcases hω_even_odd r with hr | hr
      · have hr1 : ω ^ (r + 1) = ω := by rw [pow_succ, hr, one_mul]
        rw [hr, hr1, mul_one]
        field_simp [hL1_ne, hL2_ne, hL3_ne, hprod_den_ne]
      · have hr1 : ω ^ (r + 1) = 1 := by rw [pow_succ, hr, hω]
        rw [hr, hr1, mul_one]
        field_simp [hL1_ne, hL2_ne, hL3_ne, hprod_den_ne]

/-- **Gindikin--Karpelevich root-product telescoping theorem** for `tateEulerFactor` on
$U(n, n)$ over any non-archimedean local field $F$ in the region $\mathrm{Re}(s) > n/2$. -/
theorem gindikinKarpelevich_root_product_eq_div (χF ω : PontryaginDual Fˣ) (hω : ω * ω = 1)
    (n : ℕ) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    (∏ i ∈ Finset.range n,
        tateEulerFactor χF (2 * s + (n : ℂ) - 1 - 2 * (i : ℂ)) /
          tateEulerFactor χF (2 * s + (n : ℂ) - 2 * (i : ℂ))) *
      (∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
        (tateEulerFactor χF (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ)) *
          tateEulerFactor (χF * ω) (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ))) /
        (tateEulerFactor χF (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ)) *
          tateEulerFactor (χF * ω) (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ)))) =
      siegelEulerNumer n χF ω s / siegelEulerDenom n χF ω s :=
  gindikinKarpelevich_root_product_general tateEulerFactor χF ω hω n s fun k j _ ↦
    tateEulerFactor_ne_zero_of_re_pos (χF * ω ^ k) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.natCast_re]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)

/-- On unramified data ($c(\psi) = 0$, $\chi_F, \omega$ unramified, $\omega^2 = 1$), dividing the
unramified Gindikin--Karpelevich eigenvalue $a_n(s, \chi_F, \omega) / b_n(s, \chi_F, \omega)$ by
the Lapid--Rallis normalizing factor $c_n(s, \chi_F, \omega, \psi)$ produces the exact ratio
$b_n(-s, \chi_F^{-1}, \omega) / b_n(s, \chi_F, \omega)$. -/
theorem unramified_normalized_eigenvalue_eq_b_ratio
    {ψ : AddChar F ℂ} (hcond : addCharCond ψ = 0)
    {χF ω : PontryaginDual Fˣ} (hχF : IsUnramifiedChar χF)
    (hω_unr : IsUnramifiedChar ω) (hω : ω * ω = 1) (n : ℕ) (s : ℂ)
    (hnum_ne : ∀ j ∈ Finset.range n,
      tateEulerFactor (χF * ω ^ j) (2 * s - (n : ℂ) + 1 + (j : ℂ)) ≠ 0) :
    (siegelEulerNumer n χF ω s / siegelEulerDenom n χF ω s) /
        siegelNormalizingFactor n ψ χF ω s =
      siegelEulerDenom n χF⁻¹ ω (-s) / siegelEulerDenom n χF ω s := by
  have hω_pow_unr : ∀ j : ℕ, IsUnramifiedChar (χF * ω ^ j) := fun j ↦
    isUnramifiedChar_mul hχF (isUnramifiedChar_pow hω_unr j)
  have hω_pow_inv : ∀ j : ℕ, (ω ^ j)⁻¹ = ω ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_inv, ih, ← eq_inv_of_mul_eq_one_left hω, mul_comm]
  have hc_eq : siegelNormalizingFactor n ψ χF ω s =
      siegelEulerNumer n χF ω s / siegelEulerDenom n χF⁻¹ ω (-s) := by
    rw [siegelNormalizingFactor_def, siegelEulerNumer_def, siegelEulerDenom_def,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [tateGammaFactor_of_isUnramified_cond_zero hcond (hω_pow_unr j), inv_div]
    congr 1
    rw [mul_inv, hω_pow_inv j]
    congr 1
    ring
  rw [hc_eq]
  have ha_ne : siegelEulerNumer n χF ω s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hnum_ne
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ ha_ne]

/-- The unramified normalized eigenvalue $\lambda^*_n(s, \chi_F, \omega) =
b_n(-s, \chi_F^{-1}, \omega) / b_n(s, \chi_F, \omega)$. -/
noncomputable def unramifiedNormalizedEigenvalue (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  siegelEulerDenom n χF⁻¹ ω (-s) / siegelEulerDenom n χF ω s

/-- Involutivity of the unramified normalized Siegel eigenvalue:
$\lambda^*_n(-s, \chi_F^{-1}, \omega) \cdot \lambda^*_n(s, \chi_F, \omega) = 1$. -/
theorem unramifiedNormalizedEigenvalue_mul_inv (n : ℕ) (χF ω : PontryaginDual Fˣ) (s : ℂ)
    (hb : siegelEulerDenom n χF ω s ≠ 0) (hb_neg : siegelEulerDenom n χF⁻¹ ω (-s) ≠ 0) :
    unramifiedNormalizedEigenvalue n χF⁻¹ ω (-s) *
      unramifiedNormalizedEigenvalue n χF ω s = 1 := by
  simp only [unramifiedNormalizedEigenvalue, inv_inv, neg_neg]
  field_simp [hb, hb_neg]

/-- Normalized Siegel intertwining operator $M^*(s, \chi, \psi) = c_n(s, \chi, \psi)^{-1} \cdot
M(s, \chi)$ as a $\mathbb{C}$-linear map between degenerate principal series spaces. -/
noncomputable def normalizedIntertwiningOp {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (c : ℂ) (M : V₁ →ₗ[ℂ] V₂) : V₁ →ₗ[ℂ] V₂ :=
  c⁻¹ • M

/-- Evaluation of `normalizedIntertwiningOp`. -/
@[simp, grind =]
theorem normalizedIntertwiningOp_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (c : ℂ) (M : V₁ →ₗ[ℂ] V₂) (v : V₁) :
    normalizedIntertwiningOp c M v = c⁻¹ • M v := by rfl

/-- **Involutivity of the normalized Siegel intertwining operator**:
if $M(-s, (\chi^c)^{-1}) \circ M(s, \chi) = c_n(s, \chi, \psi) c_n(-s, (\chi^c)^{-1}, \psi)
\cdot \mathrm{id}$, then $M^*(-s, (\chi^c)^{-1}, \psi) \circ M^*(s, \chi, \psi) = \mathrm{id}$. -/
theorem normalizedIntertwiningOp_comp_id {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (M₁ : V₁ →ₗ[ℂ] V₂) (M₂ : V₂ →ₗ[ℂ] V₁)
    (hplanch : M₂.comp M₁ = (c₁ * c₂) • LinearMap.id) :
    (normalizedIntertwiningOp c₂ M₂).comp (normalizedIntertwiningOp c₁ M₁) = LinearMap.id := by
  ext v
  simp only [normalizedIntertwiningOp, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    smul_smul, LinearMap.id_apply]
  have hv := congrArg (fun f : V₁ →ₗ[ℂ] V₁ ↦ f v) hplanch
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
  rw [hv, smul_smul]
  have hunit : c₁⁻¹ * c₂⁻¹ * (c₁ * c₂) = 1 := by field_simp [hc₁, hc₂]
  rw [hunit, one_smul]

/-! ### 6. Direct Bochner-Integral Evaluation for Rank-One $U(1, 1)$ -/

/-- The unramified spherical kernel $x \mapsto f_s^\circ(w_0 n(x))$ on the rank-one unipotent
radical $N \cong F$ of $U(1, 1)$: equal to $1$ on $\mathcal{O}_F$ and
$\chi_F(x)^{-1} |x|_F^{-(2s+1)}$ on $F \setminus \mathcal{O}_F$. -/
noncomputable def u11SphericalKernel (χF : PontryaginDual Fˣ) (s : ℂ) (x : F) : ℂ := by
  classical
  exact if h : x ∈ (𝒪[F] : Set F) then 1
  else
    have hx : x ≠ 0 := fun h0 ↦ h (by rw [h0]; exact (𝒪[F]).zero_mem)
    (χF (Units.mk0 x hx) : ℂ)⁻¹ *
      ((normalizedAbsoluteValue F x : ℝ) : ℂ) ^ (-(2 * s + 1))

/-- Value of `u11SphericalKernel` on $\mathcal{O}_F$. -/
theorem u11SphericalKernel_of_mem_integer (χF : PontryaginDual Fˣ) (s : ℂ) {x : F}
    (hx : x ∈ (𝒪[F] : Set F)) :
    u11SphericalKernel χF s x = 1 := by
  simp [u11SphericalKernel, hx]

/-- Value of `u11SphericalKernel` on the valuation sphere $v_F(x) = -k$ ($k \ge 1$) for an
unramified character $\chi_F$. -/
theorem u11SphericalKernel_on_neg_sphere {χF : PontryaginDual Fˣ}
    (hχF : IsUnramifiedChar χF) (s : ℂ) {k : ℕ} (hk : 1 ≤ k) {x : F}
    (hx : x ∈ valSphere F (-(k : ℤ))) :
    u11SphericalKernel χF s x =
      (frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) ^ k := by
  have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_valSphere (-(k : ℤ)) (h0 ▸ hx)
  have hx_val : (normalizedValuation F (Units.mk0 x hx_ne)).toAdd = -(k : ℤ) := by
    have hs := mem_valSphere_iff.mp hx
    have h1 : normalizedValuationWithZero F x =
        (normalizedValuation F (Units.mk0 x hx_ne) : WithZero (Multiplicative ℤ)) := by
      simpa using normalizedValuationWithZero_coe (Units.mk0 x hx_ne)
    rw [h1] at hs
    have h2 : normalizedValuation F (Units.mk0 x hx_ne) = Multiplicative.ofAdd (-(k : ℤ)) :=
      WithZero.coe_inj.mp hs
    exact congrArg Multiplicative.toAdd h2
  have hx_not_int : x ∉ (𝒪[F] : Set F) := by
    intro hint
    have h0 : (0 : ℤ) ≤ (normalizedValuation F (Units.mk0 x hx_ne)).toAdd :=
      (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx_ne)).mp hint
    omega
  simp only [u11SphericalKernel, dite_eq_right hx_not_int]
  rw [apply_eq_frobEigenval_zpow hχF (Units.mk0 x hx_ne), hx_val, zpow_neg, inv_inv,
    zpow_natCast]
  have habs := mem_valSphere_iff_normalizedAbsoluteValue_eq.mp hx
  rw [habs, neg_neg, zpow_natCast]
  push_cast
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (((Nat.card 𝓀[F] : ℂ) ^ k) ^ (-(2 * s + 1))) =
      ((Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (pow_ne_zero k hq_ne),
      Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
    congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_log (pow_pos hq_pos k).le, ← Complex.ofReal_log hq_pos.le,
      Real.log_pow]
    push_cast; ring
  rw [hpow, mul_pow]

/-- **Rank-one $U(1, 1)$ Gindikin--Karpelevich Bochner integral formula**:
for any non-archimedean local field $F$, unramified character $\chi_F$, and $\mathrm{Re}(s) > 0$,
$\int_F f_s^\circ(w_0 n(x)) \, dx = L_F(2s, \chi_F) / L_F(2s + 1, \chi_F)$. -/
theorem u11_intertwining_spherical_integral_eq_euler_ratio [MeasurableSpace F] [BorelSpace F]
    {χF : PontryaginDual Fˣ} (hχF : IsUnramifiedChar χF) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : F, u11SphericalKernel χF s x ∂(localFieldAddHaar F) =
      siegelEulerNumer 1 χF 1 s / siegelEulerDenom 1 χF 1 s := by
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := one_lt_residueCard_real
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by linarith
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set r : ℂ := frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s))
  have hr_norm : ‖r‖ < 1 := by
    rw [norm_mul, norm_frobEigenval, one_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos]
    have hre : (-(2 * s)).re < 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero]
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt hre
  -- Partition `F` into `𝒪[F]` and the countable disjoint union of negative spheres `v(x) = -(k+1)`
  let S : ℕ → Set F := fun n ↦
    if n = 0 then (𝒪[F] : Set F) else valSphere F (-(n : ℤ))
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦ by
    cases n with
    | zero => exact Valuation.isOpen_integer.measurableSet
    | succ k =>
      change MeasurableSet (valSphere F (-((k + 1 : ℕ) : ℤ)))
      rw [valSphere_eq_sdiff]
      exact (isOpen_valBall _).measurableSet.diff (isOpen_valBall _).measurableSet
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    change Disjoint (S m) (S n)
    rw [Set.disjoint_left]
    intro x hxm hxn
    cases m with
    | zero =>
      cases n with
      | zero => exact hmn rfl
      | succ k =>
        have h1 : x ∈ (𝒪[F] : Set F) := hxm
        have h2 : x ∈ valSphere F (-((k + 1 : ℕ) : ℤ)) := hxn
        have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_valSphere _ (h0 ▸ h2)
        have hval := mem_valSphere_iff.mp h2
        have hge : (0 : ℤ) ≤ (normalizedValuation F (Units.mk0 x hx_ne)).toAdd :=
          (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx_ne)).mp h1
        have hveq : (normalizedValuation F (Units.mk0 x hx_ne)).toAdd = -((k + 1 : ℕ) : ℤ) := by
          have h1' : normalizedValuationWithZero F x =
              (normalizedValuation F (Units.mk0 x hx_ne) : WithZero (Multiplicative ℤ)) := by
            simpa using normalizedValuationWithZero_coe (Units.mk0 x hx_ne)
          rw [h1'] at hval
          exact congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hval)
        omega
    | succ j =>
      cases n with
      | zero =>
        have h1 : x ∈ (𝒪[F] : Set F) := hxn
        have h2 : x ∈ valSphere F (-((j + 1 : ℕ) : ℤ)) := hxm
        have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_valSphere _ (h0 ▸ h2)
        have hval := mem_valSphere_iff.mp h2
        have hge : (0 : ℤ) ≤ (normalizedValuation F (Units.mk0 x hx_ne)).toAdd :=
          (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx_ne)).mp h1
        have hveq : (normalizedValuation F (Units.mk0 x hx_ne)).toAdd = -((j + 1 : ℕ) : ℤ) := by
          have h1' : normalizedValuationWithZero F x =
              (normalizedValuation F (Units.mk0 x hx_ne) : WithZero (Multiplicative ℤ)) := by
            simpa using normalizedValuationWithZero_coe (Units.mk0 x hx_ne)
          rw [h1'] at hval
          exact congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hval)
        omega
      | succ k =>
        have h1 := mem_valSphere_iff.mp hxm
        have h2 := mem_valSphere_iff.mp hxn
        have heq : -((j + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) :=
          congrArg Multiplicative.toAdd (WithZero.coe_inj.mp (h1.symm.trans h2))
        exact hmn (by omega)
  have hS_union : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ (𝒪[F] : Set F)
    · exact ⟨0, hx⟩
    · have hx_ne : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (𝒪[F]).zero_mem)
      have hlt : (normalizedValuation F (Units.mk0 x hx_ne)).toAdd < 0 := by
        by_contra hge
        push Not at hge
        exact hx ((mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx_ne)).mpr hge)
      set k := (-(normalizedValuation F (Units.mk0 x hx_ne)).toAdd).toNat
      have hk_pos : 0 < k := by omega
      have hk_eq : (normalizedValuation F (Units.mk0 x hx_ne)).toAdd = -(k : ℤ) := by omega
      refine ⟨k, ?_⟩
      change x ∈ if k = 0 then (𝒪[F] : Set F) else valSphere F (-(k : ℤ))
      rw [ite_eq_right hk_pos.ne', mem_valSphere_iff]
      have h1' : normalizedValuationWithZero F x =
          (normalizedValuation F (Units.mk0 x hx_ne) : WithZero (Multiplicative ℤ)) := by
        simpa using normalizedValuationWithZero_coe (Units.mk0 x hx_ne)
      rw [h1']
      exact congrArg WithZero.coe (Multiplicative.toAdd.injective hk_eq)
  -- Compute each piece integral and its norm
  have hPiece_int : ∀ n : ℕ,
      MeasureTheory.IntegrableOn (u11SphericalKernel χF s) (S n) (localFieldAddHaar F) := by
    intro n
    cases n with
    | zero =>
      have hfin : localFieldAddHaar F (𝒪[F] : Set F) < ⊤ := by
        rw [localFieldAddHaar_integer]; exact ENNReal.one_lt_top
      exact (MeasureTheory.integrableOn_const (C := (1 : ℂ)) hfin.ne).congr_fun
        (fun x hx ↦ (u11SphericalKernel_of_mem_integer χF s hx).symm) (hS_meas 0)
    | succ k =>
      have hfin : localFieldAddHaar F (valSphere F (-((k + 1 : ℕ) : ℤ))) < ⊤ := by
        rw [localFieldAddHaar_valSphere]
        exact ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
          (by rw [neg_neg, zpow_natCast]; exact ENNReal.pow_lt_top (ENNReal.natCast_lt_top _))
      exact (MeasureTheory.integrableOn_const
        (C := (frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) ^ (k + 1))
        hfin.ne).congr_fun
        (fun x hx ↦ (u11SphericalKernel_on_neg_sphere hχF s (Nat.succ_pos k) hx).symm)
        (hS_meas (k + 1))
  have hPiece_val : ∀ n : ℕ,
      ∫ x in S n, u11SphericalKernel χF s x ∂(localFieldAddHaar F) =
        if n = 0 then 1 else (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * r ^ n := by
    intro n
    cases n with
    | zero =>
      rw [ite_eq_left rfl, MeasureTheory.setIntegral_congr_fun (hS_meas 0)
        (fun x hx ↦ u11SphericalKernel_of_mem_integer χF s hx),
        MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]
      change (((localFieldAddHaar F).real (𝒪[F] : Set F) : ℝ) : ℂ) = 1
      simp [MeasureTheory.measureReal_def, localFieldAddHaar_integer]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k),
        MeasureTheory.setIntegral_congr_fun (hS_meas (k + 1))
          (fun x hx ↦ u11SphericalKernel_on_neg_sphere hχF s (Nat.succ_pos k) hx),
        MeasureTheory.setIntegral_const, Complex.real_smul]
      have hvol : (localFieldAddHaar F).real (S (k + 1)) =
          (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (k + 1) := by
        change (localFieldAddHaar F).real (valSphere F (-((k + 1 : ℕ) : ℤ))) = _
        rw [MeasureTheory.measureReal_def, localFieldAddHaar_valSphere, neg_neg, zpow_natCast,
          ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr
            (by exact_mod_cast hq_gt.le)) ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_natCast]
      rw [hvol]
      push_cast
      have hpow_combine :
          (Nat.card 𝓀[F] : ℂ) ^ (k + 1) *
            (frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) ^ (k + 1) =
          r ^ (k + 1) := by
        rw [← mul_pow]
        congr 1
        have h1 : (Nat.card 𝓀[F] : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) =
            (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s)) := by
          conv_lhs => arg 1; rw [← Complex.cpow_one (Nat.card 𝓀[F] : ℂ)]
          rw [← Complex.cpow_add _ _ hq_ne]
          congr 1; ring
        calc (Nat.card 𝓀[F] : ℂ) *
              (frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)))
            = frobEigenval χF *
                ((Nat.card 𝓀[F] : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) := by ring
          _ = r := by rw [h1]
      rw [mul_assoc, hpow_combine]
  have hPiece_norm : ∀ n : ℕ,
      ∫ x in S n, ‖u11SphericalKernel χF s x‖ ∂(localFieldAddHaar F) ≤
        if n = 0 then 1 else ‖r‖ ^ n := by
    intro n
    cases n with
    | zero =>
      rw [ite_eq_left rfl, MeasureTheory.setIntegral_congr_fun (hS_meas 0)
        (fun x hx ↦ by rw [u11SphericalKernel_of_mem_integer χF s hx, norm_one]),
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      change (localFieldAddHaar F).real (𝒪[F] : Set F) ≤ 1
      simp [MeasureTheory.measureReal_def, localFieldAddHaar_integer]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k),
        MeasureTheory.setIntegral_congr_fun (hS_meas (k + 1))
          (fun x hx ↦ by rw [u11SphericalKernel_on_neg_sphere hχF s (Nat.succ_pos k) hx]),
        MeasureTheory.setIntegral_const, smul_eq_mul]
      have hvol : (localFieldAddHaar F).real (S (k + 1)) =
          (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (k + 1) := by
        change (localFieldAddHaar F).real (valSphere F (-((k + 1 : ℕ) : ℤ))) = _
        rw [MeasureTheory.measureReal_def, localFieldAddHaar_valSphere, neg_neg, zpow_natCast,
          ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr
            (by exact_mod_cast hq_gt.le)) ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_natCast]
      rw [hvol, norm_pow, norm_mul, norm_frobEigenval, one_mul,
        Complex.norm_natCast_cpow_of_pos Nat.card_pos, mul_assoc, ← mul_pow]
      have hnorm_r : ‖r‖ = (Nat.card 𝓀[F] : ℝ) ^ (-(2 * s)).re := by
        rw [norm_mul, norm_frobEigenval, one_mul,
          Complex.norm_natCast_cpow_of_pos Nat.card_pos]
      have hstep : (Nat.card 𝓀[F] : ℝ) * (Nat.card 𝓀[F] : ℝ) ^ (-(2 * s + 1)).re = ‖r‖ := by
        rw [hnorm_r]
        conv_lhs => arg 1; rw [← Real.rpow_one (Nat.card 𝓀[F] : ℝ)]
        rw [← Real.rpow_add hq_pos]
        congr 1; simp
      rw [hstep]
      have hfac : 1 - (Nat.card 𝓀[F] : ℝ)⁻¹ ≤ 1 := by
        linarith [inv_pos.mpr hq_pos]
      nlinarith [pow_nonneg (norm_nonneg r) (k + 1)]
  have hSummable_norm : Summable (fun n : ℕ ↦
      ∫ x in S n, ‖u11SphericalKernel χF s x‖ ∂(localFieldAddHaar F)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hPiece_norm ?_
    have hgeom : Summable (fun n : ℕ ↦ ‖r‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg r) hr_norm
    exact hgeom.congr_atTop (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [ite_eq_right (by omega)]⟩)
  have hInt_union :
      MeasureTheory.IntegrableOn (u11SphericalKernel χF s) (⋃ n : ℕ, S n) (localFieldAddHaar F) :=
    MeasureTheory.integrableOn_iUnion_of_summable_integral_norm hPiece_int hSummable_norm
  have hHasSum := MeasureTheory.hasSum_integral_iUnion hS_meas hS_disj hInt_union
  rw [hS_union, MeasureTheory.setIntegral_univ] at hHasSum
  have hHasSum_eval : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * r ^ n)
      (∫ x : F, u11SphericalKernel χF s x ∂(localFieldAddHaar F)) := by
    simpa only [hPiece_val] using hHasSum
  -- Sum the geometric series explicitly
  have hGeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r * (1 - r)⁻¹) := by
    have h0 := hasSum_geometric_of_norm_lt_one hr_norm
    simpa [pow_succ', mul_comm] using h0.mul_left r
  have hTail : HasSum (fun k : ℕ ↦ (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * r ^ (k + 1))
      ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (r * (1 - r)⁻¹)) :=
    hGeom.mul_left (1 - (Nat.card 𝓀[F] : ℂ)⁻¹)
  have hFull : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * r ^ n)
      (1 + (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (r * (1 - r)⁻¹)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, add_sub_cancel_left]
    simpa [Nat.succ_ne_zero] using hTail
  have hint_eq : (∫ x : F, u11SphericalKernel χF s x ∂(localFieldAddHaar F)) =
      1 + (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (r * (1 - r)⁻¹) :=
    hHasSum_eval.unique hFull
  rw [hint_eq, siegelEulerNumer_one, siegelEulerDenom_one,
    tateEulerFactor_of_isUnramified hχF (2 * s),
    tateEulerFactor_of_isUnramified hχF (2 * s + 1)]
  have h1r_ne : 1 - r ≠ 0 := by
    intro h0
    have h1 : r = 1 := sub_eq_zero.mp h0 |>.symm
    rw [h1, norm_one] at hr_norm
    exact lt_irrefl _ hr_norm
  have hr_shift : frobEigenval χF * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) =
      (Nat.card 𝓀[F] : ℂ)⁻¹ * r := by
    have h1 : (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) =
        (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s)) := by
      rw [show -(2 * s + 1) = (-1 : ℂ) + (-(2 * s)) by ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
    rw [h1]; ring
  rw [hr_shift]
  change 1 + (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (r * (1 - r)⁻¹) =
    (1 - r)⁻¹ / (1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * r)⁻¹
  rw [div_inv_eq_mul]
  field_simp [h1r_ne]
  ring

/-- Rank-one $U(1, 1)$ normalized spherical intertwining scalar from the Bochner integral
satisfies exact involutivity. -/
theorem u11_normalized_intertwining_involutive [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hcond : addCharCond ψ = 0)
    {χF : PontryaginDual Fˣ} (hχF : IsUnramifiedChar χF) {s : ℂ} (hs : 0 < s.re)
    (hb_neg : siegelEulerDenom 1 χF⁻¹ 1 (-s) ≠ 0) :
    unramifiedNormalizedEigenvalue 1 χF⁻¹ 1 (-s) *
      ((∫ x : F, u11SphericalKernel χF s x ∂(localFieldAddHaar F)) /
        siegelNormalizingFactor 1 ψ χF 1 s) = 1 := by
  rw [u11_intertwining_spherical_integral_eq_euler_ratio hχF hs]
  have hnum_ne : ∀ j ∈ Finset.range 1,
      tateEulerFactor (χF * (1 : PontryaginDual Fˣ) ^ j)
        (2 * s - ((1 : ℕ) : ℂ) + 1 + (j : ℂ)) ≠ 0 := by
    intro j hj
    have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
    subst hj0
    simp only [pow_zero, mul_one, Nat.cast_zero, Nat.cast_one, add_zero, sub_add_cancel]
    exact tateEulerFactor_ne_zero_of_re_pos χF (by simp; linarith)
  rw [unramified_normalized_eigenvalue_eq_b_ratio hcond hχF isUnramifiedChar_one
    (mul_one 1) 1 s hnum_ne]
  have hb : siegelEulerDenom 1 χF 1 s ≠ 0 := by
    rw [siegelEulerDenom_one]
    exact tateEulerFactor_ne_zero_of_re_pos χF (by simp; linarith)
  exact unramifiedNormalizedEigenvalue_mul_inv 1 χF 1 s hb hb_neg

end GindikinKarpelevich

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rank-one $U(1, 1)$ spherical Bochner integral witness over $\mathbb{Q}_3$ at $s = 1$:
$\int_{\mathbb{Q}_3} f_1^\circ(w_0 n(x)) \, dx = \frac{1 - 3^{-3}}{1 - 3^{-2}} = \frac{13}{12}$. -/
theorem u11_spherical_integral_padic_three_witness :
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    let _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∫ x : ℚ_[3], u11SphericalKernel (1 : PontryaginDual ℚ_[3]ˣ) 1 x ∂(localFieldAddHaar ℚ_[3]) =
      (13 : ℂ) / 12 := by
  intro _ _ _
  rw [u11_intertwining_spherical_integral_eq_euler_ratio isUnramifiedChar_one (by simp)]
  simp only [siegelEulerNumer_one, siegelEulerDenom_one, tateEulerFactor_padic_one]
  have h2 : ((3 : ℕ) : ℂ) ^ (-(2 * (1 : ℂ))) = (9 : ℂ)⁻¹ := by
    rw [mul_one, show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have h3 : ((3 : ℕ) : ℂ) ^ (-(2 * (1 : ℂ) + 1)) = (27 : ℂ)⁻¹ := by
    rw [show -(2 * (1 : ℂ) + 1) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [h2, h3]
  norm_num

/-- Concrete non-vacuity witness for the doubled Hermitian space, complete Lagrangian polarization,
Siegel parabolic intersection, and Siegel Weyl involution on $W = \mathbb{Q}$. -/
theorem doubled_hermitian_polarization_rat_witness :
    let σ : ℚ ≃+* ℚ := RingEquiv.refl ℚ
    let H : ℚ →ₗ[ℚ] ℚ →ₛₗ[σ.toRingHom] ℚ := LinearMap.mul ℚ ℚ
    IsHermitianForm σ H ∧ IsNondegenerateHermitian σ H ∧
      IsCompl (diagLagrangian ℚ ℚ) (antiDiagLagrangian ℚ ℚ) ∧
      siegelWeylElem σ H * siegelWeylElem σ H = 1 ∧
      siegelWeylElem σ H ∉ siegelParabolic σ H := by
  intro σ H
  refine ⟨(isHermitianForm_iff σ H).mpr fun x y ↦ mul_comm y x,
    fun x hx ↦ by
      have h1 := hx 1
      change x * 1 = 0 at h1
      simpa using h1,
    isCompl_diag_antiDiag (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)),
    siegelWeylElem_mul_self σ H, fun hmem ↦ ?_⟩
  have h := (mem_siegelParabolic_iff.mp hmem).1 (1 : ℚ)
  simp [siegelWeylElem_apply] at h
  norm_num at h

end Witnesses

end UnitaryDoubling

