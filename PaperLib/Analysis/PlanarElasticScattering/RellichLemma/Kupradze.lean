module

public import PaperLib.Analysis.PlanarElasticScattering.BettiKupradze
public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Vector Kupradze–Rellich Uniqueness and Far-Field Pattern Theory

Far-field polarization, orthogonal P/S far-field recovery, asymptotic far-field pattern
uniqueness, exterior vector Kupradze–Rellich uniqueness, and entire Kupradze-radiating Navier
uniqueness on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Elasticity.IsLongitudinalPolarized`, `Elasticity.IsTransversePolarized`,
  `Elasticity.isLongitudinalPolarized_iff_eq_longitudinalProj`,
  `Elasticity.isTransversePolarized_iff_eq_transverseProj`,
  `Elasticity.isLongitudinalPolarized_iff_exists_smul`,
  `Elasticity.isTransversePolarized_iff_exists_smul`,
  `Elasticity.longitudinalProj_add_eq_left_of_polarized`,
  `Elasticity.transverseProj_add_eq_right_of_polarized`,
  `Elasticity.add_eq_zero_iff_of_polarized`: far-field polarization and orthogonal P/S recovery.
- `Elasticity.HasKupradzeFarField`, `Elasticity.HasModeFarField`,
  `Elasticity.HasKupradzeFarField.zero`, `Elasticity.HasKupradzeFarField.add`,
  `Elasticity.HasKupradzeFarField.sub`, `Elasticity.HasModeFarField.hasKupradzeFarField_add`,
  `Elasticity.hasKupradzeFarField_of_bigO_rpow_neg_three_halves`,
  `Elasticity.HasKupradzeFarField.unique_on_sphere`,
  `Elasticity.HasKupradzeFarField.tendsto_sqrt_mul_norm_of_add_eq_zero`:
  asymptotic Kupradze far-field expansions, uniqueness, and zero-far-field decay.
- `Elasticity.eq_zero_exterior_of_kupradzeNavierOp_of_sqrt_tendsto_zero`,
  `Elasticity.eq_zero_exterior_of_kupradzeNavierOp_of_zero_farField`,
  `Elasticity.eq_exterior_of_kupradzeNavierOp_of_farField_eq`,
  `Elasticity.eq_zero_exterior_of_kupradzeNavierOp_of_hasModeFarField_zero`:
  exterior vector Kupradze–Rellich uniqueness.
- `Elasticity.eq_zero_of_entire_kupradzeNavierOp_of_isKupradzeRadiating`:
  entire Kupradze-radiating Navier uniqueness on `ℝ²`.
-/

@[expose] public section

namespace Elasticity

open Filter MeasureTheory Set
open scoped ContDiff Convolution Topology Real

/-! ### Far-Field Polarization and Orthogonal P/S Recovery -/

section FarFieldPolarization

/-- Longitudinal far-field polarization: `Π_s(x̂) u_p^∞(x̂) = 0` on `‖x̂‖ = 1`. -/
def IsLongitudinalPolarized
    (up_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → transverseProj xhat (up_inf xhat) = 0

lemma isLongitudinalPolarized_def
    (up_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsLongitudinalPolarized up_inf ↔
      ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → transverseProj xhat (up_inf xhat) = 0 :=
  Iff.rfl

lemma isLongitudinalPolarized_iff
    (up_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsLongitudinalPolarized up_inf ↔
      ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → transverseProj xhat (up_inf xhat) = 0 :=
  Iff.rfl

/-- Transverse far-field polarization: `Π_p(x̂) u_s^∞(x̂) = 0` on `‖x̂‖ = 1`. -/
def IsTransversePolarized
    (us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → longitudinalProj xhat (us_inf xhat) = 0

lemma isTransversePolarized_def
    (us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsTransversePolarized us_inf ↔
      ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → longitudinalProj xhat (us_inf xhat) = 0 :=
  Iff.rfl

lemma isTransversePolarized_iff
    (us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsTransversePolarized us_inf ↔
      ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → longitudinalProj xhat (us_inf xhat) = 0 :=
  Iff.rfl

/-- `IsLongitudinalPolarized up_inf` holds iff `up_inf` is fixed by `longitudinalProj` on `S¹`. -/
theorem isLongitudinalPolarized_iff_eq_longitudinalProj
    (up_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsLongitudinalPolarized up_inf ↔ ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
      up_inf xhat = longitudinalProj xhat (up_inf xhat) := by
  constructor <;> intro h xhat hx
  · have h1 := longitudinalProj_add_transverseProj xhat (up_inf xhat)
    rw [h xhat hx, add_zero] at h1; exact h1.symm
  · rw [transverseProj_def, ← h xhat hx, sub_self]

/-- `IsTransversePolarized us_inf` holds iff `us_inf` is fixed by `transverseProj` on `S¹`. -/
theorem isTransversePolarized_iff_eq_transverseProj
    (us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsTransversePolarized us_inf ↔ ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
      us_inf xhat = transverseProj xhat (us_inf xhat) := by
  constructor <;> intro h xhat hx
  · rw [transverseProj_def, h xhat hx, sub_zero]
  · have h1 := longitudinalProj_add_transverseProj xhat (us_inf xhat)
    rw [← h xhat hx] at h1; exact add_right_cancel (h1.trans (zero_add _).symm)

/-- Scalar-multiple characterization of `IsLongitudinalPolarized`: `u_p^∞(x̂) = c • x̂` on `S¹`. -/
theorem isLongitudinalPolarized_iff_exists_smul
    (up_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsLongitudinalPolarized up_inf ↔ ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
      ∃ c : ℂ, up_inf xhat = c • realToComplexVec xhat := by
  rw [isLongitudinalPolarized_iff_eq_longitudinalProj]
  constructor <;> intro h xhat hx
  · refine ⟨planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)) (up_inf xhat), ?_⟩
    conv_lhs => rw [h xhat hx]
    rw [longitudinalProj_def, realToComplexVec_def]
  · obtain ⟨c, hc⟩ := h xhat hx
    have hsq : ‖xhat‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    have hself : planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ))
        (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)) = 1 := by
      rw [planarBilinDot_planarVecMk]; linear_combination (by exact_mod_cast hsq :
        (xhat 0 : ℂ) ^ 2 + (xhat 1 : ℂ) ^ 2 = 1)
    rw [hc, longitudinalProj_smul, realToComplexVec_def, longitudinalProj_def, hself, one_smul]

/-- Scalar-multiple characterization of `IsTransversePolarized`: `u_s^∞(x̂) = c • x̂^⊥` on `S¹`. -/
theorem isTransversePolarized_iff_exists_smul
    (us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsTransversePolarized us_inf ↔ ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
      ∃ c : ℂ, us_inf xhat = c • realToComplexVec (orthogVec xhat) := by
  rw [isTransversePolarized_iff_eq_transverseProj]
  constructor <;> intro h xhat hx
  · refine ⟨planarBilinDot (planarVecMk (orthogVec xhat 0 : ℂ) (orthogVec xhat 1 : ℂ))
      (us_inf xhat), ?_⟩
    conv_lhs => rw [h xhat hx]
    rw [transverseProj_eq_orthogVec hx, realToComplexVec_def]
  · obtain ⟨c, hc⟩ := h xhat hx
    have horth : planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ))
        (planarVecMk (orthogVec xhat 0 : ℂ) (orthogVec xhat 1 : ℂ)) = 0 := by
      rw [planarBilinDot_planarVecMk, orthogVec_zero_apply, orthogVec_one_apply, Complex.ofReal_neg]
      ring
    rw [hc, transverseProj_def, longitudinalProj_smul, realToComplexVec_def, longitudinalProj_def,
      horth, zero_smul, smul_zero, sub_zero]

/-- Zero is longitudinally polarized. -/
theorem isLongitudinalPolarized_zero : IsLongitudinalPolarized 0 :=
  fun _ _ ↦ by simp [transverseProj_zero]

/-- Zero is transversely polarized. -/
theorem isTransversePolarized_zero : IsTransversePolarized 0 :=
  fun _ _ ↦ by simp [longitudinalProj_zero]

/-- Pointwise sums preserve longitudinal polarization. -/
theorem IsLongitudinalPolarized.add {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : IsLongitudinalPolarized f) (hg : IsLongitudinalPolarized g) :
    IsLongitudinalPolarized (f + g) := fun xhat hx ↦ by
  rw [Pi.add_apply, transverseProj_add, hf xhat hx, hg xhat hx, add_zero]

/-- Pointwise differences preserve longitudinal polarization. -/
theorem IsLongitudinalPolarized.sub {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : IsLongitudinalPolarized f) (hg : IsLongitudinalPolarized g) :
    IsLongitudinalPolarized (f - g) := fun xhat hx ↦ by
  rw [Pi.sub_apply, transverseProj_sub, hf xhat hx, hg xhat hx, sub_self]

/-- Pointwise sums preserve transverse polarization. -/
theorem IsTransversePolarized.add {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : IsTransversePolarized f) (hg : IsTransversePolarized g) :
    IsTransversePolarized (f + g) := fun xhat hx ↦ by
  rw [Pi.add_apply, longitudinalProj_add, hf xhat hx, hg xhat hx, add_zero]

/-- Pointwise differences preserve transverse polarization. -/
theorem IsTransversePolarized.sub {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : IsTransversePolarized f) (hg : IsTransversePolarized g) :
    IsTransversePolarized (f - g) := fun xhat hx ↦ by
  rw [Pi.sub_apply, longitudinalProj_sub, hf xhat hx, hg xhat hx, sub_self]

/-- Orthogonal P-wave recovery: `Π_p(x̂)(u_p^∞(x̂) + u_s^∞(x̂)) = u_p^∞(x̂)` on `S¹`. -/
theorem longitudinalProj_add_eq_left_of_polarized
    {up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hp : IsLongitudinalPolarized up_inf) (hs : IsTransversePolarized us_inf)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) :
    longitudinalProj xhat (up_inf xhat + us_inf xhat) = up_inf xhat := by
  rw [longitudinalProj_add, hs xhat hx, add_zero,
    ← (isLongitudinalPolarized_iff_eq_longitudinalProj up_inf).mp hp xhat hx]

/-- Orthogonal S-wave recovery: `Π_s(x̂)(u_p^∞(x̂) + u_s^∞(x̂)) = u_s^∞(x̂)` on `S¹`. -/
theorem transverseProj_add_eq_right_of_polarized
    {up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hp : IsLongitudinalPolarized up_inf) (hs : IsTransversePolarized us_inf)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) :
    transverseProj xhat (up_inf xhat + us_inf xhat) = us_inf xhat := by
  rw [transverseProj_add, hp xhat hx, zero_add,
    ← (isTransversePolarized_iff_eq_transverseProj us_inf).mp hs xhat hx]

/-- For longitudinally polarized `up_inf` and transversely polarized `us_inf`, `up_inf + us_inf = 0`
on `S¹` iff both vanish on `S¹`. -/
theorem add_eq_zero_iff_of_polarized
    {up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hp : IsLongitudinalPolarized up_inf) (hs : IsTransversePolarized us_inf) :
    (∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → up_inf xhat + us_inf xhat = 0) ↔
      (∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → up_inf xhat = 0) ∧
      (∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → us_inf xhat = 0) := by
  refine ⟨fun h ↦ ⟨fun xhat hx ↦ ?_, fun xhat hx ↦ ?_⟩,
    fun ⟨h1, h2⟩ xhat hx ↦ by rw [h1 xhat hx, h2 xhat hx, add_zero]⟩
  · rw [← longitudinalProj_add_eq_left_of_polarized hp hs hx, h xhat hx, longitudinalProj_zero]
  · rw [← transverseProj_add_eq_right_of_polarized hp hs hx, h xhat hx, transverseProj_zero]

end FarFieldPolarization

/-! ### Asymptotic Kupradze Far-Field Expansions and Uniqueness -/

section FarFieldExpansion

/-- Asymptotic planar Kupradze far-field expansion predicate at wavenumbers `(kp, ks)`:
`up_inf` is longitudinally polarized, `us_inf` is transversely polarized, and
`√‖x‖ * ‖u(x) - (e^{i k_p ‖x‖} / √‖x‖) u_p^∞(x̂) - (e^{i k_s ‖x‖} / √‖x‖) u_s^∞(x̂)‖ → 0`
along `Filter.cocompact (EuclideanSpace ℝ (Fin 2))`. -/
def HasKupradzeFarField (kp ks : ℝ)
    (u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
      ‖u x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            up_inf (‖x‖⁻¹ • x) -
          (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

lemma hasKupradzeFarField_def (kp ks : ℝ)
    (u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    HasKupradzeFarField kp ks u up_inf us_inf ↔
      IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖u x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
                up_inf (‖x‖⁻¹ • x) -
              (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
                us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := Iff.rfl

lemma hasKupradzeFarField_iff (kp ks : ℝ)
    (u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    HasKupradzeFarField kp ks u up_inf us_inf ↔
      IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖u x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
                up_inf (‖x‖⁻¹ • x) -
              (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
                us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := Iff.rfl

/-- Separate P-mode and S-mode far-field expansion predicate at wavenumbers `(kp, ks)`. -/
def HasModeFarField (kp ks : ℝ)
    (up us up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
      ‖up x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
        up_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
      ‖us x - (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
        us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

lemma hasModeFarField_def (kp ks : ℝ)
    (up us up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    HasModeFarField kp ks up us up_inf us_inf ↔
      IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖up x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            up_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖us x - (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := Iff.rfl

lemma hasModeFarField_iff (kp ks : ℝ)
    (up us up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    HasModeFarField kp ks up us up_inf us_inf ↔
      IsLongitudinalPolarized up_inf ∧ IsTransversePolarized us_inf ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖up x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            up_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ *
          ‖us x - (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            us_inf (‖x‖⁻¹ • x)‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := Iff.rfl

/-- The zero displacement field has zero Kupradze far-field patterns `(0, 0)`. -/
theorem HasKupradzeFarField.zero (kp ks : ℝ) : HasKupradzeFarField kp ks 0 0 0 :=
  ⟨isLongitudinalPolarized_zero, isTransversePolarized_zero, by simp⟩

/-- The zero P- and S-mode fields have zero mode far-field patterns `(0, 0)`. -/
theorem HasModeFarField.zero (kp ks : ℝ) : HasModeFarField kp ks 0 0 0 0 :=
  ⟨isLongitudinalPolarized_zero, isTransversePolarized_zero, by simp, by simp⟩

private lemma tendsto_sqrt_mul_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₁ : Tendsto (fun x ↦ Real.sqrt ‖x‖ * g₁ x) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0))
    (hg₂ : Tendsto (fun x ↦ Real.sqrt ‖x‖ * g₂ x) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0))
    (hle : ∀ x, ‖f x‖ ≤ g₁ x + g₂ x) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖f x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
  squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun x ↦ (mul_le_mul_of_nonneg_left (hle x) (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _))
    (by simpa using hg₁.add hg₂)

/-- Linearity (addition) of `HasKupradzeFarField`. -/
theorem HasKupradzeFarField.add {kp ks : ℝ}
    {u₁ u₂ up₁ up₂ us₁ us₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (h₁ : HasKupradzeFarField kp ks u₁ up₁ us₁) (h₂ : HasKupradzeFarField kp ks u₂ up₂ us₂) :
    HasKupradzeFarField kp ks (u₁ + u₂) (up₁ + up₂) (us₁ + us₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, tendsto_sqrt_mul_norm_le h₁.2.2 h₂.2.2 fun x ↦ by
    refine le_trans (le_of_eq (congr_arg norm ?_)) (norm_add_le _ _)
    simp only [Pi.add_apply, smul_add]; abel⟩

/-- Linearity (subtraction) of `HasKupradzeFarField`. -/
theorem HasKupradzeFarField.sub {kp ks : ℝ}
    {u₁ u₂ up₁ up₂ us₁ us₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (h₁ : HasKupradzeFarField kp ks u₁ up₁ us₁) (h₂ : HasKupradzeFarField kp ks u₂ up₂ us₂) :
    HasKupradzeFarField kp ks (u₁ - u₂) (up₁ - up₂) (us₁ - us₂) :=
  ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, tendsto_sqrt_mul_norm_le h₁.2.2 h₂.2.2 fun x ↦ by
    refine le_trans (le_of_eq (congr_arg norm ?_)) (norm_sub_le _ _)
    simp only [Pi.sub_apply, smul_sub]; abel⟩

/-- Separate P-mode and S-mode far-field expansions imply `HasKupradzeFarField` for `up + us`. -/
theorem HasModeFarField.hasKupradzeFarField_add {kp ks : ℝ}
    {up us up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (h : HasModeFarField kp ks up us up_inf us_inf) :
    HasKupradzeFarField kp ks (up + us) up_inf us_inf :=
  ⟨h.1, h.2.1, tendsto_sqrt_mul_norm_le h.2.2.1 h.2.2.2 fun x ↦ by
    refine le_trans (le_of_eq (congr_arg norm ?_)) (norm_add_le _ _)
    simp only [Pi.add_apply]; abel⟩

/-- An explicit `O(‖x‖^{-(3/2)})` remainder estimate outside a ball of radius `R` implies
`HasKupradzeFarField`. -/
theorem hasKupradzeFarField_of_bigO_rpow_neg_three_halves {kp ks : ℝ}
    {u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hp : IsLongitudinalPolarized up_inf) (hs : IsTransversePolarized us_inf)
    (hrem : ∃ C R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ →
      ‖u x - (Complex.exp (Complex.I * (kp : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            up_inf (‖x‖⁻¹ • x) -
          (Complex.exp (Complex.I * (ks : ℂ) * (‖x‖ : ℂ)) / (Real.sqrt ‖x‖ : ℂ)) •
            us_inf (‖x‖⁻¹ • x)‖ ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ))) :
    HasKupradzeFarField kp ks u up_inf us_inf := by
  refine ⟨hp, hs, ?_⟩; obtain ⟨C, R, hC⟩ := hrem
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul (max C 0))
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (max R 1))] with x hx
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right R 1) hx)
  have hrpow : Real.sqrt ‖x‖ * ‖x‖ ^ (-(3 / 2 : ℝ)) = ‖x‖⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos,
      show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  calc Real.sqrt ‖x‖ * _ ≤ Real.sqrt ‖x‖ * (C * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC x (lt_of_le_of_lt (le_max_left R 1) hx)) (Real.sqrt_nonneg _)
    _ = C * ‖x‖⁻¹ := by rw [mul_left_comm, hrpow]
    _ ≤ max C 0 * ‖x‖⁻¹ := mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hx_pos.le)

/-- No nonzero constant displacement field `x ↦ c` admits a Kupradze far-field expansion with
vanishing far-field patterns `(0, 0)`. -/
theorem not_hasKupradzeFarField_const_zero (kp ks : ℝ) {c : EuclideanSpace ℂ (Fin 2)}
    (hc : c ≠ 0) : ¬ HasKupradzeFarField kp ks (fun _ ↦ c) 0 0 := fun h ↦ by
  have h1 := h.2.2; simp only [Pi.zero_apply, smul_zero, sub_zero] at h1
  exact not_tendsto_nhds_of_tendsto_atTop
    ((Real.tendsto_sqrt_atTop.comp tendsto_norm_cocompact_atTop).atTop_mul_const
      (norm_pos_iff.mpr hc)) 0 h1

private lemma norm_longitudinalProj_le {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) : ‖longitudinalProj xhat w‖ ≤ ‖w‖ := by
  have hsq := norm_sq_longitudinalProj_add_transverseProj hx w
  nlinarith [norm_nonneg (longitudinalProj xhat w), norm_nonneg w,
    sq_nonneg ‖transverseProj xhat w‖]

private lemma norm_transverseProj_le {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) : ‖transverseProj xhat w‖ ≤ ‖w‖ := by
  have hsq := norm_sq_longitudinalProj_add_transverseProj hx w
  nlinarith [norm_nonneg (transverseProj xhat w), norm_nonneg w,
    sq_nonneg ‖longitudinalProj xhat w‖]

private lemma tendsto_ray_cocompact {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) :
    Tendsto (fun r : ℝ ↦ r • xhat) atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
  rw [Filter.tendsto_def]; intro s hs; rw [Filter.mem_cocompact] at hs; obtain ⟨K, hK, hsub⟩ := hs
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  filter_upwards [eventually_gt_atTop (max M 0)] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_right M 0) hr
  refine hsub fun hmem ↦ ?_
  have := hM hmem
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le, hx,
    mul_one] at this
  linarith [le_max_left M 0]

/-- **Uniqueness of Kupradze Far-Field Patterns on `S¹`**: if a displacement field `u` admits two
Kupradze far-field expansions `(up₁, us₁)` and `(up₂, us₂)` at wavenumbers `(kp, ks)`, then
`up₁ x̂ = up₂ x̂` and `us₁ x̂ = us₂ x̂` for every unit direction `‖x̂‖ = 1`. -/
theorem HasKupradzeFarField.unique_on_sphere {kp ks : ℝ}
    {u up₁ us₁ up₂ us₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (h₁ : HasKupradzeFarField kp ks u up₁ us₁) (h₂ : HasKupradzeFarField kp ks u up₂ us₂)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) :
    up₁ xhat = up₂ xhat ∧ us₁ xhat = us₂ xhat := by
  have hdiff := h₁.sub h₂
  have hsum : Tendsto (fun r : ℝ ↦
      ‖Complex.exp (Complex.I * (kp : ℂ) * (r : ℂ)) • (up₁ xhat - up₂ xhat) +
        Complex.exp (Complex.I * (ks : ℂ) * (r : ℂ)) • (us₁ xhat - us₂ xhat)‖) atTop (𝓝 0) := by
    refine (hdiff.2.2.comp (tendsto_ray_cocompact hx)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Function.comp_apply]
    have hrn : ‖r • xhat‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hx, mul_one]
    have hdir : r⁻¹ • (r • xhat) = xhat := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hs_ne : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hvec : (u - u) (r • xhat) -
          (Complex.exp (Complex.I * (kp : ℂ) * (r : ℂ)) / (Real.sqrt r : ℂ)) • (up₁ - up₂) xhat -
          (Complex.exp (Complex.I * (ks : ℂ) * (r : ℂ)) / (Real.sqrt r : ℂ)) • (us₁ - us₂) xhat =
        -(((Complex.exp (Complex.I * (kp : ℂ) * (r : ℂ)) / (Real.sqrt r : ℂ)) •
            (up₁ xhat - up₂ xhat)) +
          ((Complex.exp (Complex.I * (ks : ℂ) * (r : ℂ)) / (Real.sqrt r : ℂ)) •
            (us₁ xhat - us₂ xhat))) := by simp only [Pi.sub_apply]; abel
    rw [hrn, hdir, hvec, norm_neg, ← Real.norm_of_nonneg hs_pos.le, ← Complex.norm_real,
      ← norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, smul_add, smul_smul,
      smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
  have hexp : ∀ (k r : ℝ), ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := fun k r ↦ by
    rw [show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hlp :=
    ((isLongitudinalPolarized_iff_eq_longitudinalProj (up₁ - up₂)).mp hdiff.1 xhat hx).symm
  have hts :=
    ((isTransversePolarized_iff_eq_transverseProj (us₁ - us₂)).mp hdiff.2.1 xhat hx).symm
  have hlp0 : longitudinalProj xhat (us₁ xhat - us₂ xhat) = 0 := by
    simpa [Pi.sub_apply] using hdiff.2.1 xhat hx
  have hts0 : transverseProj xhat (up₁ xhat - up₂ xhat) = 0 := by
    simpa [Pi.sub_apply] using hdiff.1 xhat hx
  simp only [Pi.sub_apply] at hlp hts
  have hp0 := le_of_tendsto_of_tendsto (f := fun _ : ℝ ↦ ‖up₁ xhat - up₂ xhat‖)
    tendsto_const_nhds hsum (Eventually.of_forall fun r ↦ by
      have h1 := norm_longitudinalProj_le hx
        (Complex.exp (Complex.I * (kp : ℂ) * (r : ℂ)) • (up₁ xhat - up₂ xhat) +
          Complex.exp (Complex.I * (ks : ℂ) * (r : ℂ)) • (us₁ xhat - us₂ xhat))
      rwa [longitudinalProj_add, longitudinalProj_smul, longitudinalProj_smul, hlp,
        hlp0, smul_zero, add_zero, norm_smul, hexp kp r, one_mul] at h1)
  have hs0 := le_of_tendsto_of_tendsto (f := fun _ : ℝ ↦ ‖us₁ xhat - us₂ xhat‖)
    tendsto_const_nhds hsum (Eventually.of_forall fun r ↦ by
      have h1 := norm_transverseProj_le hx
        (Complex.exp (Complex.I * (kp : ℂ) * (r : ℂ)) • (up₁ xhat - up₂ xhat) +
          Complex.exp (Complex.I * (ks : ℂ) * (r : ℂ)) • (us₁ xhat - us₂ xhat))
      rwa [transverseProj_add, transverseProj_smul, transverseProj_smul, hts0, hts,
        smul_zero, zero_add, norm_smul, hexp ks r, one_mul] at h1)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hp0 (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hs0 (norm_nonneg _)))⟩

/-- Zero total far-field implies `√‖x‖ * ‖u x‖ → 0` along `cocompact`. -/
theorem HasKupradzeFarField.tendsto_sqrt_mul_norm_of_add_eq_zero {kp ks : ℝ}
    {u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hff : HasKupradzeFarField kp ks u up_inf us_inf)
    (hzero : ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → up_inf xhat + us_inf xhat = 0) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ * ‖u x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨hp0, hs0⟩ := (add_eq_zero_iff_of_polarized hff.1 hff.2.1).mp hzero
  refine hff.2.2.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne']
  rw [hp0 _ hunit, hs0 _ hunit, smul_zero, smul_zero, sub_zero, sub_zero]

end FarFieldExpansion

/-! ### Smooth Exterior Mollification and Vector Kupradze–Rellich Uniqueness -/

section ExteriorKupradzeRellich

private noncomputable def bumpMollifier (ε : ℝ) (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

private lemma support_bumpMollifier_subset {ε : ℝ} (hε : 0 < ε)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε) :
    (bumpMollifier ε hε).normed volume y = 0 := by
  by_contra hne; have hmem : y ∈ Function.support ((bumpMollifier ε hε).normed volume) := hne
  rw [(bumpMollifier ε hε).support_normed_eq] at hmem; exact hy (Metric.ball_subset_closedBall hmem)

private lemma locallyIntegrable_exteriorCutoff {R₁ : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hu : ContinuousOn u {z | R₁ ≤ ‖z‖}) :
    LocallyIntegrable (fun z ↦ if R₁ < ‖z‖ then u z else 0) volume := fun x ↦ by
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | R₁ < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hu_on : ContinuousOn u {z : EuclideanSpace ℝ (Fin 2) | R₁ < ‖z‖} :=
    hu.mono fun z hz ↦ by change R₁ ≤ ‖z‖; change R₁ < ‖z‖ at hz; exact hz.le
  have hu_all : AEStronglyMeasurable (fun z ↦ if R₁ < ‖z‖ then u z else 0) volume :=
    ((aestronglyMeasurable_indicator_iff hset).mpr (hu_on.aestronglyMeasurable hset)).congr
      (Eventually.of_forall fun z ↦ by by_cases hz : R₁ < ‖z‖ <;> simp [Set.indicator, hz])
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).inter_right
    (isClosed_le continuous_const continuous_norm)).exists_bound_of_continuousOn
    (hu.mono inter_subset_right)
  refine Integrable.mono' (integrableOn_const (C := max C 0) (hs := measure_closedBall_lt_top.ne))
    hu_all.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  by_cases hgt : R₁ < ‖z‖
  · simp only [hgt, ↓reduceIte]; exact le_trans (hC z ⟨hz, hgt.le⟩) (le_max_left C 0)
  · simp [hgt, le_max_right C 0]

private lemma mollify_exteriorCutoff_eq {R₁ ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R₁ + ε < ‖x‖) :
    (((bumpMollifier ε hε).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun z ↦ if R₁ < ‖z‖ then u z else 0)) x =
      ∫ y, (bumpMollifier ε hε).normed volume y • u (x - y) := by
  rw [convolution_def]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hxy : R₁ < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    simp [hxy, ContinuousLinearMap.lsmul_apply]
  · simp [support_bumpMollifier_subset hε hy]

private lemma tendsto_sqrt_mul_norm_convolution_left {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : ℝ} (hR : 0 < R) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → φ y = 0)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw_dec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖w x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hφ_int : Integrable (fun y ↦ ‖φ y‖) volume :=
    hφ_cont.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ by
        by_contra hyK; exact hy (by simp [hφ_supp y hyK]))
  let I : ℝ := ∫ y, ‖φ y‖
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hmem : (fun x ↦ Real.sqrt ‖x‖ * ‖w x‖) ⁻¹' Metric.ball 0 (δ / (2 * (I + 1))) ∈
      cocompact (EuclideanSpace ℝ (Fin 2)) :=
    hw_dec (Metric.ball_mem_nhds 0 (div_pos hδ (by positivity)))
  rw [Filter.mem_cocompact] at hmem; obtain ⟨K₀, hK₀, hsub⟩ := hmem
  obtain ⟨M, hM⟩ := hK₀.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R_big : ℝ := max (M + R + 1) (2 * R + 1)
  change {x | dist (Real.sqrt ‖x‖ * ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) 0 < δ} ∈
    cocompact (EuclideanSpace ℝ (Fin 2))
  rw [Filter.mem_cocompact]
  refine ⟨Metric.closedBall 0 R_big, isCompact_closedBall 0 R_big, fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  dsimp only [R_big] at hx
  have hx_gt2R : 2 * R < ‖x‖ :=
    lt_of_le_of_lt (by linarith [le_max_right (M + R + 1) (2 * R + 1)]) hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hs_pos : 0 < Real.sqrt ‖x‖ := Real.sqrt_pos.mpr hx_pos
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖φ y • w (x - y)‖ ≤ (2 * (δ / (2 * (I + 1))) / Real.sqrt ‖x‖) * ‖φ y‖ := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hdec_xy := hsub (show x - y ∈ K₀ᶜ from fun hmemK ↦ by
        have := hM hmemK; rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_max_left (M + R + 1) (2 * R + 1), norm_sub_norm_le x y])
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity)] at hdec_xy
      have hsqrt_le : Real.sqrt ‖x‖ ≤ 2 * Real.sqrt ‖x - y‖ := by
        have h1 := Real.sqrt_le_sqrt (by linarith [norm_sub_norm_le x y] : ‖x‖ ≤ 2 * ‖x - y‖)
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 : Real.sqrt (2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      have hnorm_w : ‖w (x - y)‖ ≤ 2 * (δ / (2 * (I + 1))) / Real.sqrt ‖x‖ := by
        rw [le_div_iff₀' hs_pos]
        calc Real.sqrt ‖x‖ * ‖w (x - y)‖
            ≤ (2 * Real.sqrt ‖x - y‖) * ‖w (x - y)‖ :=
              mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)
          _ = 2 * (Real.sqrt ‖x - y‖ * ‖w (x - y)‖) := by ring
          _ ≤ 2 * (δ / (2 * (I + 1))) := by linarith
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg _)
    · simp [hφ_supp y hy]
  have hconv_le : ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖ ≤
      (2 * (δ / (2 * (I + 1))) / Real.sqrt ‖x‖) * I := by
    rw [convolution_def]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hφ_int.const_mul _) (Eventually.of_forall hpt)).trans (integral_const_mul _ _).le
  have hmul : Real.sqrt ‖x‖ * ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖ ≤
      δ * (I / (I + 1)) :=
    (mul_le_mul_of_nonneg_left hconv_le hs_pos.le).trans_eq
      (by field_simp [hs_pos.ne', (by positivity : I + 1 ≠ 0)])
  change dist (Real.sqrt ‖x‖ * ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hdiv_lt : I / (I + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact lt_of_le_of_lt hmul (by nlinarith)

private lemma planarPartial_convolution_coord_eq {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → φ y = 0)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw_loc : LocallyIntegrable w volume) (j i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun z ↦ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) z i) x =
      (((fun y ↦ fderiv ℝ φ y (planarBasis j)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        w) x) i := by
  let L : ℝ →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ by
      by_contra hyK; exact hy (hφ_supp y hyK)
  let p_i : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
    (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars ℝ
  have hfd_i := p_i.hasFDerivAt.comp x (hcs.hasFDerivAt_convolution_left L hφ_cd hw_loc x)
  rw [show (fun z ↦ (φ ⋆[L, volume] w) z i) = p_i ∘ (φ ⋆[L, volume] w) from rfl,
    hfd_i.planarPartial j]
  simp only [ContinuousLinearMap.comp_apply]
  have hcs_d : HasCompactSupport (fderiv ℝ φ) := hcs.fderiv ℝ
  have hcont_d : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
  have hexists := hcs_d.convolutionExists_left (L.precompL (EuclideanSpace ℝ (Fin 2)))
    hcont_d hw_loc x
  have hexists_j : Integrable (fun y ↦ L (fderiv ℝ φ y (planarBasis j)) (w (x - y))) volume :=
    (hcs_d.comp_left (ContinuousLinearMap.map_zero _)).convolutionExists_left L
      ((ContinuousLinearMap.apply ℝ ℝ (planarBasis j)).continuous.comp hcont_d) hw_loc x
  rw [convolution_def, ContinuousLinearMap.integral_apply hexists,
    ← p_i.integral_comp_comm (hexists.apply_continuousLinearMap _), convolution_def]
  exact p_i.integral_comp_comm hexists_j

private lemma integrable_mollify_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₀ ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : ContinuousOn g {z | R₀ < ‖z‖}) {z : EuclideanSpace ℝ (Fin 2)} (hz : R₀ + ε < ‖z‖) :
    Continuous (fun y ↦ (bumpMollifier ε hε).normed volume y • g (z - y)) ∧
      Integrable (fun y ↦ (bumpMollifier ε hε).normed volume y • g (z - y)) volume := by
  let ψ := (bumpMollifier ε hε).normed volume
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | R₀ < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have hcont : Continuous (fun y ↦ ψ y • g (z - y)) := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : ‖y‖ < ε + (‖z‖ - (R₀ + ε)) / 2
    · have hz_y : R₀ < ‖z - y‖ := by linarith [norm_sub_norm_le z y]
      exact (bumpMollifier ε hε).continuous_normed.continuousAt.smul
        ((hg.continuousAt (hopen.mem_nhds hz_y)).comp
          (continuous_const.sub continuous_id).continuousAt)
    · have hy_gt : ε < ‖y‖ := by linarith [not_lt.mp hy]
      refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy_gt] with y' hy'
      have hy'K : y' ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε := fun hm ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hm; change ε < ‖y'‖ at hy'; linarith
      simp [ψ, support_bumpMollifier_subset hε hy'K]
  exact ⟨hcont, hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun y hy ↦ by
      by_contra hyK; exact hy (by simp [ψ, support_bumpMollifier_subset hε hyK]))⟩

private lemma mollify_planarPartial_scalar {R₀ ε : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hε : 0 < ε) (hf : ContDiffOn ℝ 1 f {x | R₀ < ‖x‖})
    (j : Fin 2) {x : EuclideanSpace ℝ (Fin 2)} (hx : R₀ + ε < ‖x‖) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := (bumpMollifier ε hε).normed volume
    planarPartial j (fun z ↦ ∫ y, ψ y • f (z - y)) x =
      ∫ y, ψ y • planarPartial j f (x - y) := by
  intro ψ
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | R₀ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  let δ : ℝ := (‖x‖ - (R₀ + ε)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 ε
  have hball_sub : ∀ z ∈ Metric.ball x δ, ∀ y ∈ K, R₀ < ‖z - y‖ := fun z hz y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le x (x - z); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    dsimp only [δ] at hz; linarith [norm_sub_norm_le z y]
  have hfd_cont : ContinuousOn (fderiv ℝ f) {z | R₀ < ‖z‖} :=
    hf.continuousOn_fderiv_of_isOpen hopen le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (δ / 2)).prod (isCompact_closedBall 0 ε))
    |>.exists_bound_of_continuousOn
      (hfd_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
        hball_sub p.1 (Metric.closedBall_subset_ball (half_lt_self hδ) hp.1) p.2 hp.2)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun z y ↦ ψ y • f (z - y)
  let F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := fun z y ↦ ψ y • fderiv ℝ f (z - y)
  have hF'_int : Integrable (F' x) volume := (integrable_mollify_integrand hε hfd_cont hx).2
  have hfd : HasFDerivAt (fun z ↦ ∫ y, F z y) (∫ y, F' x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (s := Metric.ball x (δ / 2)) (bound := fun y ↦ M * ψ y)
      (Metric.ball_mem_nhds x (half_pos hδ)) ?_
      (integrable_mollify_integrand hε hf.continuousOn hx).2 hF'_int.aestronglyMeasurable ?_
      (((bumpMollifier ε hε).integrable_normed).const_mul M) ?_
    · filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
        have := norm_sub_norm_le x (x - z); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
      exact (integrable_mollify_integrand hε hf.continuousOn
        (by dsimp only [δ] at hz; linarith)).1.aestronglyMeasurable
    · exact Eventually.of_forall fun y z hz ↦ by
        by_cases hyK : y ∈ K
        · dsimp only [F']
          rw [norm_smul, Real.norm_of_nonneg ((bumpMollifier ε hε).nonneg_normed y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hM (z, y) ⟨Metric.ball_subset_closedBall hz, hyK⟩)
            ((bumpMollifier ε hε).nonneg_normed y)
        · simp [F', ψ, support_bumpMollifier_subset hε hyK]
    · exact Eventually.of_forall fun y z hz ↦ by
        by_cases hyK : y ∈ K
        · have hz_in : R₀ < ‖z - y‖ :=
            hball_sub z (Metric.ball_subset_ball (half_lt_self hδ).le hz) y hyK
          have h1 :=
            ((hf.contDiffAt (hopen.mem_nhds hz_in)).differentiableAt one_ne_zero).hasFDerivAt
          exact ((h1.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv
            (ContinuousLinearMap.comp_id (fderiv ℝ f (z - y)))).const_smul (ψ y)
        · have h0 : (fun w ↦ F w y) = fun _ ↦ 0 :=
            funext fun _ ↦ by simp [F, ψ, support_bumpMollifier_subset hε hyK]
          rw [h0, show F' z y = 0 by simp [F', ψ, support_bumpMollifier_subset hε hyK]]
          exact hasFDerivAt_const 0 z
  rw [hfd.planarPartial j, ContinuousLinearMap.integral_apply hF'_int]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [F', planarPartial_def])

private lemma kupradzeNavierOp_mollify_eq_zero {lam mu rho omega R₀ ε : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hε : 0 < ε) (hu : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hkupr : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R₀ + ε < ‖x‖) :
    kupradzeNavierOp lam mu rho omega
      (fun z ↦ ∫ y, (bumpMollifier ε hε).normed volume y • u (z - y)) x = 0 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := (bumpMollifier ε hε).normed volume
  let u_ε : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ ∫ y, ψ y • u (z - y)
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | R₀ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hopen_ε : IsOpen {z : EuclideanSpace ℝ (Fin 2) | R₀ + ε < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hu_coord_cd2 : ∀ i : Fin 2, ContDiffOn ℝ 2 (fun z ↦ u z i) {z | R₀ < ‖z‖} := fun i ↦
    ((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars ℝ).contDiff
      |>.comp_contDiffOn hu
  have hu_p1_cd1 : ∀ (j i : Fin 2),
      ContDiffOn ℝ 1 (planarPartial j (fun z ↦ u z i)) {z | R₀ < ‖z‖} := fun j i ↦
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp_contDiffOn
      ((hu_coord_cd2 i).fderiv_of_isOpen hopen (by norm_num))
  have hu_p2_cont : ∀ (k j i : Fin 2),
      ContinuousOn (planarPartial k (planarPartial j (fun z ↦ u z i))) {z | R₀ < ‖z‖} :=
    fun k j i ↦ (ContinuousLinearMap.apply ℝ ℂ (planarBasis k)).continuous.comp_continuousOn
      ((hu_p1_cd1 j i).continuousOn_fderiv_of_isOpen hopen le_rfl)
  have hcoord_eq : ∀ (i : Fin 2) {z : EuclideanSpace ℝ (Fin 2)}, R₀ + ε < ‖z‖ →
      u_ε z i = ∫ y, ψ y • u (z - y) i := fun i z hz ↦
    (((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars
      ℝ).integral_comp_comm (integrable_mollify_integrand hε hu.continuousOn hz).2).symm
  have hp1_eq : ∀ (j i : Fin 2) {z : EuclideanSpace ℝ (Fin 2)}, R₀ + ε < ‖z‖ →
      planarPartial j (fun w ↦ u_ε w i) z =
        ∫ y, ψ y • planarPartial j (fun w ↦ u w i) (z - y) := fun j i z hz ↦ by
    rw [planarPartial_congr_nhds j
      (Filter.eventuallyEq_of_mem (hopen_ε.mem_nhds hz) fun _ hw ↦ hcoord_eq i hw)]
    exact mollify_planarPartial_scalar hε ((hu_coord_cd2 i).of_le (by norm_num)) j hz
  have hp2_eq : ∀ (k j i : Fin 2),
      planarPartial k (planarPartial j (fun w ↦ u_ε w i)) x =
        ∫ y, ψ y • planarPartial k (planarPartial j (fun w ↦ u w i)) (x - y) := fun k j i ↦ by
    rw [planarPartial_congr_nhds k
      (Filter.eventuallyEq_of_mem (hopen_ε.mem_nhds hx) fun _ hz ↦ hp1_eq j i hz)]
    exact mollify_planarPartial_scalar hε (hu_p1_cd1 j i) k hx
  have hdiv_cd1 : ContDiffOn ℝ 1 (planarDiv u) {z | R₀ < ‖z‖} := by
    rw [funext (planarDiv_def u)]; exact (hu_p1_cd1 0 0).add (hu_p1_cd1 1 1)
  have hdiv_p_cont : ∀ j : Fin 2, ContinuousOn (planarPartial j (planarDiv u)) {z | R₀ < ‖z‖} :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).continuous.comp_continuousOn
      (hdiv_cd1.continuousOn_fderiv_of_isOpen hopen le_rfl)
  have hdiv_eq : ∀ j : Fin 2,
      planarPartial j (planarDiv u_ε) x = ∫ y, ψ y • planarPartial j (planarDiv u) (x - y) :=
    fun j ↦ by
      have hdiv_ev : planarDiv u_ε =ᶠ[𝓝 x] fun z ↦ ∫ y, ψ y • planarDiv u (z - y) := by
        filter_upwards [hopen_ε.mem_nhds hx] with z hz
        rw [planarDiv_def, hp1_eq 0 0 hz, hp1_eq 1 1 hz, ← integral_add
          (integrable_mollify_integrand hε (hu_p1_cd1 0 0).continuousOn hz).2
          (integrable_mollify_integrand hε (hu_p1_cd1 1 1).continuousOn hz).2]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← smul_add, ← planarDiv_def])
      rw [planarPartial_congr_nhds j hdiv_ev]; exact mollify_planarPartial_scalar hε hdiv_cd1 j hx
  have hlin4 : ∀ (c₁ c₂ c₃ : ℂ) (f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin 2) → ℂ),
      Integrable f₁ volume → Integrable f₂ volume → Integrable f₃ volume → Integrable f₄ volume →
      c₁ * ((∫ y, f₁ y) + ∫ y, f₂ y) + c₂ * (∫ y, f₃ y) + c₃ * (∫ y, f₄ y) =
        ∫ y, (c₁ * (f₁ y + f₂ y) + c₂ * f₃ y + c₃ * f₄ y) :=
    fun c₁ c₂ c₃ f₁ f₂ f₃ f₄ h1 h2 h3 h4 ↦ by
      have ha12 := integral_add h1 h2
      have hm1 := integral_const_mul (μ := volume) c₁ (fun y ↦ f₁ y + f₂ y)
      have hm2 := integral_const_mul (μ := volume) c₂ f₃
      have hm3 := integral_const_mul (μ := volume) c₃ f₄
      have hs1 := integral_add ((h1.add h2).const_mul c₁) (h3.const_mul c₂)
      have hs2 := integral_add (((h1.add h2).const_mul c₁).add (h3.const_mul c₂)) (h4.const_mul c₃)
      dsimp only [Pi.add_apply] at ha12 hs1 hs2; rw [hs2, hs1, hm1, ha12, hm2, hm3]
  have hcomp : ∀ i : Fin 2, kupradzeNavierOp lam mu rho omega u_ε x i = 0 := fun i ↦ by
    rw [kupradzeNavierOp_apply, lameNavierOp_apply, planarScalarLaplacian_def,
      hp2_eq 0 0 i, hp2_eq 1 1 i, hdiv_eq i, hcoord_eq i hx,
      hlin4 (mu : ℂ) ((lam + mu : ℝ) : ℂ) ((rho * omega ^ 2 : ℝ) : ℂ)
        (fun y ↦ ψ y • planarPartial 0 (planarPartial 0 (fun w ↦ u w i)) (x - y))
        (fun y ↦ ψ y • planarPartial 1 (planarPartial 1 (fun w ↦ u w i)) (x - y))
        (fun y ↦ ψ y • planarPartial i (planarDiv u) (x - y)) (fun y ↦ ψ y • u (x - y) i)
        (integrable_mollify_integrand hε (hu_p2_cont 0 0 i) hx).2
        (integrable_mollify_integrand hε (hu_p2_cont 1 1 i) hx).2
        (integrable_mollify_integrand hε (hdiv_p_cont i) hx).2
        (integrable_mollify_integrand hε (hu_coord_cd2 i).continuousOn hx).2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hi := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i)
        (hkupr (x - y) (by linarith [norm_sub_norm_le x y]))
      simp only [kupradzeNavierOp_apply, lameNavierOp_apply, planarScalarLaplacian_def,
        PiLp.zero_apply] at hi
      simp only [Pi.zero_apply, Complex.real_smul]; linear_combination (ψ y : ℂ) * hi
    · simp [ψ, support_bumpMollifier_subset hε hy]
  exact euclideanFinTwo_ext (hcomp 0) (hcomp 1)

/-- **2D Exterior Vector Kupradze–Rellich Lemma (Square-Root Decay Form)**:
Let `IsPlanarStronglyElliptic lam mu`, `0 < rho`, `0 < omega`, `0 ≤ R₀`, and let `u` be `C²` on
`{x | R₀ < ‖x‖}`, solving `kupradzeNavierOp lam mu rho omega u x = 0` for `R₀ < ‖x‖`. If
`√‖x‖ * ‖u x‖ → 0` along `Filter.cocompact (EuclideanSpace ℝ (Fin 2))`, then `u x = 0` for all
`R₀ < ‖x‖`. -/
theorem eq_zero_exterior_of_kupradzeNavierOp_of_sqrt_tendsto_zero
    {lam mu rho omega R₀ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    (hR₀ : 0 ≤ R₀) (hu : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hkupr : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u x = 0)
    (hdec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖u x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → u x = 0 := by
  intro x₀ hx₀
  let δ₀ : ℝ := (‖x₀‖ - R₀) / 4
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  let R₁ : ℝ := R₀ + δ₀
  let uExt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun z ↦ if R₁ < ‖z‖ then u z else 0
  have huExt_loc : LocallyIntegrable uExt volume :=
    locallyIntegrable_exteriorCutoff (hu.continuousOn.mono fun z hz ↦ by
      change R₀ < ‖z‖; change R₁ ≤ ‖z‖ at hz; dsimp only [R₁, δ₀] at hz; linarith)
  have huExt_dec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖uExt x‖) (cocompact _) (𝓝 0) := by
    refine hdec.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R₁)] with x hx
    simp [uExt, hx]
  have hmoll_zero : ∀ ε : ℝ, (hε : 0 < ε) → ε < δ₀ →
      (((bumpMollifier ε hε).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt) x₀ =
        0 := by
    intro ε hε hε_lt
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := (bumpMollifier ε hε).normed volume
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
    have hv_cd : ContDiff ℝ 4 v :=
      (bumpMollifier ε hε).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (bumpMollifier ε hε).contDiff_normed huExt_loc
    let R₂ : ℝ := R₁ + ε
    have hR₂_nn : 0 ≤ R₂ := by dsimp only [R₂, R₁]; linarith
    have hopen₂ : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₂ < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    have hv_eq : ∀ x, R₂ < ‖x‖ → v x = ∫ y, ψ y • u (x - y) := fun _ ↦ mollify_exteriorCutoff_eq hε
    have hv_kupr : ∀ x, R₂ < ‖x‖ → kupradzeNavierOp lam mu rho omega v x = 0 := fun x hx ↦ by
      have hdiv_ev : planarDiv v =ᶠ[𝓝 x] planarDiv (fun z ↦ ∫ y, ψ y • u (z - y)) :=
        Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hx) fun z hz ↦ planarDiv_congr_nhds
          (Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hz) fun w hw ↦ hv_eq w hw)
      have hlap_eq : ∀ i : Fin 2, planarScalarLaplacian (fun z ↦ v z i) x =
          planarScalarLaplacian (fun z ↦ (∫ y, ψ y • u (z - y)) i) x := fun i ↦ by
        have hp_ev : ∀ j : Fin 2, planarPartial j (fun z ↦ v z i) =ᶠ[𝓝 x]
            planarPartial j (fun z ↦ (∫ y, ψ y • u (z - y)) i) := fun j ↦
          Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hx) fun z hz ↦ planarPartial_congr_nhds j
            (Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hz) fun w hw ↦
              congr_arg (fun q ↦ q i) (hv_eq w hw))
        rw [planarScalarLaplacian_def, planarScalarLaplacian_def,
          planarPartial_congr_nhds 0 (hp_ev 0), planarPartial_congr_nhds 1 (hp_ev 1)]
      have hkupr_eq : kupradzeNavierOp lam mu rho omega v x =
          kupradzeNavierOp lam mu rho omega (fun z ↦ ∫ y, ψ y • u (z - y)) x :=
        euclideanFinTwo_ext
          (by rw [kupradzeNavierOp_apply, kupradzeNavierOp_apply, lameNavierOp_apply,
            lameNavierOp_apply, hlap_eq 0, planarPartial_congr_nhds 0 hdiv_ev, hv_eq x hx])
          (by rw [kupradzeNavierOp_apply, kupradzeNavierOp_apply, lameNavierOp_apply,
            lameNavierOp_apply, hlap_eq 1, planarPartial_congr_nhds 1 hdiv_ev, hv_eq x hx])
      rw [hkupr_eq]
      exact kupradzeNavierOp_mollify_eq_zero hε hu hkupr (by dsimp only [R₂, R₁] at hx; linarith)
    have hp_v : ∀ (j i : Fin 2), ContDiff ℝ 3 (planarPartial j (fun z ↦ v z i)) := fun j i ↦
      (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp
        ((((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars ℝ).contDiff.comp
          hv_cd).fderiv_right (m := 3) (by norm_num))
    let phi := compressionalPotential lam mu rho omega v; let psi := shearPotential mu rho omega v
    have hphi_cd : ContDiff ℝ 3 phi := by
      change ContDiff ℝ 3 (compressionalPotential lam mu rho omega v)
      rw [funext (compressionalPotential_def lam mu rho omega v), funext (planarDiv_def v)]
      exact contDiff_const.mul ((hp_v 0 0).add (hp_v 1 1))
    have hpsi_cd : ContDiff ℝ 3 psi := by
      change ContDiff ℝ 3 (shearPotential mu rho omega v)
      rw [funext (shearPotential_def mu rho omega v), funext (planarCurl_def v)]
      exact contDiff_const.mul ((hp_v 0 1).sub (hp_v 1 0))
    have hdec_partial : ∀ (j i : Fin 2),
        Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖planarPartial j (fun z ↦ v z i) x‖)
          (cocompact _) (𝓝 0) := fun j i ↦ by
      let dψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ ψ y (planarBasis j)
      have hdψ_cont : Continuous dψ :=
        (ContinuousLinearMap.apply ℝ ℝ (planarBasis j)).continuous.comp
          (((bumpMollifier ε hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero)
      have hdψ_supp : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε → dψ y = 0 :=
        fun y hy ↦ by
          have hev : ψ =ᶠ[𝓝 y] 0 :=
            Filter.eventuallyEq_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)
              fun _ hy' ↦ support_bumpMollifier_subset hε hy'
          dsimp only [dψ]; rw [hev.fderiv_eq]; simp
      refine squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun x ↦ ?_)
        (tendsto_sqrt_mul_norm_convolution_left hε hdψ_cont hdψ_supp huExt_dec)
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [planarPartial_convolution_coord_eq ((bumpMollifier ε hε).contDiff_normed (n := 1))
        (fun _ hy ↦ support_bumpMollifier_subset hε hy) huExt_loc j i x]
      exact PiLp.norm_apply_le _ i
    have hdec_lin : ∀ (c : ℂ) (f₁ f₂ g : EuclideanSpace ℝ (Fin 2) → ℂ),
        Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖f₁ x‖) (cocompact _) (𝓝 0) →
        Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖f₂ x‖) (cocompact _) (𝓝 0) →
        (∀ x, ‖g x‖ ≤ ‖c‖ * (‖f₁ x‖ + ‖f₂ x‖)) →
        Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖g x‖) (cocompact _) (𝓝 0) :=
      fun c f₁ f₂ g hd1 hd2 hle ↦
        squeeze_zero (g := fun x ↦ ‖c‖ * (Real.sqrt ‖x‖ * ‖f₁ x‖ + Real.sqrt ‖x‖ * ‖f₂ x‖))
          (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (fun x ↦ (mul_le_mul_of_nonneg_left (hle x) (Real.sqrt_nonneg _)).trans_eq (by ring))
          (by simpa using ((hd1.add hd2).const_mul ‖c‖))
    have hphi_zero := eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero
      (pWaveNumber_pos hrho homega hell.2) hR₂_nn (hphi_cd.contDiffOn.of_le (by norm_num))
      (fun _ hx ↦ by
        have h := helmholtz_compressionalPotential_on hrho homega hell hopen₂
          (hv_cd.contDiffOn.of_le (by norm_num)) (fun z hz ↦ hv_kupr z hz) hx
        rwa [Complex.ofReal_pow] at h)
      (hdec_lin (-(((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹) _ _ phi
        (hdec_partial 0 0) (hdec_partial 1 1) fun x ↦ by
          dsimp only [phi]; rw [compressionalPotential_def, planarDiv_def, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    have hpsi_zero := eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero
      (sWaveNumber_pos hrho homega hell.1) hR₂_nn (hpsi_cd.contDiffOn.of_le (by norm_num))
      (fun _ hx ↦ by
        have h := helmholtz_shearPotential_on hrho homega hell hopen₂
          (hv_cd.contDiffOn.of_le (by norm_num)) (fun z hz ↦ hv_kupr z hz) hx
        rwa [Complex.ofReal_pow] at h)
      (hdec_lin ((((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹) _ _ psi
        (hdec_partial 0 1) (hdec_partial 1 0) fun x ↦ by
          dsimp only [psi]; rw [shearPotential_def, planarCurl_def, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    have hx₀_R₂ : R₂ < ‖x₀‖ := by dsimp only [R₂, R₁, δ₀] at *; linarith
    have hv_rep := eq_helmholtzClebschField_potentials_on hrho homega hell hopen₂
      hv_cd.contDiffOn (by norm_num) (fun z hz ↦ hv_kupr z hz) hx₀_R₂
    have hphi_ev : phi =ᶠ[𝓝 x₀] 0 := Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hx₀_R₂) hphi_zero
    have hpsi_ev : psi =ᶠ[𝓝 x₀] 0 := Filter.eventuallyEq_of_mem (hopen₂.mem_nhds hx₀_R₂) hpsi_zero
    change v x₀ = 0
    rw [hv_rep, helmholtzClebschField_def, planarGrad_congr_nhds hphi_ev,
      planarRotGrad_congr_nhds hpsi_ev, planarGrad_zero, planarRotGrad_zero, add_zero]
  let φ_fam : ℝ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    fun ε ↦ if hε : 0 < ε then bumpMollifier ε hε else ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hrOut_tendsto : Tendsto (fun ε : ℝ ↦ (φ_fam ε).rOut) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε; simp [φ_fam, hpos, bumpMollifier]
  have hx₀_R₁ : R₁ < ‖x₀‖ := by dsimp only [R₁, δ₀]; linarith
  have huExt_contAt : ContinuousAt uExt x₀ := by
    have hev : uExt =ᶠ[𝓝 x₀] u :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀_R₁)
        fun z hz ↦ by change R₁ < ‖z‖ at hz; simp [uExt, hz]
    exact (hu.continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀)).congr hev.symm
  have hconv_tendsto := ContDiffBump.convolution_tendsto_right hrOut_tendsto
    (Eventually.of_forall fun _ ↦ huExt_loc.aestronglyMeasurable)
    (huExt_contAt.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := x₀))
  have hconv_zero : Tendsto
      (fun ε : ℝ ↦ ((φ_fam ε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt) x₀)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    simp only [φ_fam, hε.1, ↓reduceDIte]; exact (hmoll_zero ε hε.1 hε.2).symm
  simpa [uExt, hx₀_R₁] using tendsto_nhds_unique hconv_tendsto hconv_zero

/-- **2D Exterior Vector Kupradze–Rellich Uniqueness from Vanishing Total Far-Field**:
If `u` is `C²` on `{x | R₀ < ‖x‖}`, solves `kupradzeNavierOp lam mu rho omega u x = 0` for
`R₀ < ‖x‖`, and admits a Kupradze far-field expansion `(up_inf, us_inf)` with
`up_inf x̂ + us_inf x̂ = 0` on `S¹`, then `u x = 0` for all `R₀ < ‖x‖`. -/
theorem eq_zero_exterior_of_kupradzeNavierOp_of_zero_farField
    {lam mu rho omega R₀ : ℝ}
    {u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    (hR₀ : 0 ≤ R₀) (hu : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hkupr : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u x = 0)
    (hff : HasKupradzeFarField (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      u up_inf us_inf)
    (hzero : ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → up_inf xhat + us_inf xhat = 0) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → u x = 0 :=
  eq_zero_exterior_of_kupradzeNavierOp_of_sqrt_tendsto_zero hell hrho homega hR₀ hu hkupr
    (hff.tendsto_sqrt_mul_norm_of_add_eq_zero hzero)

private lemma kupradzeNavierOp_sub_eq_zero {lam mu rho omega R₀ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hu₁ : ContDiffOn ℝ 2 u₁ {x | R₀ < ‖x‖}) (hu₂ : ContDiffOn ℝ 2 u₂ {x | R₀ < ‖x‖})
    (hk₁ : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u₁ x = 0)
    (hk₂ : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u₂ x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R₀ < ‖x‖) :
    kupradzeNavierOp lam mu rho omega (u₁ - u₂) x = 0 := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | R₀ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have h1 := hu₁.contDiffAt (hopen.mem_nhds hx); have h2 := hu₂.contDiffAt (hopen.mem_nhds hx)
  have hp_sub : ∀ (j i : Fin 2), planarPartial j (fun y ↦ (u₁ - u₂) y i) =ᶠ[𝓝 x]
      fun z ↦ planarPartial j (fun y ↦ u₁ y i) z - planarPartial j (fun y ↦ u₂ y i) z := fun j i ↦
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun z hz ↦ planarPartial_sub j
      (((hu₁.contDiffAt (hopen.mem_nhds hz)).coord i).differentiableAt (by norm_num))
      (((hu₂.contDiffAt (hopen.mem_nhds hz)).coord i).differentiableAt (by norm_num))
  have hdiv_sub : planarDiv (u₁ - u₂) =ᶠ[𝓝 x] fun z ↦ planarDiv u₁ z - planarDiv u₂ z := by
    filter_upwards [hp_sub 0 0, hp_sub 1 1] with z hz0 hz1
    rw [planarDiv_def, planarDiv_def, planarDiv_def, hz0, hz1]; ring
  have hdiv_d1 : DifferentiableAt ℝ (planarDiv u₁) x := by
    rw [funext (planarDiv_def u₁)]
    exact ((h1.coord 0).differentiableAt_planarPartial 0).add
      ((h1.coord 1).differentiableAt_planarPartial 1)
  have hdiv_d2 : DifferentiableAt ℝ (planarDiv u₂) x := by
    rw [funext (planarDiv_def u₂)]
    exact ((h2.coord 0).differentiableAt_planarPartial 0).add
      ((h2.coord 1).differentiableAt_planarPartial 1)
  have hcomp : ∀ i : Fin 2, kupradzeNavierOp lam mu rho omega (u₁ - u₂) x i = 0 := fun i ↦ by
    have hi1 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i) (hk₁ x hx)
    have hi2 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i) (hk₂ x hx)
    simp only [kupradzeNavierOp_apply, lameNavierOp_apply, planarScalarLaplacian_def,
      PiLp.zero_apply] at hi1 hi2 ⊢
    rw [planarPartial_congr_nhds 0 (hp_sub 0 i), planarPartial_congr_nhds 1 (hp_sub 1 i),
      planarPartial_sub 0 ((h1.coord i).differentiableAt_planarPartial 0)
        ((h2.coord i).differentiableAt_planarPartial 0),
      planarPartial_sub 1 ((h1.coord i).differentiableAt_planarPartial 1)
        ((h2.coord i).differentiableAt_planarPartial 1),
      planarPartial_congr_nhds i hdiv_sub, planarPartial_sub i hdiv_d1 hdiv_d2,
      Pi.sub_apply, PiLp.sub_apply]
    linear_combination hi1 - hi2
  exact euclideanFinTwo_ext (hcomp 0) (hcomp 1)

/-- **Exterior Far-Field Uniqueness for Two Scattered Elastodynamic Fields**:
If `u₁, u₂` are `C²` solutions of `kupradzeNavierOp lam mu rho omega u = 0` on `{x | R₀ < ‖x‖}`
with Kupradze far-field patterns `(up₁, us₁)` and `(up₂, us₂)` satisfying
`up₁ x̂ + us₁ x̂ = up₂ x̂ + us₂ x̂` on `S¹`, then `u₁ x = u₂ x` for all `R₀ < ‖x‖`. -/
theorem eq_exterior_of_kupradzeNavierOp_of_farField_eq {lam mu rho omega R₀ : ℝ}
    {u₁ u₂ up₁ us₁ up₂ us₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    (hR₀ : 0 ≤ R₀) (hu₁ : ContDiffOn ℝ 2 u₁ {x | R₀ < ‖x‖})
    (hu₂ : ContDiffOn ℝ 2 u₂ {x | R₀ < ‖x‖})
    (hkupr₁ : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u₁ x = 0)
    (hkupr₂ : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u₂ x = 0)
    (hff₁ : HasKupradzeFarField (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      u₁ up₁ us₁)
    (hff₂ : HasKupradzeFarField (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      u₂ up₂ us₂)
    (heq_ff : ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 →
      up₁ xhat + us₁ xhat = up₂ xhat + us₂ xhat) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → u₁ x = u₂ x := fun x hx ↦
  sub_eq_zero.mp <| eq_zero_exterior_of_kupradzeNavierOp_of_zero_farField
    hell hrho homega hR₀ (hu₁.sub hu₂)
    (fun _ hz ↦ kupradzeNavierOp_sub_eq_zero hu₁ hu₂ hkupr₁ hkupr₂ hz) (hff₁.sub hff₂)
    (fun xhat hxh ↦ by
      simp only [Pi.sub_apply]
      rw [show up₁ xhat - up₂ xhat + (us₁ xhat - us₂ xhat) =
          (up₁ xhat + us₁ xhat) - (up₂ xhat + us₂ xhat) by abel, heq_ff xhat hxh, sub_self]) x hx

/-- Exterior uniqueness and radiation residual vanishing for `HasModeFarField` components with
vanishing total far-field pattern. -/
theorem eq_zero_exterior_of_kupradzeNavierOp_of_hasModeFarField_zero {lam mu rho omega R₀ : ℝ}
    {u up_inf us_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    (hR₀ : 0 ≤ R₀) (hu : ContDiffOn ℝ 2 u {x | R₀ < ‖x‖})
    (hkupr : ∀ x, R₀ < ‖x‖ → kupradzeNavierOp lam mu rho omega u x = 0)
    (hmode : HasModeFarField (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      (planarGrad (compressionalPotential lam mu rho omega u))
      (planarRotGrad (shearPotential mu rho omega u)) up_inf us_inf)
    (hzero : ∀ xhat : EuclideanSpace ℝ (Fin 2), ‖xhat‖ = 1 → up_inf xhat + us_inf xhat = 0) :
    (∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → u x = 0 ∧
      planarGrad (compressionalPotential lam mu rho omega u) x = 0 ∧
      planarRotGrad (shearPotential mu rho omega u) x = 0) ∧
    IsKupradzeRadiating (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      (planarGrad (compressionalPotential lam mu rho omega u))
      (planarRotGrad (shearPotential mu rho omega u)) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hu_dec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖u x‖) (cocompact _) (𝓝 0) := by
    refine (hmode.hasKupradzeFarField_add.tendsto_sqrt_mul_norm_of_add_eq_zero hzero).congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R₀)] with x hx
    rw [eq_helmholtzClebschField_potentials_on hrho homega hell hopen hu le_rfl
      (fun z hz ↦ hkupr z hz) hx, helmholtzClebschField_def]; rfl
  have hu0 := eq_zero_exterior_of_kupradzeNavierOp_of_sqrt_tendsto_zero
    hell hrho homega hR₀ hu hkupr hu_dec
  have hmodes0 : ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ →
      u x = 0 ∧ planarGrad (compressionalPotential lam mu rho omega u) x = 0 ∧
      planarRotGrad (shearPotential mu rho omega u) x = 0 := fun x hx ↦ by
    have hphi_ev : compressionalPotential lam mu rho omega u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      rw [compressionalPotential_def, planarDiv_congr_nhds
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦ hu0 w hw)]
      simp [planarDiv_def]
    have hpsi_ev : shearPotential mu rho omega u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      rw [shearPotential_def, planarCurl_congr_nhds
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦ hu0 w hw)]
      simp [planarCurl_def]
    exact ⟨hu0 x hx, by rw [planarGrad_congr_nhds hphi_ev, planarGrad_zero],
      by rw [planarRotGrad_congr_nhds hpsi_ev, planarRotGrad_zero]⟩
  exact ⟨hmodes0, isKupradzeRadiating_of_eq_zero_of_lt_norm _ _ R₀
    (fun x hx ↦ (hmodes0 x hx).2.1) (fun x hx ↦ (hmodes0 x hx).2.2)⟩

end ExteriorKupradzeRellich

/-! ### Entire Kupradze-Radiating Navier Uniqueness on `ℝ²` -/

section EntireKupradzeUniqueness

private lemma radialDerivScalar_coord_eq_radialDerivVec
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hw : Differentiable ℝ w)
    (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivScalar (fun y ↦ w y i) x = radialDerivVec w x i := by
  by_cases hx : x = 0
  · subst hx; simp [radialDerivScalar_zero_pt, radialDerivVec_zero_pt]
  · rw [radialDerivScalar_of_ne_zero _ hx, radialDerivVec_of_ne_zero _ hx]
    let p_i : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
      (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars ℝ
    rw [show (fun y ↦ w y i) = p_i ∘ w from rfl, (p_i.hasFDerivAt.comp x (hw x).hasFDerivAt).fderiv]
    rfl

private lemma helmholtz_partial_of_helmholtz {k : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ 3 f) (hhelm : ∀ x, planarScalarLaplacian f x + (k ^ 2 : ℂ) * f x = 0)
    (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (planarPartial j f) x + (k ^ 2 : ℂ) * planarPartial j f x = 0 := by
  have hp2 : ∀ l : Fin 2, ContDiff ℝ 2 (planarPartial l f) := fun l ↦
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis l)).contDiff.comp
      (hf.fderiv_right (m := 2) (by norm_num))
  have hc : ∀ l : Fin 2, planarPartial l (planarPartial l (planarPartial j f)) x =
      planarPartial j (planarPartial l (planarPartial l f)) x := fun l ↦ by
    rw [show planarPartial l (planarPartial j f) = planarPartial j (planarPartial l f) from
      funext fun y ↦ (hf.contDiffAt (x := y).of_le (by norm_num)).planarPartial_comm_gen l j,
      (hp2 l).contDiffAt.planarPartial_comm_gen l j]
  have hcomm : planarScalarLaplacian (planarPartial j f) x =
      planarPartial j (planarScalarLaplacian f) x := by
    rw [planarScalarLaplacian_def, funext (planarScalarLaplacian_def f),
      planarPartial_add j ((hp2 0).contDiffAt.differentiableAt_planarPartial 0)
        ((hp2 1).contDiffAt.differentiableAt_planarPartial 1), hc 0, hc 1]
  rw [hcomm]
  have h1 := congr_arg (fun g ↦ planarPartial j g x) (funext hhelm)
  have hd_lap : DifferentiableAt ℝ (planarScalarLaplacian f) x := by
    rw [funext (planarScalarLaplacian_def f)]
    exact ((hp2 0).contDiffAt.differentiableAt_planarPartial 0).add
      ((hp2 1).contDiffAt.differentiableAt_planarPartial 1)
  change planarPartial j (fun y ↦ planarScalarLaplacian f y + (k ^ 2 : ℂ) * f y) x =
    planarPartial j (fun _ ↦ 0) x at h1
  rwa [planarPartial_add j hd_lap (((hf.differentiable (by norm_num)) x).const_mul _),
    planarPartial_const_mul, planarPartial_const] at h1

/-- **Entire Kupradze-Radiating Navier Uniqueness on `ℝ²`**:
If `IsPlanarStronglyElliptic lam mu`, `0 < rho`, `0 < omega`, `u` is globally `C⁴` on
`EuclideanSpace ℝ (Fin 2)`, solves `kupradzeNavierOp lam mu rho omega u x = 0` for all `x`,
and its canonical Helmholtz–Clebsch components
`up = planarGrad (compressionalPotential lam mu rho omega u)` and
`us = planarRotGrad (shearPotential mu rho omega u)` satisfy
`IsKupradzeRadiating (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega) up us`,
then `u x = 0` for all `x ∈ EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_zero_of_entire_kupradzeNavierOp_of_isKupradzeRadiating
    {lam mu rho omega : ℝ} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    (hu : ContDiff ℝ 4 u) (hkupr : ∀ x, kupradzeNavierOp lam mu rho omega u x = 0)
    (hrad : IsKupradzeRadiating (pWaveNumber lam mu rho omega) (sWaveNumber mu rho omega)
      (planarGrad (compressionalPotential lam mu rho omega u))
      (planarRotGrad (shearPotential mu rho omega u))) :
    ∀ x : EuclideanSpace ℝ (Fin 2), u x = 0 := by
  let kp := pWaveNumber lam mu rho omega; let ks := sWaveNumber mu rho omega
  have hkp : 0 < kp := pWaveNumber_pos hrho homega hell.2
  have hks : 0 < ks := sWaveNumber_pos hrho homega hell.1
  let phi := compressionalPotential lam mu rho omega u; let psi := shearPotential mu rho omega u
  let up := planarGrad phi; let us := planarRotGrad psi
  have hp_u : ∀ (j i : Fin 2), ContDiff ℝ 3 (planarPartial j (fun z ↦ u z i)) := fun j i ↦
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp
      ((((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ ℂ) i).restrictScalars ℝ).contDiff.comp
        hu).fderiv_right (m := 3) (by norm_num))
  have hphi_cd3 : ContDiff ℝ 3 phi := by
    change ContDiff ℝ 3 (compressionalPotential lam mu rho omega u)
    rw [funext (compressionalPotential_def lam mu rho omega u), funext (planarDiv_def u)]
    exact contDiff_const.mul ((hp_u 0 0).add (hp_u 1 1))
  have hpsi_cd3 : ContDiff ℝ 3 psi := by
    change ContDiff ℝ 3 (shearPotential mu rho omega u)
    rw [funext (shearPotential_def mu rho omega u), funext (planarCurl_def u)]
    exact contDiff_const.mul ((hp_u 0 1).sub (hp_u 1 0))
  have hphi_helm : ∀ x, planarScalarLaplacian phi x + (kp ^ 2 : ℂ) * phi x = 0 := fun x ↦ by
    have h := helmholtz_compressionalPotential_on hrho homega hell isOpen_univ
      (hu.contDiffOn.of_le (by norm_num)) (fun z _ ↦ hkupr z) (mem_univ x)
    rwa [Complex.ofReal_pow] at h
  have hpsi_helm : ∀ x, planarScalarLaplacian psi x + (ks ^ 2 : ℂ) * psi x = 0 := fun x ↦ by
    have h := helmholtz_shearPotential_on hrho homega hell isOpen_univ
      (hu.contDiffOn.of_le (by norm_num)) (fun z _ ↦ hkupr z) (mem_univ x)
    rwa [Complex.ofReal_pow] at h
  have hup_cd2 : ∀ i : Fin 2, ContDiff ℝ 2 (fun x ↦ up x i) := fun i ↦ by
    rw [show (fun x ↦ up x i) = planarPartial i phi from funext fun _ ↦ by simp [up]]
    exact (ContinuousLinearMap.apply ℝ ℂ (planarBasis i)).contDiff.comp
      (hphi_cd3.fderiv_right (m := 2) (by norm_num))
  have hus_cd2_0 : ContDiff ℝ 2 (fun x ↦ us x 0) := by
    rw [show (fun x ↦ us x 0) = planarPartial 1 psi from funext fun _ ↦ by simp [us]]
    exact (ContinuousLinearMap.apply ℝ ℂ (planarBasis 1)).contDiff.comp
      (hpsi_cd3.fderiv_right (m := 2) (by norm_num))
  have hus_cd2_1 : ContDiff ℝ 2 (fun x ↦ us x 1) := by
    rw [show (fun x ↦ us x 1) = fun x ↦ -planarPartial 0 psi x from funext fun _ ↦ by simp [us]]
    exact ((ContinuousLinearMap.apply ℝ ℂ (planarBasis 0)).contDiff.comp
      (hpsi_cd3.fderiv_right (m := 2) (by norm_num))).neg
  have hvec_diff : ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ 2 (fun x ↦ w x 0) → ContDiff ℝ 2 (fun x ↦ w x 1) → Differentiable ℝ w :=
    fun w hw0 hw1 ↦ by
      rw [show w = fun x ↦ w x 0 • planarVecMk 1 0 + w x 1 • planarVecMk 0 1 from
        funext fun _ ↦ euclideanFinTwo_ext (by simp) (by simp)]
      exact (((hw0.differentiable (by norm_num)).smul (differentiable_const _)).add
        ((hw1.differentiable (by norm_num)).smul (differentiable_const _)))
  have hrad_coord : ∀ (k : ℝ) (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)),
      Differentiable ℝ w →
      Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖radialDerivVec w x - Complex.I • (k : ℂ) • w x‖)
        (cocompact _) (𝓝 0) → ∀ i : Fin 2,
      Tendsto (fun x ↦ Real.sqrt ‖x‖ *
        ‖radialDerivScalar (fun y ↦ w y i) x - Complex.I * (k : ℂ) * w x i‖)
        (cocompact _) (𝓝 0) := fun k w hw hrad_w i ↦
    squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun x ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [radialDerivScalar_coord_eq_radialDerivVec hw i x,
        show radialDerivVec w x i - Complex.I * (k : ℂ) * w x i =
          (radialDerivVec w x - Complex.I • (k : ℂ) • w x) i by simp [smul_eq_mul, mul_assoc]]
      exact PiLp.norm_apply_le _ i) hrad_w
  have hup0 : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), up x i = 0 := fun i ↦
    eq_zero_of_entire_helmholtz_of_sommerfeld hkp (hup_cd2 i)
      (fun x ↦ by
        rw [show (fun y ↦ up y i) = planarPartial i phi from funext fun _ ↦ by simp [up],
          show up x i = planarPartial i phi x by simp [up]]
        exact helmholtz_partial_of_helmholtz hphi_cd3 hphi_helm i x)
      (hrad_coord kp up (hvec_diff up (hup_cd2 0) (hup_cd2 1)) hrad.1 i)
  have hus_diff := hvec_diff us hus_cd2_0 hus_cd2_1
  have hus0_0 : ∀ x, us x 0 = 0 :=
    eq_zero_of_entire_helmholtz_of_sommerfeld hks hus_cd2_0
      (fun x ↦ by
        rw [show (fun y ↦ us y 0) = planarPartial 1 psi from funext fun _ ↦ by simp [us],
          show us x 0 = planarPartial 1 psi x by simp [us]]
        exact helmholtz_partial_of_helmholtz hpsi_cd3 hpsi_helm 1 x)
      (hrad_coord ks us hus_diff hrad.2 0)
  have hus0_1 : ∀ x, us x 1 = 0 :=
    eq_zero_of_entire_helmholtz_of_sommerfeld hks hus_cd2_1
      (fun x ↦ by
        have hlap_neg : planarScalarLaplacian (fun y ↦ -planarPartial 0 psi y) x =
            -planarScalarLaplacian (planarPartial 0 psi) x := by
          rw [planarScalarLaplacian_def, planarScalarLaplacian_def,
            show planarPartial 0 (fun y ↦ -planarPartial 0 psi y) =
              fun z ↦ -planarPartial 0 (planarPartial 0 psi) z from
              funext fun z ↦ planarPartial_neg 0 _ z,
            show planarPartial 1 (fun y ↦ -planarPartial 0 psi y) =
              fun z ↦ -planarPartial 1 (planarPartial 0 psi) z from
              funext fun z ↦ planarPartial_neg 1 _ z,
            planarPartial_neg, planarPartial_neg]
          ring
        rw [show (fun y ↦ us y 1) = fun y ↦ -planarPartial 0 psi y from funext fun _ ↦ by simp [us],
          hlap_neg, show us x 1 = -planarPartial 0 psi x by simp [us]]
        linear_combination -(helmholtz_partial_of_helmholtz hpsi_cd3 hpsi_helm 0 x))
      (hrad_coord ks us hus_diff hrad.2 1)
  intro x
  rw [eq_helmholtzClebschField_potentials_at hrho homega hell
    (hu.contDiffAt.of_le (by norm_num)) (hkupr x), helmholtzClebschField_def]
  change (up x + us x) = 0
  exact euclideanFinTwo_ext (by simp [hup0 0 x, hus0_0 x]) (by simp [hup0 1 x, hus0_1 x])

end EntireKupradzeUniqueness

end Elasticity
