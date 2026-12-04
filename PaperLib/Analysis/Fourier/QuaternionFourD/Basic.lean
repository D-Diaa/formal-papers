module

public import PaperLib.Analysis.Fourier.QuaternionFourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.Continuous

/-!
# Four-Dimensional Two-Sided Quaternionic Fourier Transform: Basics and Splitting

This module defines the four-dimensional two-sided Quaternionic Fourier Transform (QFT) and its
inverse on `WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))` with values in
Hamilton's quaternions `ℍ := Quaternion ℝ`, establishes basic `L¹` norm bounds, linearity,
almost-everywhere congruence, continuity, reflection and dilation `Lᵖ` scaling identities, and
diagonalizes the transform into a pair of rescaled 4D complex Fourier transforms via the
orthogonal complex splitting of `ℍ`.

## Main declarations

* `Quaternion.twoSidedQFT4D`, `Quaternion.twoSidedQFT4DInv`:
  4D two-sided QFT and inverse transform.
* `Quaternion.twoSidedQFT4D_def`, `Quaternion.twoSidedQFT4DInv_def`,
  `Quaternion.twoSidedQFT4D_zero`, `Quaternion.twoSidedQFT4DInv_zero`,
  `Quaternion.twoSidedQFT4DInv_eq_twoSidedQFT4D_neg`, `Quaternion.twoSidedQFT4D_congr_ae`,
  `Quaternion.twoSidedQFT4DInv_congr_ae`, `Quaternion.norm_twoSidedQFT4D_le`,
  `Quaternion.twoSidedQFT4D_add`, `Quaternion.twoSidedQFT4D_smul`:
  basic algebraic and `L¹` properties.
* `Quaternion.reflectSnd4D`, `Quaternion.reflectSnd4D_apply`,
  `Quaternion.reflectSnd4D_involutive`, `Quaternion.measurePreserving_reflectSnd4D`,
  `Quaternion.eLpNorm_scale4DFun`:
  second-plane reflection isometry and `2π`-dilation `Lᵖ` norm scaling on `E4`.
* `Quaternion.splitPlusCLM_twoSidedQFT4D`, `Quaternion.splitMinusCLM_twoSidedQFT4D`,
  `Quaternion.continuous_twoSidedQFT4D`, `Quaternion.continuous_twoSidedQFT4DInv`:
  orthogonal complex splitting into scaled 4D complex Fourier transforms and continuity.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Quaternion FourierTransform InnerProductSpace RealInnerProductSpace ENNReal

namespace Quaternion

private abbrev E4 := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

/-- The four-dimensional two-sided Quaternionic Fourier Transform on
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def twoSidedQFT4D
    (f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) : ℍ :=
  ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
    ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.fst, ω.fst⟫_ℝ • quatI)) * f x *
      ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.snd, ω.snd⟫_ℝ • quatJ))

/-- The inverse four-dimensional two-sided Quaternionic Fourier Transform on
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def twoSidedQFT4DInv
    (g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) : ℍ :=
  ∫ ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
    ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (⟪x.fst, ω.fst⟫_ℝ • quatI)) * g ω *
      ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (⟪x.snd, ω.snd⟫_ℝ • quatJ))

/-- Definitional unfolding of `Quaternion.twoSidedQFT4D`. -/
theorem twoSidedQFT4D_def
    (f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4D f ω =
      ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.fst, ω.fst⟫_ℝ • quatI)) * f x *
          ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.snd, ω.snd⟫_ℝ • quatJ)) := (rfl)

/-- Definitional unfolding of `Quaternion.twoSidedQFT4DInv`. -/
theorem twoSidedQFT4DInv_def
    (g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4DInv g x =
      ∫ ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (⟪x.fst, ω.fst⟫_ℝ • quatI)) * g ω *
          ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (⟪x.snd, ω.snd⟫_ℝ • quatJ)) := (rfl)

/-- The 4D two-sided QFT of the zero function vanishes identically. -/
@[simp] theorem twoSidedQFT4D_zero
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4D
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ) ω = 0 := by
  simp [twoSidedQFT4D_def]

/-- The inverse 4D two-sided QFT of the zero function vanishes identically. -/
@[simp] theorem twoSidedQFT4DInv_zero
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4DInv
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ) x = 0 := by
  simp [twoSidedQFT4DInv_def]

private lemma continuous_exp_smul_unit {u : ℍ} (h : ∀ θ : ℝ,
    NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u) :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (θ • u) := by
  rw [show (fun θ : ℝ ↦ NormedSpace.exp (θ • u)) =
      fun θ : ℝ ↦ ↑(Real.cos θ) + Real.sin θ • u from funext h]
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

private lemma continuous_e4_fst : Continuous fun x : E4 ↦ x.fst :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).continuous

private lemma continuous_e4_snd : Continuous fun x : E4 ↦ x.snd :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).continuous

private lemma integrable_qft4DIntegrand {f : E4 → ℍ} (hf : Integrable f volume) (ω : E4) :
    Integrable (fun x : E4 ↦
      ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.fst, ω.fst⟫_ℝ • quatI)) * f x *
        ((1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.snd, ω.snd⟫_ℝ • quatJ))) volume := by
  have hL : Continuous fun x : E4 ↦
      (1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.fst, ω.fst⟫_ℝ • quatI) :=
    ((continuous_exp_smul_unit exp_smul_quatI).comp
      (continuous_e4_fst.inner continuous_const).neg).const_smul (1 / (2 * Real.pi) : ℝ)
  have hR : Continuous fun x : E4 ↦
      (1 / (2 * Real.pi) : ℝ) • NormedSpace.exp (-⟪x.snd, ω.snd⟫_ℝ • quatJ) :=
    ((continuous_exp_smul_unit exp_smul_quatJ).comp
      (continuous_e4_snd.inner continuous_const).neg).const_smul (1 / (2 * Real.pi) : ℝ)
  refine (hf.norm.const_mul (1 / (2 * Real.pi) ^ 2)).mono'
    ((hL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hR.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have hpi : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  simp only [norm_mul, norm_smul, Real.norm_of_nonneg hpi, norm_exp_smul_quatI,
    norm_exp_smul_quatJ, mul_one]
  ring_nf; rfl

/-- The inverse 4D two-sided QFT equals the forward 4D two-sided QFT evaluated at `-x`. -/
theorem twoSidedQFT4DInv_eq_twoSidedQFT4D_neg
    (g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4DInv g x = twoSidedQFT4D g (-x) := by
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [WithLp.neg_fst, WithLp.neg_snd, inner_neg_right, neg_neg]
  rw [real_inner_comm x.fst ω.fst, real_inner_comm x.snd ω.snd]

/-- Almost-everywhere equal functions have the same 4D two-sided QFT. -/
theorem twoSidedQFT4D_congr_ae
    {f g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (h : f =ᵐ[volume] g)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4D f ω = twoSidedQFT4D g ω := by
  rw [twoSidedQFT4D_def, twoSidedQFT4D_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere equal functions have the same inverse 4D two-sided QFT. -/
theorem twoSidedQFT4DInv_congr_ae
    {f g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (h : f =ᵐ[volume] g)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4DInv f x = twoSidedQFT4DInv g x := by
  rw [twoSidedQFT4DInv_eq_twoSidedQFT4D_neg, twoSidedQFT4DInv_eq_twoSidedQFT4D_neg]
  exact twoSidedQFT4D_congr_ae h (-x)

/-- The `L¹ → L^∞` bound `‖twoSidedQFT4D f ω‖ ≤ (1 / (2π)²) * ∫ x, ‖f x‖`. -/
theorem norm_twoSidedQFT4D_le
    (f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    ‖twoSidedQFT4D f ω‖ ≤ (1 / (2 * Real.pi) ^ 2) *
      ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖f x‖ := by
  rw [twoSidedQFT4D_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  have hpi : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  simp only [norm_mul, norm_smul, Real.norm_of_nonneg hpi, norm_exp_smul_quatI,
    norm_exp_smul_quatJ, mul_one]
  ring

/-- Additivity of the 4D two-sided QFT on integrable functions. -/
theorem twoSidedQFT4D_add
    {f g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4D (f + g) ω = twoSidedQFT4D f ω + twoSidedQFT4D g ω := by
  rw [twoSidedQFT4D_def, twoSidedQFT4D_def, twoSidedQFT4D_def,
    ← integral_add (integrable_qft4DIntegrand hf ω) (integrable_qft4DIntegrand hg ω)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_add, add_mul])

/-- Real homogeneity of the 4D two-sided QFT. -/
theorem twoSidedQFT4D_smul (c : ℝ)
    (f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4D (c • f) ω = c • twoSidedQFT4D f ω := by
  rw [twoSidedQFT4D_def, twoSidedQFT4D_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Pi.smul_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
      mul_left_comm c])

/-- Reflection `(x.fst, x.snd) ↦ (x.fst, -x.snd)` on the second coordinate block of `E4` as an
`ℝ`-linear isometry equivalence. -/
noncomputable def reflectSnd4D :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_add x.snd y.snd)
  map_smul' r x := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_neg r x.snd).symm
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp

/-- Evaluation formula for `reflectSnd4D`. -/
@[simp] theorem reflectSnd4D_apply
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    reflectSnd4D x = WithLp.toLp 2 (x.fst, -x.snd) := (rfl)

/-- `reflectSnd4D` is an involution. -/
theorem reflectSnd4D_involutive
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    reflectSnd4D (reflectSnd4D x) = x :=
  reflectSnd4D.left_inv x

/-- `reflectSnd4D` preserves four-dimensional Lebesgue measure. -/
theorem measurePreserving_reflectSnd4D :
    MeasurePreserving reflectSnd4D
      (volume : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))
      volume :=
  reflectSnd4D.measurePreserving

private lemma finrank_e4 : Module.finrank ℝ E4 = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin]

private lemma eLpNorm_comp_smul {E : Type*} [NormedAddCommGroup E]
    (g : E4 → E) (p : ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    eLpNorm (fun ω ↦ g (r • ω)) p volume =
      ENNReal.ofReal (|r| ^ (-(4 : ℝ) / p.toReal)) * eLpNorm g p volume := by
  let e : E4 ≃ᵐ E4 := (Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv
  have he_coe : (e : E4 → E4) = fun ω ↦ r • ω := rfl
  have hmap : Measure.map e (volume : Measure E4) =
      ENNReal.ofReal (|r ^ 4|⁻¹) • (volume : Measure E4) := by
    rw [he_coe, Measure.map_addHaar_smul volume hr, finrank_e4, abs_inv]
  have hmeas_iff : AEStronglyMeasurable (g ∘ e) volume ↔ AEStronglyMeasurable g volume := by
    refine ⟨fun h ↦ ?_, fun h ↦
      h.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hr)⟩
    have hinv : (g ∘ e) ∘ (fun x : E4 ↦ r⁻¹ • x) = g := by
      ext x; simp [he_coe, smul_smul, mul_inv_cancel₀ hr]
    rw [← hinv]
    exact h.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr))
  by_cases hg : AEStronglyMeasurable g volume
  · have hge : AEStronglyMeasurable (g ∘ e) volume := hmeas_iff.2 hg
    by_cases hp0 : p = 0
    · simp only [hp0, eLpNorm_exponent_zero hg, mul_zero]; exact eLpNorm_exponent_zero hge
    have hg_map : AEStronglyMeasurable g (Measure.map e volume) := hmap ▸ hg.smul_measure _
    change eLpNorm (g ∘ e) p volume = _
    rw [← eLpNorm_map_measure hg_map e.measurable.aemeasurable, hmap]
    by_cases hpt : p = ∞
    · have hne : ENNReal.ofReal (|r ^ 4|⁻¹) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 (pow_ne_zero 4 hr)))).ne'
      simp only [hpt, eLpNorm_exponent_top hg, eLpNorm_exponent_top (hg.smul_measure _),
        ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_ennreal_smul_measure hne _
    · rw [eLpNorm_smul_measure_of_ne_top hpt g _ hg, smul_eq_mul, ENNReal.toReal_div,
        ENNReal.toReal_one]
      congr 1; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1; rw [abs_pow, ← Real.rpow_natCast |r| 4, ← Real.rpow_neg (abs_nonneg r),
        ← Real.rpow_mul (abs_nonneg r)]; ring_nf
  · have hge : ¬ AEStronglyMeasurable (g ∘ e) volume := fun h ↦ hg (hmeas_iff.1 h)
    rw [eLpNorm_of_not_aestronglyMeasurable hg,
      show (fun ω ↦ g (r • ω)) = g ∘ e from rfl, eLpNorm_of_not_aestronglyMeasurable hge]
    have hc : ENNReal.ofReal (|r| ^ (-(4 : ℝ) / p.toReal)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (abs_pos.2 hr) _)).ne'
    simp [ENNReal.mul_top hc]

/-- `Lᵖ` norm scaling law under the `2π`-frequency rescaling `ω ↦ (2π)⁻² • g ((2π)⁻¹ • ω)` on
four-dimensional Euclidean space. -/
theorem eLpNorm_scale4DFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → E) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • g ((1 / (2 * Real.pi)) • ω)) p volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (4 / p.toReal - 2)) * eLpNorm g p volume := by
  have hr : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  change eLpNorm ((1 / (2 * Real.pi) ^ 2 : ℝ) • fun ω ↦ g ((1 / (2 * Real.pi)) • ω)) p volume = _
  rw [eLpNorm_const_smul, eLpNorm_comp_smul g p hr, ← mul_assoc]; congr 1
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [one_div, one_div, Real.inv_rpow hpi.le, ← Real.rpow_neg hpi.le,
    ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]; ring_nf

private lemma smul_quat_mul_smul_quat (r : ℝ) (u q v : ℍ) :
    (r • u) * q * (r • v) = (r ^ 2) • (u * q * v) := by
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sq]

/-- Complex splitting of `twoSidedQFT4D` on the `+1`-eigenspace of `q ↦ i * q * j`. -/
theorem splitPlusCLM_twoSidedQFT4D
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    splitPlusCLM (twoSidedQFT4D f ω) =
      (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun x ↦ splitPlusCLM (f x))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • (-ω.snd))) := by
  rw [twoSidedQFT4D_def, ← splitPlusCLM.integral_comp_comm (integrable_qft4DIntegrand hf ω),
    Real.fourier_eq', ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_quat_mul_smul_quat, one_div_pow, map_smul, splitPlusCLM_exp_mul_exp, smul_eq_mul]
  congr 1; refine congrArg (· * splitPlusCLM (f x)) (congrArg Complex.exp (congrArg (· * Complex.I)
    (congrArg Complex.ofReal ?_)))
  rw [WithLp.prod_inner_apply]; simp only [inner_smul_right, inner_neg_right]
  change -⟪x.ofLp.1, ω.fst⟫_ℝ - -⟪x.ofLp.2, ω.snd⟫_ℝ = _
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]; ring

/-- Complex splitting of `twoSidedQFT4D` on the `-1`-eigenspace of `q ↦ i * q * j`. -/
theorem splitMinusCLM_twoSidedQFT4D
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume)
    (ω : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    splitMinusCLM (twoSidedQFT4D f ω) =
      (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun x ↦ splitMinusCLM (f x))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • ω.snd)) := by
  rw [twoSidedQFT4D_def, ← splitMinusCLM.integral_comp_comm (integrable_qft4DIntegrand hf ω),
    Real.fourier_eq', ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_quat_mul_smul_quat, one_div_pow, map_smul, splitMinusCLM_exp_mul_exp, smul_eq_mul]
  congr 1; refine congrArg (· * splitMinusCLM (f x)) (congrArg Complex.exp (congrArg (· * Complex.I)
    (congrArg Complex.ofReal ?_)))
  rw [WithLp.prod_inner_apply]; simp only [inner_smul_right]
  change -⟪x.ofLp.1, ω.fst⟫_ℝ - ⟪x.ofLp.2, ω.snd⟫_ℝ = _
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]; ring

private lemma continuous_toLp_pair :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 p :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.continuous

/-- The 4D two-sided QFT of an integrable function is continuous. -/
theorem continuous_twoSidedQFT4D
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) : Continuous (twoSidedQFT4D f) := by
  have hfst : Continuous fun ω : E4 ↦ (1 / (2 * Real.pi)) • ω.fst :=
    continuous_e4_fst.const_smul (1 / (2 * Real.pi) : ℝ)
  have hsnd : Continuous fun ω : E4 ↦ (1 / (2 * Real.pi)) • ω.snd :=
    continuous_e4_snd.const_smul (1 / (2 * Real.pi) : ℝ)
  have hplus_map : Continuous fun ω : E4 ↦
      WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • (-ω.snd)) :=
    continuous_toLp_pair.comp
      (hfst.prodMk (continuous_e4_snd.neg.const_smul (1 / (2 * Real.pi) : ℝ)))
  have hminus_map : Continuous fun ω : E4 ↦
      WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • ω.snd) :=
    continuous_toLp_pair.comp (hfst.prodMk hsnd)
  rw [show twoSidedQFT4D f = fun ω ↦
      recombinePlusCLM ((1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun x ↦ splitPlusCLM (f x))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • (-ω.snd)))) +
      recombineMinusCLM ((1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun x ↦ splitMinusCLM (f x))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • ω.fst, (1 / (2 * Real.pi)) • ω.snd))) from
    funext fun ω ↦ by
      rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFT4D f ω),
        splitPlusCLM_twoSidedQFT4D hf ω, splitMinusCLM_twoSidedQFT4D hf ω]
      simp only [recombinePlusCLM_apply, recombineMinusCLM_apply]]
  exact (recombinePlusCLM.continuous.comp
      (((MeasureTheory.Integrable.continuous_fourier
        (splitPlusCLM.integrable_comp hf)).comp hplus_map).const_smul
        (1 / (2 * Real.pi) ^ 2 : ℝ))).add
    (recombineMinusCLM.continuous.comp
      (((MeasureTheory.Integrable.continuous_fourier
        (splitMinusCLM.integrable_comp hf)).comp hminus_map).const_smul
        (1 / (2 * Real.pi) ^ 2 : ℝ)))

/-- The inverse 4D two-sided QFT of an integrable function is continuous. -/
theorem continuous_twoSidedQFT4DInv
    {g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hg : Integrable g volume) : Continuous (twoSidedQFT4DInv g) := by
  rw [show twoSidedQFT4DInv g = fun x ↦ twoSidedQFT4D g (-x) from
    funext (twoSidedQFT4DInv_eq_twoSidedQFT4D_neg g)]
  exact (continuous_twoSidedQFT4D hg).comp continuous_neg

end Quaternion
