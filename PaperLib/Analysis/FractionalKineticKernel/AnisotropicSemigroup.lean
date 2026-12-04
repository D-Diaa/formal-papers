module

public import PaperLib.Analysis.FractionalSobolev.ResolventPDE
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Inversion

/-!
# Anisotropic Fractional Kinetic Semigroup, Resolvent, and Product Bessel Kernels

For `d : ℕ` and `0 < α < 2` on `EuclideanSpace ℝ (Fin d)`, this module develops the anisotropic
fractional kinetic operator `P = ((-Δ_x)^{1/(1+α)} - Δ_v)^{α/2}` with Fourier symbol
`((2π ‖ξ‖)^{2/(1+α)} + (2π ‖η‖)²)^{α/2}` under standard Lean axioms:

1. **Anisotropic symbol** (`anisoSymbol`): nonnegativity, parity, continuity, and kinetic scaling.
2. **Product heat kernel** (`anisoHeatProductKernel`): tensor product of the
   `1/(1 + α)`-stable fractional heat kernel in `x` and the Euclidean heat kernel in `v`.
3. **Subordinated semigroup kernel** (`anisoSemigroupKernel`): Bochner subordination against
   `fracSubordinatorMeasure (α / 2) t`, Fourier transform, convolution semigroup law, and
   anisotropic kinetic scaling.
4. **Semigroup action** (`anisoSemigroupOp`): `L^∞` contractivity, semigroup composition, and
   kinetic rescaling invariance.
5. **Unit-parameter resolvent and product Bessel kernels** (`anisoResolventKernel`,
   `besselProductKernel`): nonnegativity, parity, `L¹` integrability, unit integral, Fourier
   transforms, and the convolution semigroup law for `besselProductKernel`.

## Main declarations

* `FractionalKineticKernel.anisoSymbol`, `FractionalKineticKernel.anisoSymbol_scaling`
* `FractionalKineticKernel.anisoHeatProductKernel`,
  `FractionalKineticKernel.fourier_anisoHeatProductKernel`,
  `FractionalKineticKernel.anisoHeatProductKernel_convolution`
* `FractionalKineticKernel.anisoSemigroupKernel`,
  `FractionalKineticKernel.fourier_anisoSemigroupKernel`,
  `FractionalKineticKernel.anisoSemigroupKernel_convolution`,
  `FractionalKineticKernel.anisoSemigroupKernel_scaling`
* `FractionalKineticKernel.anisoSemigroupOp`,
  `FractionalKineticKernel.abs_anisoSemigroupOp_le`,
  `FractionalKineticKernel.anisoSemigroupOp_add`,
  `FractionalKineticKernel.anisoSemigroupOp_scaling`
* `FractionalKineticKernel.anisoResolventKernel`,
  `FractionalKineticKernel.fourier_anisoResolventKernel`
* `FractionalKineticKernel.besselProductKernel`,
  `FractionalKineticKernel.fourier_besselProductKernel`,
  `FractionalKineticKernel.besselProductKernel_convolution_besselProductKernel`
-/

public section

noncomputable section

namespace FractionalKineticKernel

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "ProdEuc " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "LpProdEuc " d:max =>
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

local instance instIsAddLeftInvariantVolumeProdEucAniso (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance instIsAddRightInvariantVolumeProdEucAniso (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance instIsNegInvariantVolumeProdEucAniso (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsNegInvariant :=
  ⟨by
    rw [Measure.neg_def, Measure.volume_eq_prod,
      show (Neg.neg : ProdEuc d → ProdEuc d) = Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map volume volume measurable_neg measurable_neg,
      Measure.map_neg_eq_self]⟩

section Helpers

private lemma integrable_withLp_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : ProdEuc d → F) :
    Integrable (fun p : LpProdEuc d ↦ f (WithLp.ofLp p)) volume ↔ Integrable f volume :=
  (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ProdEuc d)).symm.measurableEmbedding

private lemma integral_withLp_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ProdEuc d → F) :
    ∫ p : LpProdEuc d, f (WithLp.ofLp p) = ∫ p : ProdEuc d, f p :=
  (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integral_comp
    (MeasurableEquiv.toLp 2 (ProdEuc d)).symm.measurableEmbedding f

private lemma fourier_withLp_convolution_real {d : ℕ} {f g : ProdEuc d → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ ((f ⋆ g) (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) *
        𝓕 (fun p : LpProdEuc d ↦ (g (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) := by
  let fL : LpProdEuc d → ℂ := fun p ↦ (f (WithLp.ofLp p) : ℂ)
  let gL : LpProdEuc d → ℂ := fun p ↦ (g (WithLp.ofLp p) : ℂ)
  have hconv : (fun p : LpProdEuc d ↦ ((f ⋆ g) (WithLp.ofLp p) : ℂ)) =
      fL ⋆[ContinuousLinearMap.mul ℂ ℂ] gL := by
    ext p
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul, fL, gL]
    rw [← integral_withLp_eq (fun q ↦ f q * g (WithLp.ofLp p - q)), ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun q ↦ by simp [WithLp.ofLp_sub])
  rw [hconv]
  exact Real.fourier_mul_convolution_eq
    (Complex.ofRealCLM.integrable_comp ((integrable_withLp_iff f).mpr hf))
    (Complex.ofRealCLM.integrable_comp ((integrable_withLp_iff g).mpr hg)) (WithLp.toLp 2 (ξ, η))

private lemma ae_eq_of_fourier_eq_single {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hF : ∀ ξ : E, 𝓕 (fun x ↦ (f x : ℂ)) ξ = 𝓕 (fun x ↦ (g x : ℂ)) ξ) : f =ᵐ[volume] g := by
  let h : E → ℂ := fun x ↦ ((f x - g x : ℝ) : ℂ)
  have hh : Integrable h volume := Complex.ofRealCLM.integrable_comp (hf.sub hg)
  have hFh : ∀ ξ : E, 𝓕 h ξ = 0 := fun ξ ↦ by
    have hfi : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (f x : ℂ)) volume :=
      (Real.fourierIntegral_convergent_iff ξ).mpr (Complex.ofRealCLM.integrable_comp hf)
    have hgi : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (g x : ℂ)) volume :=
      (Real.fourierIntegral_convergent_iff ξ).mpr (Complex.ofRealCLM.integrable_comp hg)
    rw [Real.fourier_eq, show (fun x ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • h x) = fun x ↦
        𝐞 (-⟪x, ξ⟫_ℝ) • (f x : ℂ) - 𝐞 (-⟪x, ξ⟫_ℝ) • (g x : ℂ) by ext x; simp [h, smul_sub],
      integral_sub hfi hgi, ← Real.fourier_eq, ← Real.fourier_eq, hF ξ, sub_self]
  have hh1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
  let u : Lp ℂ 1 (volume : Measure E) := hh1.toLp h
  have hdist : 𝓕 (u : 𝓢'(E, ℂ)) = ((0 : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hh hh1.coeFn_toLp φ,
      Lp.toTemperedDistribution_zero, zero_apply]
    simp [hFh]
  have hinv0 : 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) = 0 := by
    ext x
    rw [(Real.fourierInv_congr_ae (Lp.coeFn_zero ℂ 1 (volume : Measure E))) x, Real.fourierInv_eq]
    simp
  have hc0 : h =ᵐ[volume] 0 := hh1.coeFn_toLp.symm.trans
    ((Lp.ae_eq_fourierInv_of_fourier_eq hdist).trans (.of_forall fun x ↦ congr_fun hinv0 x))
  exact hc0.mono fun x hx ↦ sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx)

private lemma ae_eq_of_fourier_withLp_eq {d : ℕ} {f g : ProdEuc d → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hF : ∀ ξ η : Euc d,
      𝓕 (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) =
        𝓕 (fun p : LpProdEuc d ↦ (g (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η))) :
    f =ᵐ[volume] g :=
  (WithLp.volume_preserving_toLp (Euc d) (Euc d)).quasiMeasurePreserving.ae_eq_comp <|
    ae_eq_of_fourier_eq_single ((integrable_withLp_iff f).mpr hf)
      ((integrable_withLp_iff g).mpr hg) fun ζ ↦ hF ζ.fst ζ.snd

private lemma fourier_withLp_prodMul {d : ℕ} {u w : Euc d → ℝ} (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ ((u (WithLp.ofLp p).1 * w (WithLp.ofLp p).2 : ℝ) : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun x ↦ (u x : ℂ)) ξ * 𝓕 (fun v ↦ (w v : ℂ)) η := by
  rw [Real.fourier_eq, show (fun p : LpProdEuc d ↦ 𝐞 (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
        ((u (WithLp.ofLp p).1 * w (WithLp.ofLp p).2 : ℝ) : ℂ)) =
      fun p ↦ (𝐞 (-⟪(WithLp.ofLp p).1, ξ⟫_ℝ) • (u (WithLp.ofLp p).1 : ℂ)) *
        (𝐞 (-⟪(WithLp.ofLp p).2, η⟫_ℝ) • (w (WithLp.ofLp p).2 : ℂ)) by
    ext p
    rw [WithLp.prod_inner_apply, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
      Circle.smul_def, Circle.smul_def, Circle.coe_mul, Complex.ofReal_mul]
    simp only [smul_eq_mul]; ring,
    integral_withLp_eq
      (fun p ↦ (𝐞 (-⟪p.1, ξ⟫_ℝ) • (u p.1 : ℂ)) * (𝐞 (-⟪p.2, η⟫_ℝ) • (w p.2 : ℂ))),
    Measure.volume_eq_prod,
    integral_prod_mul (fun x ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (u x : ℂ)) (fun v ↦ 𝐞 (-⟪v, η⟫_ℝ) • (w v : ℂ)),
    Real.fourier_eq, Real.fourier_eq]

private lemma convolution_prodMul {d : ℕ} (u₁ u₂ w₁ w₂ : Euc d → ℝ) (x v : Euc d) :
    ((fun p : ProdEuc d ↦ u₁ p.1 * w₁ p.2) ⋆ (fun p : ProdEuc d ↦ u₂ p.1 * w₂ p.2)) (x, v) =
      (u₁ ⋆ u₂) x * (w₁ ⋆ w₂) v := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  rw [show (fun q : ProdEuc d ↦ u₁ q.1 * w₁ q.2 * (u₂ (x - q.1) * w₂ (v - q.2))) =
      fun q ↦ (u₁ q.1 * u₂ (x - q.1)) * (w₁ q.2 * w₂ (v - q.2)) by ext q; ring,
    Measure.volume_eq_prod,
    integral_prod_mul (fun a ↦ u₁ a * u₂ (x - a)) (fun b ↦ w₁ b * w₂ (v - b))]

private lemma integral_comp_smul_prod {d : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (f : ProdEuc d → ℝ) :
    ∫ p : ProdEuc d, f (c₁ • p.1, c₂ • p.2) = (c₁ ^ d * c₂ ^ d)⁻¹ * ∫ p : ProdEuc d, f p := by
  let e₁ : Euc d ≃ᵐ Euc d := (Homeomorph.smul (Units.mk0 c₁ hc₁.ne')).toMeasurableEquiv
  let e₂ : Euc d ≃ᵐ Euc d := (Homeomorph.smul (Units.mk0 c₂ hc₂.ne')).toMeasurableEquiv
  let e : ProdEuc d ≃ᵐ ProdEuc d := e₁.prodCongr e₂
  have he_map : Measure.map e (volume : Measure (ProdEuc d)) =
      ENNReal.ofReal (c₁ ^ d * c₂ ^ d)⁻¹ • volume := by
    rw [show (e : ProdEuc d → ProdEuc d) = Prod.map e₁ e₂ from rfl,
      Measure.volume_eq_prod, ← Measure.map_prod_map volume volume e₁.measurable e₂.measurable,
      show (e₁ : Euc d → Euc d) = (c₁ • ·) from funext fun _ ↦ rfl,
      show (e₂ : Euc d → Euc d) = (c₂ • ·) from funext fun _ ↦ rfl,
      Measure.map_addHaar_smul volume hc₁.ne', Measure.map_addHaar_smul volume hc₂.ne',
      finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc₁.le _)),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc₂.le _)),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc₁.le _)), mul_inv]
  have hcov := integral_map_equiv (μ := (volume : Measure (ProdEuc d))) e f
  rw [he_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hcov
  have he_pt : ∀ p : ProdEuc d, e p = (c₁ • p.1, c₂ • p.2) := fun _ ↦ rfl
  simp_rw [he_pt] at hcov
  exact hcov.symm

private lemma integrable_fourierChar_smul_prod {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    [SFinite μ] {d : ℕ} {H : ι → ProdEuc d → ℝ}
    (hH : Integrable (Function.uncurry H) (μ.prod volume)) (ξ η : Euc d) :
    Integrable (Function.uncurry fun u (p : LpProdEuc d) ↦
      Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) • (H u (WithLp.ofLp p) : ℂ))
      (μ.prod volume) := by
  have hmp : MeasurePreserving (Prod.map (id : ι → ι) (@WithLp.ofLp 2 (ProdEuc d)))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (WithLp.volume_preserving_ofLp (Euc d) (Euc d))
  have hbase := hmp.integrable_comp_of_integrable hH
  have hchar : Measurable (fun q : ι × LpProdEuc d ↦
      (Real.fourierChar (-⟪q.2, WithLp.toLp 2 (ξ, η)⟫_ℝ) : ℂ)) :=
    ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).measurable.comp
      measurable_snd
  exact hbase.norm.mono'
    (hchar.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable))
    (.of_forall fun ⟨u, p⟩ ↦ by simp [Function.uncurry_apply_pair, Circle.smul_def])

end Helpers

/-! ### 1. Anisotropic Symbol -/

section Symbol

/-- The anisotropic kinetic symbol `((2π ‖ξ‖)^{2/(1 + α)} + (2π ‖η‖)²)^{α/2}` on `E × E`. -/
def anisoSymbol (d : ℕ) (α : ℝ) (ξ η : Euc d) : ℝ :=
  ((2 * π * ‖ξ‖) ^ (2 / (1 + α)) + (2 * π * ‖η‖) ^ 2) ^ (α / 2)

/-- Definitional formula for `anisoSymbol`. -/
theorem anisoSymbol_def (d : ℕ) (α : ℝ) (ξ η : Euc d) :
    anisoSymbol d α ξ η = ((2 * π * ‖ξ‖) ^ (2 / (1 + α)) + (2 * π * ‖η‖) ^ 2) ^ (α / 2) := by
  rfl

/-- Pointwise nonnegativity of `anisoSymbol`. -/
theorem anisoSymbol_nonneg (d : ℕ) (α : ℝ) (ξ η : Euc d) : 0 ≤ anisoSymbol d α ξ η := by
  rw [anisoSymbol_def]
  exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) _

/-- Symmetry of `anisoSymbol` under simultaneous reflection `(ξ, η) ↦ (-ξ, -η)`. -/
@[simp, grind =]
theorem anisoSymbol_neg_neg (d : ℕ) (α : ℝ) (ξ η : Euc d) :
    anisoSymbol d α (-ξ) (-η) = anisoSymbol d α ξ η := by
  simp [anisoSymbol_def]

/-- Joint continuity of `(ξ, η) ↦ anisoSymbol d α ξ η` for `0 < α`. -/
theorem continuous_anisoSymbol (d : ℕ) {α : ℝ} (hα : 0 < α) :
    Continuous (fun p : ProdEuc d ↦ anisoSymbol d α p.1 p.2) := by
  simp_rw [anisoSymbol_def]
  exact Continuous.rpow_const
    (((continuous_const.mul (continuous_norm.comp continuous_fst)).rpow_const
      (fun _ ↦ Or.inr (by positivity))).add
      ((continuous_const.mul (continuous_norm.comp continuous_snd)).pow 2))
    (fun _ ↦ Or.inr (by positivity))

/-- **Kinetic scaling** of `anisoSymbol`: for `0 < α` and `0 ≤ t`,
`t * anisoSymbol d α ξ η = anisoSymbol d α (t^{1 + 1/α} • ξ) (t^{1/α} • η)`. -/
theorem anisoSymbol_scaling {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (ξ η : Euc d) :
    t * anisoSymbol d α ξ η = anisoSymbol d α (t ^ (1 + 1 / α) • ξ) (t ^ (1 / α) • η) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_mul, anisoSymbol_def,
      Real.zero_rpow (by positivity : (1 + 1 / α) ≠ 0),
      Real.zero_rpow (by positivity : (1 / α) ≠ 0),
      zero_smul, zero_smul, norm_zero, mul_zero,
      Real.zero_rpow (by positivity : (2 / (1 + α)) ≠ 0),
      sq_eq_zero_iff.mpr rfl, add_zero, Real.zero_rpow (half_pos hα).ne']
  · have hn1 : ‖t ^ (1 + 1 / α) • ξ‖ = t ^ (1 + 1 / α) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hn2 : ‖t ^ (1 / α) • η‖ = t ^ (1 / α) * ‖η‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hexp1 : (1 + 1 / α) * (2 / (1 + α)) = 2 / α := by
      field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]; ring
    have ht1 : (2 * π * ‖t ^ (1 + 1 / α) • ξ‖) ^ (2 / (1 + α)) =
        t ^ (2 / α) * (2 * π * ‖ξ‖) ^ (2 / (1 + α)) := by
      rw [hn1, show 2 * π * (t ^ (1 + 1 / α) * ‖ξ‖) = t ^ (1 + 1 / α) * (2 * π * ‖ξ‖) by ring,
        Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (by positivity), ← Real.rpow_mul ht_pos.le,
        hexp1]
    have ht2 : (2 * π * ‖t ^ (1 / α) • η‖) ^ 2 = t ^ (2 / α) * (2 * π * ‖η‖) ^ 2 := by
      rw [hn2, show 2 * π * (t ^ (1 / α) * ‖η‖) = t ^ (1 / α) * (2 * π * ‖η‖) by ring,
        mul_pow, ← Real.rpow_natCast (t ^ (1 / α)) 2, ← Real.rpow_mul ht_pos.le,
        Nat.cast_ofNat, show (1 / α) * 2 = 2 / α by ring]
    rw [anisoSymbol_def, anisoSymbol_def, ht1, ht2, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ht_pos.le _)
        (add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)),
      ← Real.rpow_mul ht_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
      Real.rpow_one]

end Symbol

/-! ### 2. Product Heat Kernel -/

section ProductHeatKernel

/-- The anisotropic product heat kernel `K_A(t, x, v) = p_{1/(1+α)}(t, x) * K_t(v)` for `t > 0`
(and `0` for `t ≤ 0`). -/
def anisoHeatProductKernel (d : ℕ) (α t : ℝ) (x v : Euc d) : ℝ :=
  if 0 < t then
    TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) t x * TauCeti.heatKernel t v
  else 0

/-- Definitional formula for `anisoHeatProductKernel`. -/
theorem anisoHeatProductKernel_def (d : ℕ) (α t : ℝ) (x v : Euc d) :
    anisoHeatProductKernel d α t x v =
      if 0 < t then
        TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) t x * TauCeti.heatKernel t v
      else 0 := by
  rfl

/-- Evaluation of `anisoHeatProductKernel` for `0 < t`. -/
theorem anisoHeatProductKernel_of_pos (d : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) (x v : Euc d) :
    anisoHeatProductKernel d α t x v =
      TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) t x * TauCeti.heatKernel t v := by
  rw [anisoHeatProductKernel_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Vanishing of `anisoHeatProductKernel` for `t ≤ 0`. -/
theorem anisoHeatProductKernel_of_not_pos (d : ℕ) (α : ℝ) {t : ℝ} (ht : ¬ 0 < t)
    (x v : Euc d) : anisoHeatProductKernel d α t x v = 0 := by
  rw [anisoHeatProductKernel_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Pointwise nonnegativity of `anisoHeatProductKernel` for all `α, t, x, v`. -/
theorem anisoHeatProductKernel_nonneg (d : ℕ) (α t : ℝ) (x v : Euc d) :
    0 ≤ anisoHeatProductKernel d α t x v := by
  by_cases ht : 0 < t
  · rw [anisoHeatProductKernel_of_pos d α ht]
    exact mul_nonneg (TauCeti.RealFracSobolev.fracHeatKernel_nonneg _ _ _)
      (TauCeti.heatKernel_pos ht v).le
  · rw [anisoHeatProductKernel_of_not_pos d α ht]

/-- Strict positivity of `anisoHeatProductKernel` for `0 < α` and `0 < t`. -/
theorem anisoHeatProductKernel_pos {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (x v : Euc d) : 0 < anisoHeatProductKernel d α t x v := by
  rw [anisoHeatProductKernel_of_pos d α ht]
  exact mul_pos (TauCeti.RealFracSobolev.fracHeatKernel_pos (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith)) ht x) (TauCeti.heatKernel_pos ht v)

/-- Simultaneous parity of `anisoHeatProductKernel`. -/
@[simp, grind =]
theorem anisoHeatProductKernel_neg_neg (d : ℕ) (α t : ℝ) (x v : Euc d) :
    anisoHeatProductKernel d α t (-x) (-v) = anisoHeatProductKernel d α t x v := by
  simp [anisoHeatProductKernel_def]

private lemma continuous_heatKernel' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) : Continuous (TauCeti.heatKernel t : E → ℝ) := by
  rw [show (TauCeti.heatKernel t : E → ℝ) = fun x ↦
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) from
    funext (TauCeti.heatKernel_apply t)]
  fun_prop

/-- Continuity of `x ↦ fracHeatKernel s t x` for all `s, t`. -/
theorem continuous_fracHeatKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s t : ℝ) :
    Continuous (TauCeti.RealFracSobolev.fracHeatKernel s t : E → ℝ) := by
  by_cases h : 0 < s ∧ s < 1 ∧ 0 < t
  · obtain ⟨hs0, hs1, ht⟩ := h
    rw [show (TauCeti.RealFracSobolev.fracHeatKernel s t : E → ℝ) = fun x ↦
        ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) x ∂
          (TauCeti.RealFracSobolev.fracSubordinatorMeasure s t) from
      funext (TauCeti.RealFracSobolev.fracHeatKernel_of_pos hs0 hs1 ht)]
    let μ := TauCeti.RealFracSobolev.fracSubordinatorMeasure s t
    have hsing : ∀ᵐ u : ℝ≥0 ∂μ, u ≠ 0 :=
      compl_mem_ae_iff.mpr (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero
        hs0 hs1.le ht)
    have hmeas : ∀ x : E, AEStronglyMeasurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) μ :=
      fun x ↦ by
        rw [show (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) = fun u : ℝ≥0 ↦
            (4 * π * (u : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-‖x‖ ^ 2 / (4 * (u : ℝ))) from funext fun u ↦ TauCeti.heatKernel_apply _ _]
        exact (((measurable_const.mul measurable_subtype_coe).pow_const _).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.div
              (measurable_const.mul measurable_subtype_coe)))).aestronglyMeasurable
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) hmeas (fun x ↦ ?_)
        (integrable_const _) (.of_forall fun u ↦ continuous_heatKernel' (u : ℝ))
      filter_upwards [hsing] with u hu
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le]
      simpa [Module.finrank_zero_of_subsingleton] using TauCeti.heatKernel_le hu_pos x
    · set N : ℝ := (Module.finrank ℝ E : ℝ)
      have hN2 : 0 < N / 2 := div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos
      have hint_b : Integrable (fun u : ℝ≥0 ↦ (4 * π) ^ (-(N / 2)) * (u : ℝ) ^ (-(N / 2))) μ := by
        refine Integrable.const_mul
          ⟨(measurable_subtype_coe.pow_const _).aestronglyMeasurable, ?_⟩ _
        change (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-(N / 2))‖ₑ ∂μ) < ⊤
        rw [show (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-(N / 2))‖ₑ ∂μ) =
            ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-(N / 2))) ∂μ from
            lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg u.coe_nonneg _),
          TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_eq hs0 hs1.le ht hN2]
        exact ENNReal.ofReal_lt_top
      refine continuous_of_dominated hmeas (fun x ↦ ?_) hint_b
        (.of_forall fun u ↦ continuous_heatKernel' (u : ℝ))
      filter_upwards [hsing] with u hu
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le]
      exact (TauCeti.heatKernel_le hu_pos x).trans_eq <| by
        rw [show -(Module.finrank ℝ E : ℝ) / 2 = -(N / 2) by ring,
          Real.mul_rpow (by positivity) hu_pos.le]
  · exact (show (TauCeti.RealFracSobolev.fracHeatKernel s t : E → ℝ) = 0 from
      funext (TauCeti.RealFracSobolev.fracHeatKernel_of_not_pos h)) ▸ continuous_zero

/-- Joint spatial continuity of `(x, v) ↦ anisoHeatProductKernel d α t x v`. -/
theorem continuous_anisoHeatProductKernel (d : ℕ) (α t : ℝ) :
    Continuous (fun p : ProdEuc d ↦ anisoHeatProductKernel d α t p.1 p.2) := by
  by_cases ht : 0 < t
  · simp_rw [anisoHeatProductKernel_of_pos d α ht]
    exact ((continuous_fracHeatKernel (1 / (1 + α)) t).comp continuous_fst).mul
      ((continuous_heatKernel' t).comp continuous_snd)
  · simp_rw [anisoHeatProductKernel_of_not_pos d α ht]; exact continuous_zero

/-- Integrability of `anisoHeatProductKernel d α t` on `E × E` for `0 < α` and `0 < t`. -/
theorem integrable_anisoHeatProductKernel {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun p : ProdEuc d ↦ anisoHeatProductKernel d α t p.1 p.2) volume := by
  simp_rw [anisoHeatProductKernel_of_pos d α ht]; rw [Measure.volume_eq_prod]
  exact (TauCeti.RealFracSobolev.integrable_fracHeatKernel (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith)) ht).mul_prod (TauCeti.integrable_heatKernel ht)

/-- Unit total mass of `anisoHeatProductKernel d α t` for `0 < α` and `0 < t`. -/
@[simp]
theorem integral_anisoHeatProductKernel {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ p : ProdEuc d, anisoHeatProductKernel d α t p.1 p.2 = 1 := by
  simp_rw [anisoHeatProductKernel_of_pos d α ht]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    TauCeti.RealFracSobolev.integral_fracHeatKernel (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith)) ht,
    TauCeti.integral_heatKernel ht, mul_one]

/-- **Fourier transform of `anisoHeatProductKernel`** on `WithLp 2 (E × E)`. -/
theorem fourier_anisoHeatProductKernel {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (anisoHeatProductKernel d α t p.fst p.snd : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      ((Real.exp (-(t * ((2 * π * ‖ξ‖) ^ (2 / (1 + α)) + (2 * π * ‖η‖) ^ 2))) : ℝ) : ℂ) := by
  simp_rw [anisoHeatProductKernel_of_pos d α ht]
  change 𝓕 (fun p : LpProdEuc d ↦
      ((TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) t (WithLp.ofLp p).1 *
        TauCeti.heatKernel t (WithLp.ofLp p).2 : ℝ) : ℂ)) (WithLp.toLp 2 (ξ, η)) = _
  rw [fourier_withLp_prodMul ξ η,
    TauCeti.RealFracSobolev.fourier_fracHeatKernel (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith)) ht ξ,
    TauCeti.fourier_heatKernel ht η, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [show 2 * (1 / (1 + α)) = 2 / (1 + α) by ring,
    show 4 * π ^ 2 * t * ‖η‖ ^ 2 = t * (2 * π * ‖η‖) ^ 2 by ring]
  ring

/-- Semigroup convolution law for `fracHeatKernel`: `p_s(t₁) ⋆ p_s(t₂) = p_s(t₁ + t₂)`. -/
theorem fracHeatKernel_convolution_fracHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s t₁ t₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (TauCeti.RealFracSobolev.fracHeatKernel s t₁ : E → ℝ) ⋆
        (TauCeti.RealFracSobolev.fracHeatKernel s t₂ : E → ℝ) =
      TauCeti.RealFracSobolev.fracHeatKernel s (t₁ + t₂) := by
  have hi1 := TauCeti.RealFracSobolev.integrable_fracHeatKernel (E := E) hs0 hs1 ht₁
  have hi2 := TauCeti.RealFracSobolev.integrable_fracHeatKernel (E := E) hs0 hs1 ht₂
  have hi12 := TauCeti.RealFracSobolev.integrable_fracHeatKernel (E := E) hs0 hs1 (add_pos ht₁ ht₂)
  have hF : ∀ ξ : E,
      𝓕 (fun x : E ↦ (((TauCeti.RealFracSobolev.fracHeatKernel s t₁ ⋆
          TauCeti.RealFracSobolev.fracHeatKernel s t₂) x : ℝ) : ℂ)) ξ =
        𝓕 (fun x : E ↦ (TauCeti.RealFracSobolev.fracHeatKernel s (t₁ + t₂) x : ℂ)) ξ :=
    fun ξ ↦ by
      have hconv_eq : (fun x : E ↦ (((TauCeti.RealFracSobolev.fracHeatKernel s t₁ ⋆
          TauCeti.RealFracSobolev.fracHeatKernel s t₂) x : ℝ) : ℂ)) =
          ((fun x : E ↦ (TauCeti.RealFracSobolev.fracHeatKernel s t₁ x : ℂ))
            ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            fun x : E ↦ (TauCeti.RealFracSobolev.fracHeatKernel s t₂ x : ℂ)) := by
        ext x
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
          ContinuousLinearMap.mul_apply', smul_eq_mul]
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun y ↦ Complex.ofReal_mul _ _)
      have hfmul := Real.fourier_mul_convolution_eq (Complex.ofRealCLM.integrable_comp hi1)
        (Complex.ofRealCLM.integrable_comp hi2) ξ
      dsimp only [Complex.ofRealCLM_apply] at hfmul
      rw [hconv_eq, hfmul,
        TauCeti.RealFracSobolev.fourier_fracHeatKernel hs0 hs1 ht₁ ξ,
        TauCeti.RealFracSobolev.fourier_fracHeatKernel hs0 hs1 ht₂ ξ,
        TauCeti.RealFracSobolev.fourier_fracHeatKernel hs0 hs1 (add_pos ht₁ ht₂) ξ,
        ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
  have hae := ae_eq_of_fourier_eq_single
    (hi1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2) hi12 hF
  have hbdd : BddAbove (range fun x : E ↦ ‖TauCeti.RealFracSobolev.fracHeatKernel s t₁ x‖) := by
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · refine ⟨TauCeti.RealFracSobolev.fracHeatKernel s t₁ (0 : E), ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [Subsingleton.elim x (0 : E), Real.norm_of_nonneg
        (TauCeti.RealFracSobolev.fracHeatKernel_nonneg s t₁ (0 : E))]
    · obtain ⟨C₁, _, hC₁⟩ :=
        TauCeti.RealFracSobolev.exists_fracHeatKernel_onDiag_le (E := E) hs0 hs1
      refine ⟨C₁ * t₁ ^ (-(Module.finrank ℝ E : ℝ) / (2 * s)), ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (TauCeti.RealFracSobolev.fracHeatKernel_nonneg s t₁ x)]
      exact hC₁ t₁ ht₁ x
  have hcont1 := hbdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_fracHeatKernel s t₁) hi2
  exact (hcont1.ae_eq_iff_eq volume (continuous_fracHeatKernel s (t₁ + t₂))).mp hae

/-- **Semigroup convolution property** of `anisoHeatProductKernel`:
`K_A(t₁) ⋆ K_A(t₂) = K_A(t₁ + t₂)`. -/
theorem anisoHeatProductKernel_convolution {d : ℕ} {α t₁ t₂ : ℝ} (hα : 0 < α)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (fun p : ProdEuc d ↦ anisoHeatProductKernel d α t₁ p.1 p.2) ⋆
        (fun p : ProdEuc d ↦ anisoHeatProductKernel d α t₂ p.1 p.2) =
      fun p ↦ anisoHeatProductKernel d α (t₁ + t₂) p.1 p.2 := by
  ext ⟨x, v⟩
  simp_rw [anisoHeatProductKernel_of_pos d α ht₁, anisoHeatProductKernel_of_pos d α ht₂,
    anisoHeatProductKernel_of_pos d α (add_pos ht₁ ht₂)]
  rw [convolution_prodMul, fracHeatKernel_convolution_fracHeatKernel (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith)) ht₁ ht₂,
    TauCeti.heatKernel_convolution_heatKernel ht₁ ht₂]

end ProductHeatKernel

/-! ### 3. Subordinated Anisotropic Semigroup Kernel -/

section SubordinatedKernel

/-- The subordinated anisotropic semigroup kernel `K_P(t)` for `0 < α < 2` and `0 < t`. -/
def anisoSemigroupKernel (d : ℕ) (α t : ℝ) (x v : Euc d) : ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < t then
    ∫ u : ℝ≥0, anisoHeatProductKernel d α (u : ℝ) x v ∂
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t)
  else 0

/-- Definitional formula for `anisoSemigroupKernel`. -/
theorem anisoSemigroupKernel_def (d : ℕ) (α t : ℝ) (x v : Euc d) :
    anisoSemigroupKernel d α t x v =
      if 0 < α ∧ α < 2 ∧ 0 < t then
        ∫ u : ℝ≥0, anisoHeatProductKernel d α (u : ℝ) x v ∂
          (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t)
      else 0 := by
  rfl

/-- Evaluation of `anisoSemigroupKernel` in the active regime `0 < α < 2` and `0 < t`. -/
theorem anisoSemigroupKernel_of_pos {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (x v : Euc d) :
    anisoSemigroupKernel d α t x v =
      ∫ u : ℝ≥0, anisoHeatProductKernel d α (u : ℝ) x v ∂
        (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) := by
  simp [anisoSemigroupKernel_def, hα0, hα2, ht]

/-- Outside `0 < α < 2` and `0 < t`, `anisoSemigroupKernel` vanishes identically. -/
theorem anisoSemigroupKernel_of_not_pos {d : ℕ} {α t : ℝ} (h : ¬(0 < α ∧ α < 2 ∧ 0 < t))
    (x v : Euc d) : anisoSemigroupKernel d α t x v = 0 := by
  simp [anisoSemigroupKernel_def, h]

/-- Pointwise nonnegativity of `anisoSemigroupKernel` for all `α, t, x, v`. -/
theorem anisoSemigroupKernel_nonneg (d : ℕ) (α t : ℝ) (x v : Euc d) :
    0 ≤ anisoSemigroupKernel d α t x v := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < t
  · obtain ⟨hα0, hα2, ht⟩ := h
    rw [anisoSemigroupKernel_of_pos hα0 hα2 ht]
    exact integral_nonneg fun u ↦ anisoHeatProductKernel_nonneg d α (u : ℝ) x v
  · rw [anisoSemigroupKernel_of_not_pos h]

/-- Simultaneous parity of `anisoSemigroupKernel`. -/
@[simp, grind =]
theorem anisoSemigroupKernel_neg_neg (d : ℕ) (α t : ℝ) (x v : Euc d) :
    anisoSemigroupKernel d α t (-x) (-v) = anisoSemigroupKernel d α t x v := by
  simp [anisoSemigroupKernel_def]

private lemma fracSubordinatorMeasure_map_smul {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 < t) :
    TauCeti.RealFracSobolev.fracSubordinatorMeasure s t =
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure s 1).map
        (Real.toNNReal (t ^ s⁻¹) * ·) := by
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun r : ℝ ↦ Real.exp (-r ^ s)) := by
    simpa only [one_mul, neg_mul] using
      (TauCeti.isBernsteinFunction_rpow hs0.le hs1).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
        (x := (1 : ℝ)) zero_le_one
  have hcm_t : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun r : ℝ ↦ Real.exp (-(t * r ^ s))) := by
    simpa only [neg_mul] using
      (TauCeti.isBernsteinFunction_rpow hs0.le hs1).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
        ht.le
  have hrep : TauCeti.RepresentsLaplace
      (TauCeti.bernsteinMeasure fun r : ℝ ↦ Real.exp (-(t * r ^ s)))
      (fun r : ℝ ↦ Real.exp (-((Real.toNNReal (t ^ s⁻¹) : ℝ) * r) ^ s)) :=
    (TauCeti.representsLaplace_bernsteinMeasure hcm_t).congr fun r hr ↦ by
      dsimp only
      rw [Real.mul_rpow (NNReal.coe_nonneg _) hr, Real.coe_toNNReal _ (by positivity),
        ← Real.rpow_mul ht.le, inv_mul_cancel₀ hs0.ne', Real.rpow_one]
  rw [TauCeti.RealFracSobolev.fracSubordinatorMeasure_def,
    TauCeti.RealFracSobolev.fracSubordinatorMeasure_def,
    TauCeti.subordinatorMeasure_def, TauCeti.subordinatorMeasure_def]
  simp only [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.coe_toNNReal t ht.le]
  rw [← TauCeti.bernsteinMeasure_comp_const_mul hcm (Real.toNNReal (t ^ s⁻¹))]
  exact TauCeti.eq_bernsteinMeasure _ hrep

private lemma fracHeatKernel_scaling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 0 < t) (x : E) :
    TauCeti.RealFracSobolev.fracHeatKernel s t x =
      t ^ (-(Module.finrank ℝ E : ℝ) / (2 * s)) *
        TauCeti.RealFracSobolev.fracHeatKernel s 1 (t ^ (-(1 / (2 * s))) • x) := by
  let c : ℝ := t ^ s⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hsqrt : (Real.sqrt c)⁻¹ = t ^ (-(1 / (2 * s))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]; congr 1; ring
  have hm : Measurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) := by
    simp_rw [TauCeti.heatKernel_apply]
    exact ((measurable_const.mul measurable_subtype_coe).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.div (measurable_const.mul measurable_subtype_coe)))
  rw [TauCeti.RealFracSobolev.fracHeatKernel_of_pos hs0 hs1 ht,
    TauCeti.RealFracSobolev.fracHeatKernel_of_pos hs0 hs1 one_pos,
    fracSubordinatorMeasure_map_smul hs0 hs1.le ht,
    integral_map (φ := fun u : ℝ≥0 ↦ Real.toNNReal c * u)
      (measurable_const.mul measurable_id).aemeasurable hm.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ hc.le]
  rw [TauCeti.heatKernel_mul_eq_mul_heatKernel_smul hc.le x, hsqrt]
  congr 1
  rw [← Real.rpow_natCast (t ^ (-(1 / (2 * s)))) (Module.finrank ℝ E), ← Real.rpow_mul ht.le]
  congr 1; ring

private lemma measurable_heatKernel_uncurry_nnreal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) := by
  rw [show (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) =
      fun p : ℝ≥0 × E ↦ (4 * π * (p.1 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 : ℝ))) from funext fun _ ↦ TauCeti.heatKernel_apply _ _]
  exact ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
        (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))))

private lemma measurable_fracHeatKernel_real_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      TauCeti.RealFracSobolev.fracHeatKernel s t x) := by
  by_cases hs : 0 < s ∧ s < 1
  · obtain ⟨hs0, hs1⟩ := hs
    rw [show (Function.uncurry fun (t : ℝ) (x : E) ↦
        TauCeti.RealFracSobolev.fracHeatKernel s t x) = fun p : ℝ × E ↦
          if 0 < p.1 then p.1 ^ (-(Module.finrank ℝ E : ℝ) / (2 * s)) *
            TauCeti.RealFracSobolev.fracHeatKernel s 1 (p.1 ^ (-(1 / (2 * s))) • p.2) else 0 from
      funext fun ⟨t, x⟩ ↦ by
        dsimp only [Function.uncurry_apply_pair]
        split_ifs with ht
        · exact fracHeatKernel_scaling hs0 hs1 ht x
        · exact TauCeti.RealFracSobolev.fracHeatKernel_of_not_pos (by tauto) x]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_fst.pow_const _).mul
        ((continuous_fracHeatKernel (E := E) s 1).measurable.comp
          ((measurable_fst.pow_const _).smul measurable_snd)))
      measurable_const
  · exact (show (Function.uncurry fun (t : ℝ) (x : E) ↦
        TauCeti.RealFracSobolev.fracHeatKernel s t x) = 0 from
      funext fun ⟨_, x⟩ ↦ TauCeti.RealFracSobolev.fracHeatKernel_of_not_pos (by tauto) x) ▸
      measurable_const

/-- Joint measurability of `(t, (x, v)) ↦ anisoHeatProductKernel d α t x v` on `ℝ × (E × E)`. -/
theorem measurable_anisoHeatProductKernel_uncurry (d : ℕ) (α : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
      anisoHeatProductKernel d α t p.1 p.2) := by
  simp_rw [Function.uncurry_def, anisoHeatProductKernel_def]
  have hm1 : Measurable (fun q : ℝ × ProdEuc d ↦
      TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) q.1 q.2.1) :=
    (measurable_fracHeatKernel_real_uncurry (E := Euc d) (1 / (1 + α))).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm2 : Measurable (fun q : ℝ × ProdEuc d ↦ TauCeti.heatKernel q.1 q.2.2) := by
    rw [show (fun q : ℝ × ProdEuc d ↦ TauCeti.heatKernel q.1 q.2.2) = fun q ↦
        (4 * π * q.1) ^ (-(Module.finrank ℝ (Euc d) : ℝ) / 2) *
          Real.exp (-‖q.2.2‖ ^ 2 / (4 * q.1)) from funext fun _ ↦ TauCeti.heatKernel_apply _ _]
    exact ((measurable_const.mul measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp
          (measurable_snd.comp measurable_snd)).pow_const 2).neg.div
          (measurable_const.mul measurable_fst)))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hm1.mul hm2)
    measurable_const

private lemma integrable_anisoHeatProductKernel_bound {d : ℕ} {α t : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (ht : 0 < t) :
    ∃ g : ℝ≥0 → ℝ, Integrable g (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) ∧
      (∀ᵐ u : ℝ≥0 ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t),
        ∀ x v : Euc d, anisoHeatProductKernel d α (u : ℝ) x v ≤ g u) := by
  let μ := TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t
  have hγ0 : 0 < α / 2 := half_pos hα0
  have hγ1 : α / 2 ≤ 1 := by linarith
  have hsing : ∀ᵐ u : ℝ≥0 ∂μ, u ≠ 0 :=
    compl_mem_ae_iff.mpr (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero
      hγ0 hγ1 ht)
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨fun _ ↦ 1, integrable_const _, hsing.mono fun u hu x v ↦ ?_⟩
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [anisoHeatProductKernel_of_pos 0 α hu_pos]
    have h1 : TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) (u : ℝ) x ≤ 1 := by
      have hs0 : 0 < 1 / (1 + α) := by positivity
      have hs1 : 1 / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [TauCeti.RealFracSobolev.fracHeatKernel_of_pos hs0 hs1 hu_pos]
      let ν := TauCeti.RealFracSobolev.fracSubordinatorMeasure (1 / (1 + α)) u
      have : IsProbabilityMeasure ν :=
        TauCeti.RealFracSobolev.isProbabilityMeasure_fracSubordinatorMeasure hs0 hs1.le hu_pos.le
      have hsing0 : ∀ᵐ r : ℝ≥0 ∂ν, r ≠ 0 :=
        compl_mem_ae_iff.mpr
          (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero hs0 hs1.le hu_pos)
      have hm_r : Measurable (fun r : ℝ≥0 ↦ TauCeti.heatKernel (r : ℝ) x) :=
        measurable_heatKernel_uncurry_nnreal.comp (measurable_id.prodMk measurable_const)
      have hsing' : ∀ᵐ r : ℝ≥0 ∂ν, TauCeti.heatKernel (r : ℝ) x ≤ 1 :=
        hsing0.mono fun r hr ↦ by
          simpa [finrank_euclideanSpace_fin] using
            TauCeti.heatKernel_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)) x
      refine (integral_mono_ae ((integrable_const (1 : ℝ)).mono' hm_r.aestronglyMeasurable
        (hsing0.mono fun r hr ↦ by
          have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
          rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hr_pos x).le]
          simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hr_pos x))
        (integrable_const 1) hsing').trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
    have h2 : TauCeti.heatKernel (u : ℝ) v ≤ 1 := by
      simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hu_pos v
    exact (mul_le_mul h1 h2 (TauCeti.heatKernel_pos hu_pos v).le zero_le_one).trans_eq (mul_one _)
  · have hnt : Nontrivial (Euc d) :=
      Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero hd)
    have hs0 : 0 < 1 / (1 + α) := by positivity
    have hs1 : 1 / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨C₁, _, hC₁⟩ :=
      TauCeti.RealFracSobolev.exists_fracHeatKernel_onDiag_le (E := Euc d) (s := 1 / (1 + α))
        hs0 hs1
    let a : ℝ := (d : ℝ) * (2 + α) / 2
    have ha_pos : 0 < a := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd); positivity
    refine ⟨fun u ↦ C₁ * (4 * π) ^ (-(d : ℝ) / 2) * (u : ℝ) ^ (-a), Integrable.const_mul ?_ _, ?_⟩
    · refine ⟨(measurable_subtype_coe.pow_const _).aestronglyMeasurable, ?_⟩
      change (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-a)‖ₑ ∂μ) < ⊤
      rw [show (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-a)‖ₑ ∂μ) =
          ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-a)) ∂μ from
          lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg u.coe_nonneg _),
        TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_eq hγ0 hγ1 ht ha_pos]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [hsing] with u hu x v
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      rw [anisoHeatProductKernel_of_pos d α hu_pos]
      have h1 := hC₁ (u : ℝ) hu_pos x
      have h2 := TauCeti.heatKernel_le hu_pos v
      simp only [finrank_euclideanSpace_fin] at h1 h2
      rw [show -(d : ℝ) / (2 * (1 / (1 + α))) = -((d : ℝ) * (1 + α) / 2) by field_simp] at h1
      have h2' : TauCeti.heatKernel (u : ℝ) v ≤
          (4 * π) ^ (-(d : ℝ) / 2) * (u : ℝ) ^ (-(d : ℝ) / 2) :=
        h2.trans_eq <| by rw [Real.mul_rpow (by positivity) hu_pos.le]
      calc TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) (u : ℝ) x *
            TauCeti.heatKernel (u : ℝ) v
          ≤ (C₁ * (u : ℝ) ^ (-((d : ℝ) * (1 + α) / 2))) *
              ((4 * π) ^ (-(d : ℝ) / 2) * (u : ℝ) ^ (-(d : ℝ) / 2)) :=
            mul_le_mul h1 h2' (TauCeti.heatKernel_pos hu_pos v).le (by positivity)
        _ = C₁ * (4 * π) ^ (-(d : ℝ) / 2) * (u : ℝ) ^ (-a) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hu_pos]; congr 3; dsimp [a]; ring

/-- Continuity of `(x, v) ↦ anisoSemigroupKernel d α t x v` for all `α, t`. -/
theorem continuous_anisoSemigroupKernel (d : ℕ) (α t : ℝ) :
    Continuous (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < t
  · obtain ⟨hα0, hα2, ht⟩ := h
    rw [show (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) = fun p ↦
        ∫ u : ℝ≥0, anisoHeatProductKernel d α (u : ℝ) p.1 p.2 ∂
          (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) from
      funext fun p ↦ anisoSemigroupKernel_of_pos hα0 hα2 ht p.1 p.2]
    obtain ⟨g, hg_int, hg_bound⟩ := integrable_anisoHeatProductKernel_bound (d := d) hα0 hα2 ht
    exact continuous_of_dominated
      (fun p ↦ ((measurable_anisoHeatProductKernel_uncurry d α).comp
        (measurable_subtype_coe.prodMk measurable_const)).aestronglyMeasurable)
      (fun p ↦ hg_bound.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (anisoHeatProductKernel_nonneg d α (u : ℝ) p.1 p.2)]
        exact hu p.1 p.2)
      hg_int (.of_forall fun u ↦ continuous_anisoHeatProductKernel d α (u : ℝ))
  · exact (show (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) = 0 from
      funext fun p ↦ anisoSemigroupKernel_of_not_pos h p.1 p.2) ▸ continuous_zero

private lemma isProbabilityMeasure_halfSubordinator {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) :
    IsProbabilityMeasure (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) :=
  TauCeti.RealFracSobolev.isProbabilityMeasure_fracSubordinatorMeasure (half_pos hα0)
    (by linarith) ht.le

private lemma ae_ne_zero_halfSubordinator {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    ∀ᵐ u : ℝ≥0 ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t), u ≠ 0 :=
  compl_mem_ae_iff.mpr (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero
    (half_pos hα0) (by linarith) ht)

private lemma integrable_anisoHeatProductKernel_prod {d : ℕ} {α t : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (ht : 0 < t) :
    Integrable (Function.uncurry fun (u : ℝ≥0) (p : ProdEuc d) ↦
        anisoHeatProductKernel d α (u : ℝ) p.1 p.2)
      ((TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t).prod volume) := by
  have : IsProbabilityMeasure (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) :=
    isProbabilityMeasure_halfSubordinator hα0 hα2 ht
  have hmeas : Measurable (Function.uncurry fun (u : ℝ≥0) (p : ProdEuc d) ↦
      anisoHeatProductKernel d α (u : ℝ) p.1 p.2) :=
    (measurable_anisoHeatProductKernel_uncurry d α).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖Function.uncurry (fun (u : ℝ≥0) (p : ProdEuc d) ↦
    anisoHeatProductKernel d α (u : ℝ) p.1 p.2) q‖ₑ
      ∂((TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t).prod volume)) < ⊤
  rw [lintegral_prod _ hmeas.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ᵐ u : ℝ≥0 ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t),
      ∫⁻ p : ProdEuc d, ‖anisoHeatProductKernel d α (u : ℝ) p.1 p.2‖ₑ = 1 :=
    (ae_ne_zero_halfSubordinator hα0 hα2 ht).mono fun u hu ↦ by
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      rw [show (∫⁻ p : ProdEuc d, ‖anisoHeatProductKernel d α (u : ℝ) p.1 p.2‖ₑ) =
          ∫⁻ p, ENNReal.ofReal (anisoHeatProductKernel d α (u : ℝ) p.1 p.2) from
          lintegral_congr fun p ↦ Real.eNorm_eq_ofReal (anisoHeatProductKernel_nonneg _ _ _ _ _),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_anisoHeatProductKernel hα0 hu_pos)
          (.of_forall fun p ↦ anisoHeatProductKernel_nonneg _ _ _ _ _),
        integral_anisoHeatProductKernel hα0 hu_pos, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
  exact ENNReal.one_lt_top

/-- Strict positivity of `anisoSemigroupKernel` for `0 < α < 2` and `0 < t`. -/
theorem anisoSemigroupKernel_pos {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (x v : Euc d) : 0 < anisoSemigroupKernel d α t x v := by
  let μ := TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_halfSubordinator hα0 hα2 ht
  obtain ⟨g, hg_int, hg_bound⟩ := integrable_anisoHeatProductKernel_bound (d := d) hα0 hα2 ht
  have hm_u : Measurable (fun u : ℝ≥0 ↦ anisoHeatProductKernel d α (u : ℝ) x v) :=
    (measurable_anisoHeatProductKernel_uncurry d α).comp
      (measurable_subtype_coe.prodMk (measurable_const (a := (x, v))))
  have hint : Integrable (fun u : ℝ≥0 ↦ anisoHeatProductKernel d α (u : ℝ) x v) μ :=
    hg_int.mono' hm_u.aestronglyMeasurable
      (hg_bound.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (anisoHeatProductKernel_nonneg d α (u : ℝ) x v)]; exact hu x v)
  rw [anisoSemigroupKernel_of_pos hα0 hα2 ht]
  have hnn : (0 : ℝ≥0 → ℝ) ≤ᵐ[μ] fun u ↦ anisoHeatProductKernel d α (u : ℝ) x v :=
    .of_forall fun u ↦ anisoHeatProductKernel_nonneg d α (u : ℝ) x v
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have hcompl : μ (Function.support fun u : ℝ≥0 ↦
      anisoHeatProductKernel d α (u : ℝ) x v)ᶜ = 0 :=
    measure_mono_null (fun u hu ↦ by
      by_contra hu0
      exact hu (anisoHeatProductKernel_pos hα0
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)) x v).ne')
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero (half_pos hα0)
        (by linarith) ht)
  have htot := measure_add_measure_compl (measurableSet_support hm_u) (μ := μ)
  rw [measure_univ] at htot
  change μ (Function.support fun u : ℝ≥0 ↦ anisoHeatProductKernel d α (u : ℝ) x v) +
    μ (Function.support fun u : ℝ≥0 ↦ anisoHeatProductKernel d α (u : ℝ) x v)ᶜ = 1 at htot
  rw [hcompl, add_zero] at htot
  rw [htot]; exact one_pos

/-- Integrability of `anisoSemigroupKernel d α t` on `E × E` for `0 < α < 2` and `0 < t`. -/
theorem integrable_anisoSemigroupKernel {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) :
    Integrable (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) volume :=
  (show (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) = fun p ↦
      ∫ u : ℝ≥0, Function.uncurry (fun (u : ℝ≥0) (p : ProdEuc d) ↦
        anisoHeatProductKernel d α (u : ℝ) p.1 p.2) (u, p) ∂
        (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) from
    funext fun p ↦ anisoSemigroupKernel_of_pos hα0 hα2 ht p.1 p.2) ▸
    (integrable_anisoHeatProductKernel_prod hα0 hα2 ht).integral_prod_right

/-- Unit total mass of `anisoSemigroupKernel d α t` for `0 < α < 2` and `0 < t`. -/
@[simp]
theorem integral_anisoSemigroupKernel {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) :
    ∫ p : ProdEuc d, anisoSemigroupKernel d α t p.1 p.2 = 1 := by
  have : IsProbabilityMeasure (TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t) :=
    isProbabilityMeasure_halfSubordinator hα0 hα2 ht
  simp_rw [anisoSemigroupKernel_of_pos hα0 hα2 ht]
  rw [← integral_integral_swap (integrable_anisoHeatProductKernel_prod hα0 hα2 ht)]
  have hinner : ∀ᵐ u : ℝ≥0 ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t),
      ∫ p : ProdEuc d, anisoHeatProductKernel d α (u : ℝ) p.1 p.2 = 1 :=
    (ae_ne_zero_halfSubordinator hα0 hα2 ht).mono fun u hu ↦
      integral_anisoHeatProductKernel hα0 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu))
  rw [integral_congr_ae hinner, integral_const]
  simp [measureReal_def]

/-- **Fourier transform of `anisoSemigroupKernel`** on `WithLp 2 (E × E)`:
`𝓕 K_P(t)(ξ, η) = exp (-t * anisoSymbol d α ξ η)`. -/
theorem fourier_anisoSemigroupKernel {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (anisoSemigroupKernel d α t p.fst p.snd : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      ((Real.exp (-(t * anisoSymbol d α ξ η)) : ℝ) : ℂ) := by
  let μ := TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_halfSubordinator hα0 hα2 ht
  let F : ℝ≥0 → LpProdEuc d → ℂ := fun u p ↦
    Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
      (anisoHeatProductKernel d α (u : ℝ) p.fst p.snd : ℂ)
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) :=
    integrable_fourierChar_smul_prod
      (integrable_anisoHeatProductKernel_prod (d := d) hα0 hα2 ht) ξ η
  rw [Real.fourier_eq, show (∫ p : LpProdEuc d,
        Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          (anisoSemigroupKernel d α t p.fst p.snd : ℂ)) =
      ∫ p, ∫ u : ℝ≥0, F u p ∂μ from integral_congr_ae (.of_forall fun p ↦ by
        simp only [anisoSemigroupKernel_of_pos hα0 hα2 ht]
        rw [← integral_complex_ofReal, Circle.smul_def, smul_eq_mul, ← integral_const_mul]; rfl),
    ← integral_integral_swap hF_int]
  let A : ℝ := (2 * π * ‖ξ‖) ^ (2 / (1 + α)) + (2 * π * ‖η‖) ^ 2
  have hsing : ∀ᵐ u : ℝ≥0 ∂μ, u ≠ 0 := ae_ne_zero_halfSubordinator hα0 hα2 ht
  have hinner : ∀ᵐ u : ℝ≥0 ∂μ, (∫ p, F u p) = ((Real.exp (-(A * (u : ℝ))) : ℝ) : ℂ) :=
    hsing.mono fun u hu ↦ by
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      change 𝓕 (fun p : LpProdEuc d ↦ (anisoHeatProductKernel d α (u : ℝ) p.fst p.snd : ℂ))
        (WithLp.toLp 2 (ξ, η)) = _
      rw [fourier_anisoHeatProductKernel hα0 hu_pos ξ η]
      congr 2; dsimp [A]; ring
  rw [integral_congr_ae hinner, integral_complex_ofReal, ← TauCeti.laplaceTransform_apply,
    TauCeti.RealFracSobolev.laplaceTransform_fracSubordinatorMeasure (half_pos hα0).le
      (by linarith) ht.le (add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)),
    anisoSymbol_def]

/-- **Semigroup convolution property** of `anisoSemigroupKernel`:
`K_P(t₁) ⋆ K_P(t₂) = K_P(t₁ + t₂)` pointwise everywhere. -/
theorem anisoSemigroupKernel_convolution {d : ℕ} {α t₁ t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t₁ p.1 p.2) ⋆
        (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t₂ p.1 p.2) =
      fun p ↦ anisoSemigroupKernel d α (t₁ + t₂) p.1 p.2 := by
  have hi1 := integrable_anisoSemigroupKernel (d := d) hα0 hα2 ht₁
  have hi2 := integrable_anisoSemigroupKernel (d := d) hα0 hα2 ht₂
  have hi12 := integrable_anisoSemigroupKernel (d := d) hα0 hα2 (add_pos ht₁ ht₂)
  have hae := ae_eq_of_fourier_withLp_eq
    (hi1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2) hi12 fun ξ η ↦ by
    rw [fourier_withLp_convolution_real hi1 hi2 ξ η]
    change 𝓕 (fun p : LpProdEuc d ↦ (anisoSemigroupKernel d α t₁ p.fst p.snd : ℂ))
          (WithLp.toLp 2 (ξ, η)) *
        𝓕 (fun p : LpProdEuc d ↦ (anisoSemigroupKernel d α t₂ p.fst p.snd : ℂ))
          (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun p : LpProdEuc d ↦ (anisoSemigroupKernel d α (t₁ + t₂) p.fst p.snd : ℂ))
        (WithLp.toLp 2 (ξ, η))
    rw [fourier_anisoSemigroupKernel hα0 hα2 ht₁ ξ η,
      fourier_anisoSemigroupKernel hα0 hα2 ht₂ ξ η,
      fourier_anisoSemigroupKernel hα0 hα2 (add_pos ht₁ ht₂) ξ η,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hbdd : BddAbove (range fun p : ProdEuc d ↦ ‖anisoSemigroupKernel d α t₁ p.1 p.2‖) := by
    obtain ⟨g, hg_int, hg_bound⟩ := integrable_anisoHeatProductKernel_bound (d := d) hα0 hα2 ht₁
    refine ⟨∫ u : ℝ≥0, g u ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) t₁), ?_⟩
    rintro _ ⟨⟨x, v⟩, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (anisoSemigroupKernel_nonneg _ _ _ _ _),
      anisoSemigroupKernel_of_pos hα0 hα2 ht₁]
    exact integral_mono_ae (hg_int.mono' ((measurable_anisoHeatProductKernel_uncurry d α).comp
      (measurable_subtype_coe.prodMk (measurable_const (a := (x, v))))).aestronglyMeasurable
      (hg_bound.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (anisoHeatProductKernel_nonneg _ _ _ _ _)]; exact hu x v))
      hg_int (hg_bound.mono fun u hu ↦ hu x v)
  have hcont := hbdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_anisoSemigroupKernel d α t₁) hi2
  exact (hcont.ae_eq_iff_eq volume (continuous_anisoSemigroupKernel d α (t₁ + t₂))).mp hae

/-- **Kinetic scaling** of `anisoSemigroupKernel`: for `0 < α < 2` and `0 < t`,
`K_P(t, x, v) = t^{-d - 2d/α} * K_P(1, t^{-1 - 1/α} • x, t^{-1/α} • v)`. -/
theorem anisoSemigroupKernel_scaling {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (x v : Euc d) :
    anisoSemigroupKernel d α t x v =
      t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) *
        anisoSemigroupKernel d α 1 (t ^ (-1 - 1 / α) • x) (t ^ (-1 / α) • v) := by
  have hγ0 : 0 < α / 2 := half_pos hα0
  have hγ1 : α / 2 ≤ 1 := by linarith
  have hs0 : 0 < 1 / (1 + α) := by positivity
  have hs1 : 1 / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let c : ℝ := t ^ (α / 2)⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hm : Measurable (fun u : ℝ≥0 ↦ anisoHeatProductKernel d α (u : ℝ) x v) :=
    (measurable_anisoHeatProductKernel_uncurry d α).comp
      (measurable_subtype_coe.prodMk (measurable_const (a := (x, v))))
  have hsing : ∀ᵐ u : ℝ≥0 ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure (α / 2) 1), u ≠ 0 :=
    compl_mem_ae_iff.mpr
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero hγ0 hγ1 one_pos)
  rw [anisoSemigroupKernel_of_pos hα0 hα2 ht, anisoSemigroupKernel_of_pos hα0 hα2 one_pos,
    fracSubordinatorMeasure_map_smul hγ0 hγ1 ht,
    integral_map (φ := fun u : ℝ≥0 ↦ Real.toNNReal c * u)
      (measurable_const.mul measurable_id).aemeasurable hm.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (hsing.mono fun u hu ↦ ?_)
  have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  have hcu_pos : 0 < c * (u : ℝ) := mul_pos hc hu_pos
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ hc.le]
  rw [anisoHeatProductKernel_of_pos d α hcu_pos, anisoHeatProductKernel_of_pos d α hu_pos,
    fracHeatKernel_scaling hs0 hs1 hcu_pos x, fracHeatKernel_scaling hs0 hs1 hu_pos,
    TauCeti.heatKernel_mul_eq_mul_heatKernel_smul hc.le v, finrank_euclideanSpace_fin]
  have hc_pow : c = t ^ (2 / α) := by dsimp [c]; congr 1; ring
  have hsqrt : (Real.sqrt c)⁻¹ = t ^ (-1 / α) := by
    rw [hc_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]; congr 1; ring
  rw [hsqrt, show (c * (u : ℝ)) ^ (-(1 / (2 * (1 / (1 + α))))) =
      t ^ (-1 - 1 / α) * (u : ℝ) ^ (-(1 / (2 * (1 / (1 + α))))) by
      rw [Real.mul_rpow hc.le hu_pos.le, hc_pow, ← Real.rpow_mul ht.le]
      congr 2; field_simp; ring,
    show (c * (u : ℝ)) ^ (-(d : ℝ) / (2 * (1 / (1 + α)))) =
      t ^ (-(d : ℝ) - (d : ℝ) / α) * (u : ℝ) ^ (-(d : ℝ) / (2 * (1 / (1 + α)))) by
      rw [Real.mul_rpow hc.le hu_pos.le, hc_pow, ← Real.rpow_mul ht.le]
      congr 2; field_simp; ring,
    show (t ^ (-1 / α)) ^ d = t ^ (-(d : ℝ) / α) by
      rw [← Real.rpow_natCast (t ^ (-1 / α)) d, ← Real.rpow_mul ht.le]; congr 1; ring,
    smul_smul, show t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) =
      t ^ (-(d : ℝ) - (d : ℝ) / α) * t ^ (-(d : ℝ) / α) by
      rw [← Real.rpow_add ht]; congr 1; ring]
  ring_nf

/-- Two-time kinetic scaling of `anisoSemigroupKernel`: for `0 < α < 2`, `0 < r`, `0 < t`,
`K_P(r * t, x, v) = r^{-d - 2d/α} * K_P(t, r^{-1 - 1/α} • x, r^{-1/α} • v)`. -/
theorem anisoSemigroupKernel_mul_scaling {d : ℕ} {α r t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hr : 0 < r) (ht : 0 < t) (x v : Euc d) :
    anisoSemigroupKernel d α (r * t) x v =
      r ^ (-(d : ℝ) - 2 * (d : ℝ) / α) *
        anisoSemigroupKernel d α t (r ^ (-1 - 1 / α) • x) (r ^ (-1 / α) • v) := by
  have h0 : r ^ (-(d : ℝ) - 2 * (d : ℝ) / α) * t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) =
      (r * t) ^ (-(d : ℝ) - 2 * (d : ℝ) / α) := (Real.mul_rpow hr.le ht.le).symm
  have h1 : t ^ (-1 - 1 / α) * r ^ (-1 - 1 / α) = (r * t) ^ (-1 - 1 / α) := by
    rw [mul_comm, Real.mul_rpow hr.le ht.le]
  have h2 : t ^ (-1 / α) * r ^ (-1 / α) = (r * t) ^ (-1 / α) := by
    rw [mul_comm, Real.mul_rpow hr.le ht.le]
  rw [anisoSemigroupKernel_scaling hα0 hα2 (mul_pos hr ht) x v,
    anisoSemigroupKernel_scaling hα0 hα2 ht (r ^ (-1 - 1 / α) • x) (r ^ (-1 / α) • v),
    smul_smul, smul_smul, ← mul_assoc, h0, h1, h2]

/-- Joint measurability of `(t, (x, v)) ↦ anisoSemigroupKernel d α t x v` on `ℝ × (E × E)`. -/
theorem measurable_anisoSemigroupKernel_uncurry (d : ℕ) (α : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
      anisoSemigroupKernel d α t p.1 p.2) := by
  by_cases hα : 0 < α ∧ α < 2
  · obtain ⟨hα0, hα2⟩ := hα
    rw [show (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
        anisoSemigroupKernel d α t p.1 p.2) = fun q : ℝ × ProdEuc d ↦
          if 0 < q.1 then q.1 ^ (-(d : ℝ) - 2 * (d : ℝ) / α) *
            anisoSemigroupKernel d α 1 (q.1 ^ (-1 - 1 / α) • q.2.1) (q.1 ^ (-1 / α) • q.2.2)
          else 0 from funext fun ⟨t, ⟨x, v⟩⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair]
      split_ifs with ht
      · exact anisoSemigroupKernel_scaling hα0 hα2 ht x v
      · exact anisoSemigroupKernel_of_not_pos (by tauto) x v]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_fst.pow_const _).mul ((continuous_anisoSemigroupKernel d α 1).measurable.comp
        (((measurable_fst.pow_const _).smul (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_fst.pow_const _).smul (measurable_snd.comp measurable_snd)))))
      measurable_const
  · exact (show (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
        anisoSemigroupKernel d α t p.1 p.2) = 0 from
      funext fun ⟨_, p⟩ ↦ anisoSemigroupKernel_of_not_pos (by tauto) p.1 p.2) ▸ measurable_const

end SubordinatedKernel

/-! ### 4. Semigroup Action -/

section SemigroupAction

/-- The anisotropic fractional kinetic semigroup action `(e^{-tP} f)(x, v)` on `E × E`. -/
def anisoSemigroupOp (d : ℕ) (α t : ℝ) (f : ProdEuc d → ℝ) : ProdEuc d → ℝ :=
  fun q ↦ if 0 < t then
    ∫ p : ProdEuc d, anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2)
  else f q

/-- Definitional formula for `anisoSemigroupOp`. -/
theorem anisoSemigroupOp_def (d : ℕ) (α t : ℝ) (f : ProdEuc d → ℝ) (q : ProdEuc d) :
    anisoSemigroupOp d α t f q =
      if 0 < t then
        ∫ p : ProdEuc d, anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2)
      else f q := by
  rfl

/-- Evaluation of `anisoSemigroupOp` for `0 < t`. -/
theorem anisoSemigroupOp_of_pos (d : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) (f : ProdEuc d → ℝ)
    (q : ProdEuc d) :
    anisoSemigroupOp d α t f q =
      ∫ p : ProdEuc d, anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2) := by
  rw [anisoSemigroupOp_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `anisoSemigroupOp` for `t ≤ 0`. -/
theorem anisoSemigroupOp_of_not_pos (d : ℕ) (α : ℝ) {t : ℝ} (ht : ¬ 0 < t)
    (f : ProdEuc d → ℝ) (q : ProdEuc d) : anisoSemigroupOp d α t f q = f q := by
  rw [anisoSemigroupOp_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- At `t = 0`, `anisoSemigroupOp` is the identity operator. -/
@[simp, grind =]
theorem anisoSemigroupOp_zero (d : ℕ) (α : ℝ) (f : ProdEuc d → ℝ) :
    anisoSemigroupOp d α 0 f = f := by
  ext q; exact anisoSemigroupOp_of_not_pos d α (lt_irrefl 0) f q

/-- Identification of `anisoSemigroupOp` for `0 < t` with convolution. -/
theorem anisoSemigroupOp_eq_convolution (d : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t)
    (f : ProdEuc d → ℝ) :
    anisoSemigroupOp d α t f =
      (fun p : ProdEuc d ↦ anisoSemigroupKernel d α t p.1 p.2) ⋆ f := by
  ext ⟨x, v⟩; rw [anisoSemigroupOp_of_pos d α ht, convolution_def]; rfl

/-- `L^∞` contraction bound for `anisoSemigroupOp` at positive time under an a.e. bound. -/
theorem abs_anisoSemigroupOp_le_of_pos {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) {f : ProdEuc d → ℝ} (hf_meas : AEStronglyMeasurable f volume) {M : ℝ}
    (hfM : ∀ᵐ p : ProdEuc d ∂volume, |f p| ≤ M) (q : ProdEuc d) :
    |anisoSemigroupOp d α t f q| ≤ M := by
  rw [anisoSemigroupOp_of_pos d α ht]
  have hK_int := integrable_anisoSemigroupKernel (d := d) hα0 hα2 ht
  have hqmp := (Measure.measurePreserving_sub_left
    (volume : Measure (ProdEuc d)) q).quasiMeasurePreserving
  have hM_nn : 0 ≤ M := by
    rcases (hfM.and (.of_forall fun p ↦ abs_nonneg (f p))).exists with ⟨p, hp1, hp2⟩
    exact hp2.trans hp1
  have hfq := hqmp.ae hfM
  have hint : Integrable (fun p : ProdEuc d ↦
      anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2)) volume := by
    refine (hK_int.const_mul M).mono'
      (hK_int.aestronglyMeasurable.mul (hf_meas.comp_quasiMeasurePreserving hqmp)) ?_
    filter_upwards [hfq] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (anisoSemigroupKernel_nonneg _ _ _ _ _),
      mul_comm M]
    exact mul_le_mul_of_nonneg_left hp (anisoSemigroupKernel_nonneg _ _ _ _ _)
  rw [← Real.norm_eq_abs]
  calc ‖∫ p : ProdEuc d, anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2)‖
      ≤ ∫ p : ProdEuc d, ‖anisoSemigroupKernel d α t p.1 p.2 * f (q.1 - p.1, q.2 - p.2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ProdEuc d, M * anisoSemigroupKernel d α t p.1 p.2 := by
        refine integral_mono_ae hint.norm (hK_int.const_mul M) ?_
        filter_upwards [hfq] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (anisoSemigroupKernel_nonneg _ _ _ _ _),
          mul_comm M]
        exact mul_le_mul_of_nonneg_left hp (anisoSemigroupKernel_nonneg _ _ _ _ _)
    _ = M := by rw [integral_const_mul, integral_anisoSemigroupKernel hα0 hα2 ht, mul_one]

/-- `L^∞` contraction bound for `anisoSemigroupOp` on bounded measurable functions (`0 ≤ t`). -/
theorem abs_anisoSemigroupOp_le {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 ≤ t)
    {f : ProdEuc d → ℝ} (hf_meas : AEStronglyMeasurable f volume) {M : ℝ}
    (hfM : ∀ p : ProdEuc d, |f p| ≤ M) (q : ProdEuc d) :
    |anisoSemigroupOp d α t f q| ≤ M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hfM q
  · exact abs_anisoSemigroupOp_le_of_pos hα0 hα2 ht_pos hf_meas (.of_forall hfM) q

private lemma convolution_assoc_of_integrable_bdd {d : ℕ} {g₁ g₂ f : ProdEuc d → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hfM : ∀ᵐ p : ProdEuc d ∂volume, |f p| ≤ M) :
    (g₁ ⋆ g₂) ⋆ f = g₁ ⋆ (g₂ ⋆ f) := by
  ext q
  have hconv_norm := hg₁.norm.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg₂.norm
  have hF_int : Integrable (Function.uncurry fun z y : ProdEuc d ↦
      g₁ y * g₂ (z - y) * f (q - z)) (volume.prod volume) := by
    refine (hconv_norm.const_mul M).mono'
      ((hg₁.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
        hg₂.aestronglyMeasurable).mul
        ((hf_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving).comp_fst)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.ae hfM)]
      with ⟨z, y⟩ hp
    dsimp only [Function.uncurry_apply_pair, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hp ⊢
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∫ z : ProdEuc d, (∫ y : ProdEuc d, g₁ y * g₂ (z - y)) * f (q - z)
      = ∫ z : ProdEuc d, ∫ y : ProdEuc d, g₁ y * g₂ (z - y) * f (q - z) :=
          integral_congr_ae (.of_forall fun z ↦ (integral_mul_const _ _).symm)
    _ = ∫ y : ProdEuc d, ∫ z : ProdEuc d, g₁ y * g₂ (z - y) * f (q - z) :=
          integral_integral_swap hF_int
    _ = ∫ y : ProdEuc d, g₁ y * ∫ z : ProdEuc d, g₂ (z - y) * f (q - z) :=
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring))
    _ = ∫ y : ProdEuc d, g₁ y * ∫ w : ProdEuc d, g₂ w * f (q - y - w) :=
          integral_congr_ae (.of_forall fun y ↦ congrArg (g₁ y * ·) <| by
            rw [← integral_add_right_eq_self (fun z : ProdEuc d ↦ g₂ (z - y) * f (q - z)) y]
            exact integral_congr_ae (.of_forall fun w ↦ by
              dsimp only
              rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap]))

/-- **Semigroup composition** for `anisoSemigroupOp` on bounded measurable functions. -/
theorem anisoSemigroupOp_add {d : ℕ} {α t₁ t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {f : ProdEuc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ M : ℝ, ∀ p : ProdEuc d, |f p| ≤ M) :
    anisoSemigroupOp d α t₁ (anisoSemigroupOp d α t₂ f) = anisoSemigroupOp d α (t₁ + t₂) f := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simp [anisoSemigroupOp_zero]
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · simp [anisoSemigroupOp_zero]
  obtain ⟨M, hfM⟩ := hf_bdd
  rw [anisoSemigroupOp_eq_convolution d α ht₁_pos, anisoSemigroupOp_eq_convolution d α ht₂_pos,
    anisoSemigroupOp_eq_convolution d α (add_pos ht₁_pos ht₂_pos),
    ← convolution_assoc_of_integrable_bdd (integrable_anisoSemigroupKernel hα0 hα2 ht₁_pos)
      (integrable_anisoSemigroupKernel hα0 hα2 ht₂_pos) hf_meas (.of_forall hfM),
    anisoSemigroupKernel_convolution hα0 hα2 ht₁_pos ht₂_pos]

/-- **Kinetic rescaling invariance** of `anisoSemigroupOp`:
`e^{-(r t) P} f (r^{1+1/α} x, r^{1/α} v) = e^{-t P} (f(r^{1+1/α} ·, r^{1/α} ·))(x, v)`. -/
theorem anisoSemigroupOp_scaling {d : ℕ} {α r t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hr : 0 < r) (ht : 0 ≤ t) (f : ProdEuc d → ℝ) (x v : Euc d) :
    anisoSemigroupOp d α (r * t) f (r ^ (1 + 1 / α) • x, r ^ (1 / α) • v) =
      anisoSemigroupOp d α t
        (fun p : ProdEuc d ↦ f (r ^ (1 + 1 / α) • p.1, r ^ (1 / α) • p.2)) (x, v) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [anisoSemigroupOp_of_pos d α (mul_pos hr ht_pos), anisoSemigroupOp_of_pos d α ht_pos]
  let c₁ : ℝ := r ^ (1 + 1 / α)
  let c₂ : ℝ := r ^ (1 / α)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hr _
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos hr _
  have hc₁_inv : c₁⁻¹ = r ^ (-1 - 1 / α) := by rw [← Real.rpow_neg hr.le]; congr 1; ring
  have hc₂_inv : c₂⁻¹ = r ^ (-1 / α) := by rw [← Real.rpow_neg hr.le]; congr 1; ring
  let F : ProdEuc d → ℝ := fun p ↦
    anisoSemigroupKernel d α (r * t) p.1 p.2 * f (c₁ • x - p.1, c₂ • v - p.2)
  have hcov := integral_comp_smul_prod hc₁ hc₂ F
  have hscale : ∀ q : ProdEuc d, F (c₁ • q.1, c₂ • q.2) = r ^ (-(d : ℝ) - 2 * (d : ℝ) / α) *
      (anisoSemigroupKernel d α t q.1 q.2 * f (c₁ • (x - q.1), c₂ • (v - q.2))) := fun q ↦ by
    dsimp [F]
    rw [anisoSemigroupKernel_mul_scaling hα0 hα2 hr ht_pos (c₁ • q.1) (c₂ • q.2),
      ← hc₁_inv, ← hc₂_inv, smul_smul, inv_mul_cancel₀ hc₁.ne', one_smul,
      smul_smul, inv_mul_cancel₀ hc₂.ne', one_smul, smul_sub, smul_sub, mul_assoc]
  have hconst : (c₁ ^ d * c₂ ^ d) * r ^ (-(d : ℝ) - 2 * (d : ℝ) / α) = 1 := by
    dsimp [c₁, c₂]
    rw [← Real.rpow_natCast (r ^ (1 + 1 / α)) d, ← Real.rpow_natCast (r ^ (1 / α)) d,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show (1 + 1 / α) * d + (1 / α) * d + (-(d : ℝ) - 2 * (d : ℝ) / α) = 0 by ring,
      Real.rpow_zero]
  change (∫ p, F p) = _
  rw [eq_inv_mul_iff_mul_eq₀ (mul_pos (pow_pos hc₁ d) (pow_pos hc₂ d)).ne'] at hcov
  rw [← hcov]
  simp_rw [hscale, integral_const_mul, ← mul_assoc, hconst, one_mul]
  rfl

end SemigroupAction

/-! ### 5. Unit-Parameter Resolvent and Product Bessel Kernels -/

section ResolventAndBesselProduct

/-- The anisotropic kinetic resolvent kernel `R₁(x, v) = ∫₀^∞ e^{-t} K_P(t, x, v) dt`. -/
def anisoResolventKernel (d : ℕ) (α : ℝ) (p : ProdEuc d) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2

/-- Definitional formula for `anisoResolventKernel`. -/
theorem anisoResolventKernel_def (d : ℕ) (α : ℝ) (p : ProdEuc d) :
    anisoResolventKernel d α p =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2 := by
  rfl

/-- Pointwise nonnegativity of `anisoResolventKernel`. -/
theorem anisoResolventKernel_nonneg (d : ℕ) (α : ℝ) (p : ProdEuc d) :
    0 ≤ anisoResolventKernel d α p := by
  rw [anisoResolventKernel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_nonneg _) (anisoSemigroupKernel_nonneg d α t p.1 p.2)

/-- Evenness of `anisoResolventKernel`. -/
@[simp, grind =]
theorem anisoResolventKernel_neg (d : ℕ) (α : ℝ) (p : ProdEuc d) :
    anisoResolventKernel d α (-p) = anisoResolventKernel d α p := by
  simp [anisoResolventKernel_def]

private lemma integrable_resolvent_prod {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Integrable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
        Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
      Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2) :=
    (Real.continuous_exp.measurable.comp measurable_fst.neg).mul
      (measurable_anisoSemigroupKernel_uncurry d α)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖Function.uncurry (fun (t : ℝ) (p : ProdEuc d) ↦
    Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2) q‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ p : ProdEuc d, ‖Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2‖ₑ =
        ENNReal.ofReal (Real.exp (-t)) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    rw [show (∫⁻ p : ProdEuc d, ‖Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2‖ₑ) =
        ∫⁻ p : ProdEuc d, ENNReal.ofReal (Real.exp (-t)) *
          ENNReal.ofReal (anisoSemigroupKernel d α t p.1 p.2) from lintegral_congr fun p ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _)
              (anisoSemigroupKernel_nonneg _ _ _ _ _)), ENNReal.ofReal_mul (Real.exp_nonneg _)],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_anisoSemigroupKernel hα0 hα2 ht_pos)
        (.of_forall fun p ↦ anisoSemigroupKernel_nonneg _ _ _ _ _),
      integral_anisoSemigroupKernel hα0 hα2 ht_pos, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `anisoResolventKernel d α` on `E × E` for `0 < α < 2`. -/
theorem integrable_anisoResolventKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Integrable (anisoResolventKernel d α) volume :=
  (show anisoResolventKernel d α = fun p ↦ ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2 from
    funext (anisoResolventKernel_def d α)) ▸
    (integrable_resolvent_prod hα0 hα2).integral_prod_right

/-- Unit total mass of `anisoResolventKernel d α` for `0 < α < 2`. -/
@[simp]
theorem integral_anisoResolventKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ p : ProdEuc d, anisoResolventKernel d α p = 1 := by
  simp_rw [anisoResolventKernel_def]
  rw [← integral_integral_swap (integrable_resolvent_prod hα0 hα2),
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [integral_const_mul, integral_anisoSemigroupKernel hα0 hα2 ht, mul_one]]
  simpa using integral_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0

/-- **Fourier transform of `anisoResolventKernel`**:
`𝓕 R₁ (ξ, η) = (1 + anisoSymbol d α ξ η)⁻¹`. -/
theorem fourier_anisoResolventKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (anisoResolventKernel d α (WithLp.ofLp p) : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      (((1 + anisoSymbol d α ξ η)⁻¹ : ℝ) : ℂ) := by
  let F : ℝ → LpProdEuc d → ℂ := fun t p ↦
    Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
      ((Real.exp (-t) * anisoSemigroupKernel d α t p.fst p.snd : ℝ) : ℂ)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_fourierChar_smul_prod (integrable_resolvent_prod (d := d) hα0 hα2) ξ η
  rw [Real.fourier_eq, show (∫ p : LpProdEuc d,
        Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          (anisoResolventKernel d α (WithLp.ofLp p) : ℂ)) =
      ∫ p, ∫ t in Ioi (0 : ℝ), F t p from integral_congr_ae (.of_forall fun p ↦ by
        simp only [anisoResolventKernel_def]
        rw [← integral_complex_ofReal, Circle.smul_def, smul_eq_mul, ← integral_const_mul]; rfl),
    ← integral_integral_swap hF_int]
  let A : ℝ := 1 + anisoSymbol d α ξ η
  have hA_pos : 0 < A := by linarith [anisoSymbol_nonneg d α ξ η]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫ p, F t p) = ((Real.exp (-A * t) : ℝ) : ℂ) := fun t ht ↦ by
    have hfac : ∀ p : LpProdEuc d, F t p = (Real.exp (-t) : ℂ) *
        (Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          (anisoSemigroupKernel d α t p.fst p.snd : ℂ)) := fun p ↦ by
      simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hfac, integral_const_mul, ← Real.fourier_eq,
      fourier_anisoSemigroupKernel hα0 hα2 ht ξ η, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; dsimp [A]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]
  congr 1
  have hexp := integral_exp_mul_Ioi (neg_lt_zero.mpr hA_pos) 0
  simpa [mul_zero, Real.exp_zero, neg_neg, div_eq_inv_mul] using hexp

/-- Product Bessel potential kernel `besselProductKernel d s (x, v) = G_s(x) * G_s(v)`. -/
def besselProductKernel (d : ℕ) (s : ℝ) (p : ProdEuc d) : ℝ :=
  TauCeti.besselKernel s p.1 * TauCeti.besselKernel s p.2

/-- Definitional formula for `besselProductKernel`. -/
theorem besselProductKernel_def (d : ℕ) (s : ℝ) (p : ProdEuc d) :
    besselProductKernel d s p = TauCeti.besselKernel s p.1 * TauCeti.besselKernel s p.2 := by
  rfl

/-- Pointwise nonnegativity of `besselProductKernel` for `0 < s`. -/
theorem besselProductKernel_nonneg (d : ℕ) {s : ℝ} (hs : 0 < s) (p : ProdEuc d) :
    0 ≤ besselProductKernel d s p := by
  rw [besselProductKernel_def]
  exact mul_nonneg (TauCeti.besselKernel_nonneg hs p.1) (TauCeti.besselKernel_nonneg hs p.2)

/-- Evenness of `besselProductKernel`. -/
@[simp, grind =]
theorem besselProductKernel_neg (d : ℕ) (s : ℝ) (p : ProdEuc d) :
    besselProductKernel d s (-p) = besselProductKernel d s p := by
  simp [besselProductKernel_def]

/-- Integrability of `besselProductKernel d s` on `E × E` for `0 < s`. -/
theorem integrable_besselProductKernel {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (besselProductKernel d s) volume := by
  rw [show besselProductKernel d s = fun p ↦ TauCeti.besselKernel s p.1 *
      TauCeti.besselKernel s p.2 from funext (besselProductKernel_def d s), Measure.volume_eq_prod]
  exact (TauCeti.integrable_besselKernel hs).mul_prod (TauCeti.integrable_besselKernel hs)

/-- Unit total mass of `besselProductKernel d s` for `0 < s`. -/
@[simp]
theorem integral_besselProductKernel {d : ℕ} {s : ℝ} (hs : 0 < s) :
    ∫ p : ProdEuc d, besselProductKernel d s p = 1 := by
  simp_rw [besselProductKernel_def]
  rw [Measure.volume_eq_prod, integral_prod_mul, TauCeti.integral_besselKernel hs, mul_one]

/-- **Fourier transform of `besselProductKernel`**:
`𝓕 (besselProductKernel d s) (ξ, η) = (1 + ‖ξ‖²)^{-s/2} * (1 + ‖η‖²)^{-s/2}`. -/
theorem fourier_besselProductKernel {d : ℕ} {s : ℝ} (hs : 0 < s) (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (besselProductKernel d s (WithLp.ofLp p) : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
  simp_rw [besselProductKernel_def]
  rw [fourier_withLp_prodMul ξ η, TauCeti.fourier_besselKernel hs ξ,
    TauCeti.fourier_besselKernel hs η, ← Complex.ofReal_mul]

/-- Convolution semigroup property of `besselProductKernel` in `L¹(E × E)`. -/
theorem besselProductKernel_convolution_besselProductKernel {d : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) :
    besselProductKernel d s₁ ⋆ besselProductKernel d s₂ =ᵐ[volume]
      besselProductKernel d (s₁ + s₂) := by
  have hi1 := integrable_besselProductKernel (d := d) hs₁
  have hi2 := integrable_besselProductKernel (d := d) hs₂
  refine ae_eq_of_fourier_withLp_eq
    (hi1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2)
    (integrable_besselProductKernel (d := d) (add_pos hs₁ hs₂)) fun ξ η ↦ ?_
  rw [fourier_withLp_convolution_real hi1 hi2 ξ η,
    fourier_besselProductKernel hs₁ ξ η, fourier_besselProductKernel hs₂ ξ η,
    fourier_besselProductKernel (add_pos hs₁ hs₂) ξ η, ← Complex.ofReal_mul]
  congr 1
  have hξ : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hη : 0 < 1 + ‖η‖ ^ 2 := by positivity
  rw [mul_mul_mul_comm, ← Real.rpow_add hξ, ← Real.rpow_add hη]
  congr 2 <;> ring

end ResolventAndBesselProduct

end FractionalKineticKernel
