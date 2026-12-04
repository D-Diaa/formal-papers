module

public import PaperLib.Analysis.Fourier.WeylTransform.PhaseSpace

import PaperLib.Analysis.Fourier.WeylTransform.Kernel
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Cross-Wigner Distribution and Unitary Weyl Transform on $L^2(\mathbb{R}^d)$

Constructs the unitary Weyl transform
`weylTransform : L2Phase d ≃ₗᵢ[ℂ] TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)` and its inverse
`weylSymbol` from the unitary factorization in `PaperLib.Analysis.Fourier.WeylTransform.Kernel`:
`hsToProdKernel`, `halfShearLp`, `partialFourierSndLp`, and `phaseSplitLp`.

Establishes Moyal's identity (`inner_weylTransform`), the weak defining relation against
`crossWignerLp` (`inner_weylTransform_apply`), the almost-everywhere pointwise integral formula
(`coeFn_crossWignerLp`), and translation equivariance (`weylTransform_phaseTranslate`,
`weylSymbol_opTranslate`).

## Main declarations

- Pointwise cross-Wigner distribution (`PaperLib.WeylTransform`): `crossWignerFun`,
  `crossWignerFun_def`, `crossWignerFun_congr_ae`.
- Weyl transform & cross-Wigner distribution (`PaperLib.WeylTransform`): `weylTransform`,
  `weylSymbol`, `weylTransform_weylSymbol`, `weylSymbol_weylTransform`, `crossWignerLp`,
  `crossWignerLp_def`, `weylTransform_crossWignerLp`, `inner_weylTransform`, `norm_weylTransform`,
  `inner_weylTransform_apply`, `coeFn_crossWignerLp`.
- Translation equivariance (`PaperLib.WeylTransform`): `weylSymbol_opTranslate`,
  `weylTransform_phaseTranslate`.

## References

- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton Univ. Press, 1989.
  DOI: 10.1515/9781400882427.
- J. C. T. Pool, *Mathematical Aspects of the Weyl Correspondence*, J. Math. Phys. 7 (1966), 66–76.
  DOI: 10.1063/1.1704817.
- A. Grossmann, G. Loupias, and E. M. Stein, *An algebra of pseudo-differential operators and
  quantum mechanics in phase space*, Ann. Inst. Fourier 18 (1968), 343–368.
  DOI: 10.5802/aif.305.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

namespace PaperLib.WeylTransform

section WeylTransformSection

/-- Pointwise cross-Wigner distribution `W(ψ, φ)(x, ω) = ∫ ψ(x + t/2) conj(φ(x - t/2))
exp(-2πi ⟪ω, t⟫) dt`. -/
def crossWignerFun {d : ℕ} (ψ φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t : EuclideanSpace ℝ (Fin d),
    ψ (x + (1 / 2 : ℝ) • t) * star (φ (x - (1 / 2 : ℝ) • t)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))

/-- Definitional unfolding of `crossWignerFun`. -/
theorem crossWignerFun_def {d : ℕ} (ψ φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    crossWignerFun ψ φ x ω =
      ∫ t : EuclideanSpace ℝ (Fin d),
        ψ (x + (1 / 2 : ℝ) • t) * star (φ (x - (1 / 2 : ℝ) • t)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by rfl

private lemma measurePreserving_sub_left_vol {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ x - t) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x).comp
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
  simpa only [Function.comp_def, ← sub_eq_add_neg] using h

private lemma quasiMeasurePreserving_add_half_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ x + (1 / 2 : ℝ) • t)
      volume volume :=
  ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
    x).quasiMeasurePreserving).comp
    (Measure.quasiMeasurePreserving_smul volume (by norm_num : (1 / 2 : ℝ) ≠ 0))

private lemma quasiMeasurePreserving_sub_half_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ x - (1 / 2 : ℝ) • t)
      volume volume :=
  (measurePreserving_sub_left_vol x).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume (by norm_num : (1 / 2 : ℝ) ≠ 0))

/-- Almost-everywhere equal functions have identical pointwise cross-Wigner distributions. -/
theorem crossWignerFun_congr_ae {d : ℕ} {ψ₁ ψ₂ φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : ψ₁ =ᵐ[volume] ψ₂) (hφ : φ₁ =ᵐ[volume] φ₂) (x ω : EuclideanSpace ℝ (Fin d)) :
    crossWignerFun ψ₁ φ₁ x ω = crossWignerFun ψ₂ φ₂ x ω := by
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_add_half_smul x).ae_eq_comp hψ,
    (quasiMeasurePreserving_sub_half_smul x).ae_eq_comp hφ] with t ht1 ht2
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ht1 (congrArg star ht2)) rfl

private def weylSymbolAux (d : ℕ) :
    TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) ≃ₗᵢ[ℂ] L2Phase d :=
  hsToProdKernel.trans (halfShearLp.trans (partialFourierSndLp.trans phaseSplitLp.symm))

/-- The **unitary Weyl transform** `L²(ℝ^{d + d}, ℂ) ≃ₗᵢ[ℂ] HilbertSchmidtOp ℂ L²(ℝ^d, ℂ)
L²(ℝ^d, ℂ)`. -/
def weylTransform {d : ℕ} :
    L2Phase d ≃ₗᵢ[ℂ] TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) :=
  (weylSymbolAux d).symm

/-- The **Weyl symbol** inverse equivalence `HilbertSchmidtOp ℂ L²(ℝ^d, ℂ) L²(ℝ^d, ℂ)
≃ₗᵢ[ℂ] L²(ℝ^{d + d}, ℂ)`. -/
def weylSymbol {d : ℕ} :
    TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) ≃ₗᵢ[ℂ] L2Phase d :=
  weylTransform.symm

private lemma weylTransform_symm_eq (d : ℕ)
    (S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    weylTransform.symm S =
      phaseSplitLp.symm (partialFourierSndLp (halfShearLp (hsToProdKernel S))) := rfl

/-- Left inverse identity `weylTransform (weylSymbol S) = S`. -/
@[simp] theorem weylTransform_weylSymbol {d : ℕ}
    (S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    weylTransform (weylSymbol S) = S :=
  weylTransform.apply_symm_apply S

/-- Right inverse identity `weylSymbol (weylTransform f) = f`. -/
@[simp] theorem weylSymbol_weylTransform {d : ℕ} (f : L2Phase d) :
    weylSymbol (weylTransform f) = f :=
  weylTransform.symm_apply_apply f

/-- Cross-Wigner distribution `W(ψ, φ) ∈ L²(ℝ^{d + d}, ℂ)` defined as the Weyl symbol of the
rank-one operator `rankOne φ ψ`. -/
def crossWignerLp {d : ℕ} (ψ φ : L2d d) : L2Phase d :=
  weylTransform.symm (TauCeti.HilbertSchmidtOp.rankOne φ ψ)

/-- Definitional unfolding of `crossWignerLp`. -/
theorem crossWignerLp_def {d : ℕ} (ψ φ : L2d d) :
    crossWignerLp ψ φ = weylTransform.symm (TauCeti.HilbertSchmidtOp.rankOne φ ψ) := by rfl

/-- Weyl transform of `crossWignerLp ψ φ` is the rank-one operator `rankOne φ ψ`. -/
@[simp] theorem weylTransform_crossWignerLp {d : ℕ} (ψ φ : L2d d) :
    weylTransform (crossWignerLp ψ φ) = TauCeti.HilbertSchmidtOp.rankOne φ ψ :=
  weylTransform.apply_symm_apply _

/-- **Moyal / Plancherel identity** for the Weyl transform: `⟪W_f, W_g⟫_{HS} = ⟪f, g⟫_{L²}`. -/
theorem inner_weylTransform {d : ℕ} (f g : L2Phase d) :
    ⟪weylTransform f, weylTransform g⟫_ℂ = ⟪f, g⟫_ℂ :=
  weylTransform.inner_map_map f g

/-- Norm preservation of the Weyl transform: `‖W_f‖_{HS} = ‖f‖_{L²}`. -/
theorem norm_weylTransform {d : ℕ} (f : L2Phase d) : ‖weylTransform f‖ = ‖f‖ :=
  weylTransform.norm_map f

private lemma eq_of_eq_on_rankOne_span {d : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {F G : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) → Y} (hF : Continuous F) (hG : Continuous G)
    (hspan : ∀ A ∈ Submodule.span ℂ
      {T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) |
        ∃ φ ψ, T = TauCeti.HilbertSchmidtOp.rankOne φ ψ}, F A = G A)
    (S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) : F S = G S := by
  have hsub : closure (Submodule.span ℂ
      {T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) |
        ∃ φ ψ, T = TauCeti.HilbertSchmidtOp.rankOne φ ψ} :
      Set (TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d))) ⊆ {T | F T = G T} :=
    closure_minimal hspan (isClosed_eq hF hG)
  rw [(TauCeti.HilbertSchmidtOp.dense_span_rankOne
    (𝕜 := ℂ) (E := L2d d) (F := L2d d)).closure_eq] at hsub
  exact hsub (Set.mem_univ S)

private lemma inner_rankOne_left {d : ℕ} (φ ψ : L2d d)
    (S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ ψ, S⟫_ℂ =
      ⟪ψ, S.toContinuousLinearMap φ⟫_ℂ := by
  let L : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun T := ⟪ψ, T.toContinuousLinearMap φ⟫_ℂ
        map_add' T₁ T₂ := by
          change ⟪ψ, (T₁.toContinuousLinearMap + T₂.toContinuousLinearMap) φ⟫_ℂ = _
          simp [inner_add_right]
        map_smul' c T := by
          change ⟪ψ, (c • T.toContinuousLinearMap) φ⟫_ℂ = _
          simp [inner_smul_right] }
      (‖ψ‖ * ‖φ‖) fun T ↦ by
        calc ‖⟪ψ, T.toContinuousLinearMap φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖T.toContinuousLinearMap φ‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖ψ‖ * (‖T.toContinuousLinearMap‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm φ) (norm_nonneg _)
          _ ≤ ‖ψ‖ * (‖T‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le T) (norm_nonneg _))
                (norm_nonneg _)
          _ = ‖ψ‖ * ‖φ‖ * ‖T‖ := by ring
  refine eq_of_eq_on_rankOne_span
    (F := fun T ↦ ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ ψ, T⟫_ℂ)
    (G := fun T ↦ L T) (Continuous.inner continuous_const continuous_id) L.continuous
    (fun A hA ↦ ?_) S
  induction hA using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨φ', ψ', rfl⟩
    simp [L, TauCeti.HilbertSchmidtOp.inner_rankOne, inner_smul_right, mul_comm]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [inner_add_right, map_add, h1, h2]
  | smul c _ _ h1 => simp only [inner_smul_right, map_smul, h1, smul_eq_mul]

/-- **Weak defining relation** of the Weyl transform:
`⟪ψ, (weylTransform f) φ⟫ = ⟪crossWignerLp ψ φ, f⟫`. -/
theorem inner_weylTransform_apply {d : ℕ} (f : L2Phase d) (ψ φ : L2d d) :
    ⟪ψ, (weylTransform f).toContinuousLinearMap φ⟫_ℂ = ⟪crossWignerLp ψ φ, f⟫_ℂ := by
  rw [← inner_rankOne_left, ← weylTransform_crossWignerLp ψ φ, inner_weylTransform]

private def negFunLp {d : ℕ} : L2d d ≃ₗᵢ[ℂ] L2d d :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (.of_eq (funext fun _ ↦ neg_neg _))

private lemma coeFn_negFunLp {d : ℕ} (f : L2d d) :
    (⇑(negFunLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (.of_eq (funext fun _ ↦ neg_neg _)) f

private def wignerLeftOp {d : ℕ} (ψ : L2d d) (x : EuclideanSpace ℝ (Fin d)) : L2d d :=
  Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 2 two_pos
    (Gabor.euclidTranslateLp (-x) (star ψ))

private def wignerRightOp {d : ℕ} (φ : L2d d) (x ω : EuclideanSpace ℝ (Fin d)) : L2d d :=
  Gabor.euclidModulateLp (-ω)
    (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 2 two_pos
      (negFunLp (Gabor.euclidTranslateLp (-x) (star φ))))

private lemma crossWignerFun_eq_inner {d : ℕ} (ψ φ : L2d d)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    crossWignerFun ψ φ x ω = (2 : ℝ) ^ d • ⟪wignerLeftOp ψ x, wignerRightOp φ x ω⟫_ℂ := by
  have hd_eq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 : ℝ≥0∞).toReal =
      (d : ℝ) / 2 := by rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
  have hsm : QuasiMeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)⁻¹ • t)
      volume volume := Measure.quasiMeasurePreserving_smul volume (by norm_num)
  have h1 : (⇑(wignerLeftOp ψ x) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * star (ψ (x + (1 / 2 : ℝ) • t)) := by
    filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (p := 2) two_pos (Gabor.euclidTranslateLp (-x) (star ψ)),
      hsm.ae_eq_comp (Gabor.coeFn_euclidTranslateLp (-x) (star ψ)),
      (quasiMeasurePreserving_add_half_smul x).ae_eq_comp (Lp.coeFn_star ψ)] with t hdt htr hst
    simp only [Function.comp_apply, hd_eq, Complex.real_smul] at hdt htr hst
    dsimp only [wignerLeftOp]
    rw [hdt, htr, Gabor.euclidTranslateFun_apply, sub_neg_eq_add, add_comm]
    simp only [one_div] at hst ⊢; rw [hst, Pi.star_apply]
  have h2 : (⇑(wignerRightOp φ x ω) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) *
        ((((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * star (φ (x - (1 / 2 : ℝ) • t))) := by
    have hns : QuasiMeasurePreserving
        (fun t : EuclideanSpace ℝ (Fin d) ↦ -((2 : ℝ)⁻¹ • t)) volume volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp hsm
    filter_upwards [Gabor.coeFn_euclidModulateLp (-ω) _,
      Measure.coeFn_dilateLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (p := 2) two_pos (negFunLp (Gabor.euclidTranslateLp (-x) (star φ))),
      hsm.ae_eq_comp (coeFn_negFunLp (Gabor.euclidTranslateLp (-x) (star φ))),
      hns.ae_eq_comp (Gabor.coeFn_euclidTranslateLp (-x) (star φ)),
      (quasiMeasurePreserving_sub_half_smul x).ae_eq_comp (Lp.coeFn_star φ)]
      with t hm hdt hng htr hst
    simp only [Function.comp_apply, Gabor.euclidModulateFun_apply,
      Gabor.euclidTranslateFun_apply] at hm hdt hng htr hst
    dsimp only [wignerRightOp]
    rw [hm, hdt, hng, htr, hd_eq, Complex.real_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      ← one_div, hst, Pi.star_apply]
    congr 2; simp [inner_neg_left]
  rw [L2.inner_def]
  have hint_eq : (∫ t : EuclideanSpace ℝ (Fin d),
      ⟪(⇑(wignerLeftOp ψ x) : EuclideanSpace ℝ (Fin d) → ℂ) t,
        (⇑(wignerRightOp φ x ω) : EuclideanSpace ℝ (Fin d) → ℂ) t⟫_ℂ ∂volume) =
      (((2 : ℝ) ^ (-(d : ℝ)) : ℝ) : ℂ) * crossWignerFun ψ φ x ω := by
    rw [crossWignerFun_def, ← integral_const_mul]
    simp only [Complex.star_def]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal]
    have hpow : (((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) = (((2 : ℝ) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos]; congr 2; ring
    calc Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) *
          ((((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (φ (x - (1 / 2 : ℝ) • t))) *
          ((((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * ψ (x + (1 / 2 : ℝ) • t))
        = ((((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ)) *
          (ψ (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (φ (x - (1 / 2 : ℝ) • t)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) := by ring
      _ = _ := by rw [hpow]
  rw [hint_eq, Complex.real_smul, ← mul_assoc]
  have hcancel : (((2 : ℝ) ^ d : ℝ) : ℂ) * (((2 : ℝ) ^ (-(d : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos,
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  rw [hcancel, one_mul]

private lemma norm_crossWignerFun_sub_le {d : ℕ} (ψ₁ ψ₂ φ₁ φ₂ : L2d d)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    ‖crossWignerFun ψ₁ φ₁ x ω - crossWignerFun ψ₂ φ₂ x ω‖ ≤
      (2 : ℝ) ^ d * (‖ψ₁ - ψ₂‖ * ‖φ₁‖ + ‖ψ₂‖ * ‖φ₁ - φ₂‖) := by
  have hL : ∀ u : L2d d, ‖wignerLeftOp u x‖ = ‖u‖ := fun u ↦ by simp [wignerLeftOp, norm_star]
  have hR : ∀ v : L2d d, ‖wignerRightOp v x ω‖ = ‖v‖ := fun v ↦ by simp [wignerRightOp, norm_star]
  rw [crossWignerFun_eq_inner ψ₁ φ₁, crossWignerFun_eq_inner ψ₂ φ₂, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hdiff : ⟪wignerLeftOp ψ₁ x, wignerRightOp φ₁ x ω⟫_ℂ -
      ⟪wignerLeftOp ψ₂ x, wignerRightOp φ₂ x ω⟫_ℂ =
      ⟪wignerLeftOp (ψ₁ - ψ₂) x, wignerRightOp φ₁ x ω⟫_ℂ +
        ⟪wignerLeftOp ψ₂ x, wignerRightOp (φ₁ - φ₂) x ω⟫_ℂ := by
    have hl : wignerLeftOp (ψ₁ - ψ₂) x = wignerLeftOp ψ₁ x - wignerLeftOp ψ₂ x := by
      simp [wignerLeftOp, star_sub, map_sub]
    have hr : wignerRightOp (φ₁ - φ₂) x ω = wignerRightOp φ₁ x ω - wignerRightOp φ₂ x ω := by
      simp [wignerRightOp, star_sub, map_sub]
    rw [hl, hr, inner_sub_left, inner_sub_right]; ring
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖⟪wignerLeftOp (ψ₁ - ψ₂) x, wignerRightOp φ₁ x ω⟫_ℂ +
        ⟪wignerLeftOp ψ₂ x, wignerRightOp (φ₁ - φ₂) x ω⟫_ℂ‖
      ≤ ‖⟪wignerLeftOp (ψ₁ - ψ₂) x, wignerRightOp φ₁ x ω⟫_ℂ‖ +
          ‖⟪wignerLeftOp ψ₂ x, wignerRightOp (φ₁ - φ₂) x ω⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖wignerLeftOp (ψ₁ - ψ₂) x‖ * ‖wignerRightOp φ₁ x ω‖ +
          ‖wignerLeftOp ψ₂ x‖ * ‖wignerRightOp (φ₁ - φ₂) x ω‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖ψ₁ - ψ₂‖ * ‖φ₁‖ + ‖ψ₂‖ * ‖φ₁ - φ₂‖ := by rw [hL, hR, hL, hR]

private lemma continuous_crossWignerFun {d : ℕ} (ψ φ : L2d d) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      crossWignerFun ψ φ p.1 p.2) := by
  have htr : ∀ g : L2d d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Gabor.euclidTranslateLp (-x) g) := fun g ↦ by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [ContinuousAt, ← map_add_left_nhds_zero x₀, tendsto_map'_iff]
    have hlim := ((Gabor.euclidTranslateLp (-x₀)).continuous.tendsto _).comp
      ((Gabor.tendsto_euclidTranslateLp g).comp
        (by simpa using (continuous_neg (G := EuclideanSpace ℝ (Fin d))).tendsto 0))
    refine hlim.congr fun h ↦ ?_
    dsimp only [Function.comp_apply]; rw [← Gabor.euclidTranslateLp_add, neg_add]
  have hL : Continuous (wignerLeftOp ψ) :=
    (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 2 two_pos).continuous.comp
      (htr (star ψ))
  let R₀ : EuclideanSpace ℝ (Fin d) → L2d d := fun x ↦
    Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 2 two_pos
      (negFunLp (Gabor.euclidTranslateLp (-x) (star φ)))
  have hR₀ : Continuous R₀ :=
    (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 2 two_pos).continuous.comp
      (negFunLp.continuous.comp (htr (star φ)))
  have hR : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      wignerRightOp φ p.1 p.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, ω₀⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖R₀ p.1 - R₀ x₀‖ + ‖Gabor.euclidModulateLp (-p.2 + ω₀) (R₀ x₀) - R₀ x₀‖)
      (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ?_
    · change ‖Gabor.euclidModulateLp (-p.2) (R₀ p.1) - Gabor.euclidModulateLp (-ω₀) (R₀ x₀)‖ ≤
          ‖R₀ p.1 - R₀ x₀‖ + ‖Gabor.euclidModulateLp (-p.2 + ω₀) (R₀ x₀) - R₀ x₀‖
      have hdecomp : Gabor.euclidModulateLp (-p.2) (R₀ p.1) -
            Gabor.euclidModulateLp (-ω₀) (R₀ x₀) =
          Gabor.euclidModulateLp (-p.2) (R₀ p.1 - R₀ x₀) +
            Gabor.euclidModulateLp (-ω₀) (Gabor.euclidModulateLp (-p.2 + ω₀) (R₀ x₀) - R₀ x₀) := by
        rw [map_sub, map_sub, ← Gabor.euclidModulateLp_add, show -ω₀ + (-p.2 + ω₀) = -p.2 by abel]
        abel
      rw [hdecomp]
      calc ‖_ + _‖ ≤ ‖Gabor.euclidModulateLp (-p.2) (R₀ p.1 - R₀ x₀)‖ +
            ‖Gabor.euclidModulateLp (-ω₀) (Gabor.euclidModulateLp (-p.2 + ω₀) (R₀ x₀) -
              R₀ x₀)‖ := norm_add_le _ _
        _ = _ := by rw [(Gabor.euclidModulateLp _).norm_map, (Gabor.euclidModulateLp _).norm_map]
    · have h1 : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖R₀ p.1 - R₀ x₀‖) (𝓝 (x₀, ω₀)) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp (hR₀.continuousAt (x := x₀)).tendsto).comp
          (continuous_fst.continuousAt (x := (x₀, ω₀)))
      have hω : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          -p.2 + ω₀) (𝓝 (x₀, ω₀)) (𝓝 0) := by
        simpa only [neg_add_cancel] using
          ((continuous_snd.tendsto (x₀, ω₀)).neg.add (tendsto_const_nhds (x := ω₀)))
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_euclidModulateLp (R₀ x₀))).comp hω
      simpa using h1.add h2
  simp_rw [crossWignerFun_eq_inner]
  exact Continuous.const_smul (Continuous.inner (hL.comp continuous_fst) hR) ((2 : ℝ) ^ d)

private def wignerSchwartzK₀ {d : ℕ} (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ψs p.1 * star (φs p.2)

private def wignerSchwartzF {d : ℕ} (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
  (wignerSchwartzK₀ ψs φs) ∘ halfShearFun

private def wignerSchwartzW {d : ℕ} (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  crossWignerFun ψs φs p.1 p.2

private lemma wignerSchwartzF_int {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Integrable (wignerSchwartzF ψs φs) (volume.prod volume) :=
  (measurePreserving_halfShearFun d).integrable_comp_of_integrable
    ((ψs.integrable (μ := volume)).mul_prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (φs.integrable (μ := volume))))

private lemma wignerSchwartzF_memLp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MemLp (wignerSchwartzF ψs φs) 2 (volume.prod volume) :=
  ((ψs.memLp 2 volume).mul_prod (φs.memLp 2 volume).star).comp_measurePreserving
    (measurePreserving_halfShearFun d)

private def wignerSchwartzF_lp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (wignerSchwartzF_memLp ψs φs).toLp (wignerSchwartzF ψs φs)

private lemma coeFn_wignerSchwartzF_lp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    (⇑(wignerSchwartzF_lp ψs φs) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.prod volume]
      wignerSchwartzF ψs φs :=
  (wignerSchwartzF_memLp ψs φs).coeFn_toLp

private lemma wignerSchwartzW_fourier {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (x ω : EuclideanSpace ℝ (Fin d)) :
    wignerSchwartzW ψs φs (x, ω) = 𝓕 (fun t ↦ wignerSchwartzF ψs φs (x, t)) ω := by
  simp only [wignerSchwartzW, crossWignerFun_def, Real.fourier_eq', smul_eq_mul, wignerSchwartzF,
    Function.comp_apply, halfShearFun_def, wignerSchwartzK₀]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [mul_comm (Complex.exp _), real_inner_comm ω t]; congr 2; push_cast; ring

private lemma wignerSchwartzW_memLp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MemLp (wignerSchwartzW ψs φs) 2 (volume.prod volume) := by
  have hF_int := wignerSchwartzF_int ψs φs
  have hF_mem := wignerSchwartzF_memLp ψs φs
  have hW_cont : Continuous (wignerSchwartzW ψs φs) := by
    have hcongr : wignerSchwartzW ψs φs =
        fun p ↦ crossWignerFun (ψs.toLp 2) (φs.toLp 2) p.1 p.2 :=
      funext fun p ↦ crossWignerFun_congr_ae (ψs.coeFn_toLp 2 volume).symm
        (φs.coeFn_toLp 2 volume).symm p.1 p.2
    rw [hcongr]; exact continuous_crossWignerFun (ψs.toLp 2) (φs.toLp 2)
  have hF_x_mem : ∀ᵐ x ∂volume, MemLp (fun t ↦ wignerSchwartzF ψs φs (x, t)) 2 volume := by
    filter_upwards [hF_mem.aestronglyMeasurable.prodMk_left,
      hF_mem.norm.integrable_sq.prod_right_ae] with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  have hW_norm_sq :
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖wignerSchwartzW ψs φs p‖ₑ ^ (2 : ℕ) ∂(volume.prod volume) =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖wignerSchwartzF ψs φs p‖ₑ ^ (2 : ℕ) ∂(volume.prod volume) := by
    rw [lintegral_prod _ (hW_cont.measurable.eNorm.pow_const 2).aemeasurable,
      lintegral_prod _ (hF_mem.aestronglyMeasurable.eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [hF_int.prod_right_ae, hF_x_mem] with x hxi hxm
    have hWx : Continuous (fun ω ↦ wignerSchwartzW ψs φs (x, ω)) :=
      hW_cont.comp (continuous_const.prodMk continuous_id)
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := (volume : Measure _)) two_ne_zero
      hWx.aestronglyMeasurable
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := (volume : Measure _)) two_ne_zero
      hxm.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h1 h2
    rw [← h1, ← h2,
      show (fun ω ↦ wignerSchwartzW ψs φs (x, ω)) = 𝓕 (fun t ↦ wignerSchwartzF ψs φs (x, t)) from
        funext (wignerSchwartzW_fourier ψs φs x),
      hxi.eLpNorm_fourier_two_eq hxm]
  rw [memLp_iff]
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hW_cont.aestronglyMeasurable).2 ?_
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [hW_norm_sq]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hF_mem.eLpNorm_lt_top

private def wignerSchwartzW_lp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (wignerSchwartzW_memLp ψs φs).toLp (wignerSchwartzW ψs φs)

private lemma coeFn_wignerSchwartzW_lp {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    (⇑(wignerSchwartzW_lp ψs φs) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.prod volume]
      wignerSchwartzW ψs φs :=
  (wignerSchwartzW_memLp ψs φs).coeFn_toLp

private lemma wignerSchwartz_inner_eq {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (u : L2d d) (vs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    ⟪Lp.prodMul u (vs.toLp 2), wignerSchwartzW_lp ψs φs⟫_ℂ =
      ⟪Lp.prodMul u (vs.toLp 2), partialFourierSndLp (wignerSchwartzF_lp ψs φs)⟫_ℂ := by
  let vsInv : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕⁻ vs
  have hvs_inv_lp : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (vs.toLp 2) =
      vsInv.toLp 2 := by
    change 𝓕⁻ (vs.toLp 2) = (𝓕⁻ vs).toLp 2; exact SchwartzMap.toLp_fourierInv_eq vs
  have h_fub : ∀ᵐ x ∂volume,
      ∫ ω : EuclideanSpace ℝ (Fin d), star (vs ω) * wignerSchwartzW ψs φs (x, ω) ∂volume =
        ∫ t : EuclideanSpace ℝ (Fin d),
          star (vsInv t) * wignerSchwartzF ψs φs (x, t) ∂volume := by
    filter_upwards [(wignerSchwartzF_int ψs φs).prod_right_ae] with x hxi
    let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
      fun p ↦ star (vs p.1) * wignerSchwartzF ψs φs (x, p.2) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))
    have hG_int : Integrable G (volume.prod volume) := by
      refine (vs.integrable.norm.mul_prod hxi.norm).mono'
        (((vs.continuous.star.comp continuous_fst).aestronglyMeasurable.mul
          hxi.aestronglyMeasurable.comp_snd).mul
          (by fun_prop : Continuous fun p :
              EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (-2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))).aestronglyMeasurable)
        (.of_forall fun p ↦ ?_)
      have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))‖ = 1 := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) =
          ((-(2 * Real.pi * ⟪p.1, p.2⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [G, norm_mul, hnorm, mul_one, norm_star, le_rfl]
    have hL_eq : ∫ ω : EuclideanSpace ℝ (Fin d),
          star (vs ω) * wignerSchwartzW ψs φs (x, ω) ∂volume =
        ∫ ω : EuclideanSpace ℝ (Fin d),
          ∫ t : EuclideanSpace ℝ (Fin d), G (ω, t) ∂volume ∂volume := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; rw [wignerSchwartzW_fourier ψs φs x ω, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [G]
      have hexp : Complex.exp (↑(-2 * Real.pi * ⟪t, ω⟫_ℝ) * Complex.I) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by
        rw [real_inner_comm t ω]; congr 1; push_cast; ring
      rw [smul_eq_mul, hexp]; ring
    have hR_eq : ∫ t : EuclideanSpace ℝ (Fin d),
          ∫ ω : EuclideanSpace ℝ (Fin d), G (ω, t) ∂volume ∂volume =
        ∫ t : EuclideanSpace ℝ (Fin d),
          star (vsInv t) * wignerSchwartzF ψs φs (x, t) ∂volume := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hconj : star (vsInv t) = ∫ ω : EuclideanSpace ℝ (Fin d), star (vs ω) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) ∂volume := by
        have hv : (vsInv : EuclideanSpace ℝ (Fin d) → ℂ) t = ∫ ω : EuclideanSpace ℝ (Fin d),
            Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) * vs ω ∂volume := by
          rw [show (vsInv : EuclideanSpace ℝ (Fin d) → ℂ) t =
              (𝓕⁻ (vs : EuclideanSpace ℝ (Fin d) → ℂ)) t from by
            simp [vsInv, SchwartzMap.fourierInv_coe], Real.fourierInv_eq']
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring
        rw [hv, Complex.star_def, ← integral_conj]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        have hexp : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_conj]
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        rw [starRingEnd_apply, star_mul, Complex.star_def, hexp, mul_comm]
      calc ∫ ω : EuclideanSpace ℝ (Fin d), G (ω, t) ∂volume
          = ∫ ω : EuclideanSpace ℝ (Fin d), wignerSchwartzF ψs φs (x, t) * (star (vs ω) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) ∂volume :=
            integral_congr_ae (.of_forall fun ω ↦ by dsimp only [G]; ring)
        _ = wignerSchwartzF ψs φs (x, t) * ∫ ω : EuclideanSpace ℝ (Fin d), star (vs ω) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) ∂volume :=
            integral_const_mul _ _
        _ = star (vsInv t) * wignerSchwartzF ψs φs (x, t) := by rw [← hconj, mul_comm]
    rw [hL_eq, integral_integral_swap hG_int, hR_eq]
  have hL := inner_prodMul_memLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) u (vs.toLp 2 volume) vs
    (vs.coeFn_toLp 2 volume) (wignerSchwartzW_memLp ψs φs)
  have hR := inner_prodMul_memLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) u (vsInv.toLp 2 volume) vsInv
    (vsInv.coeFn_toLp 2 volume) (wignerSchwartzF_memLp ψs φs)
  have h_mid : ⟪Lp.prodMul u (vs.toLp 2), wignerSchwartzW_lp ψs φs⟫_ℂ =
      ⟪Lp.prodMul u (vsInv.toLp 2), wignerSchwartzF_lp ψs φs⟫_ℂ := by
    change ⟪Lp.prodMul u (vs.toLp 2 volume), (wignerSchwartzW_memLp ψs φs).toLp _⟫_ℂ =
      ⟪Lp.prodMul u (vsInv.toLp 2 volume), (wignerSchwartzF_memLp ψs φs).toLp _⟫_ℂ
    rw [hL, hR]
    exact integral_congr_ae (h_fub.mono fun x hx ↦ congrArg (star ((u : _ → ℂ) x) * ·) hx)
  have h_swap : ⟪Lp.prodMul u (vsInv.toLp 2), wignerSchwartzF_lp ψs φs⟫_ℂ =
      ⟪Lp.prodMul u (vs.toLp 2), partialFourierSndLp (wignerSchwartzF_lp ψs φs)⟫_ℂ := by
    rw [← hvs_inv_lp, ← partialFourierSndLp_symm_prodMul, ← partialFourierSndLp.inner_map_map,
      partialFourierSndLp.apply_symm_apply]
  exact h_mid.trans h_swap

private lemma coeFn_crossWignerLp_schwartz {d : ℕ}
    (ψs φs : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    (⇑(crossWignerLp (ψs.toLp 2) (φs.toLp 2)) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun z ↦ crossWignerFun (ψs.toLp 2) (φs.toLp 2) (phaseFst z) (phaseSnd z) := by
  have hK₀_mem : MemLp (wignerSchwartzK₀ ψs φs) 2 (volume.prod volume) :=
    (ψs.memLp 2 volume).mul_prod (φs.memLp 2 volume).star
  have hK₀_lp : Lp.prodMul (ψs.toLp 2) (star (φs.toLp 2)) =
      hK₀_mem.toLp (wignerSchwartzK₀ ψs φs) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_prodMul (ψs.toLp 2) (star (φs.toLp 2)),
      (Measure.quasiMeasurePreserving_fst).ae_eq_comp (ψs.coeFn_toLp 2 volume),
      (Measure.quasiMeasurePreserving_snd).ae_eq_comp (Lp.coeFn_star (φs.toLp 2)),
      (Measure.quasiMeasurePreserving_snd).ae_eq_comp (φs.coeFn_toLp 2 volume),
      hK₀_mem.coeFn_toLp] with p hp h1 h2 h3 hk
    simp only [Function.comp_apply, Pi.star_apply] at h1 h2 h3; rw [hp, h1, h2, h3, hk]; rfl
  have hF_lp : halfShearLp (Lp.prodMul (ψs.toLp 2) (star (φs.toLp 2))) =
      wignerSchwartzF_lp ψs φs := by
    rw [hK₀_lp]; apply Lp.ext
    filter_upwards [coeFn_halfShearLp (hK₀_mem.toLp (wignerSchwartzK₀ ψs φs)),
      (measurePreserving_halfShearFun d).quasiMeasurePreserving.ae_eq_comp hK₀_mem.coeFn_toLp,
      coeFn_wignerSchwartzF_lp ψs φs] with p hp hk hf
    dsimp only [Function.comp_apply] at hk
    rw [hp, hk, hf]; rfl
  have heq_lp : partialFourierSndLp (wignerSchwartzF_lp ψs φs) = wignerSchwartzW_lp ψs φs := by
    let Δ := wignerSchwartzW_lp ψs φs - partialFourierSndLp (wignerSchwartzF_lp ψs φs)
    have h_uv : ∀ u v : L2d d, ⟪Lp.prodMul u v, Δ⟫_ℂ = 0 := fun u v ↦
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
          ENNReal.ofNat_ne_top).induction_on
        (p := fun w ↦ ⟪Lp.prodMul u w, Δ⟫_ℂ = 0) v
        (isClosed_eq (Continuous.inner (continuous_prodMul_right u) continuous_const)
          continuous_const)
        fun vs ↦ by
          rw [SchwartzMap.toLpCLM_apply]
          dsimp only [Δ]
          rw [inner_sub_right, wignerSchwartz_inner_eq ψs φs u vs, sub_self]
    have hspan : ∀ G ∈ Submodule.span ℂ
        {G : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) | ∃ u v, G = Lp.prodMul u v},
        ⟪G, Δ⟫_ℂ = 0 := fun G hG ↦ by
      induction hG using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨u, v, rfl⟩; exact h_uv u v
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
    have hsub : closure (Submodule.span ℂ
        {G : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) | ∃ u v, G = Lp.prodMul u v} :
        Set _) ⊆ {G | ⟪G, Δ⟫_ℂ = 0} :=
      closure_minimal hspan
        (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const)
    have hmem := (dense_span_prodMul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))) Δ
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hsub hmem))).symm
  have hcw : crossWignerLp (ψs.toLp 2) (φs.toLp 2) =
      phaseSplitLp.symm (wignerSchwartzW_lp ψs φs) := by
    rw [crossWignerLp_def, weylTransform_symm_eq, hsToProdKernel_rankOne, hF_lp, heq_lp]
  rw [hcw]
  filter_upwards [coeFn_phaseSplitLp_symm (wignerSchwartzW_lp ψs φs),
    (measurePreserving_phaseJoin_symm d).quasiMeasurePreserving.ae_eq_comp
      (coeFn_wignerSchwartzW_lp ψs φs)] with z hz1 hz2
  have hz_pair : (phaseJoin d).symm z = (phaseFst z, phaseSnd z) :=
    Prod.ext (phaseFst_def z).symm (phaseSnd_def z).symm
  dsimp only [Function.comp_apply] at hz2; rw [hz_pair] at hz2
  rw [hz1, hz2]; dsimp only [wignerSchwartzW]
  exact crossWignerFun_congr_ae (ψs.coeFn_toLp 2 volume).symm (φs.coeFn_toLp 2 volume).symm
    (phaseFst z) (phaseSnd z)

private lemma tendsto_crossWignerLp {d : ℕ} {ψ φ : L2d d}
    {ψn φn : ℕ → L2d d} (hψ : Tendsto ψn atTop (𝓝 ψ)) (hφ : Tendsto φn atTop (𝓝 φ)) :
    Tendsto (fun n ↦ crossWignerLp (ψn n) (φn n)) atTop (𝓝 (crossWignerLp ψ φ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun n ↦
      ‖φn n - φ‖ * ‖ψn n‖ + ‖φ‖ * ‖ψn n - ψ‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
  · have hrank : TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (φn n) (ψn n) -
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ ψ =
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (φn n - φ) (ψn n) +
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ (ψn n - ψ) := by
      rw [TauCeti.HilbertSchmidtOp.rankOne_sub_left (𝕜 := ℂ),
        TauCeti.HilbertSchmidtOp.rankOne_sub_right (𝕜 := ℂ)]
      abel
    have hsplit : crossWignerLp (ψn n) (φn n) - crossWignerLp ψ φ =
        weylTransform.symm
          (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (φn n - φ) (ψn n) +
           TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ (ψn n - ψ)) := by
      rw [crossWignerLp_def, crossWignerLp_def, ← map_sub, hrank]
    rw [hsplit, weylTransform.symm.norm_map]
    calc ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (φn n - φ) (ψn n) +
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ (ψn n - ψ)‖
        ≤ ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (φn n - φ) (ψn n)‖ +
            ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ (ψn n - ψ)‖ := norm_add_le _ _
      _ = ‖φn n - φ‖ * ‖ψn n‖ + ‖φ‖ * ‖ψn n - ψ‖ := by
          rw [TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ),
            TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ)]
  · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hφ).mul hψ.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hψ).const_mul ‖φ‖)

private lemma tendsto_crossWignerFun {d : ℕ} {ψ φ : L2d d}
    {ψn φn : ℕ → L2d d} (hψ : Tendsto ψn atTop (𝓝 ψ)) (hφ : Tendsto φn atTop (𝓝 φ))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ crossWignerFun (ψn n) (φn n) x ω) atTop (𝓝 (crossWignerFun ψ φ x ω)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (g := fun n ↦ (2 : ℝ) ^ d * (‖ψn n - ψ‖ * ‖φn n‖ + ‖ψ‖ * ‖φn n - φ‖))
    (fun _ ↦ norm_nonneg _) (fun n ↦ norm_crossWignerFun_sub_le (ψn n) ψ (φn n) φ x ω) ?_)
  simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hψ).mul hφ.norm).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp hφ).const_mul ‖ψ‖)).const_mul ((2 : ℝ) ^ d)

private lemma exists_schwartz_tendsto {d : ℕ} (ψ : L2d d) :
    ∃ ψs : ℕ → SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      Tendsto (fun n ↦ (ψs n).toLp 2) atTop (𝓝 ψ) := by
  have hdense : DenseRange (fun f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ ↦ f.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top
  choose ψs hψs using fun n : ℕ ↦ Metric.denseRange_iff.mp hdense ψ (1 / ((n : ℝ) + 1))
    (by positivity)
  refine ⟨ψs, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn ↦ by rw [dist_comm]; exact (hψs n).trans_le (hN.le.trans' (by gcongr))⟩

/-- Almost-everywhere evaluation formula for `crossWignerLp`:
`crossWignerLp ψ φ` agrees a.e. with `(x, ω) ↦ crossWignerFun ψ φ x ω`. -/
theorem coeFn_crossWignerLp {d : ℕ} (ψ φ : L2d d) :
    (⇑(crossWignerLp ψ φ) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun z ↦ crossWignerFun ψ φ (phaseFst z) (phaseSnd z) := by
  obtain ⟨ψs, hψ_lim⟩ := exists_schwartz_tendsto ψ
  obtain ⟨φs, hφ_lim⟩ := exists_schwartz_tendsto φ
  have hmeas := tendstoInMeasure_of_tendsto_Lp (tendsto_crossWignerLp hψ_lim hφ_lim)
  obtain ⟨ns, hns_strict, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hae_all : ∀ᵐ z ∂volume, ∀ k : ℕ,
      (⇑(crossWignerLp ((ψs (ns k)).toLp 2) ((φs (ns k)).toLp 2)) :
        EuclideanSpace ℝ (Fin (d + d)) → ℂ) z =
        crossWignerFun ((ψs (ns k)).toLp 2) ((φs (ns k)).toLp 2) (phaseFst z) (phaseSnd z) :=
    ae_all_iff.mpr fun k ↦ coeFn_crossWignerLp_schwartz (ψs (ns k)) (φs (ns k))
  filter_upwards [hns_ae, hae_all] with z hz_lim hz_eq
  exact tendsto_nhds_unique (hz_lim.congr fun k ↦ hz_eq k)
    (tendsto_crossWignerFun (hψ_lim.comp hns_strict.tendsto_atTop)
      (hφ_lim.comp hns_strict.tendsto_atTop) (phaseFst z) (phaseSnd z))

private lemma crossWignerFun_timeFreqShift {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d)))
    (ψ φ : L2d d) (x ω : EuclideanSpace ℝ (Fin d)) :
    crossWignerFun (timeFreqShift z ψ) (timeFreqShift z φ) x ω =
      crossWignerFun ψ φ (x - phaseFst z) (ω - phaseSnd z) := by
  rw [crossWignerFun_def, crossWignerFun_def]
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_add_half_smul x).ae_eq_comp (coeFn_timeFreqShift z ψ),
    (quasiMeasurePreserving_sub_half_smul x).ae_eq_comp (coeFn_timeFreqShift z φ)]
    with t ht1 ht2
  simp only [Function.comp_apply, Gabor.euclidTimeFreqShiftFun_apply] at ht1 ht2
  rw [ht1, ht2]
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj]
  simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [show x + (1 / 2 : ℝ) • t - phaseFst z = (x - phaseFst z) + (1 / 2 : ℝ) • t by abel,
    show x - (1 / 2 : ℝ) • t - phaseFst z = (x - phaseFst z) - (1 / 2 : ℝ) • t by abel]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (⟪phaseSnd z, x + (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
      Complex.exp (2 * Real.pi * -Complex.I * (⟪phaseSnd z, x - (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ω - phaseSnd z, t⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    push_cast; ring
  calc Complex.exp (2 * Real.pi * Complex.I * (⟪phaseSnd z, x + (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
        ψ ((x - phaseFst z) + (1 / 2 : ℝ) • t) *
        (Complex.exp (2 * Real.pi * -Complex.I * (⟪phaseSnd z, x - (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
          starRingEnd ℂ (φ ((x - phaseFst z) - (1 / 2 : ℝ) • t))) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))
      = ψ ((x - phaseFst z) + (1 / 2 : ℝ) • t) *
          starRingEnd ℂ (φ ((x - phaseFst z) - (1 / 2 : ℝ) • t)) *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪phaseSnd z, x + (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
            Complex.exp (2 * Real.pi * -Complex.I * (⟪phaseSnd z, x - (1 / 2 : ℝ) • t⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) := by ring
    _ = _ := by rw [hexp]

private lemma crossWignerLp_timeFreqShift {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d)))
    (ψ φ : L2d d) :
    crossWignerLp (timeFreqShift z ψ) (timeFreqShift z φ) =
      phaseTranslate z (crossWignerLp ψ φ) := by
  apply Lp.ext
  filter_upwards [coeFn_crossWignerLp (timeFreqShift z ψ) (timeFreqShift z φ),
    coeFn_phaseTranslate z (crossWignerLp ψ φ),
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp
      (coeFn_crossWignerLp ψ φ)] with w hw1 hw2 hw3
  simp only [Function.comp_apply, phaseFst_sub, phaseSnd_sub] at hw3
  rw [hw1, hw2, hw3]
  exact crossWignerFun_timeFreqShift z ψ φ (phaseFst w) (phaseSnd w)

/-- **Translation equivariance** of the Weyl symbol:
`weylTransform.symm (opTranslate z S) = phaseTranslate z (weylTransform.symm S)`. -/
theorem weylSymbol_opTranslate {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d)))
    (S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    weylTransform.symm (opTranslate z S) = phaseTranslate z (weylTransform.symm S) := by
  refine eq_of_eq_on_rankOne_span (F := fun T ↦ weylTransform.symm (opTranslate z T))
    (G := fun T ↦ phaseTranslate z (weylTransform.symm T))
    (weylTransform.symm.continuous.comp (opTranslate z).continuous)
    ((phaseTranslate z).continuous.comp weylTransform.symm.continuous)
    (fun A hA ↦ ?_) S
  induction hA using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨φ, ψ, rfl⟩
    rw [opTranslate_rankOne]
    exact crossWignerLp_timeFreqShift z ψ φ
  | zero => simp only [map_zero]
  | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2]
  | smul c _ _ h1 => simp only [map_smul, h1]

/-- **Translation equivariance** of the Weyl transform:
`weylTransform (phaseTranslate z f) = opTranslate z (weylTransform f)`. -/
theorem weylTransform_phaseTranslate {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d)))
    (f : L2Phase d) :
    weylTransform (phaseTranslate z f) = opTranslate z (weylTransform f) := by
  apply weylTransform.symm.injective
  rw [weylTransform.symm_apply_apply, weylSymbol_opTranslate, weylTransform.symm_apply_apply]

/-! ### Concrete non-vacuity witness on `d = 1` -/

/- Non-vacuity witness on `d = 1` using `unitCubeIco 1`: verifies unit norm of `ψ₁` and its
cross-Wigner distribution, rank-one Weyl correspondence, unit weak pairing, explicit central
value `crossWignerFun g₁ g₁ (1/2) 0 = 2`, and translation equivariance. -/
private theorem weylTransform_unitCubeIco_one_witness (z : EuclideanSpace ℝ (Fin (1 + 1))) :
    let g₁ : EuclideanSpace ℝ (Fin 1) → ℂ := Set.indicator (unitCubeIco 1) (fun _ ↦ (1 : ℂ))
    let ψ₁ : L2d 1 := indicatorConstLp 2 (measurableSet_unitCubeIco 1) (by simp) (1 : ℂ)
    let S₁ := TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) ψ₁ ψ₁
    let x₁ : EuclideanSpace ℝ (Fin 1) := Gabor.realEquivEuclideanFinOne (1 / 2 : ℝ)
    ‖ψ₁‖ = 1 ∧ ‖crossWignerLp ψ₁ ψ₁‖ = 1 ∧ crossWignerLp ψ₁ ψ₁ ≠ 0 ∧
      weylTransform (crossWignerLp ψ₁ ψ₁) = S₁ ∧ ‖S₁‖ = 1 ∧
      ⟪ψ₁, (weylTransform (crossWignerLp ψ₁ ψ₁)).toContinuousLinearMap ψ₁⟫_ℂ = 1 ∧
      crossWignerFun g₁ g₁ x₁ 0 = 2 ∧
      weylTransform (phaseTranslate z (crossWignerLp ψ₁ ψ₁)) = opTranslate z S₁ := by
  intro g₁ ψ₁ S₁ x₁
  have hψ_norm : ‖ψ₁‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp [Measure.real]
  have hcw_norm : ‖crossWignerLp ψ₁ ψ₁‖ = 1 := by
    rw [crossWignerLp_def, weylTransform.symm.norm_map,
      TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ), hψ_norm, mul_one]
  have hcw_ne : crossWignerLp ψ₁ ψ₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcw_norm; exact zero_ne_one hcw_norm
  have hS_norm : ‖S₁‖ = 1 := by
    rw [TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ), hψ_norm, mul_one]
  have hpair : ⟪ψ₁, (weylTransform (crossWignerLp ψ₁ ψ₁)).toContinuousLinearMap ψ₁⟫_ℂ = 1 := by
    rw [inner_weylTransform_apply, inner_self_eq_norm_sq_to_K, hcw_norm]; norm_num
  have hval : crossWignerFun g₁ g₁ x₁ 0 = 2 := by
    rw [crossWignerFun_def]
    have hemb :
        MeasurableEmbedding (Gabor.realEquivEuclideanFinOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
      Gabor.realEquivEuclideanFinOne.toHomeomorph.measurableEmbedding
    rw [← Gabor.measurePreserving_realEquivEuclideanFinOne.integral_comp hemb
      (fun t : EuclideanSpace ℝ (Fin 1) ↦
        g₁ (x₁ + (1 / 2 : ℝ) • t) * star (g₁ (x₁ - (1 / 2 : ℝ) • t)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin 1)), t⟫_ℝ : ℂ)))]
    have heq : (fun r : ℝ ↦
        g₁ (x₁ + (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r) *
          star (g₁ (x₁ - (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪(0 : EuclideanSpace ℝ (Fin 1)), Gabor.realEquivEuclideanFinOne r⟫_ℝ : ℂ))) =
        (Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      ext r
      have h1 : x₁ + (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r ∈ unitCubeIco 1 ↔
          -1 ≤ r ∧ r < 1 := by
        simp only [mem_unitCubeIco_iff, Fin.forall_fin_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, x₁, Gabor.realEquivEuclideanFinOne_apply, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have h2 : x₁ - (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r ∈ unitCubeIco 1 ↔
          -1 < r ∧ r ≤ 1 := by
        simp only [mem_unitCubeIco_iff, Fin.forall_fin_one, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, x₁, Gabor.realEquivEuclideanFinOne_apply, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      by_cases hr : r ∈ Set.Ioo (-1 : ℝ) 1
      · dsimp only [g₁]
        rw [Set.indicator_of_mem (h1.mpr ⟨hr.1.le, hr.2⟩),
          Set.indicator_of_mem (h2.mpr ⟨hr.1, hr.2.le⟩), Set.indicator_of_mem hr]; norm_num
      · rw [Set.indicator_of_notMem hr]; dsimp only [g₁]
        by_cases hm1 : x₁ + (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r ∈ unitCubeIco 1
        · have hm2 : x₁ - (1 / 2 : ℝ) • Gabor.realEquivEuclideanFinOne r ∉ unitCubeIco 1 :=
            fun hm2 ↦ hr ⟨(h2.mp hm2).1, (h1.mp hm1).2⟩
          rw [Set.indicator_of_notMem hm2, star_zero, mul_zero]
        · rw [Set.indicator_of_notMem hm1, zero_mul]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Complex.real_smul, mul_one,
      Real.volume_real_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  exact ⟨hψ_norm, hcw_norm, hcw_ne, weylTransform_crossWignerLp ψ₁ ψ₁, hS_norm, hpair, hval,
    by rw [weylTransform_phaseTranslate, weylTransform_crossWignerLp]⟩

end WeylTransformSection

end PaperLib.WeylTransform
