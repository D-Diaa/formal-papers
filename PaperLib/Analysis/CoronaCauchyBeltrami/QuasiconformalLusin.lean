module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Wirtinger Inverse Calculus and Lusin's Condition `(N)` for Analytic Quasiconformal Maps

This module provides the first half of the pure-proof under standard Lean axioms of Ahlfors's
inverse quasiconformality
theorem (`Complex.ahlfors_inverse_quasiconformal`):

1. **Planar Wirtinger linear algebra and inverse differentiation**: exact identification of the
   real Fréchet determinant with `Complex.complexJacobian`, the sharp dilatation energy bound
   `‖Df(z)‖ ^ 2 ≤ K * J_f(z)`, and exact Wirtinger/Jacobian/Beltrami inversion formulas at any
   `ℝ`-differentiable point with positive complex Jacobian.
2. **Planar homeomorphism boundary oscillation and Lusin's condition `(N)`**: for every planar
   homeomorphism `f : Ω ≃ₜ Ω'` that is `IsACLOn Ω f`, `ℝ`-differentiable a.e. on `Ω`, and has
   locally `L²` Fréchet derivative, a closed-square boundary-diameter estimate combined with a
   bounded-overlap Whitney dyadic cover yields `volume (f '' U) ≤ C * ∫⁻ z in U, ‖Df z‖ₑ ^ 2` for
   bounded open `U ⊆ Ω`, and hence Lusin's condition `(N)`: `volume N = 0 → volume (f '' N) = 0`.

## Main declarations

- `Complex.det_fderiv_eq_complexJac`, `Complex.opNorm_fderiv_le_add_wirtinger`,
  `Complex.opNorm_fderiv_sq_le_mul_complexJacobian`,
  `Complex.hasFDerivAt_inverse_of_complexJacobian_pos`
- `Complex.volume_image_isOpen_le_lintegral_fderiv_sq`,
  `Complex.volume_image_eq_zero_of_acl`
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

/-! ### 1. Planar Wirtinger Linear Algebra and Inverse Differentiation -/

section WirtingerInverseAlgebra

/-- Real-linear determinant identity: for every map `f : ℂ → ℂ` and point `z ∈ ℂ`, the real
determinant of `fderiv ℝ f z` equals `complexJacobian f z`. -/
theorem det_fderiv_eq_complexJac (f : ℂ → ℂ) (z : ℂ) :
    LinearMap.det ((fderiv ℝ f z).toLinearMap) = complexJacobian f z := by
  let a := planarWirtingerDeriv f z
  let b := planarWirtingerDerivBar f z
  have happ : ∀ v : ℂ, fderiv ℝ f z v = a * v + b * conj v :=
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z
  have hmat :
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f z).toLinearMap =
        !![a.re + b.re, -a.im + b.im; a.im + b.im, a.re - b.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, happ]
    ring
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of,
    complexJacobian_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  ring

/-- Operator-norm upper bound `‖fderiv ℝ f z‖ ≤ ‖∂_z f(z)‖ + ‖∂_{\bar z} f(z)‖`. -/
theorem opNorm_fderiv_le_add_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  calc ‖planarWirtingerDeriv f z * v + planarWirtingerDerivBar f z * conj v‖
      ≤ ‖planarWirtingerDeriv f z * v‖ + ‖planarWirtingerDerivBar f z * conj v‖ :=
        norm_add_le _ _
    _ = ‖planarWirtingerDeriv f z‖ * ‖v‖ + ‖planarWirtingerDerivBar f z‖ * ‖v‖ := by
        rw [norm_mul, norm_mul, norm_conj]
    _ = (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖v‖ := by ring

/-- Pointwise dilatation energy bound: if `1 ≤ K` and
`‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖`, then
`‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z`. -/
theorem opNorm_fderiv_sq_le_mul_complexJacobian {K : ℝ} (hK : 1 ≤ K) {f : ℂ → ℂ} {z : ℂ}
    (hdil : ‖planarWirtingerDerivBar f z‖ ≤
      beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z := by
  have hop := opNorm_fderiv_le_add_wirtinger f z
  have h1 : ‖fderiv ℝ f z‖ ^ 2 ≤
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  refine h1.trans ?_
  rw [complexJacobian_apply]
  have hK1 : 0 < K + 1 := by linarith
  rw [beltramiEccentricity_def, div_mul_eq_mul_div, le_div_iff₀ hK1] at hdil
  have hdiff : K * (‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2) -
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ^ 2 =
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) *
        ((K - 1) * ‖planarWirtingerDeriv f z‖ - (K + 1) * ‖planarWirtingerDerivBar f z‖) := by
    ring
  have hnonneg : 0 ≤ (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) *
      ((K - 1) * ‖planarWirtingerDeriv f z‖ - (K + 1) * ‖planarWirtingerDerivBar f z‖) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Explicit real-linear inverse of `v ↦ a * v + b * conj v` when `0 < ‖a‖^2 - ‖b‖^2`. -/
private noncomputable def wirtingerLinearEquiv (a b : ℂ) (hJ : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2) :
    ℂ ≃L[ℝ] ℂ :=
  let J : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2
  let fwd : ℂ →L[ℝ] ℂ :=
    a • ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap
  let inv : ℂ →L[ℝ] ℂ :=
    (J⁻¹ : ℝ) • ((conj a) • ContinuousLinearMap.id ℝ ℂ -
      b • Complex.conjCLE.toContinuousLinearMap)
  have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
  have hmul : a * conj a - b * conj b = (J : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.sq_norm, ← Complex.sq_norm]
    simp [J]
  { toLinearMap := fwd.toLinearMap
    invFun := inv
    left_inv := fun v ↦ by
      change inv (fwd v) = v
      have hfwd : fwd v = a * v + b * conj v := by
        simp [fwd]
      have hinv : ∀ w : ℂ, inv w = (J : ℂ)⁻¹ * (conj a * w - b * conj w) := fun w ↦ by
        simp [inv, Complex.real_smul]
      rw [hfwd, hinv]
      simp only [map_add, map_mul, conj_conj]
      have h1 : conj a * (a * v + b * conj v) - b * (conj a * conj v + conj b * v) =
          (a * conj a - b * conj b) * v := by ring
      rw [h1, hmul]
      field_simp [hJc]
    right_inv := fun u ↦ by
      change fwd (inv u) = u
      have hfwd : ∀ w : ℂ, fwd w = a * w + b * conj w := fun w ↦ by
        simp [fwd]
      have hinv : inv u = (J : ℂ)⁻¹ * (conj a * u - b * conj u) := by
        simp [inv, Complex.real_smul]
      rw [hinv, hfwd]
      simp only [map_mul, map_inv₀, conj_ofReal, map_sub, conj_conj]
      have h1 : a * ((J : ℂ)⁻¹ * (conj a * u - b * conj u)) +
          b * ((J : ℂ)⁻¹ * (a * conj u - conj b * u)) =
          (J : ℂ)⁻¹ * (a * conj a - b * conj b) * u := by ring
      rw [h1, hmul]
      field_simp [hJc]
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- Pointwise inverse Wirtinger differentiation: if `f` is `ℝ`-differentiable at `z` with
`0 < complexJacobian f z`, `g` is continuous at `f z`, `g (f z) = z`, and `f (g w) = w` near
`f z`, then `g` is `ℝ`-differentiable at `f z` with explicit inverse Wirtinger derivatives and
Jacobian `complexJacobian g (f z) = (complexJacobian f z)⁻¹`. -/
theorem hasFDerivAt_inverse_of_complexJacobian_pos {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hJ : 0 < complexJacobian f z)
    (hg_cont : ContinuousAt g (f z)) (hgf : g (f z) = z)
    (hfg : ∀ᶠ w in 𝓝 (f z), f (g w) = w) :
    DifferentiableAt ℝ g (f z) ∧
      planarWirtingerDeriv g (f z) =
        conj (planarWirtingerDeriv f z) / (complexJacobian f z : ℂ) ∧
      planarWirtingerDerivBar g (f z) =
        -(planarWirtingerDerivBar f z) / (complexJacobian f z : ℂ) ∧
      complexJacobian g (f z) = (complexJacobian f z)⁻¹ := by
  let a := planarWirtingerDeriv f z
  let b := planarWirtingerDerivBar f z
  let J : ℝ := complexJacobian f z
  have hJ' : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2 := hJ
  let L : ℂ ≃L[ℝ] ℂ := wirtingerLinearEquiv a b hJ'
  have hL_eq : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := by
    ext v
    change a * v + b * conj v = fderiv ℝ f z v
    exact (fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z v).symm
  have hfL : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) (g (f z)) := by
    rw [hgf, hL_eq]
    exact hf.hasFDerivAt
  have hgL : HasFDerivAt g (L.symm : ℂ →L[ℝ] ℂ) (f z) :=
    hfL.of_local_left_inverse hg_cont hfg
  have hsymm_app : ∀ u : ℂ, fderiv ℝ g (f z) u =
      ((J : ℂ)⁻¹) * (conj a * u - b * conj u) := fun u ↦ by
    rw [hgL.fderiv]
    change (J⁻¹ : ℝ) • (conj a * u - b * conj u) = _
    rw [Complex.real_smul, Complex.ofReal_inv]
  have hdg : planarWirtingerDeriv g (f z) = conj a / (J : ℂ) := by
    rw [planarWirtingerDeriv_eq_fderiv, hsymm_app 1, hsymm_app I]
    simp only [map_one, mul_one, conj_I, mul_neg, sub_neg_eq_add, div_eq_mul_inv]
    ring_nf
    simp only [I_sq]
    ring
  have hdgbar : planarWirtingerDerivBar g (f z) = -b / (J : ℂ) := by
    rw [planarWirtingerDerivBar_eq_fderiv, hsymm_app 1, hsymm_app I]
    simp only [map_one, mul_one, conj_I, mul_neg, sub_neg_eq_add, div_eq_mul_inv]
    ring_nf
    simp only [I_sq]
    ring
  have hJg : complexJacobian g (f z) = J⁻¹ := by
    rw [complexJacobian_apply, hdg, hdgbar, norm_div, norm_div, norm_conj, norm_neg,
      Complex.norm_of_nonneg hJ.le]
    have hJne : J ≠ 0 := hJ.ne'
    have hnum : ‖a‖ ^ 2 - ‖b‖ ^ 2 = J := rfl
    calc (‖a‖ / J) ^ 2 - (‖b‖ / J) ^ 2
        = (‖a‖ ^ 2 - ‖b‖ ^ 2) / J ^ 2 := by ring
      _ = J / J ^ 2 := by rw [hnum]
      _ = J⁻¹ := by field_simp [hJne]
  exact ⟨hgL.differentiableAt, hdg, hdgbar, hJg⟩

end WirtingerInverseAlgebra

/-! ### 2. Planar Rectangle Volume, Fubini Helpers, and Boundary Oscillation -/

section PlanarRectangleMeasure

/-- The open axis-parallel rectangle `(a₁, b₁) ×_i (a₂, b₂)`. -/
def openComplexRect (a₁ b₁ a₂ b₂ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ z.im ∈ Ioo a₂ b₂}

/-- `openComplexRect a₁ b₁ a₂ b₂` is open in `ℂ`. -/
theorem isOpen_openComplexRect (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (openComplexRect a₁ b₁ a₂ b₂) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- `closedComplexRect a₁ b₁ a₂ b₂` is closed in `ℂ`. -/
theorem isClosed_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) : IsClosed (closedComplexRect a₁ b₁ a₂ b₂) :=
  (isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)

/-- Exact planar Lebesgue volume of `closedComplexRect a₁ b₁ a₂ b₂`. -/
theorem volume_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    volume (closedComplexRect a₁ b₁ a₂ b₂) =
      ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  have hpre : closedComplexRect a₁ b₁ a₂ b₂ =
      Complex.measurableEquivRealProd ⁻¹' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    ext z; rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- Exact planar Lebesgue volume of `openComplexRect a₁ b₁ a₂ b₂`. -/
theorem volume_openComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    volume (openComplexRect a₁ b₁ a₂ b₂) =
      ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  have hpre : openComplexRect a₁ b₁ a₂ b₂ =
      Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
    ext z; rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

private lemma measurePreserving_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict (closedComplexRect a₁ b₁ a₂ b₂)) := by
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' closedComplexRect a₁ b₁ a₂ b₂ =
      Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
    ext ⟨x, y⟩
    simp [mem_closedComplexRect_iff]
    tauto
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
  exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (closedComplexRect a₁ b₁ a₂ b₂)

/-- Fubini's theorem (iterated `x` then `y`) for `lintegral` on `closedComplexRect`. -/
theorem lintegral_closedComplexRect_xy {F : ℂ → ℝ≥0∞} (hF : Measurable F) (a₁ b₁ a₂ b₂ : ℝ) :
    ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂, F z =
      ∫⁻ x in Icc a₁ b₁, ∫⁻ y in Icc a₂ b₂, F ((x : ℂ) + (y : ℂ) * I) := by
  rw [← (measurePreserving_closedComplexRect a₁ b₁ a₂ b₂).lintegral_comp hF]
  have heq : (fun p : ℝ × ℝ ↦ F (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    ext ⟨x, y⟩; congr 1; apply Complex.ext <;> simp
  rw [heq, lintegral_prod]
  exact (hF.comp ((continuous_ofReal.comp continuous_fst).add
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable).aemeasurable

/-- Fubini's theorem (iterated `y` then `x`) for `lintegral` on `closedComplexRect`. -/
theorem lintegral_closedComplexRect_yx {F : ℂ → ℝ≥0∞} (hF : Measurable F) (a₁ b₁ a₂ b₂ : ℝ) :
    ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂, F z =
      ∫⁻ y in Icc a₂ b₂, ∫⁻ x in Icc a₁ b₁, F ((x : ℂ) + (y : ℂ) * I) := by
  rw [lintegral_closedComplexRect_xy hF, lintegral_lintegral_swap]
  exact (hF.comp ((continuous_ofReal.comp continuous_fst).add
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable).aemeasurable

/-- Horizontal Fubini a.e. slicing on `closedComplexRect`. -/
theorem ae_ae_horiz_of_ae_closedComplexRect {P : ℂ → Prop} {a₁ b₁ a₂ b₂ : ℝ}
    (hP : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂), P z) :
    ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁), P ((x : ℂ) + (y : ℂ) * I) := by
  have hprod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))),
      P ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [(measurePreserving_closedComplexRect a₁ b₁ a₂ b₂).quasiMeasurePreserving.ae hP]
      with p hp
    convert hp using 1; apply Complex.ext <;> simp
  have hswap : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₂ b₂)).prod (volume.restrict (Icc a₁ b₁))),
      P ((p.2 : ℂ) + (p.1 : ℂ) * I) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

/-- Vertical Fubini a.e. slicing on `closedComplexRect`. -/
theorem ae_ae_vert_of_ae_closedComplexRect {P : ℂ → Prop} {a₁ b₁ a₂ b₂ : ℝ}
    (hP : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂), P z) :
    ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), P ((x : ℂ) + (y : ℂ) * I) := by
  have hprod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))),
      P ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [(measurePreserving_closedComplexRect a₁ b₁ a₂ b₂).quasiMeasurePreserving.ae hP]
      with p hp
    convert hp using 1; apply Complex.ext <;> simp
  exact Measure.ae_ae_of_ae_prod hprod

/-- Elementary planar topology: for a homeomorphism `f : Ω ≃ₜ Ω'` between open planar sets and a
closed rectangle `Q ⊆ Ω`, the distance between any two points of `f '' Q` is dominated by the
distance between two boundary image points in `f '' (Q \ Q°)`. -/
theorem exists_boundary_points_norm_le {Ω Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    {f : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hrect : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedComplexRect a₁ b₁ a₂ b₂)
    (hz₂ : z₂ ∈ closedComplexRect a₁ b₁ a₂ b₂) :
    ∃ p₁ p₂, p₁ ∈ closedComplexRect a₁ b₁ a₂ b₂ \ openComplexRect a₁ b₁ a₂ b₂ ∧
      p₂ ∈ closedComplexRect a₁ b₁ a₂ b₂ \ openComplexRect a₁ b₁ a₂ b₂ ∧
      ‖f z₂ - f z₁‖ ≤ ‖f p₂ - f p₁‖ := by
  let Q := closedComplexRect a₁ b₁ a₂ b₂
  let Q₀ := openComplexRect a₁ b₁ a₂ b₂
  have hcont : ContinuousOn f Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : Ω.domRestrict f = fun z : Ω ↦ (e z : ℂ) := funext fun z ↦ (he z).symm
    rw [hdom]
    exact continuous_subtype_val.comp e.continuous
  by_cases hfeq : f z₂ = f z₁
  · let c₀ : ℂ := (a₁ : ℂ) + (a₂ : ℂ) * I
    have hc₀_Q : c₀ ∈ Q := ⟨by simp [c₀, ha₁], by simp [c₀, ha₂]⟩
    have hc₀_not : c₀ ∉ Q₀ := fun h ↦ by
      have hre : a₁ < a₁ := by simpa [c₀] using h.1.1
      exact lt_irrefl a₁ hre
    exact ⟨c₀, c₀, ⟨hc₀_Q, hc₀_not⟩, ⟨hc₀_Q, hc₀_not⟩, by simp [hfeq]⟩
  · let w₁ := f z₁
    let v := f z₂ - f z₁
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hfeq)
    let γ : ℝ → ℂ := fun t ↦ w₁ + (t : ℂ) * v
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    let T : Set ℝ := γ ⁻¹' (f '' Q)
    have hfQ_comp : IsCompact (f '' Q) :=
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂).image_of_continuousOn (hcont.mono hrect)
    have hT_closed : IsClosed T := hfQ_comp.isClosed.preimage hγ_cont
    have h0T : (0 : ℝ) ∈ T := ⟨z₁, hz₁, by simp [γ, w₁]⟩
    have h1T : (1 : ℝ) ∈ T := ⟨z₂, hz₂, by simp [γ, w₁, v]⟩
    obtain ⟨R, hR⟩ := hfQ_comp.isBounded.subset_closedBall w₁
    have hT_bdd : ∀ t ∈ T, |t| ≤ R / ‖v‖ := fun t ht ↦ by
      have hdist : ‖γ t - w₁‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht
      rw [show γ t - w₁ = (t : ℂ) * v by simp [γ], norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at hdist
      exact (le_div_iff₀ hv).mpr hdist
    have hT_bddBelow : BddBelow T := ⟨-(R / ‖v‖), fun t ht ↦ neg_le_of_abs_le (hT_bdd t ht)⟩
    have hT_bddAbove : BddAbove T := ⟨R / ‖v‖, fun t ht ↦ le_of_abs_le (hT_bdd t ht)⟩
    let t₁ := sInf T
    let t₂ := sSup T
    have ht₁_mem : t₁ ∈ T := hT_closed.csInf_mem ⟨0, h0T⟩ hT_bddBelow
    have ht₂_mem : t₂ ∈ T := hT_closed.csSup_mem ⟨1, h1T⟩ hT_bddAbove
    have ht₁_le : t₁ ≤ 0 := csInf_le hT_bddBelow h0T
    have ht₂_ge : 1 ≤ t₂ := le_csSup hT_bddAbove h1T
    have hQ₀_sub_Q : Q₀ ⊆ Q := fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hQ₀_sub_Ω : Q₀ ⊆ Ω := hQ₀_sub_Q.trans hrect
    have hfQ₀_open : IsOpen (f '' Q₀) := by
      let U : Set Ω := Subtype.val ⁻¹' Q₀
      have hU_open : IsOpen U :=
        (isOpen_openComplexRect a₁ b₁ a₂ b₂).preimage continuous_subtype_val
      have heU_open : IsOpen (e '' U) := e.isOpenMap U hU_open
      have himg : f '' Q₀ = Subtype.val '' (e '' U) := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨e ⟨z, hQ₀_sub_Ω hz⟩, ⟨⟨z, hQ₀_sub_Ω hz⟩, hz, rfl⟩, he ⟨z, hQ₀_sub_Ω hz⟩⟩
        · rintro ⟨_, ⟨⟨z, hzΩ⟩, hzQ₀, rfl⟩, rfl⟩
          exact ⟨z, hzQ₀, (he ⟨z, hzΩ⟩).symm⟩
      rw [himg]
      exact hΩ'.isOpenMap_subtype_val _ heU_open
    have ht₂_not : γ t₂ ∉ f '' Q₀ := fun hmem ↦ by
      have hnhds : γ ⁻¹' (f '' Q₀) ∈ 𝓝 t₂ := hγ_cont.continuousAt.preimage_mem_nhds
        (hfQ₀_open.mem_nhds hmem)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hmem' : t₂ + ε / 2 ∈ T := image_mono hQ₀_sub_Q (hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith))
      linarith [le_csSup hT_bddAbove hmem']
    have ht₁_not : γ t₁ ∉ f '' Q₀ := fun hmem ↦ by
      have hnhds : γ ⁻¹' (f '' Q₀) ∈ 𝓝 t₁ := hγ_cont.continuousAt.preimage_mem_nhds
        (hfQ₀_open.mem_nhds hmem)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hmem' : t₁ - ε / 2 ∈ T := image_mono hQ₀_sub_Q (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε)]
        linarith))
      linarith [csInf_le hT_bddBelow hmem']
    obtain ⟨p₁, hp₁Q, hp₁eq⟩ := ht₁_mem
    obtain ⟨p₂, hp₂Q, hp₂eq⟩ := ht₂_mem
    have hp₁_not : p₁ ∉ Q₀ := fun h ↦ ht₁_not (hp₁eq ▸ ⟨p₁, h, rfl⟩)
    have hp₂_not : p₂ ∉ Q₀ := fun h ↦ ht₂_not (hp₂eq ▸ ⟨p₂, h, rfl⟩)
    refine ⟨p₁, p₂, ⟨hp₁Q, hp₁_not⟩, ⟨hp₂Q, hp₂_not⟩, ?_⟩
    rw [hp₁eq, hp₂eq]
    have hsub : γ t₂ - γ t₁ = ((t₂ - t₁ : ℝ) : ℂ) * v := by
      dsimp only [γ]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg v) (by linarith)

/-- Arc-length chord bound for a single finite-dimensional AC slice. -/
private lemma norm_sub_le_lintegral_deriv_of_ac {φ : ℝ → ℂ} {a b u v : ℝ} (hab : a ≤ b)
    (hφ : AbsolutelyContinuousOnInterval φ a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ‖φ v - φ u‖ₑ ≤ ∫⁻ t in Icc a b, ‖deriv φ t‖ₑ := by
  have hsub : uIcc u v ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hu hv
  have hftc := (hφ.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hint := hφ.intervalIntegrable_deriv_of_finiteDimensional
  have h1 : ‖φ v - φ u‖ ≤ ∫ t in Icc a b, ‖deriv φ t‖ := by
    rw [← hftc]
    rcases le_total u v with huv | hvu
    · calc ‖∫ t in u..v, deriv φ t‖
          ≤ ∫ t in u..v, ‖deriv φ t‖ := intervalIntegral.norm_integral_le_integral_norm huv
        _ ≤ ∫ t in a..b, ‖deriv φ t‖ :=
            intervalIntegral.integral_mono_interval hu.1 huv hv.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _) hint.norm
        _ = ∫ t in Ioc a b, ‖deriv φ t‖ := intervalIntegral.integral_of_le hab
        _ = ∫ t in Icc a b, ‖deriv φ t‖ := integral_Icc_eq_integral_Ioc.symm
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in v..u, deriv φ t‖
          ≤ ∫ t in v..u, ‖deriv φ t‖ := intervalIntegral.norm_integral_le_integral_norm hvu
        _ ≤ ∫ t in a..b, ‖deriv φ t‖ :=
            intervalIntegral.integral_mono_interval hv.1 hvu hu.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _) hint.norm
        _ = ∫ t in Ioc a b, ‖deriv φ t‖ := intervalIntegral.integral_of_le hab
        _ = ∫ t in Icc a b, ‖deriv φ t‖ := integral_Icc_eq_integral_Ioc.symm
  have hint_Icc : IntegrableOn (deriv φ) (Icc a b) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_Icc]
  exact ENNReal.ofReal_le_ofReal h1

/-- Bounding the distance between any two boundary points of a rectangle `Q` under `f` by twice the
sum of the four edge `lintegral`s of `‖fderiv ℝ f‖ₑ`. -/
private lemma edist_boundary_le_four_edges {f : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hbot : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (a₂ : ℂ) * I)) a₁ b₁)
    (htop : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (b₂ : ℂ) * I)) a₁ b₁)
    (hleft : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((a₁ : ℂ) + (y : ℂ) * I)) a₂ b₂)
    (hright : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((b₁ : ℂ) + (y : ℂ) * I)) a₂ b₂)
    (hd_bot : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      DifferentiableAt ℝ f ((x : ℂ) + (a₂ : ℂ) * I))
    (hd_top : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      DifferentiableAt ℝ f ((x : ℂ) + (b₂ : ℂ) * I))
    (hd_left : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      DifferentiableAt ℝ f ((a₁ : ℂ) + (y : ℂ) * I))
    (hd_right : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      DifferentiableAt ℝ f ((b₁ : ℂ) + (y : ℂ) * I))
    {p₁ p₂ : ℂ}
    (hp₁ : p₁ ∈ closedComplexRect a₁ b₁ a₂ b₂ \ openComplexRect a₁ b₁ a₂ b₂)
    (hp₂ : p₂ ∈ closedComplexRect a₁ b₁ a₂ b₂ \ openComplexRect a₁ b₁ a₂ b₂) :
    ‖f p₂ - f p₁‖ₑ ≤ 2 *
      ((∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ) +
       (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ) +
       (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ) +
       (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((b₁ : ℂ) + (y : ℂ) * I)‖ₑ)) := by
  let S := (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ) +
           (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ) +
           (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ) +
           (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((b₁ : ℂ) + (y : ℂ) * I)‖ₑ)
  have hderiv_x : ∀ y x : ℝ, DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) →
      ‖deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x‖ₑ ≤
        ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ := fun y x hd ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt x hγ
    change ‖deriv (f ∘ fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) x‖ₑ ≤ _
    rw [hcomp.deriv, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using (fderiv ℝ f _).le_opNorm (1 : ℂ))
  have hderiv_y : ∀ x y : ℝ, DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) →
      ‖deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y‖ₑ ≤
        ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ := fun x y hd ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt y hγ
    change ‖deriv (f ∘ fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) y‖ₑ ≤ _
    rw [hcomp.deriv, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using (fderiv ℝ f _).le_opNorm I)
  have hbot_le : ∫⁻ x in Icc a₁ b₁, ‖deriv (fun t : ℝ ↦ f ((t : ℂ) + (a₂ : ℂ) * I)) x‖ₑ ≤
      ∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ :=
    lintegral_mono_ae (by filter_upwards [hd_bot] with x hx using hderiv_x a₂ x hx)
  have htop_le : ∫⁻ x in Icc a₁ b₁, ‖deriv (fun t : ℝ ↦ f ((t : ℂ) + (b₂ : ℂ) * I)) x‖ₑ ≤
      ∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ :=
    lintegral_mono_ae (by filter_upwards [hd_top] with x hx using hderiv_x b₂ x hx)
  have hleft_le : ∫⁻ y in Icc a₂ b₂, ‖deriv (fun t : ℝ ↦ f ((a₁ : ℂ) + (t : ℂ) * I)) y‖ₑ ≤
      ∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ :=
    lintegral_mono_ae (by filter_upwards [hd_left] with y hy using hderiv_y a₁ y hy)
  have hright_le : ∫⁻ y in Icc a₂ b₂, ‖deriv (fun t : ℝ ↦ f ((b₁ : ℂ) + (t : ℂ) * I)) y‖ₑ ≤
      ∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((b₁ : ℂ) + (y : ℂ) * I)‖ₑ :=
    lintegral_mono_ae (by filter_upwards [hd_right] with y hy using hderiv_y b₁ y hy)
  let c₀ : ℂ := (a₁ : ℂ) + (a₂ : ℂ) * I
  have hcorner : ∀ p ∈ closedComplexRect a₁ b₁ a₂ b₂ \ openComplexRect a₁ b₁ a₂ b₂,
      ‖f p - f c₀‖ₑ ≤ S := fun p ⟨⟨hpre, hpim⟩, hpnot⟩ ↦ by
    have hcases : p.re = a₁ ∨ p.re = b₁ ∨ p.im = a₂ ∨ p.im = b₂ := by
      by_contra hnone
      push Not at hnone
      exact hpnot ⟨⟨lt_of_le_of_ne hpre.1 (Ne.symm hnone.1),
        lt_of_le_of_ne hpre.2 hnone.2.1⟩,
        ⟨lt_of_le_of_ne hpim.1 (Ne.symm hnone.2.2.1),
        lt_of_le_of_ne hpim.2 hnone.2.2.2⟩⟩
    have hp_eq : p = (p.re : ℂ) + (p.im : ℂ) * I := (Complex.re_add_im p).symm
    rcases hcases with hre1 | hre2 | him1 | him2
    · have hp' : p = (a₁ : ℂ) + (p.im : ℂ) * I := by rw [← hre1]; exact hp_eq
      rw [hp']
      exact (norm_sub_le_lintegral_deriv_of_ac ha₂ hleft ⟨le_rfl, ha₂⟩ hpim).trans
        (hleft_le.trans (by dsimp only [S]; exact le_trans le_add_self le_self_add))
    · have hp' : p = (b₁ : ℂ) + (p.im : ℂ) * I := by rw [← hre2]; exact hp_eq
      let c₁ : ℂ := (b₁ : ℂ) + (a₂ : ℂ) * I
      have htri : ‖f p - f c₀‖ₑ ≤ ‖f p - f c₁‖ₑ + ‖f c₁ - f c₀‖ₑ := by
        simpa [sub_add_sub_cancel] using eNorm_add_le (f p - f c₁) (f c₁ - f c₀)
      have hseg1 : ‖f p - f c₁‖ₑ ≤
          ∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((b₁ : ℂ) + (y : ℂ) * I)‖ₑ := by
        rw [hp']
        exact (norm_sub_le_lintegral_deriv_of_ac ha₂ hright ⟨le_rfl, ha₂⟩ hpim).trans hright_le
      have hseg2 : ‖f c₁ - f c₀‖ₑ ≤
          ∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ :=
        (norm_sub_le_lintegral_deriv_of_ac ha₁ hbot ⟨le_rfl, ha₁⟩ ⟨ha₁, le_rfl⟩).trans hbot_le
      calc ‖f p - f c₀‖ₑ ≤ _ := htri
        _ ≤ (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((b₁ : ℂ) + (y : ℂ) * I)‖ₑ) +
              (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ) :=
            add_le_add hseg1 hseg2
        _ ≤ S := by dsimp only [S]; rw [add_comm]; gcongr; exact le_self_add.trans le_self_add
    · have hp' : p = (p.re : ℂ) + (a₂ : ℂ) * I := by rw [← him1]; exact hp_eq
      rw [hp']
      exact (norm_sub_le_lintegral_deriv_of_ac ha₁ hbot ⟨le_rfl, ha₁⟩ hpre).trans
        (hbot_le.trans (by dsimp only [S]; exact le_self_add.trans (le_self_add.trans le_self_add)))
    · have hp' : p = (p.re : ℂ) + (b₂ : ℂ) * I := by rw [← him2]; exact hp_eq
      let c₂ : ℂ := (a₁ : ℂ) + (b₂ : ℂ) * I
      have htri : ‖f p - f c₀‖ₑ ≤ ‖f p - f c₂‖ₑ + ‖f c₂ - f c₀‖ₑ := by
        simpa [sub_add_sub_cancel] using eNorm_add_le (f p - f c₂) (f c₂ - f c₀)
      have hseg1 : ‖f p - f c₂‖ₑ ≤
          ∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ := by
        rw [hp']
        exact (norm_sub_le_lintegral_deriv_of_ac ha₁ htop ⟨le_rfl, ha₁⟩ hpre).trans htop_le
      have hseg2 : ‖f c₂ - f c₀‖ₑ ≤
          ∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ :=
        (norm_sub_le_lintegral_deriv_of_ac ha₂ hleft ⟨le_rfl, ha₂⟩ ⟨ha₂, le_rfl⟩).trans hleft_le
      calc ‖f p - f c₀‖ₑ ≤ _ := htri
        _ ≤ (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ) +
              (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ) :=
            add_le_add hseg1 hseg2
        _ ≤ S := by
            dsimp only [S]
            calc _ ≤ ((∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (a₂ : ℂ) * I)‖ₑ) +
                    (∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (b₂ : ℂ) * I)‖ₑ)) +
                    (∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((a₁ : ℂ) + (y : ℂ) * I)‖ₑ) := by
                    gcongr; exact le_add_self
              _ ≤ _ := le_self_add
  have htri : ‖f p₂ - f p₁‖ₑ ≤ ‖f p₂ - f c₀‖ₑ + ‖f p₁ - f c₀‖ₑ := by
    have h : f p₂ - f p₁ = (f p₂ - f c₀) + -(f p₁ - f c₀) := by ring
    rw [h]
    exact (eNorm_add_le _ _).trans (by rw [eNorm_neg])
  calc ‖f p₂ - f p₁‖ₑ ≤ ‖f p₂ - f c₀‖ₑ + ‖f p₁ - f c₀‖ₑ := htri
    _ ≤ S + S := add_le_add (hcorner p₂ hp₂) (hcorner p₁ hp₁)
    _ = 2 * S := (two_mul S).symm

/-- Square oscillation area bound: for a planar homeomorphism `f : Ω ≃ₜ Ω'` that is `IsACLOn Ω f`
and `ℝ`-differentiable a.e. on `Ω`, whenever `Q(z₀, 2r) ⊆ Ω` (`r > 0`),
`volume (f '' Q(z₀, r)) ≤ 4096 * ∫⁻ z in Q(z₀, 2r), ‖fderiv ℝ f z‖ₑ ^ 2`. -/
theorem volume_image_square_le_lintegral_fderiv_sq {Ω Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    {f : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    (hacl : IsACLOn Ω f) (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (z₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (h2r : closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r)
      (z₀.im - 2 * r) (z₀.im + 2 * r) ⊆ Ω) :
    volume (f '' closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r)) ≤
      4096 * ∫⁻ z in closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r)
        (z₀.im - 2 * r) (z₀.im + 2 * r), ‖fderiv ℝ f z‖ₑ ^ 2 := by
  let Q₁ := closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r)
  let Q₂ := closedComplexRect (z₀.re - 2 * r) (z₀.re + 2 * r) (z₀.im - 2 * r) (z₀.im + 2 * r)
  have hdiff_Q₂ : ∀ᵐ z : ℂ ∂volume.restrict Q₂, DifferentiableAt ℝ f z :=
    ae_mono (Measure.restrict_mono h2r le_rfl) hdiff
  obtain ⟨hacl_x, hacl_y⟩ := hacl (z₀.re - 2 * r) (z₀.re + 2 * r) (z₀.im - 2 * r) (z₀.im + 2 * r)
    (by linarith) (by linarith) h2r
  have hdiff_h := ae_ae_horiz_of_ae_closedComplexRect hdiff_Q₂
  have hdiff_v := ae_ae_vert_of_ae_closedComplexRect hdiff_Q₂
  have hqmp_add : ∀ c a b : ℝ, a ≤ b →
      MeasurePreserving (fun s : ℝ ↦ c + s) (volume.restrict (Icc a b))
        (volume.restrict (Icc (c + a) (c + b))) := fun c a b _ ↦ by
    have himg : (fun s : ℝ ↦ c + s) '' Icc a b = Icc (c + a) (c + b) := by
      ext u; simp only [mem_image, mem_Icc]
      exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hu ↦ ⟨u - c, ⟨by linarith, by linarith⟩, add_sub_cancel c u⟩⟩
    rw [← himg]
    exact (measurePreserving_add_left volume c).restrict_image_emb
      (Homeomorph.addLeft c).measurableEmbedding (Icc a b)
  have hqmp_sub : ∀ c a b : ℝ, a ≤ b →
      MeasurePreserving (fun s : ℝ ↦ c - s) (volume.restrict (Icc a b))
        (volume.restrict (Icc (c - b) (c - a))) := fun c a b _ ↦ by
    have himg : (fun s : ℝ ↦ c - s) '' Icc a b = Icc (c - b) (c - a) := by
      ext u; simp only [mem_image, mem_Icc]
      exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hu ↦ ⟨c - u, ⟨by linarith, by linarith⟩, sub_sub_cancel c u⟩⟩
    rw [← himg]
    have hmp0 : MeasurePreserving (fun s : ℝ ↦ c - s) volume volume := by
      simpa [sub_eq_add_neg, Function.comp_def] using
        (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
    exact hmp0.restrict_image_emb (Homeomorph.subLeft c).measurableEmbedding (Icc a b)
  have hsub_y1 : Icc (z₀.im + r) (z₀.im + 2 * r) ⊆ Icc (z₀.im - 2 * r) (z₀.im + 2 * r) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsub_y2 : Icc (z₀.im - 2 * r) (z₀.im - r) ⊆ Icc (z₀.im - 2 * r) (z₀.im + 2 * r) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hsub_x1 : Icc (z₀.re + r) (z₀.re + 2 * r) ⊆ Icc (z₀.re - 2 * r) (z₀.re + 2 * r) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsub_x2 : Icc (z₀.re - 2 * r) (z₀.re - r) ⊆ Icc (z₀.re - 2 * r) (z₀.re + 2 * r) :=
    Icc_subset_Icc le_rfl (by linarith)
  have htop_ac : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + s : ℝ) : ℂ) * I))
        (z₀.re - 2 * r) (z₀.re + 2 * r) :=
    (hqmp_add z₀.im r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_y1 le_rfl) hacl_x)
  have hbot_ac : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - s : ℝ) : ℂ) * I))
        (z₀.re - 2 * r) (z₀.re + 2 * r) :=
    (hqmp_sub z₀.im r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_y2 le_rfl) hacl_x)
  have hright_ac : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re + s : ℝ) : ℂ) + (y : ℂ) * I))
        (z₀.im - 2 * r) (z₀.im + 2 * r) :=
    (hqmp_add z₀.re r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_x1 le_rfl) hacl_y)
  have hleft_ac : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re - s : ℝ) : ℂ) + (y : ℂ) * I))
        (z₀.im - 2 * r) (z₀.im + 2 * r) :=
    (hqmp_sub z₀.re r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_x2 le_rfl) hacl_y)
  have htop_d : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      ∀ᵐ x : ℝ ∂volume.restrict (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)),
        DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im + s : ℝ) : ℂ) * I) :=
    (hqmp_add z₀.im r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_y1 le_rfl) hdiff_h)
  have hbot_d : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      ∀ᵐ x : ℝ ∂volume.restrict (Icc (z₀.re - 2 * r) (z₀.re + 2 * r)),
        DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im - s : ℝ) : ℂ) * I) :=
    (hqmp_sub z₀.im r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_y2 le_rfl) hdiff_h)
  have hright_d : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)),
        DifferentiableAt ℝ f (((z₀.re + s : ℝ) : ℂ) + (y : ℂ) * I) :=
    (hqmp_add z₀.re r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_x1 le_rfl) hdiff_v)
  have hleft_d : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (z₀.im - 2 * r) (z₀.im + 2 * r)),
        DifferentiableAt ℝ f (((z₀.re - s : ℝ) : ℂ) + (y : ℂ) * I) :=
    (hqmp_sub z₀.re r (2 * r) (by linarith)).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono hsub_x2 le_rfl) hdiff_v)
  let D : ℝ≥0∞ := ⨆ z ∈ Q₁, ‖f z - f z₀‖ₑ
  let g₁ : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ x in Icc (z₀.re - 2 * r) (z₀.re + 2 * r), ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - s : ℝ) : ℂ) * I)‖ₑ
  let g₂ : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ x in Icc (z₀.re - 2 * r) (z₀.re + 2 * r), ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + s : ℝ) : ℂ) * I)‖ₑ
  let g₃ : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ y in Icc (z₀.im - 2 * r) (z₀.im + 2 * r), ‖fderiv ℝ f (((z₀.re - s : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ
  let g₄ : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ y in Icc (z₀.im - 2 * r) (z₀.im + 2 * r), ‖fderiv ℝ f (((z₀.re + s : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ
  let g_edge : ℝ → ℝ≥0∞ := fun s ↦ g₁ s + g₂ s + g₃ s + g₄ s
  have hD_le_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc r (2 * r)), D ≤ 2 * g_edge s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp htop_ac,
      (ae_restrict_iff' measurableSet_Icc).mp hbot_ac,
      (ae_restrict_iff' measurableSet_Icc).mp hright_ac,
      (ae_restrict_iff' measurableSet_Icc).mp hleft_ac,
      (ae_restrict_iff' measurableSet_Icc).mp htop_d,
      (ae_restrict_iff' measurableSet_Icc).mp hbot_d,
      (ae_restrict_iff' measurableSet_Icc).mp hright_d,
      (ae_restrict_iff' measurableSet_Icc).mp hleft_d] with
        s hta hba hra hla htd hbd hrd hld hs
    have hs1 : r ≤ s := hs.1
    have hs2 : s ≤ 2 * r := hs.2
    have hsub_s : closedComplexRect (z₀.re - s) (z₀.re + s) (z₀.im - s) (z₀.im + s) ⊆ Ω :=
      fun z ⟨hre, him⟩ ↦ h2r ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
        ⟨by linarith [him.1], by linarith [him.2]⟩⟩
    have hsub_x : Icc (z₀.re - s) (z₀.re + s) ⊆ Icc (z₀.re - 2 * r) (z₀.re + 2 * r) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsub_y : Icc (z₀.im - s) (z₀.im + s) ⊆ Icc (z₀.im - 2 * r) (z₀.im + 2 * r) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hu_x : uIcc (z₀.re - s) (z₀.re + s) ⊆ uIcc (z₀.re - 2 * r) (z₀.re + 2 * r) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact hsub_x
    have hu_y : uIcc (z₀.im - s) (z₀.im + s) ⊆ uIcc (z₀.im - 2 * r) (z₀.im + 2 * r) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact hsub_y
    refine iSup₂_le fun z hz ↦ ?_
    have hz_s : z ∈ closedComplexRect (z₀.re - s) (z₀.re + s) (z₀.im - s) (z₀.im + s) :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    have hz₀_s : z₀ ∈ closedComplexRect (z₀.re - s) (z₀.re + s) (z₀.im - s) (z₀.im + s) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨p₁, p₂, hp₁, hp₂, hnorm⟩ :=
      exists_boundary_points_norm_le hΩ' e he (by linarith) (by linarith) hsub_s hz₀_s hz_s
    have hed : ‖f z - f z₀‖ₑ ≤ ‖f p₂ - f p₁‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    have h4 := edist_boundary_le_four_edges (by linarith) (by linarith)
      ((hba hs).mono hu_x) ((hta hs).mono hu_x) ((hla hs).mono hu_y) ((hra hs).mono hu_y)
      (ae_mono (Measure.restrict_mono hsub_x le_rfl) (hbd hs))
      (ae_mono (Measure.restrict_mono hsub_x le_rfl) (htd hs))
      (ae_mono (Measure.restrict_mono hsub_y le_rfl) (hld hs))
      (ae_mono (Measure.restrict_mono hsub_y le_rfl) (hrd hs))
      hp₁ hp₂
    refine hed.trans (h4.trans ?_)
    dsimp only [g_edge, g₁, g₂, g₃, g₄]
    gcongr
  have hF_meas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ₑ) :=
    (measurable_fderiv ℝ f).eNorm
  have h1 : ENNReal.ofReal r * D ≤ 2 * ∫⁻ s in Icc r (2 * r), g_edge s := by
    have hvol_r : volume (Icc r (2 * r)) = ENNReal.ofReal r := by
      rw [Real.volume_Icc]; congr 1; ring
    calc ENNReal.ofReal r * D = ∫⁻ _ in Icc r (2 * r), D := by
          rw [setLIntegral_const, hvol_r, mul_comm]
      _ ≤ ∫⁻ s in Icc r (2 * r), 2 * g_edge s := lintegral_mono_ae hD_le_ae
      _ = 2 * ∫⁻ s in Icc r (2 * r), g_edge s := lintegral_const_mul' 2 g_edge (by norm_num)
  have h2 : ∫⁻ s in Icc r (2 * r), g_edge s ≤ 4 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
    have hm_y : Measurable (fun y : ℝ ↦ ∫⁻ x in Icc (z₀.re - 2 * r) (z₀.re + 2 * r),
        ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ) :=
      (hF_meas.comp ((continuous_ofReal.comp continuous_snd).add
        ((continuous_ofReal.comp continuous_fst).mul
          continuous_const)).measurable).lintegral_prod_right'
    have hm_x : Measurable (fun x : ℝ ↦ ∫⁻ y in Icc (z₀.im - 2 * r) (z₀.im + 2 * r),
        ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ) :=
      (hF_meas.comp ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul
          continuous_const)).measurable).lintegral_prod_right'
    have hterm1 : ∫⁻ s in Icc r (2 * r), g₁ s ≤ ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
      rw [(hqmp_sub z₀.im r (2 * r) (by linarith)).lintegral_comp hm_y,
        lintegral_closedComplexRect_yx hF_meas]
      exact lintegral_mono_set hsub_y2
    have hterm2 : ∫⁻ s in Icc r (2 * r), g₂ s ≤ ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
      rw [(hqmp_add z₀.im r (2 * r) (by linarith)).lintegral_comp hm_y,
        lintegral_closedComplexRect_yx hF_meas]
      exact lintegral_mono_set hsub_y1
    have hterm3 : ∫⁻ s in Icc r (2 * r), g₃ s ≤ ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
      rw [(hqmp_sub z₀.re r (2 * r) (by linarith)).lintegral_comp hm_x,
        lintegral_closedComplexRect_xy hF_meas]
      exact lintegral_mono_set hsub_x2
    have hterm4 : ∫⁻ s in Icc r (2 * r), g₄ s ≤ ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
      rw [(hqmp_add z₀.re r (2 * r) (by linarith)).lintegral_comp hm_x,
        lintegral_closedComplexRect_xy hF_meas]
      exact lintegral_mono_set hsub_x1
    have hm1 : Measurable g₁ := hm_y.comp (measurable_const.sub measurable_id)
    have hm2 : Measurable g₂ := hm_y.comp (measurable_const.add measurable_id)
    have hm3 : Measurable g₃ := hm_x.comp (measurable_const.sub measurable_id)
    have hm12 : Measurable (fun s ↦ g₁ s + g₂ s) := hm1.add hm2
    have hm123 : Measurable (fun s ↦ g₁ s + g₂ s + g₃ s) := hm12.add hm3
    have hadd : ∫⁻ s in Icc r (2 * r), g_edge s =
        (∫⁻ s in Icc r (2 * r), g₁ s) + (∫⁻ s in Icc r (2 * r), g₂ s) +
        (∫⁻ s in Icc r (2 * r), g₃ s) + (∫⁻ s in Icc r (2 * r), g₄ s) := by
      dsimp only [g_edge]
      rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
    rw [hadd]
    calc _ ≤ (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) + (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) +
            (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) + (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) := by gcongr
      _ = 4 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by ring
  have hcs : (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) ^ 2 ≤
      volume Q₂ * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2 := by
    have hconj : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q₂) hconj
      hF_meas.aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, setLIntegral_const, ENNReal.rpow_two, one_pow,
      one_mul] at hhold
    have hsq := pow_le_pow_left' hhold 2
    rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast (volume Q₂ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul] at hsq
    norm_num at hsq
    rwa [mul_comm] at hsq
  have hvol_Q₂ : volume Q₂ = ENNReal.ofReal (4 * r) * ENNReal.ofReal (4 * r) := by
    dsimp only [Q₂]; rw [volume_closedComplexRect]; congr 1 <;> ring_nf
  have hD_sq : D ^ 2 ≤ 1024 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2 := by
    have hr_pos : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcomb : ENNReal.ofReal r * D ≤ 8 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by
      calc ENNReal.ofReal r * D ≤ 2 * ∫⁻ s in Icc r (2 * r), g_edge s := h1
        _ ≤ 2 * (4 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) := by gcongr
        _ = 8 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ := by rw [← mul_assoc]; norm_num
    have hsq : ENNReal.ofReal r ^ 2 * D ^ 2 ≤
        ENNReal.ofReal r ^ 2 * (1024 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2) := by
      calc ENNReal.ofReal r ^ 2 * D ^ 2
          = (ENNReal.ofReal r * D) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (8 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) ^ 2 := pow_le_pow_left' hcomb 2
        _ = 64 * (∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ) ^ 2 := by rw [mul_pow]; norm_num
        _ ≤ 64 * (volume Q₂ * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2) := by gcongr
        _ = ENNReal.ofReal r ^ 2 * (1024 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2) := by
            rw [hvol_Q₂, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
              show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
            ring
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hr_pos) (ENNReal.pow_ne_top hr_top)).mp hsq
  have hfQ₁_vol : volume (f '' Q₁) ≤ 4 * D ^ 2 := by
    by_cases hD_top : D = ⊤
    · rw [hD_top, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by norm_num)]
      exact le_top
    · let d : ℝ := D.toReal
      have hd_eq : ENNReal.ofReal d = D := ENNReal.ofReal_toReal hD_top
      have hsub_rect : f '' Q₁ ⊆ closedComplexRect ((f z₀).re - d) ((f z₀).re + d)
          ((f z₀).im - d) ((f z₀).im + d) := by
        rintro _ ⟨z, hz, rfl⟩
        have hle : ‖f z - f z₀‖ ≤ d := by
          rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm, hd_eq]
          exact le_iSup₂ (f := fun z _ ↦ ‖f z - f z₀‖ₑ) z hz
        have hre : |(f z - f z₀).re| ≤ d := (Complex.abs_re_le_norm _).trans hle
        have him : |(f z - f z₀).im| ≤ d := (Complex.abs_im_le_norm _).trans hle
        simp only [sub_re, sub_im, abs_le] at hre him
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      calc volume (f '' Q₁)
          ≤ volume (closedComplexRect ((f z₀).re - d) ((f z₀).re + d)
              ((f z₀).im - d) ((f z₀).im + d)) := measure_mono hsub_rect
        _ = ENNReal.ofReal (2 * d) * ENNReal.ofReal (2 * d) := by
            rw [volume_closedComplexRect]; congr 1 <;> ring_nf
        _ = 4 * D ^ 2 := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, hd_eq]
            ring
  calc volume (f '' Q₁) ≤ 4 * D ^ 2 := hfQ₁_vol
    _ ≤ 4 * (1024 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2) := by gcongr
    _ = 4096 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ^ 2 := by rw [← mul_assoc]; norm_num

end PlanarRectangleMeasure

/-! ### 3. Whitney Dyadic Cover and Lusin's Condition `(N)` -/

section WhitneyLusinN

/-- Center of the dyadic square indexed by `(k, m, n) ∈ ℤ × ℤ × ℤ` of side length `2 ^ k`. -/
private noncomputable def dyadicCenter (q : ℤ × ℤ × ℤ) : ℂ :=
  Complex.ofReal (((q.2.1 : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1) +
    Complex.ofReal (((q.2.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1) * I

private lemma dyadicCenter_re (q : ℤ × ℤ × ℤ) :
    (dyadicCenter q).re = ((q.2.1 : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1 := by
  simp only [dyadicCenter, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero]

private lemma dyadicCenter_im (q : ℤ × ℤ × ℤ) :
    (dyadicCenter q).im = ((q.2.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1 := by
  simp only [dyadicCenter, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
    mul_zero, add_zero, zero_add]

/-- Half-side length `2 ^ (k - 1)` of the dyadic square indexed by `q = (k, m, n)`. -/
private noncomputable def dyadicHalfSide (q : ℤ × ℤ × ℤ) : ℝ :=
  (2 : ℝ) ^ (q.1 - 1)

private lemma two_mul_dyadicHalfSide (q : ℤ × ℤ × ℤ) :
    2 * dyadicHalfSide q = (2 : ℝ) ^ q.1 := by
  dsimp only [dyadicHalfSide]
  calc 2 * (2 : ℝ) ^ (q.1 - 1) = (2 : ℝ) ^ (q.1 - 1) * 2 := mul_comm _ _
    _ = (2 : ℝ) ^ ((q.1 - 1) + 1) := (zpow_add_one₀ two_ne_zero _).symm
    _ = (2 : ℝ) ^ q.1 := by congr 1; omega

/-- Concentric `λ`-enlargement of the closed dyadic square `q`. -/
private noncomputable def dyadicRect (lam : ℝ) (q : ℤ × ℤ × ℤ) : Set ℂ :=
  let c := dyadicCenter q
  let r := dyadicHalfSide q
  closedComplexRect (c.re - lam * r) (c.re + lam * r) (c.im - lam * r) (c.im + lam * r)

private lemma dyadicHalfSide_pos (q : ℤ × ℤ × ℤ) : 0 < dyadicHalfSide q :=
  zpow_pos two_pos _

private lemma mem_dyadicRect_iff {lam : ℝ} {q : ℤ × ℤ × ℤ} {z : ℂ} :
    z ∈ dyadicRect lam q ↔
      |z.re - (dyadicCenter q).re| ≤ lam * dyadicHalfSide q ∧
      |z.im - (dyadicCenter q).im| ≤ lam * dyadicHalfSide q := by
  simp only [dyadicRect, mem_closedComplexRect_iff, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Dyadic parent of `(k, m, n)` is `(k + 1, m / 2, n / 2)`. -/
private def dyadicParent (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (q.1 + 1, q.2.1 / 2, q.2.2 / 2)

private lemma dyadicCenter_parent_dist (q : ℤ × ℤ × ℤ) :
    |(dyadicCenter (dyadicParent q)).re - (dyadicCenter q).re| ≤ dyadicHalfSide q ∧
    |(dyadicCenter (dyadicParent q)).im - (dyadicCenter q).im| ≤ dyadicHalfSide q := by
  have h2pow : (2 : ℝ) ^ (q.1 + 1) = 2 * (2 : ℝ) ^ q.1 := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have h2half : (2 : ℝ) ^ q.1 = 2 * dyadicHalfSide q := (two_mul_dyadicHalfSide q).symm
  have hmod : ∀ m : ℤ, |((m / 2 : ℤ) : ℝ) * 2 + 1 - ((m : ℝ) + 1 / 2)| = 1 / 2 := fun m ↦ by
    have hdiv : 2 * (m / 2) + m % 2 = m := by omega
    have hmod_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hdivR : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
    rcases hmod_cases with h0 | h1
    · rw [hdivR, h0]; simp only [Int.cast_zero, add_zero]; ring_nf; norm_num
    · rw [hdivR, h1]; simp only [Int.cast_one]; ring_nf; norm_num
  have hr : 0 < dyadicHalfSide q := dyadicHalfSide_pos q
  constructor
  · rw [dyadicCenter_re, dyadicCenter_re]
    simp only [dyadicParent, h2pow, h2half]
    have hfac : (((q.2.1 / 2 : ℤ) : ℝ) + 1 / 2) * (2 * (2 * dyadicHalfSide q)) -
        ((q.2.1 : ℝ) + 1 / 2) * (2 * dyadicHalfSide q) =
        (((q.2.1 / 2 : ℤ) : ℝ) * 2 + 1 - ((q.2.1 : ℝ) + 1 / 2)) * (2 * dyadicHalfSide q) := by
      ring
    rw [hfac, abs_mul, hmod q.2.1, abs_of_pos (by positivity)]
    linarith
  · rw [dyadicCenter_im, dyadicCenter_im]
    simp only [dyadicParent, h2pow, h2half]
    have hfac : (((q.2.2 / 2 : ℤ) : ℝ) + 1 / 2) * (2 * (2 * dyadicHalfSide q)) -
        ((q.2.2 : ℝ) + 1 / 2) * (2 * dyadicHalfSide q) =
        (((q.2.2 / 2 : ℤ) : ℝ) * 2 + 1 - ((q.2.2 : ℝ) + 1 / 2)) * (2 * dyadicHalfSide q) := by
      ring
    rw [hfac, abs_mul, hmod q.2.2, abs_of_pos (by positivity)]
    linarith

private lemma dyadicRect_five_parent_subset (q : ℤ × ℤ × ℤ) :
    dyadicRect 5 (dyadicParent q) ⊆ dyadicRect 11 q := by
  intro p hp
  rw [mem_dyadicRect_iff] at hp ⊢
  obtain ⟨hre, him⟩ := dyadicCenter_parent_dist q
  have hrh : dyadicHalfSide (dyadicParent q) = 2 * dyadicHalfSide q := by
    simp only [dyadicHalfSide, dyadicParent]
    calc (2 : ℝ) ^ (q.1 + 1 - 1) = (2 : ℝ) ^ ((q.1 - 1) + 1) := by congr 1; omega
      _ = (2 : ℝ) ^ (q.1 - 1) * 2 := zpow_add_one₀ two_ne_zero _
      _ = 2 * (2 : ℝ) ^ (q.1 - 1) := mul_comm _ _
  rw [hrh] at hp
  constructor
  · calc |p.re - (dyadicCenter q).re|
        = |(p.re - (dyadicCenter (dyadicParent q)).re) +
            ((dyadicCenter (dyadicParent q)).re - (dyadicCenter q).re)| := by ring_nf
      _ ≤ |p.re - (dyadicCenter (dyadicParent q)).re| +
            |(dyadicCenter (dyadicParent q)).re - (dyadicCenter q).re| := abs_add_le _ _
      _ ≤ 5 * (2 * dyadicHalfSide q) + dyadicHalfSide q := add_le_add hp.1 hre
      _ = 11 * dyadicHalfSide q := by ring
  · calc |p.im - (dyadicCenter q).im|
        = |(p.im - (dyadicCenter (dyadicParent q)).im) +
            ((dyadicCenter (dyadicParent q)).im - (dyadicCenter q).im)| := by ring_nf
      _ ≤ |p.im - (dyadicCenter (dyadicParent q)).im| +
            |(dyadicCenter (dyadicParent q)).im - (dyadicCenter q).im| := abs_add_le _ _
      _ ≤ 5 * (2 * dyadicHalfSide q) + dyadicHalfSide q := add_le_add hp.2 him
      _ = 11 * dyadicHalfSide q := by ring

/-- Whitney dyadic cover of a bounded open set `U ⊆ ℂ`: there exists a family `M ⊆ ℤ³` such that
`U ⊆ ⋃ q ∈ M, dyadicRect 1 q`, `dyadicRect 2 q ⊆ U` for all `q ∈ M`, and every `w ∈ ℂ` belongs to
`dyadicRect 2 q` for at most `45` elements `q ∈ M`. -/
private theorem exists_whitney_dyadic_cover {U : Set ℂ} (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) :
    ∃ M : Set (ℤ × ℤ × ℤ),
      (U ⊆ ⋃ q ∈ M, dyadicRect 1 q) ∧
      (∀ q ∈ M, dyadicRect 2 q ⊆ U) ∧
      (∀ w : ℂ, ∑' q : M, (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ≤ 45) := by
  let F : Set (ℤ × ℤ × ℤ) := {q | dyadicRect 5 q ⊆ U}
  let M : Set (ℤ × ℤ × ℤ) := {q ∈ F | dyadicParent q ∉ F}
  obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : ℂ)
  have hk_bdd : ∃ K : ℤ, ∀ q ∈ F, q.1 ≤ K := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 + 1)
    refine ⟨N, fun q hq ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hc_mem : dyadicCenter q ∈ dyadicRect 5 q := by
      rw [mem_dyadicRect_iff]
      simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (dyadicHalfSide_pos q).le]
    have hp_mem : dyadicCenter q + (5 * dyadicHalfSide q : ℝ) ∈ dyadicRect 5 q := by
      rw [mem_dyadicRect_iff]
      simp [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 5) (dyadicHalfSide_pos q)),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (dyadicHalfSide_pos q).le]
    have h1 : ‖dyadicCenter q‖ ≤ R := mem_closedBall_zero_iff.mp (hR (hq hc_mem))
    have h2 : ‖dyadicCenter q + (5 * dyadicHalfSide q : ℝ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hR (hq hp_mem))
    have h5r : 5 * dyadicHalfSide q ≤ 2 * R := by
      have htri : ‖((5 * dyadicHalfSide q : ℝ) : ℂ)‖ ≤
          ‖dyadicCenter q + (5 * dyadicHalfSide q : ℝ)‖ + ‖dyadicCenter q‖ := by
        simpa [add_sub_cancel_left] using
          norm_sub_le (dyadicCenter q + (5 * dyadicHalfSide q : ℝ)) (dyadicCenter q)
      rw [Complex.norm_of_nonneg (mul_nonneg (by norm_num) (dyadicHalfSide_pos q).le)] at htri
      linarith
    have hpow : (N : ℝ) < dyadicHalfSide q := by
      have hle : (N : ℤ) ≤ q.1 - 1 := by omega
      have h1' : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ (q.1 - 1) :=
        zpow_le_zpow_right₀ one_le_two hle
      have h2' : (N : ℝ) < (2 : ℝ) ^ N := by
        exact_mod_cast Nat.lt_two_pow_self (n := N)
      rw [zpow_natCast] at h1'
      exact h2'.trans_le h1'
    linarith [le_max_left R 0, le_max_right R 0]
  obtain ⟨K, hK⟩ := hk_bdd
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / ε)
    let k₀ : ℤ := -(n : ℤ)
    have h2k₀ : (2 : ℝ) ^ k₀ < ε / 6 := by
      have hn_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : 6 / ε < (2 : ℝ) ^ n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))
      rw [show (2 : ℝ) ^ k₀ = ((2 : ℝ) ^ n)⁻¹ by simp [k₀, zpow_neg]]
      rw [inv_lt_comm₀ hn_pos (by positivity)]
      simpa [div_eq_mul_inv] using hlt
    let q_of : ℤ → ℤ × ℤ × ℤ := fun k ↦
      (k, ⌊z.re / (2 : ℝ) ^ k⌋, ⌊z.im / (2 : ℝ) ^ k⌋)
    have hmem_q : ∀ k : ℤ, z ∈ dyadicRect 1 (q_of k) := fun k ↦ by
      rw [mem_dyadicRect_iff, one_mul]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      have h2half : (2 : ℝ) ^ k = 2 * dyadicHalfSide (q_of k) :=
        (two_mul_dyadicHalfSide (q_of k)).symm
      constructor
      · have hfl := Int.floor_le (z.re / (2 : ℝ) ^ k)
        have hlt := Int.lt_floor_add_one (z.re / (2 : ℝ) ^ k)
        have h1 : (⌊z.re / (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ) ^ k ≤ z.re := (le_div_iff₀ hpos).mp hfl
        have h2 : z.re < ((⌊z.re / (2 : ℝ) ^ k⌋ : ℝ) + 1) * (2 : ℝ) ^ k := (div_lt_iff₀ hpos).mp hlt
        rw [dyadicCenter_re]
        dsimp only [q_of] at h2half ⊢
        rw [abs_le]; constructor <;> linarith
      · have hfl := Int.floor_le (z.im / (2 : ℝ) ^ k)
        have hlt := Int.lt_floor_add_one (z.im / (2 : ℝ) ^ k)
        have h1 : (⌊z.im / (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ) ^ k ≤ z.im := (le_div_iff₀ hpos).mp hfl
        have h2 : z.im < ((⌊z.im / (2 : ℝ) ^ k⌋ : ℝ) + 1) * (2 : ℝ) ^ k := (div_lt_iff₀ hpos).mp hlt
        rw [dyadicCenter_im]
        dsimp only [q_of] at h2half ⊢
        rw [abs_le]; constructor <;> linarith
    have hq₀_F : q_of k₀ ∈ F := by
      intro w hw
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hz1 := mem_dyadicRect_iff.mp (hmem_q k₀)
      have hw5 := mem_dyadicRect_iff.mp hw
      have h2half : (2 : ℝ) ^ k₀ = 2 * dyadicHalfSide (q_of k₀) :=
        (two_mul_dyadicHalfSide (q_of k₀)).symm
      have hre : |(w - z).re| ≤ 6 * dyadicHalfSide (q_of k₀) := by
        rw [sub_re]
        calc |w.re - z.re|
            = |(w.re - (dyadicCenter (q_of k₀)).re) - (z.re - (dyadicCenter (q_of k₀)).re)| := by
              ring_nf
          _ ≤ |w.re - (dyadicCenter (q_of k₀)).re| + |z.re - (dyadicCenter (q_of k₀)).re| :=
              abs_sub _ _
          _ ≤ 5 * dyadicHalfSide (q_of k₀) + 1 * dyadicHalfSide (q_of k₀) :=
              add_le_add hw5.1 hz1.1
          _ = 6 * dyadicHalfSide (q_of k₀) := by ring
      have him : |(w - z).im| ≤ 6 * dyadicHalfSide (q_of k₀) := by
        rw [sub_im]
        calc |w.im - z.im|
            = |(w.im - (dyadicCenter (q_of k₀)).im) - (z.im - (dyadicCenter (q_of k₀)).im)| := by
              ring_nf
          _ ≤ |w.im - (dyadicCenter (q_of k₀)).im| + |z.im - (dyadicCenter (q_of k₀)).im| :=
              abs_sub _ _
          _ ≤ 5 * dyadicHalfSide (q_of k₀) + 1 * dyadicHalfSide (q_of k₀) :=
              add_le_add hw5.2 hz1.2
          _ = 6 * dyadicHalfSide (q_of k₀) := by ring
      have hnorm : ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im _
      linarith
    have hparent_q : ∀ k : ℤ, dyadicParent (q_of k) = q_of (k + 1) := fun k ↦ by
      simp only [dyadicParent, q_of, Prod.mk.injEq, true_and]
      have hfl2 : ∀ t : ℝ, ⌊t / (2 : ℝ) ^ k⌋ / 2 = ⌊t / (2 : ℝ) ^ (k + 1)⌋ := fun t ↦ by
        rw [zpow_add_one₀ two_ne_zero, ← div_div]
        set u : ℝ := t / (2 : ℝ) ^ k
        symm
        rw [Int.floor_eq_iff]
        have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
        have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
        have hdiv : 2 * (⌊u⌋ / 2) + ⌊u⌋ % 2 = ⌊u⌋ := by omega
        have hmod : ⌊u⌋ % 2 = 0 ∨ ⌊u⌋ % 2 = 1 := by omega
        have hdivR : (⌊u⌋ : ℝ) = 2 * ((⌊u⌋ / 2 : ℤ) : ℝ) + ((⌊u⌋ % 2 : ℤ) : ℝ) := by
          exact_mod_cast hdiv.symm
        rcases hmod with h0 | h1'
        · rw [h0, Int.cast_zero, add_zero] at hdivR
          constructor <;> linarith
        · rw [h1', Int.cast_one] at hdivR
          constructor <;> linarith
      exact ⟨hfl2 z.re, hfl2 z.im⟩
    let S : Set ℤ := {k : ℤ | k₀ ≤ k ∧ q_of k ∈ F}
    have hS_ne : S.Nonempty := ⟨k₀, le_rfl, hq₀_F⟩
    have hS_bdd : BddAbove S := ⟨K, fun k hk ↦ hK (q_of k) hk.2⟩
    obtain ⟨kmax, hkmax_mem, hkmax_top⟩ := Int.exists_greatest_of_bdd hS_bdd hS_ne
    have hqmax_M : q_of kmax ∈ M := by
      refine ⟨hkmax_mem.2, fun hpF ↦ ?_⟩
      rw [hparent_q kmax] at hpF
      have hle : kmax + 1 ≤ kmax := hkmax_top (kmax + 1) ⟨by linarith [hkmax_mem.1], hpF⟩
      omega
    exact mem_biUnion hqmax_M (hmem_q kmax)
  · intro q hq z hz
    apply hq.1
    rw [mem_dyadicRect_iff] at hz ⊢
    have hr := (dyadicHalfSide_pos q).le
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro w
    by_cases hex : ∃ q₁ ∈ M, w ∈ dyadicRect 2 q₁
    · obtain ⟨q₁, hq₁M, hw₁⟩ := hex
      have hscale : ∀ q₂ ∈ M, w ∈ dyadicRect 2 q₂ →
          q₁.1 - 2 ≤ q₂.1 ∧ q₂.1 ≤ q₁.1 + 2 := by
        have hstep : ∀ a b : ℤ × ℤ × ℤ, a ∈ M → b ∈ M →
            w ∈ dyadicRect 2 a → w ∈ dyadicRect 2 b → b.1 ≤ a.1 + 2 := by
          intro a b haM hbM hwa hwb
          have hnot : ¬ dyadicRect 5 (dyadicParent a) ⊆ U := haM.2
          rw [Set.not_subset] at hnot
          obtain ⟨p, hp5, hpnotU⟩ := hnot
          have hp11 : p ∈ dyadicRect 11 a := dyadicRect_five_parent_subset a hp5
          have hpnot5 : p ∉ dyadicRect 5 b := fun h ↦ hpnotU (hbM.1 h)
          rw [mem_dyadicRect_iff] at hp11 hwa hwb hpnot5
          push Not at hpnot5
          have hra := dyadicHalfSide_pos a
          have hrb := dyadicHalfSide_pos b
          have h3rb : 3 * dyadicHalfSide b < 13 * dyadicHalfSide a := by
            by_cases hre : 5 * dyadicHalfSide b < |p.re - (dyadicCenter b).re|
            · have h1 : p.re - (dyadicCenter b).re =
                  (p.re - (dyadicCenter a).re) - (w.re - (dyadicCenter a).re) +
                    (w.re - (dyadicCenter b).re) := by ring
              have htri1 := abs_add_le
                ((p.re - (dyadicCenter a).re) - (w.re - (dyadicCenter a).re))
                (w.re - (dyadicCenter b).re)
              have htri2 := abs_sub (p.re - (dyadicCenter a).re) (w.re - (dyadicCenter a).re)
              rw [← h1] at htri1
              linarith [hp11.1, hwa.1, hwb.1]
            · have him : 5 * dyadicHalfSide b < |p.im - (dyadicCenter b).im| :=
                hpnot5 (not_lt.mp hre)
              have h1 : p.im - (dyadicCenter b).im =
                  (p.im - (dyadicCenter a).im) - (w.im - (dyadicCenter a).im) +
                    (w.im - (dyadicCenter b).im) := by ring
              have htri1 := abs_add_le
                ((p.im - (dyadicCenter a).im) - (w.im - (dyadicCenter a).im))
                (w.im - (dyadicCenter b).im)
              have htri2 := abs_sub (p.im - (dyadicCenter a).im) (w.im - (dyadicCenter a).im)
              rw [← h1] at htri1
              linarith [hp11.2, hwa.2, hwb.2]
          by_contra hgt
          push Not at hgt
          have hge : a.1 + 2 ≤ b.1 - 1 := by omega
          have hpow : (2 : ℝ) ^ (a.1 + 2) ≤ dyadicHalfSide b :=
            zpow_le_zpow_right₀ one_le_two hge
          have h8 : (2 : ℝ) ^ (a.1 + 2) = 8 * dyadicHalfSide a := by
            dsimp only [dyadicHalfSide]
            calc (2 : ℝ) ^ (a.1 + 2) = (2 : ℝ) ^ ((a.1 - 1) + 3) := by congr 1; omega
              _ = (2 : ℝ) ^ (a.1 - 1) * (2 : ℝ) ^ (3 : ℤ) := zpow_add₀ two_ne_zero _ _
              _ = 8 * (2 : ℝ) ^ (a.1 - 1) := by norm_num; ring
          linarith
        intro q₂ hq₂M hw₂
        exact ⟨by linarith [hstep q₂ q₁ hq₂M hq₁M hw₂ hw₁], hstep q₁ q₂ hq₁M hq₂M hw₁ hw₂⟩
      let boxAt : ℤ → Finset (ℤ × ℤ × ℤ) := fun k ↦
        let mx : ℤ := ⌊w.re / (2 : ℝ) ^ k⌋
        let my : ℤ := ⌊w.im / (2 : ℝ) ^ k⌋
        ({k} : Finset ℤ) ×ˢ ((Finset.Icc (mx - 1) (mx + 1)) ×ˢ (Finset.Icc (my - 1) (my + 1)))
      let Sfin : Finset (ℤ × ℤ × ℤ) := (Finset.Icc (q₁.1 - 2) (q₁.1 + 2)).biUnion boxAt
      have hcard3 : ∀ m : ℤ, (Finset.Icc (m - 1) (m + 1)).card = 3 := fun m ↦ by
        rw [Int.card_Icc]; omega
      have hcard : Sfin.card ≤ 45 := by
        calc Sfin.card ≤ ∑ k ∈ Finset.Icc (q₁.1 - 2) (q₁.1 + 2), (boxAt k).card :=
              Finset.card_biUnion_le
          _ = ∑ _k ∈ Finset.Icc (q₁.1 - 2) (q₁.1 + 2), 9 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [boxAt, hcard3]
          _ = (Finset.Icc (q₁.1 - 2) (q₁.1 + 2)).card * 9 := by simp
          _ = 45 := by rw [Int.card_Icc]; omega
      have hsub : ∀ q : M, w ∈ dyadicRect 2 q.1 → q.1 ∈ Sfin := fun q hqw ↦ by
        obtain ⟨hk1, hk2⟩ := hscale q.1 q.2 hqw
        rw [Finset.mem_biUnion]
        refine ⟨q.1.1, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
        rw [mem_dyadicRect_iff, two_mul_dyadicHalfSide, dyadicCenter_re, dyadicCenter_im] at hqw
        have hpos : (0 : ℝ) < (2 : ℝ) ^ q.1.1 := zpow_pos two_pos _
        have hcoord : ∀ (t : ℝ) (m : ℤ),
            |t - ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1.1| ≤ (2 : ℝ) ^ q.1.1 →
            ⌊t / (2 : ℝ) ^ q.1.1⌋ - 1 ≤ m ∧ m ≤ ⌊t / (2 : ℝ) ^ q.1.1⌋ + 1 := fun t m hm ↦ by
          rw [abs_le] at hm
          have h1 : (m : ℝ) - 1 / 2 ≤ t / (2 : ℝ) ^ q.1.1 := by
            rw [le_div_iff₀ hpos]; linarith [hm.1]
          have h2 : t / (2 : ℝ) ^ q.1.1 ≤ (m : ℝ) + 3 / 2 := by
            rw [div_le_iff₀ hpos]; linarith [hm.2]
          have hfl1 := Int.floor_le (t / (2 : ℝ) ^ q.1.1)
          have hfl2 := Int.lt_floor_add_one (t / (2 : ℝ) ^ q.1.1)
          have hl : ((⌊t / (2 : ℝ) ^ q.1.1⌋ : ℝ) - 2) < (m : ℝ) := by linarith
          have hr : (m : ℝ) < ((⌊t / (2 : ℝ) ^ q.1.1⌋ : ℝ) + 2) := by linarith
          have hl' : ⌊t / (2 : ℝ) ^ q.1.1⌋ - 2 < m := by exact_mod_cast hl
          have hr' : m < ⌊t / (2 : ℝ) ^ q.1.1⌋ + 2 := by exact_mod_cast hr
          omega
        have hm1 := hcoord w.re q.1.2.1 hqw.1
        have hm2 := hcoord w.im q.1.2.2 hqw.2
        simp only [boxAt, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
        exact ⟨trivial, hm1, hm2⟩
      calc ∑' q : M, (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
          ≤ ∑' q : M, (if q.1 ∈ Sfin then (1 : ℝ≥0∞) else 0) :=
            tsum_le_tsum fun q ↦ by
              by_cases hqw : w ∈ dyadicRect 2 q.1
              · simp [hqw, hsub q hqw]
              · simp [hqw]
        _ ≤ ∑' q : ℤ × ℤ × ℤ, (if q ∈ Sfin then (1 : ℝ≥0∞) else 0) :=
            tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ M)))
              (fun q ↦ if q ∈ Sfin then (1 : ℝ≥0∞) else 0)
        _ = ∑ q ∈ Sfin, (1 : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := Sfin) (fun q hq ↦ by simp [hq])]
            exact Finset.sum_congr rfl fun q hq ↦ by simp [hq]
        _ = (Sfin.card : ℝ≥0∞) := by simp
        _ ≤ 45 := by exact_mod_cast hcard
    · push Not at hex
      have hzero : ∀ q : M, (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) w = 0 :=
        fun q ↦ indicator_of_notMem (hex q.1 q.2) _
      simp [hzero]

/-- Quantitative area-energy inequality on bounded open subsets `U ⊆ Ω`:
`volume (f '' U) ≤ 184320 * ∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2`. -/
theorem volume_image_isOpen_le_lintegral_fderiv_sq {Ω Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    {f : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    (hacl : IsACLOn Ω f) (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUΩ : U ⊆ Ω) :
    volume (f '' U) ≤ 184320 * ∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 := by
  obtain ⟨M, hcov, hsubU, hoverlap⟩ := exists_whitney_dyadic_cover hU hUbdd
  have hF2 : Measurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ₑ ^ 2) :=
    ((measurable_fderiv ℝ f).eNorm).pow_const 2
  have hrect_meas : ∀ q : ℤ × ℤ × ℤ, MeasurableSet (dyadicRect 2 q) := fun q ↦
    (isClosed_closedComplexRect _ _ _ _).measurableSet
  have hcov_img : f '' U ⊆ ⋃ q : M, f '' dyadicRect 1 q.1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hqM, hzq⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion.mpr ⟨⟨q, hqM⟩, z, hzq, rfl⟩
  calc volume (f '' U)
      ≤ volume (⋃ q : M, f '' dyadicRect 1 q.1) := measure_mono hcov_img
    _ ≤ ∑' q : M, volume (f '' dyadicRect 1 q.1) := measure_iUnion_le _
    _ ≤ ∑' q : M, (4096 * ∫⁻ z in dyadicRect 2 q.1, ‖fderiv ℝ f z‖ₑ ^ 2) := by
        refine tsum_le_tsum fun q ↦ ?_
        have h1 : dyadicRect 1 q.1 = closedComplexRect
            ((dyadicCenter q.1).re - dyadicHalfSide q.1)
            ((dyadicCenter q.1).re + dyadicHalfSide q.1)
            ((dyadicCenter q.1).im - dyadicHalfSide q.1)
            ((dyadicCenter q.1).im + dyadicHalfSide q.1) := by
          simp [dyadicRect]
        rw [h1]
        exact volume_image_square_le_lintegral_fderiv_sq hΩ' e he hacl hdiff
          (dyadicCenter q.1) (dyadicHalfSide_pos q.1) ((hsubU q.1 q.2).trans hUΩ)
    _ = 4096 * ∑' q : M, ∫⁻ z in U,
          (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * ‖fderiv ℝ f z‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun q ↦ ?_
        have heq : (fun z ↦ (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
            ‖fderiv ℝ f z‖ₑ ^ 2) =
            (dyadicRect 2 q.1).indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ ^ 2) := by
          ext z; by_cases hz : z ∈ dyadicRect 2 q.1 <;> simp [hz]
        rw [heq, lintegral_indicator (hrect_meas q.1), Measure.restrict_restrict (hrect_meas q.1),
          inter_eq_self_of_subset_left (hsubU q.1 q.2)]
    _ = 4096 * ∫⁻ z in U,
          (∑' q : M, (dyadicRect 2 q.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) *
            ‖fderiv ℝ f z‖ₑ ^ 2 := by
        congr 1
        rw [← lintegral_tsum]
        · refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.tsum_mul_right]
        · intro q
          exact ((measurable_const.indicator (hrect_meas q.1)).mul hF2).aemeasurable
    _ ≤ 4096 * ∫⁻ z in U, 45 * ‖fderiv ℝ f z‖ₑ ^ 2 := by
        gcongr with z
        exact hoverlap z
    _ = 184320 * ∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ hF2, ← mul_assoc]; norm_num

/-- **Lusin's condition `(N)`** for planar `W^{1,2}_{loc}` homeomorphisms: if `f` restricts to a
homeomorphism `Ω ≃ₜ Ω'` between open planar sets, is `IsACLOn Ω f`, has locally `L²` Fréchet
derivative on `Ω`, and is `ℝ`-differentiable a.e. on `Ω`, then `f` maps every Lebesgue-null
subset `N ⊆ Ω` to a Lebesgue-null set `f '' N`. -/
theorem volume_image_eq_zero_of_acl {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {f : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    (hacl : IsACLOn Ω f)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {N : Set ℂ} (hNΩ : N ⊆ Ω) (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  have hball_null : ∀ z ∈ Ω, ∀ r : ℝ, closedBall z r ⊆ Ω →
      volume (f '' (N ∩ ball z r)) = 0 := by
    intro z _ r hcb
    have hint : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ f w‖ ^ 2) (ball z r) volume :=
      (hloc.integrableOn_compact_subset hcb (isCompact_closedBall z r)).mono_set
        ball_subset_closedBall
    have hfin : ∫⁻ w in ball z r, ‖fderiv ℝ f w‖ₑ ^ 2 ≠ ⊤ := by
      have h1 := hint.hasFiniteIntegral.ne
      simpa only [HasFiniteIntegral, eNorm_pow, Real.eNorm_eq_ofReal (norm_nonneg _),
        ofReal_norm] using h1
    have hN0 : volume (N ∩ ball z r) = 0 := measure_mono_null inter_subset_left hN
    have hex : ∀ n : ℕ, ∃ U : Set ℂ, IsOpen U ∧ N ∩ ball z r ⊆ U ∧ U ⊆ ball z r ∧
        volume U < (n + 1 : ℝ≥0∞)⁻¹ := fun n ↦ by
      have hpos : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
      obtain ⟨V, hNV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_add (μ := volume) (N ∩ ball z r)
        (by rw [hN0]; simp) hpos.ne'
      rw [hN0, zero_add] at hVlt
      exact ⟨V ∩ ball z r, hVopen.inter isOpen_ball, subset_inter hNV inter_subset_right,
        inter_subset_right, (measure_mono inter_subset_left).trans_lt hVlt⟩
    choose U hU_open hNU hU_ball hU_vol using hex
    have htend_vol : Tendsto (fun n ↦ (volume.restrict (ball z r)) (U n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ bot_le) fun n ↦ ?_
      rw [Measure.restrict_apply (hU_open n).measurableSet,
        inter_eq_self_of_subset_left (hU_ball n)]
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using (hU_vol n).le
    have htend_int : Tendsto (fun n ↦ ∫⁻ w in U n, ‖fderiv ℝ f w‖ₑ ^ 2) atTop (𝓝 0) := by
      have h := tendsto_setLIntegral_zero (μ := volume.restrict (ball z r)) hfin htend_vol
      refine h.congr fun n ↦ ?_
      rw [Measure.restrict_restrict (hU_open n).measurableSet,
        inter_eq_self_of_subset_left (hU_ball n)]
    have hle : ∀ n : ℕ, volume (f '' (N ∩ ball z r)) ≤
        184320 * ∫⁻ w in U n, ‖fderiv ℝ f w‖ₑ ^ 2 := fun n ↦
      (measure_mono (image_mono (hNU n))).trans
        (volume_image_isOpen_le_lintegral_fderiv_sq hΩ' e he hacl hdiff (hU_open n)
          (isBounded_ball.subset (hU_ball n))
          ((hU_ball n).trans (ball_subset_closedBall.trans hcb)))
    have htend_rhs : Tendsto (fun n ↦ 184320 * ∫⁻ w in U n, ‖fderiv ℝ f w‖ₑ ^ 2) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul htend_int (Or.inr (by norm_num : (184320 : ℝ≥0∞) ≠ ⊤)))
    exact le_antisymm (ge_of_tendsto' htend_rhs hle) zero_le
  let B : Set (Set ℂ) := {s | ∃ z ∈ Ω, ∃ r : ℝ, closedBall z r ⊆ Ω ∧ s = ball z r}
  have hcov : Ω ⊆ ⋃ s ∈ B, s := fun z hz ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
    exact mem_biUnion ⟨z, hz, ε / 2,
      (closedBall_subset_ball (half_lt_self hε)).trans hball, rfl⟩
      (mem_ball_self (half_pos hε))
  obtain ⟨C, hC_count, hC_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s : B ↦ s.1) (fun ⟨s, ⟨z, _, r, _, hs⟩⟩ ↦ hs ▸ isOpen_ball)
  have hN_sub : N ⊆ ⋃ s ∈ C, N ∩ s.1 := fun z hz ↦ by
    have hz' : z ∈ ⋃ s : B, s.1 := by
      rw [iUnion_coe_set]; exact hcov (hNΩ hz)
    rw [← hC_cov] at hz'
    obtain ⟨s, hsC, hzs⟩ := mem_iUnion₂.mp hz'
    exact mem_biUnion hsC ⟨hz, hzs⟩
  have himg_sub : f '' N ⊆ ⋃ s ∈ C, f '' (N ∩ s.1) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hsC, hzs⟩ := mem_iUnion₂.mp (hN_sub hz)
    exact mem_biUnion hsC ⟨z, hzs, rfl⟩
  refine measure_mono_null himg_sub (measure_biUnion_null_iff hC_count |>.mpr fun s _ ↦ ?_)
  rcases s.2 with ⟨z, hz, r, hcb, hs⟩
  rw [hs]
  exact hball_null z hz r hcb

end WhitneyLusinN

end Complex
