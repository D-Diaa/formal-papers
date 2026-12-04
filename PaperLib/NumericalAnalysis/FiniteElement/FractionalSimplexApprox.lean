module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate
public import PaperLib.NumericalAnalysis.FiniteElement.TensorHDiv

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Fractional and Integer Slobodeckij–Sobolev Polynomial Approximation on Shape-Regular Simplices

Establishes local and broken-mesh polynomial approximation estimates in the real-order
Slobodeckij–Sobolev scale `H^s(Ω)` (`s > 0`) on shape-regular `d`-simplices (`d ≥ 1`) entirely
under standard Lean axioms:

1. Canonical linear isometry `iteratedGradientToMultilinear` identifying
   `TauCeti.IteratedGradient E j` with `ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ`,
   mapping `TauCeti.iteratedGradientChain f j` to `iteratedFDeriv ℝ (j + 1) f`.
2. Banach-space fractional Gagliardo–Poincaré inequality on shape-regular `d`-simplices.
3. Matching the simplex average of the top weak derivative `Wkp.iteratedGradient j u` by a
   homogeneous degree-`(j + 1)` polynomial, yielding local `H^{j+1+θ}` polynomial approximation.
4. Unified broken-simplex `L²` approximation of order `min s (k + 1)` for all `s > 0`, `k : ℕ`,
   and `d ≥ 1`.

## Main definitions

* `PaperLib.FiniteElement.iteratedGradientToMultilinear`: canonical linear isometry equivalence
  from `TauCeti.IteratedGradient E j` to `ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ`.

## Main results

* `PaperLib.FiniteElement.iteratedGradientToMultilinear_iteratedGradientChain`
* `PaperLib.FiniteElement.lintegral_norm_sub_setAverage_sq_le_gagliardo`
* `PaperLib.FiniteElement.exists_poly_sub_iteratedGradient_eq_setAverage`
* `PaperLib.FiniteElement.exists_simplex_sobolev_poly_approx_fractional`
* `PaperLib.FiniteElement.exists_broken_poly_sobolev_approx_of_disjoint_simplices`
* `PaperLib.FiniteElement.exists_broken_poly_lp_sobolev_approx`

## References

* A. Ern and J.-L. Guermond, *Theory and Practice of Finite Elements*, Applied Mathematical
  Sciences, vol. 159, Springer-Verlag, New York, 2004, Proposition 1.135, ISBN 0-387-20574-8,
  zbMATH 1059.65103.
* D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer
  Series in Computational Mathematics, vol. 44, Springer, Heidelberg, 2013, Proposition 2.5.1,
  ISBN 978-3-642-36518-8, DOI `10.1007/978-3-642-36519-5`, zbMATH 1277.65092.
-/

public section

noncomputable section

open Bornology Filter FiniteElement MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.FiniteElement

/-! ### 1. Canonical Isometry Between Iterated Gradients and Multilinear Derivatives -/

section IteratedGradientMultilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def postcompLIE {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (e : F₁ ≃ₗᵢ[ℝ] F₂) :
    (E →L[ℝ] F₁) ≃ₗᵢ[ℝ] (E →L[ℝ] F₂) where
  toFun A := (e : F₁ →L[ℝ] F₂).comp A
  invFun B := (e.symm : F₂ →L[ℝ] F₁).comp B
  map_add' A₁ A₂ := ContinuousLinearMap.comp_add _ A₁ A₂
  map_smul' c A := ContinuousLinearMap.comp_smul _ c A
  left_inv A := by ext x; exact e.symm_apply_apply (A x)
  right_inv B := by ext x; exact e.apply_symm_apply (B x)
  norm_map' A := by
    change ‖(e : F₁ →L[ℝ] F₂).comp A‖ = ‖A‖
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
        rw [ContinuousLinearMap.comp_apply]
        change ‖e (A x)‖ ≤ ‖A‖ * ‖x‖
        rw [e.norm_map]
        exact A.le_opNorm x)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    have h1 := ((e : F₁ →L[ℝ] F₂).comp A).le_opNorm x
    rw [ContinuousLinearMap.comp_apply] at h1
    change ‖e (A x)‖ ≤ _ at h1
    rwa [e.norm_map] at h1

/-- Canonical linear isometry equivalence identifying `TauCeti.IteratedGradient E j` with
continuous `(j + 1)`-linear real forms on `E`. -/
def iteratedGradientToMultilinear :
    (j : ℕ) → TauCeti.IteratedGradient E j ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ
  | 0 => (InnerProductSpace.toDual ℝ E).trans (continuousMultilinearCurryFin1 ℝ E ℝ).symm
  | j + 1 =>
      (postcompLIE (iteratedGradientToMultilinear j)).trans
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) ↦ E) ℝ).symm

/-- For a `C^{j+1}` scalar function `f` at `x`, `iteratedGradientToMultilinear j` maps the `j`-th
iterated gradient `iteratedGradientChain f j x` to `iteratedFDeriv ℝ (j + 1) f x`. -/
theorem iteratedGradientToMultilinear_iteratedGradientChain :
    ∀ (j : ℕ) {f : E → ℝ} {x : E}, ContDiffAt ℝ (j + 1 : ℕ) f x →
      iteratedGradientToMultilinear (E := E) j (iteratedGradientChain f j x) =
        iteratedFDeriv ℝ (j + 1) f x
  | 0, f, x, _ => by
      ext v
      simp [iteratedGradientToMultilinear, iteratedGradientChain_zero, gradient,
        iteratedFDeriv_one_apply]
  | j + 1, f, x, hf => by
      have hev : (fun y ↦
            iteratedGradientToMultilinear (E := E) j (iteratedGradientChain f j y)) =ᶠ[𝓝 x]
          iteratedFDeriv ℝ (j + 1) f := by
        filter_upwards [hf.eventually (by simp)] with y hy
        exact iteratedGradientToMultilinear_iteratedGradientChain j (hy.of_le (by norm_cast; omega))
      have hcomp : ((iteratedGradientToMultilinear (E := E) j : _ →L[ℝ] _).comp
            (fderiv ℝ (iteratedGradientChain f j) x)) =
          fderiv ℝ (fun y ↦
            iteratedGradientToMultilinear (E := E) j (iteratedGradientChain f j y)) x :=
        ((iteratedGradientToMultilinear (E := E) j).toContinuousLinearEquiv.comp_fderiv).symm
      rw [iteratedGradientChain_succ, iteratedGradientToMultilinear,
        LinearIsometryEquiv.trans_apply]
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) ↦ E) ℝ).symm
        ((iteratedGradientToMultilinear (E := E) j : _ →L[ℝ] _).comp
          (fderiv ℝ (iteratedGradientChain f j) x)) = iteratedFDeriv ℝ (j + 2) f x
      rw [hcomp, hev.fderiv_eq, iteratedFDeriv_succ_eq_comp_left]
      rfl

end IteratedGradientMultilinear

/-! ### 2. Banach-Space Fractional Gagliardo–Poincaré Inequality on a Shape-Regular Simplex -/

section FractionalGagliardoPoincare

private lemma lp_norm_sq_eq_integral_norm_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (g : Lp F 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hlint : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
  have hnn : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, one_div, hlint]
  rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma sq_integral_le_measureReal_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ} (hh : MemLp h 2 μ) :
    (∫ y, h y ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ y, h y ^ 2 ∂μ := by
  have hint1 : Integrable h μ := hh.integrable one_le_two
  have hint2 : Integrable (fun y ↦ h y ^ 2) μ := hh.integrable_sq
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with h0 | hpos
  · have hμ0 : μ = 0 := by
      have h0' : (μ Set.univ).toReal = 0 := by simpa [Measure.real_def] using h0.symm
      rw [ENNReal.toReal_eq_zero_iff] at h0'
      exact Measure.measure_univ_eq_zero.mp (h0'.resolve_right (measure_ne_top μ _))
    simp [hμ0]
  · let c : ℝ := (μ.real Set.univ)⁻¹ * ∫ y, h y ∂μ
    have hexp : ∀ y, (h y - c) ^ 2 = h y ^ 2 - 2 * c * h y + c ^ 2 := fun y ↦ by ring
    have hnn : 0 ≤ ∫ y, (h y - c) ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
    have hint_sub : Integrable (fun y ↦ h y ^ 2 - 2 * c * h y) μ :=
      hint2.sub (hint1.const_mul (2 * c))
    rw [show (fun y ↦ (h y - c) ^ 2) = fun y ↦ (h y ^ 2 - 2 * c * h y) + c ^ 2 from funext hexp,
      integral_add hint_sub (integrable_const _),
      integral_sub hint2 (hint1.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul] at hnn
    have hmul := mul_nonneg hpos.le hnn
    have hc_eq : μ.real Set.univ * c = ∫ y, h y ∂μ := by
      dsimp only [c]; field_simp [hpos.ne']
    nlinarith [hc_eq]

/-- **Banach-space fractional Gagliardo–Poincaré inequality on a shape-regular `d`-simplex**:
for every `σ`-shape-regular `d`-simplex `T` (`d ≥ 1`, `σ > 0`), `θ ≥ 0`, and `g ∈ L²(U_T; F)`,
the squared `L²` deviation of `g` from its cell average is controlled by
`(σ^d / ω_d) * (diam T)^{2θ}` times the `θ`-Gagliardo energy of `g` on `U_T`. -/
theorem lintegral_norm_sub_setAverage_sq_le_gagliardo {d : ℕ} [NeZero d]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {σ θ : ℝ} (hσ_pos : 0 < σ) (hθ : 0 ≤ θ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hσ : IsShapeRegularSimplex T σ)
    (g : Lp F 2 (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫⁻ x in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
      ‖g x - ⨍ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))), g y ∂volume‖ₑ ^ (2 : ℝ)
        ∂volume ≤
    ENNReal.ofReal
        (σ ^ d / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (Metric.diam T.closedInterior) ^ (2 * θ)) *
      ∫⁻ x in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
          ‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict U
  have hU_bdd : IsBounded U := isBounded_simplexOpens T
  have hU_ne : volume U ≠ 0 := volume_simplexOpens_ne_zero T
  have hU_lt : volume U < ⊤ := hU_bdd.measure_lt_top
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos hU_ne hU_lt.ne
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hU_lt⟩
  have hg_mem : MemLp (g : EuclideanSpace ℝ (Fin d) → F) 2 μ := Lp.memLp g
  have hg_int : Integrable (g : EuclideanSpace ℝ (Fin d) → F) μ := hg_mem.integrable one_le_two
  let hT : ℝ := Metric.diam T.closedInterior
  have hhT_pos : 0 < hT := diam_closedInterior_pos T
  have h_pt : ∀ x ∈ U,
      ‖g x - ⨍ y in U, g y ∂volume‖ₑ ^ (2 : ℝ) ≤
        (volume U)⁻¹ * (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) *
          ∫⁻ y in U, ‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume := by
    intro x hx
    have hdiff_eq : g x - ⨍ y in U, g y ∂volume =
        (volume.real U)⁻¹ • ∫ y in U, (g x - g y) ∂volume := by
      rw [setAverage_eq, integral_sub (integrable_const _) hg_int, integral_const,
        show (volume.restrict U).real Set.univ = volume.real U from by simp [Measure.real_def],
        smul_sub, smul_smul, inv_mul_cancel₀ hU_pos.ne', one_smul]
    have hnorm1 : ‖g x - ⨍ y in U, g y ∂volume‖ ≤
        (volume.real U)⁻¹ * ∫ y in U, ‖g x - g y‖ ∂volume := by
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hU_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hU_pos.le)
    have hmem_x : MemLp (fun y ↦ ‖g x - g y‖) 2 μ := ((memLp_const (g x)).sub hg_mem).norm
    have hcs := sq_integral_le_measureReal_mul_integral_sq hmem_x
    have hμ_univ : μ.real Set.univ = volume.real U := by simp [μ, Measure.real_def]
    rw [hμ_univ] at hcs
    have hnorm2 : ‖g x - ⨍ y in U, g y ∂volume‖ ^ 2 ≤
        (volume.real U)⁻¹ * ∫ y in U, ‖g x - g y‖ ^ 2 ∂volume := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      rw [mul_pow, inv_pow] at hsq1
      calc ‖g x - ⨍ y in U, g y ∂volume‖ ^ 2
          ≤ (volume.real U ^ 2)⁻¹ * (∫ y in U, ‖g x - g y‖ ∂volume) ^ 2 := hsq1
        _ ≤ (volume.real U ^ 2)⁻¹ * (volume.real U * ∫ y in U, ‖g x - g y‖ ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (volume.real U)⁻¹ * ∫ y in U, ‖g x - g y‖ ^ 2 ∂volume := by
            field_simp [hU_pos.ne']
    have hlhs_eq : ‖g x - ⨍ y in U, g y ∂volume‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖g x - ⨍ y in U, g y ∂volume‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
    have hint_sq : ∫⁻ y in U, ‖g x - g y‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal (∫ y in U, ‖g x - g y‖ ^ 2 ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hmem_x.integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun y ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
    have hinv_eq : ENNReal.ofReal (volume.real U)⁻¹ = (volume U)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hU_pos, Measure.real_def, ENNReal.ofReal_toReal hU_lt.ne]
    have hstep1 : ‖g x - ⨍ y in U, g y ∂volume‖ₑ ^ (2 : ℝ) ≤
        (volume U)⁻¹ * ∫⁻ y in U, ‖g x - g y‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [hlhs_eq, hint_sq, ← hinv_eq,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hU_pos.le)]
      exact ENNReal.ofReal_le_ofReal hnorm2
    have hstep2 : ∫⁻ y in U, ‖g x - g y‖ₑ ^ (2 : ℝ) ∂volume ≤
        (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) *
          ∫⁻ y in U, ‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top)]
      refine setLIntegral_mono_ae' (simplexOpens T).isOpen.measurableSet
        (Filter.Eventually.of_forall fun y hy ↦ ?_)
      by_cases hxy : x = y
      · simp [hxy]
      · have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hdist_le : ‖x - y‖ ≤ hT := by
          have hxK : x ∈ T.closedInterior := interior_subset ((coe_simplexOpens T) ▸ hx)
          have hyK : y ∈ T.closedInterior := interior_subset ((coe_simplexOpens T) ▸ hy)
          simpa only [dist_eq_norm] using
            Metric.dist_le_diam_of_mem (isCompact_closedInterior T).isBounded hxK hyK
        have hpow_ne0 : ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ≠ 0 := by
          rw [← ofReal_norm]
          exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdist_pos) ENNReal.ofReal_ne_top).ne'
        have hpow_ntop : ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ≠ ⊤ := by
          rw [← ofReal_norm]
          exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
        have hpow_le : ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ≤ (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) := by
          rw [← ofReal_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist_le) (by positivity)
        calc ‖g x - g y‖ₑ ^ (2 : ℝ)
            = ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) *
                (‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ)) := by
              rw [mul_comm, ENNReal.div_mul_cancel hpow_ne0 hpow_ntop]
          _ ≤ (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) *
                (‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ)) :=
              mul_le_mul_of_nonneg_right hpow_le zero_le
    exact hstep1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstep2 zero_le)
  have hconst_ntop : (volume U)⁻¹ * (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hU_ne)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hbound : ∫⁻ x in U, ‖g x - ⨍ y in U, g y ∂volume‖ₑ ^ (2 : ℝ) ∂volume ≤
      (volume U)⁻¹ * (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) *
        ∫⁻ x in U, ∫⁻ y in U,
          ‖g x - g y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume := by
    rw [← lintegral_const_mul' _ _ hconst_ntop]
    exact setLIntegral_mono_ae' (simplexOpens T).isOpen.measurableSet
      (Filter.Eventually.of_forall h_pt)
  have hball_vol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (Metric.isBounded_ball.measure_lt_top).ne
  have hU_ge : (simplexInradius T) ^ d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume.real U := by
    have hsub : Metric.ball (simplexIncenter T) (simplexInradius T) ⊆ U := by
      rw [show U = interior T.closedInterior from coe_simplexOpens T]
      exact interior_maximal (Metric.ball_subset_closedBall.trans
        (closedBall_simplexIncenter_subset_closedInterior T)) Metric.isOpen_ball
    have hball_eq : volume.real (Metric.ball (simplexIncenter T) (simplexInradius T)) =
        (simplexInradius T) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.real_def, Measure.addHaar_ball volume (simplexIncenter T)
        (simplexInradius_pos T).le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (simplexInradius_pos T).le d), Measure.real_def]
    exact hball_eq ▸ measureReal_mono hsub hU_lt.ne
  have hcoeff_real : hT ^ d / volume.real U ≤
      σ ^ d / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hpow_le : hT ^ d ≤ σ ^ d * (simplexInradius T) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hhT_pos.le hσ d
    rw [div_le_div_iff₀ hU_pos hball_vol_pos]
    calc hT ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        ≤ (σ ^ d * (simplexInradius T) ^ d) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          mul_le_mul_of_nonneg_right hpow_le hball_vol_pos.le
      _ = σ ^ d * ((simplexInradius T) ^ d *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by ring
      _ ≤ σ ^ d * volume.real U := mul_le_mul_of_nonneg_left hU_ge (by positivity)
  have hconst_le : (volume U)⁻¹ * (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) ≤
      ENNReal.ofReal (σ ^ d / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        hT ^ (2 * θ)) := by
    have hrpow : (ENNReal.ofReal hT) ^ ((d : ℝ) + 2 * θ) =
        ENNReal.ofReal (hT ^ d * hT ^ (2 * θ)) := by
      rw [ENNReal.ofReal_rpow_of_pos hhT_pos, Real.rpow_add hhT_pos, Real.rpow_natCast]
    have hinv_eq : (volume U)⁻¹ = ENNReal.ofReal (volume.real U)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hU_pos, Measure.real_def, ENNReal.ofReal_toReal hU_lt.ne]
    rw [hrpow, hinv_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hU_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (volume.real U)⁻¹ * (hT ^ d * hT ^ (2 * θ))
        = (hT ^ d / volume.real U) * hT ^ (2 * θ) := by ring
      _ ≤ σ ^ d / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * hT ^ (2 * θ) :=
          mul_le_mul_of_nonneg_right hcoeff_real (Real.rpow_nonneg hhT_pos.le _)
  exact hbound.trans (mul_le_mul_of_nonneg_right hconst_le zero_le)

end FractionalGagliardoPoincare

/-! ### 3. Top-Derivative Average Matching and Local Fractional Simplex Approximation -/

section LocalFractionalApprox

variable {d : ℕ}

/-- Given `u ∈ W^{j+1,2}(U_T)` on a `d`-simplex `T`, there exist a polynomial `P` of total degree
at most `j + 1` and its Sobolev representative `pWkp ∈ W^{j+1,2}(U_T)` whose top weak derivative
equals the cell average `⨍ y in U_T, Wkp.iteratedGradient j u y` almost everywhere on `U_T`. -/
theorem exists_poly_sub_iteratedGradient_eq_setAverage [NeZero d] (j : ℕ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpens T) 2 (j + 1)) :
    ∃ P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (j + 1),
      ∃ pWkp : TauCeti.Wkp volume (simplexOpens T) 2 (j + 1),
        (TauCeti.Wkp.value (j + 1) pWkp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (simplexOpens T)] P ∧
        (TauCeti.Wkp.iteratedGradient j pWkp :
          EuclideanSpace ℝ (Fin d) → TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j) =ᵐ[
          volume.restrict (simplexOpens T)]
          (fun _ ↦ ⨍ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.Wkp.iteratedGradient j u y ∂volume) := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := simplexOpens T
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))
  have hU_bdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) := isBounded_simplexOpens T
  have hU_lt : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hU_bdd.measure_lt_top
  have hU_pos : 0 < volume.real (U : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (volume_simplexOpens_ne_zero T) hU_lt.ne
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hU_lt⟩
  let Φ := iteratedGradientToMultilinear (E := EuclideanSpace ℝ (Fin d)) j
  let G_avg : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j :=
    ⨍ y in (U : Set _), TauCeti.Wkp.iteratedGradient j u y ∂volume
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ := Φ G_avg
  have hA_symm : ∀ (σ : Equiv.Perm (Fin (j + 1))) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin d)),
      A (v ∘ σ) = A v := by
    obtain ⟨seq, f, hf_cd, hseq_ae, hseq_lim⟩ :=
      TauCeti.Wkp.exists_contDiffOn_approximation (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (j + 1) u
    have hgrad_lim : Tendsto (fun n ↦ TauCeti.Wkp.iteratedGradient j (seq n)) atTop
        (𝓝 (TauCeti.Wkp.iteratedGradient j u)) := by
      have h :=
        ((TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := 2) j).continuous.tendsto
          u).comp hseq_lim
      rw [TauCeti.Wkp.iteratedGradientL_apply] at h
      exact h.congr fun n ↦ TauCeti.Wkp.iteratedGradientL_apply j (seq n)
    have havg_bound : ∀ n,
        ‖(⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) - G_avg‖ ≤
          (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
            Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) *
            ‖TauCeti.Wkp.iteratedGradient j (seq n) - TauCeti.Wkp.iteratedGradient j u‖ := by
      intro n
      let g_n := TauCeti.Wkp.iteratedGradient j (seq n)
      let g_u := TauCeti.Wkp.iteratedGradient j u
      have hsub_avg : (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), g_n y ∂volume) - G_avg =
          (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))⁻¹ •
            ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))), (g_n - g_u) y ∂volume := by
        dsimp only [G_avg]
        rw [setAverage_eq, setAverage_eq, ← smul_sub,
          ← integral_sub ((Lp.memLp g_n).integrable one_le_two)
            ((Lp.memLp g_u).integrable one_le_two)]
        congr 1; exact integral_congr_ae ((Lp.coeFn_sub g_n g_u).symm.mono fun x hx ↦ hx)
      rw [hsub_avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hU_pos.le)]
      have hcs := sq_integral_le_measureReal_mul_integral_sq (Lp.memLp (g_n - g_u)).norm
      have hμ_univ : μ.real Set.univ = volume.real (U : Set (EuclideanSpace ℝ (Fin d))) := by
        simp [μ, Measure.real_def]
      rw [hμ_univ] at hcs
      have hlp2 : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))), ‖(g_n - g_u) y‖ ^ 2 ∂volume =
          ‖g_n - g_u‖ ^ 2 :=
        (lp_norm_sq_eq_integral_norm_sq (g_n - g_u)).symm
      have hint_le : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))), ‖(g_n - g_u) y‖ ∂volume ≤
          Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) * ‖g_n - g_u‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt hU_pos.le, ← hlp2]; exact hcs
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_le)
        (inv_nonneg.mpr hU_pos.le)
    have havg_lim : Tendsto (fun n ↦ ⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) atTop (𝓝 G_avg) := by
      rw [Metric.tendsto_nhds] at hgrad_lim ⊢
      intro ε hε
      let K : ℝ := (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
        Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))
      have hK_pos : 0 < K := by positivity
      filter_upwards [hgrad_lim (ε / K) (div_pos hε hK_pos)] with n hn
      rw [dist_eq_norm] at hn ⊢
      exact (havg_bound n).trans_lt (by
        calc K * ‖TauCeti.Wkp.iteratedGradient j (seq n) - TauCeti.Wkp.iteratedGradient j u‖
            < K * (ε / K) := mul_lt_mul_of_pos_left hn hK_pos
          _ = ε := mul_div_cancel₀ ε hK_pos.ne')
    have hA_lim : Tendsto (fun n ↦
          Φ (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume)) atTop (𝓝 A) :=
      (Φ.continuous.tendsto G_avg).comp havg_lim
    have hAn_symm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin (j + 1)))
        (v : Fin (j + 1) → EuclideanSpace ℝ (Fin d)),
        Φ (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) (v ∘ σ) =
          Φ (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) v := by
      intro n σ v
      have hInt : Integrable (TauCeti.Wkp.iteratedGradient j (seq n) : _ → _) μ :=
        (Lp.memLp _).integrable one_le_two
      have hΦ_avg : Φ (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) =
          (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))⁻¹ •
            ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
              Φ (TauCeti.Wkp.iteratedGradient j (seq n) y) ∂volume := by
        rw [setAverage_eq, map_smul]
        congr 1
        exact (Φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hInt).symm
      have hΦ_ae : (fun y ↦ Φ (TauCeti.Wkp.iteratedGradient j (seq n) y)) =ᵐ[μ]
          iteratedFDeriv ℝ (j + 1) (f n) := by
        filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn j (seq n)
            ((hf_cd n).of_le (by simp)) (hseq_ae n),
          ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
        rw [hy]
        exact iteratedGradientToMultilinear_iteratedGradientChain j
          (((hf_cd n).contDiffAt (U.isOpen.mem_nhds hyU)).of_le (by simp))
      have hIntΦ : Integrable (iteratedFDeriv ℝ (j + 1) (f n)) μ :=
        ((Φ : _ →L[ℝ] _).integrable_comp hInt).congr hΦ_ae
      rw [hΦ_avg, integral_congr_ae hΦ_ae]
      simp only [smul_apply,
        ContinuousMultilinearMap.integral_apply hIntΦ]
      congr 1
      refine setIntegral_congr_fun U.isOpen.measurableSet fun y hy ↦ ?_
      exact iteratedFDeriv_comp_perm_of_contDiffOn U.isOpen ((hf_cd n).of_le (by simp)) hy σ v
    intro σ v
    have heval : ∀ w : Fin (j + 1) → EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦
          Φ (⨍ y in (U : Set _), TauCeti.Wkp.iteratedGradient j (seq n) y ∂volume) w)
          atTop (𝓝 (A w)) :=
      fun w ↦ ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (j + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ w).continuous.tendsto A).comp hA_lim
    exact tendsto_nhds_unique (heval (v ∘ σ))
      ((heval v).congr fun n ↦ (hAn_symm n σ v).symm)
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ((j + 1).factorial : ℝ)⁻¹ * A (fun _ ↦ y)
  have hP_mem : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (j + 1) :=
    Submodule.smul_mem _ _ (by
      simpa using continuousMultilinearMap_sub_diag_mem_polyFunSubmodule (d := d)
        (i := j + 1) (k := j + 1) le_rfl A 0)
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P := (analyticOnNhd_of_mem_polyFunSubmodule hP_mem).contDiff
  obtain ⟨hP_deriv, _⟩ := iteratedFDeriv_homog_poly A hA_symm
  obtain ⟨pWkp, hpWkp_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := 2) (j + 1)
    isOpen_univ (hP_cd.of_le (by simp)).contDiffOn hU_bdd.isCompact_closure subset_closure
    (subset_univ _)
  refine ⟨P, hP_mem, pWkp, hpWkp_ae, ?_⟩
  filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn j pWkp
    (hP_cd.of_le (by simp)).contDiffOn hpWkp_ae] with x hx
  rw [hx]
  apply Φ.injective
  rw [iteratedGradientToMultilinear_iteratedGradientChain j ((hP_cd.of_le (by simp)).contDiffAt),
    hP_deriv x]

/-- **Local fractional Slobodeckij–Sobolev polynomial approximation on shape-regular simplices**:
for `d ≥ 1`, `σ > 0`, `j : ℕ`, `θ ≥ 0`, there exists `C > 0` depending only on `(d, σ, j)` such
that every `u ∈ W^{j+1,2}(U_T)` whose top weak derivative `g = Wkp.iteratedGradient j u` has
finite `θ`-Gagliardo energy `E` admits a polynomial `q` of total degree at most `j + 1` with
`∫ x in U_T, (u x - q x)^2 ≤ C * (diam T)^{2(j + 1 + θ)} * E.toReal`. -/
theorem exists_simplex_sobolev_poly_approx_fractional [NeZero d] {σ : ℝ} (hσ_pos : 0 < σ)
    (j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (j + 1)),
        (∫⁻ x in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
          ∫⁻ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
            ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
              (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume) ≠ ⊤ →
        ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (j + 1),
          ∫ x in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.Wkp.value (j + 1) u x - q x) ^ 2 ∂volume ≤
          C * (Metric.diam T.closedInterior) ^ (2 * ((j + 1 : ℝ) + θ)) *
            (∫⁻ x in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
              ∫⁻ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))),
                ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume).toReal := by
  obtain ⟨C_bh, hCbh_pos, hbh⟩ := exists_sobolev_approx_simplex (d := d) j σ
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' (Metric.isBounded_ball.measure_lt_top).ne
  let C : ℝ := C_bh ^ 2 * (σ ^ d / ω_d)
  refine ⟨C, by positivity, fun T hσ u hE_ntop ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin d)) := (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨P, hP_mem, pWkp, hpWkp_ae, hpWkp_grad⟩ :=
    exists_poly_sub_iteratedGradient_eq_setAverage j T u
  obtain ⟨r, hr_mem, rWkp, hrWkp_ae, hr_est⟩ := hbh T hσ (u - pWkp)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ P x + r x
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (j + 1) :=
    Submodule.add_mem _ hP_mem (Module.polyFunSubmodule_mono (Nat.le_succ j) hr_mem)
  refine ⟨q, hq_mem, ?_⟩
  have h0_est := hr_est 0 (Nat.zero_le _)
  simp only [sobolevSeminorm_zero_order, Nat.sub_zero, sobolevSeminorm_succ_order,
    lowerOrderN_self] at h0_est
  have hsq_est : ‖TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp)‖ ^ 2 ≤
      C_bh ^ 2 * (Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
        ‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0_est 2
    calc ‖TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp)‖ ^ 2
        ≤ (C_bh * Metric.diam T.closedInterior ^ (j + 1) *
            ‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖) ^ 2 := h1
      _ = C_bh ^ 2 * (Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
            ‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm (j + 1) 2]
  have hval_ae : (TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp) : _ → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ TauCeti.Wkp.value (j + 1) u x - q x := by
    have hs1 : TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp) =
        TauCeti.Wkp.value (j + 1) u - TauCeti.Wkp.value (j + 1) pWkp -
          TauCeti.Wkp.value (j + 1) rWkp := by
      simp only [← TauCeti.Wkp.valueL_apply, map_sub]
    rw [hs1]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (j + 1) u - TauCeti.Wkp.value (j + 1) pWkp)
        (TauCeti.Wkp.value (j + 1) rWkp),
      Lp.coeFn_sub (TauCeti.Wkp.value (j + 1) u) (TauCeti.Wkp.value (j + 1) pWkp),
      hpWkp_ae, hrWkp_ae] with x hsub1 hsub2 hp hr
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hp, hr]; dsimp only [q]; ring
  have hlhs_int : ∫ x in U, (TauCeti.Wkp.value (j + 1) u x - q x) ^ 2 ∂volume =
      ‖TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (hval_ae.mono fun x hx ↦ by
      simp only [Real.norm_eq_abs, sq_abs]; rw [hx])
  have hgrad_ae : (TauCeti.Wkp.iteratedGradient j (u - pWkp) : _ → _) =ᵐ[volume.restrict U]
      fun x ↦ TauCeti.Wkp.iteratedGradient j u x -
        ⨍ y in U, TauCeti.Wkp.iteratedGradient j u y ∂volume := by
    have hg_sub : TauCeti.Wkp.iteratedGradient j (u - pWkp) =
        TauCeti.Wkp.iteratedGradient j u - TauCeti.Wkp.iteratedGradient j pWkp := by
      simp only [← TauCeti.Wkp.iteratedGradientL_apply, map_sub]
    rw [hg_sub]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient j u)
        (TauCeti.Wkp.iteratedGradient j pWkp), hpWkp_grad] with x hsub hp
    rw [hsub, Pi.sub_apply, hp]
  have hgrad_sq : ‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖ ^ 2 ≤
      (σ ^ d / ω_d) * (Metric.diam T.closedInterior) ^ (2 * θ) *
        (∫⁻ x in U, ∫⁻ y in U,
          ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
            (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
            ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume).toReal := by
    have hnorm_l : ENNReal.ofReal (‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖ ^ 2) =
        ∫⁻ x in U, ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
          ⨍ y in U, TauCeti.Wkp.iteratedGradient j u y ∂volume‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [lp_norm_sq_eq_integral_norm_sq, ofReal_integral_eq_lintegral_ofReal
        (Lp.memLp (TauCeti.Wkp.iteratedGradient j (u - pWkp))).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le,
        Real.rpow_two]
    have hgp := lintegral_norm_sub_setAverage_sq_le_gagliardo hσ_pos hθ T hσ
      (TauCeti.Wkp.iteratedGradient j u)
    rw [← hnorm_l] at hgp
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ntop) hgp
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have hhT_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hpow_comb : (Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
      (Metric.diam T.closedInterior) ^ (2 * θ) =
      (Metric.diam T.closedInterior) ^ (2 * ((j + 1 : ℝ) + θ)) := by
    rw [show (2 : ℝ) * ((j + 1 : ℝ) + θ) = ((2 * (j + 1) : ℕ) : ℝ) + 2 * θ by push_cast; ring,
      Real.rpow_add hhT_pos, Real.rpow_natCast]
  calc ∫ x in U, (TauCeti.Wkp.value (j + 1) u x - q x) ^ 2 ∂volume
      = ‖TauCeti.Wkp.value (j + 1) (u - pWkp - rWkp)‖ ^ 2 := hlhs_int
    _ ≤ C_bh ^ 2 * (Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
          ‖TauCeti.Wkp.iteratedGradient j (u - pWkp)‖ ^ 2 := hsq_est
    _ ≤ C_bh ^ 2 * (Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
          ((σ ^ d / ω_d) * (Metric.diam T.closedInterior) ^ (2 * θ) *
            (∫⁻ x in U, ∫⁻ y in U,
              ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
                (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
                ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume).toReal) :=
        mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
    _ = C * ((Metric.diam T.closedInterior) ^ (2 * (j + 1)) *
          (Metric.diam T.closedInterior) ^ (2 * θ)) *
          (∫⁻ x in U, ∫⁻ y in U,
            ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
              (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume).toReal := by dsimp only [C]; ring
    _ = C * (Metric.diam T.closedInterior) ^ (2 * ((j + 1 : ℝ) + θ)) *
          (∫⁻ x in U, ∫⁻ y in U,
            ‖(TauCeti.Wkp.iteratedGradient j u : _ → _) x -
              (TauCeti.Wkp.iteratedGradient j u : _ → _) y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume).toReal := by rw [hpow_comb]

end LocalFractionalApprox

/-! ### 4. Unified Broken-Simplex Slobodeckij–Sobolev `L²` Approximation Estimate -/

section BrokenSimplexApprox

private lemma sum_lintegral_disjoint_subset_le {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (U : ι → Opens (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ t : ι, (U t : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _))
    (hdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
      Disjoint (U t₁ : Set (EuclideanSpace ℝ (Fin d))) (U t₂ : Set _))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∑ t : ι, ∫⁻ x in (U t : Set _), ∫⁻ y in (U t : Set _), K x y ∂volume ∂volume ≤
      ∫⁻ x in (Ω : Set _), ∫⁻ y in (Ω : Set _), K x y ∂volume ∂volume := by
  classical
  calc ∑ t : ι, ∫⁻ x in (U t : Set _), ∫⁻ y in (U t : Set _), K x y ∂volume ∂volume
      ≤ ∑ t : ι, ∫⁻ x in (U t : Set _), ∫⁻ y in (Ω : Set _), K x y ∂volume ∂volume :=
        Finset.sum_le_sum fun t _ ↦ setLIntegral_mono' (U t).isOpen.measurableSet
          fun x _ ↦ lintegral_mono_set (hsub t)
    _ = ∫⁻ x in (⋃ t ∈ (Finset.univ : Finset ι), (U t : Set _)),
          ∫⁻ y in (Ω : Set _), K x y ∂volume ∂volume :=
        (lintegral_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hdisj hne)
          (fun t _ ↦ (U t).isOpen.measurableSet) _).symm
    _ ≤ ∫⁻ x in (Ω : Set _), ∫⁻ y in (Ω : Set _), K x y ∂volume ∂volume :=
        lintegral_mono_set (Set.iUnion₂_subset fun t _ ↦ hsub t)

private lemma sum_sobolevSeminorm_sq_restrict_le {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (U : ι → Opens (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ t : ι, U t ≤ Ω)
    (hdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
      Disjoint (U t₁ : Set (EuclideanSpace ℝ (Fin d))) (U t₂ : Set _))
    {j m : ℕ} (hjm : j + 1 ≤ m) (w : TauCeti.Wkp volume Ω 2 m) :
    ∑ t : ι, sobolevSeminorm (U t) (j + 1) m hjm (TauCeti.Wkp.restrictL (hsub t) m w) ^ 2 ≤
      sobolevSeminorm Ω (j + 1) m hjm w ^ 2 := by
  classical
  let g := TauCeti.Wkp.iteratedGradient j (lowerOrderN Ω hjm w)
  have hterm : ∀ t : ι,
      sobolevSeminorm (U t) (j + 1) m hjm (TauCeti.Wkp.restrictL (hsub t) m w) ^ 2 =
        ∫ x in (U t : Set _), ‖g x‖ ^ 2 ∂volume := fun t ↦ by
    rw [sobolevSeminorm_succ_order, lowerOrderN_restrictL (hsub t) hjm w,
      lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae
      ((TauCeti.Wkp.iteratedGradient_restrictL_ae (hsub t) j (lowerOrderN Ω hjm w)).mono
        fun x hx ↦ by dsimp only; rw [hx])
  have htot : sobolevSeminorm Ω (j + 1) m hjm w ^ 2 = ∫ x in (Ω : Set _), ‖g x‖ ^ 2 ∂volume := by
    rw [sobolevSeminorm_succ_order]
    exact lp_norm_sq_eq_integral_norm_sq g
  have hint : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Ω : Set _) volume :=
    (Lp.memLp g).norm.integrable_sq
  simp_rw [hterm]; rw [htot]
  calc ∑ t : ι, ∫ x in (U t : Set _), ‖g x‖ ^ 2 ∂volume
      = ∫ x in (⋃ t ∈ (Finset.univ : Finset ι), (U t : Set _)), ‖g x‖ ^ 2 ∂volume :=
        (integral_biUnion_finset Finset.univ (fun t _ ↦ (U t).isOpen.measurableSet)
          (fun t₁ _ t₂ _ hne ↦ hdisj hne)
          (fun t _ ↦ hint.mono_set (hsub t))).symm
    _ ≤ ∫ x in (Ω : Set _), ‖g x‖ ^ 2 ∂volume :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (Set.iUnion₂_subset fun t _ ↦ hsub t))

/-- **Broken-simplex Slobodeckij–Sobolev `L²` approximation estimate**: for `d ≥ 1`, `θ > 0`,
`k : ℕ`, and `s > 0`, there exists `C > 0` depending only on `(d, θ, k, s)` such that on any
open set `Ω ⊆ ℝ^d` and any finite pairwise-disjoint family of `θ`-shape-regular `d`-simplices
`T t` with `interior (T t).closedInterior ⊆ Ω`, every `f ∈ H^s(Ω; ℝ)` admits cellwise polynomials
`p t ∈ P_k(ℝ^d)` satisfying `∑ t, ∫_{U_t} (f - p t)^2 ≤ C^2 * h^{2 min(s, k + 1)} * ‖f‖_{H^s}^2`. -/
theorem exists_broken_poly_sobolev_approx_of_disjoint_simplices.{u}
    {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type u} [Fintype ι] [Nonempty ι]
      (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      (∀ t : ι, interior (T t).closedInterior ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
        Disjoint (interior (T t₁).closedInterior) (interior (T t₂).closedInterior)) →
      (∀ t : ι, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ Metric.closedBall c r ⊆ (T t).closedInterior ∧
          Metric.diam (T t).closedInterior ≤ θ * r) →
      ∀ {h : ℝ}, (∀ t : ι, Metric.diam (T t).closedInterior ≤ h) →
      ∀ (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      MemSobolevHs Ω s f →
      ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        ∑ t : ι, ∫ x in interior (T t).closedInterior, (f x - (p t).1 x) ^ 2 ∂volume ≤
          C ^ 2 * h ^ (2 * min s ((k : ℝ) + 1)) * sobolevHsNorm Ω s f ^ 2 := by
  let m : ℕ := ⌊s⌋₊
  let σ_s : ℝ := s - (m : ℝ)
  have hσ_nn : 0 ≤ σ_s := sub_nonneg.mpr (Nat.floor_le hs.le)
  have hσ_lt1 : σ_s < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
  have hshape : ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      (∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ Metric.closedBall c r ⊆ T.closedInterior ∧ Metric.diam T.closedInterior ≤ θ * r) →
      IsShapeRegularSimplex T θ := fun T ⟨c, r, _, hball, hdiam⟩ ↦
    hdiam.trans (mul_le_mul_of_nonneg_left (le_simplexInradius_of_closedBall_subset T hball) hθ.le)
  have hh_pos : ∀ {ι : Type u} [Nonempty ι]
      (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      {h : ℝ}, (∀ t : ι, Metric.diam (T t).closedInterior ≤ h) → 0 < h :=
    fun {ι} _ T {h} hh ↦
      let ⟨t₀⟩ := ‹Nonempty ι›; lt_of_lt_of_le (diam_closedInterior_pos (T t₀)) (hh t₀)
  by_cases hkm : k + 1 ≤ m
  · obtain ⟨C_bh, hCbh_pos, hbh⟩ := exists_sobolev_approx_simplex (d := d) k θ
    refine ⟨C_bh, hCbh_pos, fun {Ω ι} _ _ T hsub hdisj hreg {h} hh f hf ↦ ?_⟩
    obtain ⟨w, hw_val, hw_norm, _⟩ := exists_wkp_of_memSobolevHs Ω hf
    have hmin : min s ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      min_eq_right ((by exact_mod_cast hkm : ((k : ℝ) + 1) ≤ (m : ℝ)).trans (Nat.floor_le hs.le))
    have hUsub : ∀ t : ι, simplexOpens (T t) ≤ Ω := fun t ↦ by
      change (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d)))
      rw [coe_simplexOpens]; exact hsub t
    have hUdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
        Disjoint (simplexOpens (T t₁) : Set (EuclideanSpace ℝ (Fin d)))
          (simplexOpens (T t₂) : Set (EuclideanSpace ℝ (Fin d))) := by
      intro t₁ t₂ hne; rw [coe_simplexOpens, coe_simplexOpens]; exact hdisj hne
    have hcell : ∀ t : ι, ∃ p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        ∫ x in interior (T t).closedInterior, (f x - p.1 x) ^ 2 ∂volume ≤
          C_bh ^ 2 * h ^ (2 * (k + 1)) *
            sobolevSeminorm (simplexOpens (T t)) (k + 1) m hkm
              (TauCeti.Wkp.restrictL (hUsub t) m w) ^ 2 := fun t ↦ by
      let u_t : TauCeti.Wkp volume (simplexOpens (T t)) 2 (k + 1) :=
        lowerOrderN (simplexOpens (T t)) hkm (TauCeti.Wkp.restrictL (hUsub t) m w)
      obtain ⟨q, hq_mem, qWkp, hqWkp_ae, hq_est⟩ := hbh (T t) (hshape (T t) (hreg t)) u_t
      refine ⟨⟨q, hq_mem⟩, ?_⟩
      have h0 := hq_est 0 (Nat.zero_le _)
      simp only [sobolevSeminorm_zero_order, Nat.sub_zero, sobolevSeminorm_succ_order,
        lowerOrderN_self] at h0
      have hsq : ‖TauCeti.Wkp.value (k + 1) (u_t - qWkp)‖ ^ 2 ≤
          C_bh ^ 2 * h ^ (2 * (k + 1)) *
            sobolevSeminorm (simplexOpens (T t)) (k + 1) m hkm
              (TauCeti.Wkp.restrictL (hUsub t) m w) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        have hpow_le : (Metric.diam (T t).closedInterior) ^ (2 * (k + 1)) ≤ h ^ (2 * (k + 1)) :=
          pow_le_pow_left₀ (diam_closedInterior_pos (T t)).le (hh t) _
        calc ‖TauCeti.Wkp.value (k + 1) (u_t - qWkp)‖ ^ 2
            ≤ (C_bh * Metric.diam (T t).closedInterior ^ (k + 1) *
                ‖TauCeti.Wkp.iteratedGradient k u_t‖) ^ 2 := h1
          _ = C_bh ^ 2 * (Metric.diam (T t).closedInterior) ^ (2 * (k + 1)) *
                ‖TauCeti.Wkp.iteratedGradient k u_t‖ ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k + 1) 2]
          _ ≤ C_bh ^ 2 * h ^ (2 * (k + 1)) * ‖TauCeti.Wkp.iteratedGradient k u_t‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
                (sq_nonneg _)
          _ = C_bh ^ 2 * h ^ (2 * (k + 1)) *
                sobolevSeminorm (simplexOpens (T t)) (k + 1) m hkm
                  (TauCeti.Wkp.restrictL (hUsub t) m w) ^ 2 := by rw [sobolevSeminorm_succ_order]
      have hval_ae : (TauCeti.Wkp.value (k + 1) (u_t - qWkp) : _ → ℝ) =ᵐ[
            volume.restrict (simplexOpens (T t))]
          fun x ↦ f x - q x := by
        have hsub_val : TauCeti.Wkp.value (k + 1) (u_t - qWkp) =
            TauCeti.Wkp.value (k + 1) u_t - TauCeti.Wkp.value (k + 1) qWkp := by
          simp only [← TauCeti.Wkp.valueL_apply, map_sub]
        have hu_ae : (TauCeti.Wkp.value (k + 1) u_t : _ → ℝ) =ᵐ[
              volume.restrict (simplexOpens (T t))] f := by
          dsimp only [u_t]; rw [value_lowerOrderN, ← hw_val]
          exact TauCeti.Wkp.value_restrictL_ae (hUsub t) m w
        rw [hsub_val]
        filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) u_t)
            (TauCeti.Wkp.value (k + 1) qWkp), hu_ae, hqWkp_ae] with x hsx hux hqx
        rw [hsx, Pi.sub_apply, hux, hqx]
      have hint_eq : ∫ x in interior (T t).closedInterior, (f x - q x) ^ 2 ∂volume =
          ‖TauCeti.Wkp.value (k + 1) (u_t - qWkp)‖ ^ 2 := by
        rw [← coe_simplexOpens (T t), lp_norm_sq_eq_integral_norm_sq]
        exact integral_congr_ae (hval_ae.mono fun x hx ↦ by
          simp only [Real.norm_eq_abs, sq_abs]; rw [hx])
      exact hint_eq.symm ▸ hsq
    choose p hp using hcell
    refine ⟨p, ?_⟩
    have hh_nn : 0 ≤ h := (hh_pos T hh).le
    have hrpow : h ^ (2 * min s ((k : ℝ) + 1)) = h ^ (2 * (k + 1)) := by
      rw [hmin, show (2 : ℝ) * ((k : ℝ) + 1) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hrpow]
    calc ∑ t : ι, ∫ x in interior (T t).closedInterior, (f x - (p t).1 x) ^ 2 ∂volume
        ≤ ∑ t : ι, C_bh ^ 2 * h ^ (2 * (k + 1)) *
            sobolevSeminorm (simplexOpens (T t)) (k + 1) m hkm
              (TauCeti.Wkp.restrictL (hUsub t) m w) ^ 2 := Finset.sum_le_sum fun t _ ↦ hp t
      _ = C_bh ^ 2 * h ^ (2 * (k + 1)) *
            ∑ t : ι, sobolevSeminorm (simplexOpens (T t)) (k + 1) m hkm
              (TauCeti.Wkp.restrictL (hUsub t) m w) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ C_bh ^ 2 * h ^ (2 * (k + 1)) * sobolevSeminorm Ω (k + 1) m hkm w ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sobolevSeminorm_sq_restrict_le _ hUsub hUdisj hkm w)
            (by positivity)
      _ ≤ C_bh ^ 2 * h ^ (2 * (k + 1)) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sobolevSeminorm_nonneg ..)
            (sobolevSeminorm_le_norm ..) 2) (by positivity)
      _ ≤ C_bh ^ 2 * h ^ (2 * (k + 1)) * sobolevHsNorm Ω s f ^ 2 :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
  · have hmk : m ≤ k := Nat.lt_succ_iff.mp (not_le.mp hkm)
    have hmin : min s ((k : ℝ) + 1) = s := min_eq_left (by
      have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith [hσ_lt1])
    by_cases hσ_pos : 0 < σ_s
    · cases hm : m with
      | zero =>
        let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        have hω_pos : 0 < ω_d := ENNReal.toReal_pos
          (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
          Metric.isBounded_ball.measure_lt_top.ne
        let C : ℝ := Real.sqrt (θ ^ d / ω_d)
        refine ⟨C, Real.sqrt_pos.mpr (by positivity),
          fun {Ω ι} _ _ T hsub hdisj hreg {h} hh f hf ↦ ?_⟩
        have hs_lt1 : s < 1 := by
          have : σ_s = s := by simp [σ_s, m, hm]
          linarith
        have hWsp : MemWsp 2 s (Ω : Set _) (f : _ → ℝ) :=
          (memSobolevHs_iff_memWsp Ω hs hs_lt1 f).mp hf
        have hE_le : gagliardoEnergy 2 s (Ω : Set _) (f : _ → ℝ) ≤
            ENNReal.ofReal (sobolevHsNorm Ω s f ^ 2) := by
          rw [sobolevHsNorm_eq_wspNorm Ω hs hs_lt1 hf, wspNorm_def]
          have h1 : (ENNReal.ofReal (((∫⁻ x in (Ω : Set _), ‖(f : _ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume +
              gagliardoEnergy 2 s (Ω : Set _) (f : _ → ℝ)).toReal ^ ((1 : ℝ) / 2)) ^ 2)) =
              (∫⁻ x in (Ω : Set _), ‖(f : _ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) +
                gagliardoEnergy 2 s (Ω : Set _) (f : _ → ℝ) := by
            have hlp_ntop : (∫⁻ x in (Ω : Set _), ‖(f : _ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) ≠ ⊤ := by
              have hlint : ∫⁻ x in (Ω : Set _), ‖(f : _ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume =
                  ENNReal.ofReal (∫ x in (Ω : Set _), ‖f x‖ ^ 2 ∂volume) := by
                rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
                  (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
                exact lintegral_congr fun x ↦ by
                  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le,
                    Real.rpow_two]
              rw [hlint]; exact ENNReal.ofReal_ne_top
            rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
              show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
              ENNReal.ofReal_toReal
                (ENNReal.add_ne_top.mpr ⟨hlp_ntop, hWsp.gagliardoEnergy_ne_top⟩)]
          rw [h1]; exact le_add_self
        have hUsub : ∀ t : ι, simplexOpens (T t) ≤ Ω := fun t ↦ by
          change (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d))) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin d)))
          rw [coe_simplexOpens]; exact hsub t
        have hUdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
            Disjoint (simplexOpens (T t₁) : Set (EuclideanSpace ℝ (Fin d)))
              (simplexOpens (T t₂) : Set (EuclideanSpace ℝ (Fin d))) := by
          intro t₁ t₂ hne; rw [coe_simplexOpens, coe_simplexOpens]; exact hdisj hne
        let f_cell : (t : ι) →
            Lp ℝ 2 (volume.restrict (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d)))) :=
          fun t ↦
            ((Lp.memLp f).mono_measure (Measure.restrict_mono (hUsub t) le_rfl)).toLp (f : _ → ℝ)
        let c_cell : ι → ℝ := fun t ↦ ⨍ y in (simplexOpens (T t) : Set _), f_cell t y ∂volume
        let p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := fun t ↦
          ⟨fun _ ↦ c_cell t, const_mem_polyFunSubmodule k (c_cell t)⟩
        refine ⟨p, ?_⟩
        have hcell_le : ∀ t : ι,
            ENNReal.ofReal (∫ x in interior (T t).closedInterior, (f x - (p t).1 x) ^ 2 ∂volume) ≤
              ENNReal.ofReal (C ^ 2 * h ^ (2 * s)) *
                ∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖(f : _ → ℝ) x - (f : _ → ℝ) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume := fun t ↦ by
          have hf_ae : (f_cell t : _ → ℝ) =ᵐ[volume.restrict (simplexOpens (T t) : Set _)] f :=
            ((Lp.memLp f).mono_measure (Measure.restrict_mono (hUsub t) le_rfl)).coeFn_toLp
          have hint_eq : ENNReal.ofReal (∫ x in interior (T t).closedInterior,
                (f x - c_cell t) ^ 2 ∂volume) =
              ∫⁻ x in (simplexOpens (T t) : Set _),
                ‖f_cell t x - c_cell t‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [← coe_simplexOpens (T t)]
            have hmem_sub : MemLp (fun x ↦ f x - c_cell t) 2
                (volume.restrict (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d)))) := by
              have : IsFiniteMeasure
                  (volume.restrict (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d)))) :=
                ⟨by rw [Measure.restrict_apply_univ]
                    exact (isBounded_simplexOpens (T t)).measure_lt_top⟩
              exact ((Lp.memLp f).mono_measure (Measure.restrict_mono (hUsub t) le_rfl)).sub
                (memLp_const _)
            rw [ofReal_integral_eq_lintegral_ofReal hmem_sub.integrable_sq
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le,
              Real.rpow_two, Real.norm_eq_abs, sq_abs]
          have hgp := lintegral_norm_sub_setAverage_sq_le_gagliardo hθ hs.le (T t)
            (hshape (T t) (hreg t)) (f_cell t)
          have hgp_congr : (∫⁻ x in (simplexOpens (T t) : Set _),
                ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖f_cell t x - f_cell t y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume) =
              ∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                ‖(f : _ → ℝ) x - (f : _ → ℝ) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume := by
            refine lintegral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
            refine lintegral_congr_ae (hf_ae.mono fun y hy ↦ ?_)
            dsimp only; rw [hx, hy]
          have hC_sq : C ^ 2 = θ ^ d / ω_d := Real.sq_sqrt (by positivity)
          have hpow_le : (Metric.diam (T t).closedInterior) ^ (2 * s) ≤ h ^ (2 * s) :=
            Real.rpow_le_rpow (diam_closedInterior_pos (T t)).le (hh t) (by positivity)
          rw [show (p t).1 = fun _ ↦ c_cell t from rfl, hint_eq]
          exact hgp.trans (by
            rw [hgp_congr, hC_sq]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
              zero_le)
        have hsum_enn : ENNReal.ofReal (∑ t : ι, ∫ x in interior (T t).closedInterior,
              (f x - (p t).1 x) ^ 2 ∂volume) ≤
            ENNReal.ofReal (C ^ 2 * h ^ (2 * s) * sobolevHsNorm Ω s f ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
          calc ∑ t : ι, ENNReal.ofReal (∫ x in interior (T t).closedInterior,
                  (f x - (p t).1 x) ^ 2 ∂volume)
              ≤ ∑ t : ι, ENNReal.ofReal (C ^ 2 * h ^ (2 * s)) *
                  ∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                    ‖(f : _ → ℝ) x - (f : _ → ℝ) y‖ₑ ^ (2 : ℝ) /
                      ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume :=
                Finset.sum_le_sum fun t _ ↦ hcell_le t
            _ = ENNReal.ofReal (C ^ 2 * h ^ (2 * s)) *
                  ∑ t : ι, ∫⁻ x in (simplexOpens (T t) : Set _),
                    ∫⁻ y in (simplexOpens (T t) : Set _),
                      ‖(f : _ → ℝ) x - (f : _ → ℝ) y‖ₑ ^ (2 : ℝ) /
                        ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume := (Finset.mul_sum ..).symm
            _ ≤ ENNReal.ofReal (C ^ 2 * h ^ (2 * s)) *
                  gagliardoEnergy 2 s (Ω : Set _) (f : _ → ℝ) := by
                rw [gagliardoEnergy_def, finrank_euclideanSpace_fin]
                exact mul_le_mul_of_nonneg_left
                  (sum_lintegral_disjoint_subset_le _ hUsub hUdisj _) zero_le
            _ ≤ ENNReal.ofReal (C ^ 2 * h ^ (2 * s)) *
                  ENNReal.ofReal (sobolevHsNorm Ω s f ^ 2) :=
                mul_le_mul_of_nonneg_left hE_le zero_le
            _ = ENNReal.ofReal (C ^ 2 * h ^ (2 * s) * sobolevHsNorm Ω s f ^ 2) :=
                (ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
                  (Real.rpow_nonneg (hh_pos T hh).le _))).symm
        rw [hmin]
        exact (ENNReal.ofReal_le_ofReal_iff (by
          exact mul_nonneg (mul_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (hh_pos T hh).le _)) (sq_nonneg _))).mp hsum_enn
      | succ j =>
        obtain ⟨C_frac, hCfrac_pos, hfrac⟩ :=
          exists_simplex_sobolev_poly_approx_fractional (d := d) hθ j hσ_nn
        refine ⟨Real.sqrt C_frac, Real.sqrt_pos.mpr hCfrac_pos,
          fun {Ω ι} _ _ T hsub hdisj hreg {h} hh f hf ↦ ?_⟩
        obtain ⟨w, hw_val, _, hw_gagl⟩ := exists_wkp_of_memSobolevHs Ω hf
        have hm' : ⌊s⌋₊ = j + 1 := hm
        let w' : TauCeti.Wkp volume Ω 2 (j + 1) := hm' ▸ w
        have hE_tot : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) ≤
            ENNReal.ofReal (sobolevHsNorm Ω s f ^ 2) := hw_gagl j hm' hσ_pos
        have hE_ntop : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) ≠ ⊤ :=
          (hE_tot.trans_lt ENNReal.ofReal_lt_top).ne
        have hUsub : ∀ t : ι, simplexOpens (T t) ≤ Ω := fun t ↦ by
          change (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d))) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin d)))
          rw [coe_simplexOpens]; exact hsub t
        have hUdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
            Disjoint (simplexOpens (T t₁) : Set (EuclideanSpace ℝ (Fin d)))
              (simplexOpens (T t₂) : Set (EuclideanSpace ℝ (Fin d))) := by
          intro t₁ t₂ hne; rw [coe_simplexOpens, coe_simplexOpens]; exact hdisj hne
        have hw'_val : TauCeti.Wkp.value (j + 1) w' = f :=
          ((show ∀ (n : ℕ) (hn : n = j + 1) (u : TauCeti.Wkp volume Ω 2 n),
              TauCeti.Wkp.value (j + 1) (hn ▸ u) = TauCeti.Wkp.value n u from by
              rintro _ rfl _; rfl) ⌊s⌋₊ hm' w).trans hw_val
        have hs_eq : (j + 1 : ℝ) + σ_s = s := by
          dsimp only [σ_s]; rw [hm]; push_cast; ring
        have hcell : ∀ t : ι, ∃ p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
            ∫ x in interior (T t).closedInterior, (f x - p.1 x) ^ 2 ∂volume ≤
              C_frac * h ^ (2 * s) *
                (∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                    (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume).toReal := fun t ↦ by
          let u_t : TauCeti.Wkp volume (simplexOpens (T t)) 2 (j + 1) :=
            TauCeti.Wkp.restrictL (hUsub t) (j + 1) w'
          have hgrad_ae := TauCeti.Wkp.iteratedGradient_restrictL_ae (hUsub t) j w'
          have hE_eq : (∫⁻ x in (simplexOpens (T t) : Set _),
                ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖(TauCeti.Wkp.iteratedGradient j u_t : _ → _) x -
                    (TauCeti.Wkp.iteratedGradient j u_t : _ → _) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) =
              ∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume := by
            refine lintegral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
            refine lintegral_congr_ae (hgrad_ae.mono fun y hy ↦ ?_)
            dsimp only; rw [hx, hy]
          have hE_t_ntop : (∫⁻ x in (simplexOpens (T t) : Set _),
                ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖(TauCeti.Wkp.iteratedGradient j u_t : _ → _) x -
                    (TauCeti.Wkp.iteratedGradient j u_t : _ → _) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) ≠ ⊤ := by
            rw [hE_eq]
            have hle_t : (∫⁻ x in (simplexOpens (T t) : Set _),
                  ∫⁻ y in (simplexOpens (T t) : Set _),
                    ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                      (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                      ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) ≤
                ∫⁻ x in (Ω : Set _), ∫⁻ y in (Ω : Set _),
                  ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                    (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume :=
              (setLIntegral_mono' (simplexOpens (T t)).isOpen.measurableSet fun x _ ↦
                lintegral_mono_set (hUsub t)).trans (lintegral_mono_set (hUsub t))
            exact (hle_t.trans_lt (lt_top_iff_ne_top.mpr hE_ntop)).ne
          obtain ⟨q, hq_mem, hq_est⟩ := hfrac (T t) (hshape (T t) (hreg t)) u_t hE_t_ntop
          refine ⟨⟨q, Module.polyFunSubmodule_mono (hm ▸ hmk) hq_mem⟩, ?_⟩
          have hu_ae : (TauCeti.Wkp.value (j + 1) u_t : _ → ℝ) =ᵐ[
                volume.restrict (simplexOpens (T t))] f := by
            rw [← hw'_val]; exact TauCeti.Wkp.value_restrictL_ae (hUsub t) (j + 1) w'
          have hint_eq : ∫ x in interior (T t).closedInterior, (f x - q x) ^ 2 ∂volume =
              ∫ x in (simplexOpens (T t) : Set _),
                (TauCeti.Wkp.value (j + 1) u_t x - q x) ^ 2 ∂volume := by
            rw [← coe_simplexOpens (T t)]
            exact integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
          have hpow_le : (Metric.diam (T t).closedInterior) ^ (2 * s) ≤ h ^ (2 * s) :=
            Real.rpow_le_rpow (diam_closedInterior_pos (T t)).le (hh t) (by positivity)
          rw [hint_eq]; rw [hE_eq, hs_eq] at hq_est
          exact hq_est.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCfrac_pos.le) ENNReal.toReal_nonneg)
        choose p hp using hcell
        refine ⟨p, ?_⟩
        rw [hmin, Real.sq_sqrt hCfrac_pos.le]
        have hsum_E : ∑ t : ι,
              (∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume).toReal ≤
            sobolevHsNorm Ω s f ^ 2 := by
          have hle_sum := sum_lintegral_disjoint_subset_le (fun t ↦ simplexOpens (T t)) hUsub hUdisj
            (fun x y ↦ ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
              (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s))
          have hsum_ntop : ∀ t ∈ (Finset.univ : Finset ι),
              (∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                  (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                  ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume) ≠ ⊤ := fun t ht ↦
            (((Finset.single_le_sum (fun _ _ ↦ zero_le) ht).trans hle_sum).trans_lt
              (lt_top_iff_ne_top.mpr hE_ntop)).ne
          rw [← ENNReal.toReal_sum hsum_ntop]
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_sum.trans hE_tot)
          rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hto
        calc ∑ t : ι, ∫ x in interior (T t).closedInterior, (f x - (p t).1 x) ^ 2 ∂volume
            ≤ ∑ t : ι, C_frac * h ^ (2 * s) *
                (∫⁻ x in (simplexOpens (T t) : Set _), ∫⁻ y in (simplexOpens (T t) : Set _),
                  ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                    (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                    ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume).toReal :=
              Finset.sum_le_sum fun t _ ↦ hp t
          _ = C_frac * h ^ (2 * s) *
                ∑ t : ι, (∫⁻ x in (simplexOpens (T t) : Set _),
                  ∫⁻ y in (simplexOpens (T t) : Set _),
                    ‖(TauCeti.Wkp.iteratedGradient j w' : _ → _) x -
                      (TauCeti.Wkp.iteratedGradient j w' : _ → _) y‖ₑ ^ (2 : ℝ) /
                      ‖x - y‖ₑ ^ ((d : ℝ) + 2 * σ_s) ∂volume ∂volume).toReal :=
              (Finset.mul_sum ..).symm
          _ ≤ C_frac * h ^ (2 * s) * sobolevHsNorm Ω s f ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_E (mul_nonneg hCfrac_pos.le
                (Real.rpow_nonneg (hh_pos T hh).le _))
    · have hσ_zero : σ_s = 0 := le_antisymm (not_lt.mp hσ_pos) hσ_nn
      have hs_eq_m : s = (m : ℝ) := sub_eq_zero.mp hσ_zero
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, Nat.cast_zero] at hs_eq_m; linarith
      obtain ⟨j, hj⟩ : ∃ j : ℕ, m = j + 1 := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      obtain ⟨C_bh, hCbh_pos, hbh⟩ := exists_sobolev_approx_simplex (d := d) j θ
      refine ⟨C_bh, hCbh_pos, fun {Ω ι} _ _ T hsub hdisj hreg {h} hh f hf ↦ ?_⟩
      obtain ⟨w, hw_val, hw_norm, _⟩ := exists_wkp_of_memSobolevHs Ω hf
      have hUsub : ∀ t : ι, simplexOpens (T t) ≤ Ω := fun t ↦ by
        change (simplexOpens (T t) : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (Ω : Set (EuclideanSpace ℝ (Fin d)))
        rw [coe_simplexOpens]; exact hsub t
      have hUdisj : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
          Disjoint (simplexOpens (T t₁) : Set (EuclideanSpace ℝ (Fin d)))
            (simplexOpens (T t₂) : Set (EuclideanSpace ℝ (Fin d))) := by
        intro t₁ t₂ hne; rw [coe_simplexOpens, coe_simplexOpens]; exact hdisj hne
      have hj' : ⌊s⌋₊ = j + 1 := hj
      let w' : TauCeti.Wkp volume Ω 2 (j + 1) := hj' ▸ w
      have hw'_val : TauCeti.Wkp.value (j + 1) w' = f :=
        ((show ∀ (n : ℕ) (hn : n = j + 1) (u : TauCeti.Wkp volume Ω 2 n),
            TauCeti.Wkp.value (j + 1) (hn ▸ u) = TauCeti.Wkp.value n u from by
            rintro _ rfl _; rfl) ⌊s⌋₊ hj' w).trans hw_val
      have hw'_norm : ‖w'‖ ^ 2 ≤ sobolevHsNorm Ω s f ^ 2 := by
        have heq : ‖w'‖ = ‖w‖ :=
          (show ∀ (n : ℕ) (hn : n = j + 1) (u : TauCeti.Wkp volume Ω 2 n),
            ‖hn ▸ u‖ = ‖u‖ from by rintro _ rfl _; rfl) ⌊s⌋₊ hj' w
        rw [heq]; exact hw_norm
      have hcell : ∀ t : ι, ∃ p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          ∫ x in interior (T t).closedInterior, (f x - p.1 x) ^ 2 ∂volume ≤
            C_bh ^ 2 * h ^ (2 * (j + 1)) *
              sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl
                (TauCeti.Wkp.restrictL (hUsub t) (j + 1) w') ^ 2 := fun t ↦ by
        let u_t := TauCeti.Wkp.restrictL (hUsub t) (j + 1) w'
        obtain ⟨q, hq_mem, qWkp, hqWkp_ae, hq_est⟩ := hbh (T t) (hshape (T t) (hreg t)) u_t
        refine ⟨⟨q, Module.polyFunSubmodule_mono (by omega : j ≤ k) hq_mem⟩, ?_⟩
        have h0 := hq_est 0 (Nat.zero_le _)
        simp only [sobolevSeminorm_zero_order, Nat.sub_zero] at h0
        have hsq : ‖TauCeti.Wkp.value (j + 1) (u_t - qWkp)‖ ^ 2 ≤
            C_bh ^ 2 * h ^ (2 * (j + 1)) *
              sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl u_t ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
          have hpow_le : (Metric.diam (T t).closedInterior) ^ (2 * (j + 1)) ≤ h ^ (2 * (j + 1)) :=
            pow_le_pow_left₀ (diam_closedInterior_pos (T t)).le (hh t) _
          calc ‖TauCeti.Wkp.value (j + 1) (u_t - qWkp)‖ ^ 2
              ≤ (C_bh * Metric.diam (T t).closedInterior ^ (j + 1) *
                  sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl u_t) ^ 2 := h1
            _ = C_bh ^ 2 * (Metric.diam (T t).closedInterior) ^ (2 * (j + 1)) *
                  sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl u_t ^ 2 := by
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm (j + 1) 2]
            _ ≤ C_bh ^ 2 * h ^ (2 * (j + 1)) *
                  sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl u_t ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
                  (sq_nonneg _)
        have hval_ae : (TauCeti.Wkp.value (j + 1) (u_t - qWkp) : _ → ℝ) =ᵐ[
              volume.restrict (simplexOpens (T t))]
            fun x ↦ f x - q x := by
          have hsub_val : TauCeti.Wkp.value (j + 1) (u_t - qWkp) =
              TauCeti.Wkp.value (j + 1) u_t - TauCeti.Wkp.value (j + 1) qWkp := by
            simp only [← TauCeti.Wkp.valueL_apply, map_sub]
          have hu_ae : (TauCeti.Wkp.value (j + 1) u_t : _ → ℝ) =ᵐ[
                volume.restrict (simplexOpens (T t))] f := by
            rw [← hw'_val]; exact TauCeti.Wkp.value_restrictL_ae (hUsub t) (j + 1) w'
          rw [hsub_val]
          filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (j + 1) u_t)
              (TauCeti.Wkp.value (j + 1) qWkp), hu_ae, hqWkp_ae] with x hsx hux hqx
          rw [hsx, Pi.sub_apply, hux, hqx]
        have hint_eq : ∫ x in interior (T t).closedInterior, (f x - q x) ^ 2 ∂volume =
            ‖TauCeti.Wkp.value (j + 1) (u_t - qWkp)‖ ^ 2 := by
          rw [← coe_simplexOpens (T t), lp_norm_sq_eq_integral_norm_sq]
          exact integral_congr_ae (hval_ae.mono fun x hx ↦ by
            simp only [Real.norm_eq_abs, sq_abs]; rw [hx])
        exact hint_eq.symm ▸ hsq
      choose p hp using hcell
      refine ⟨p, ?_⟩
      have hh_nn : 0 ≤ h := (hh_pos T hh).le
      have hrpow : h ^ (2 * min s ((k : ℝ) + 1)) = h ^ (2 * (j + 1)) := by
        rw [hmin, hs_eq_m, hj, show (2 : ℝ) * (((j + 1 : ℕ) : ℝ)) = ((2 * (j + 1) : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
      rw [hrpow]
      calc ∑ t : ι, ∫ x in interior (T t).closedInterior, (f x - (p t).1 x) ^ 2 ∂volume
          ≤ ∑ t : ι, C_bh ^ 2 * h ^ (2 * (j + 1)) *
              sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl
                (TauCeti.Wkp.restrictL (hUsub t) (j + 1) w') ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hp t
        _ = C_bh ^ 2 * h ^ (2 * (j + 1)) *
              ∑ t : ι, sobolevSeminorm (simplexOpens (T t)) (j + 1) (j + 1) le_rfl
                (TauCeti.Wkp.restrictL (hUsub t) (j + 1) w') ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ C_bh ^ 2 * h ^ (2 * (j + 1)) * sobolevSeminorm Ω (j + 1) (j + 1) le_rfl w' ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_sobolevSeminorm_sq_restrict_le _ hUsub hUdisj le_rfl w') (by positivity)
        _ ≤ C_bh ^ 2 * h ^ (2 * (j + 1)) * ‖w'‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sobolevSeminorm_nonneg ..)
              (sobolevSeminorm_le_norm ..) 2) (by positivity)
        _ ≤ C_bh ^ 2 * h ^ (2 * (j + 1)) * sobolevHsNorm Ω s f ^ 2 :=
            mul_le_mul_of_nonneg_left hw'_norm (by positivity)

/-- **Vector broken-polynomial `L²` Sobolev approximation estimate**: for `d ≥ 1`, `θ > 0`,
`k : ℕ`, and `s > 0`, there exists `C > 0` depending only on `(d, θ, k, s)` such that on any
open set `Ω ⊆ ℝ^d` tiled by a finite pairwise-disjoint family of `θ`-shape-regular `d`-simplices
`T t` (`closure Ω = ⋃ t, (T t).closedInterior`), every `v ∈ H^s(Ω; ℝ^d)` admits a broken
degree-`k` polynomial `w ∈ VecL2 ℝ d Ω` with
`‖v - w‖ ≤ C * h^{min s (k + 1)} * vecSobolevHsNorm Ω s v`. -/
theorem exists_broken_poly_lp_sobolev_approx.{u}
    {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type u} [Fintype ι] [Nonempty ι]
      (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      (∀ t : ι, interior (T t).closedInterior ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
        Disjoint (interior (T t₁).closedInterior) (interior (T t₂).closedInterior)) →
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) = ⋃ t : ι, (T t).closedInterior →
      (∀ t : ι, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ Metric.closedBall c r ⊆ (T t).closedInterior ∧
          Metric.diam (T t).closedInterior ≤ θ * r) →
      ∀ {h : ℝ}, (∀ t : ι, Metric.diam (T t).closedInterior ≤ h) →
      ∀ v : VecL2 ℝ d Ω, MemVecSobolevHs Ω s v →
      ∃ w : VecL2 ℝ d Ω,
        (∀ (t : ι) (i : Fin d), ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            x ∈ (T t).closedInterior → w i x = MvPolynomial.eval x.ofLp p) ∧
        ‖v - w‖ ≤ C * h ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s v := by
  classical
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_broken_poly_sobolev_approx_of_disjoint_simplices.{u} (d := d) hθ k hs
  refine ⟨C, hC_pos, fun {Ω ι} _ _ T hsub hdisj hcover hreg {h} hh v hv ↦ ?_⟩
  have hh_pos : 0 < h :=
    let ⟨t₀⟩ := ‹Nonempty ι›; lt_of_lt_of_le (diam_closedInterior_pos (T t₀)) (hh t₀)
  have hfront_zero : ∀ t : ι, volume (frontier (T t).closedInterior) = 0 := fun t ↦
    (T t).convexHull_eq_closedInterior ▸ (convex_convexHull ℝ _).addHaar_frontier volume
  have hdiff_t_zero : ∀ t : ι,
      volume ((T t).closedInterior \ interior (T t).closedInterior) = 0 := fun t ↦ by
    rw [← (T t).isCompact_closedInterior.isClosed.frontier_eq]; exact hfront_zero t
  have hΩ_ae_union : (⋃ t : ι, interior (T t).closedInterior : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[
      volume] (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have hsub_u : (⋃ t : ι, interior (T t).closedInterior) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.iUnion_subset hsub
    have hdiff_sub : (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ t : ι, interior (T t).closedInterior ⊆ ⋃ t : ι, frontier (T t).closedInterior := by
      intro x ⟨hxΩ, hxnot⟩
      have hxcl : x ∈ ⋃ t : ι, (T t).closedInterior := hcover ▸ subset_closure hxΩ
      obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hxcl
      refine Set.mem_iUnion.mpr ⟨t, ?_⟩
      rw [(T t).isCompact_closedInterior.isClosed.frontier_eq]
      exact ⟨hxt, fun hxin ↦ hxnot (Set.mem_iUnion.mpr ⟨t, hxin⟩)⟩
    have hdiff_null : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ t : ι, interior (T t).closedInterior) = 0 :=
      measure_mono_null hdiff_sub (measure_iUnion_null hfront_zero)
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub_u, measure_empty], hdiff_null⟩
  have hcomp : ∀ i : Fin d, ∃ w_i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ t : ι, ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ (T t).closedInterior → w_i x = MvPolynomial.eval x.ofLp p) ∧
      ‖v i - w_i‖ ^ 2 ≤ C ^ 2 * h ^ (2 * min s ((k : ℝ) + 1)) * sobolevHsNorm Ω s (v i) ^ 2 := by
    intro i
    obtain ⟨p, hp⟩ := hC T hsub hdisj hreg hh (v i) ((memVecSobolevHs_iff Ω s v).mp hv i)
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      ∑ t : ι, (interior (T t).closedInterior).indicator (p t).1
    have hg_mem : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine Finset.sum_induction (p := fun f ↦ MemLp f 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) _
        (fun _ _ hf₁ hf₂ ↦ hf₁.add hf₂) MemLp.zero fun t _ ↦ ?_
      rw [memLp_indicator_iff_restrict
          (isOpen_interior (s := (T t).closedInterior)).measurableSet.nullMeasurableSet,
        Measure.restrict_restrict_of_subset (hsub t)]
      have hcont : Continuous (p t).1 :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (p t).2).1.continuous
      obtain ⟨M, hM⟩ :=
        (T t).isCompact_closedInterior.exists_bound_of_continuousOn hcont.continuousOn
      have : IsFiniteMeasure (volume.restrict (interior (T t).closedInterior)) :=
        ⟨by rw [Measure.restrict_apply_univ, ← coe_simplexOpens (T t)]
            exact (isBounded_simplexOpens (T t)).measure_lt_top⟩
      exact MemLp.of_bound hcont.aestronglyMeasurable M
        ((ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx ↦ hM x (interior_subset hx))
    let w_i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hg_mem.toLp g
    have hg_eq_on : ∀ t : ι, ∀ x ∈ interior (T t).closedInterior, g x = (p t).1 x := by
      intro t x hx
      dsimp only [g]
      rw [Finset.sum_apply, Finset.sum_eq_single t
        (fun s _ hst ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hdisj hst.symm) hx) _)
        (fun h ↦ (h (Finset.mem_univ t)).elim), Set.indicator_of_mem hx]
    refine ⟨w_i, fun t ↦ ?_, ?_⟩
    · obtain ⟨q, hq_mem, hq_eq⟩ :=
        (Module.mem_polyFunSubmodule_iff_of_linearEquiv
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))).mp (p t).2
      refine ⟨q, hq_mem, ?_⟩
      have hnot_diff : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∉ (T t).closedInterior \ interior (T t).closedInterior :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using hdiff_t_zero t))
      filter_upwards [hg_mem.coeFn_toLp, hnot_diff] with x hwx hxnd hxK
      have hxin : x ∈ interior (T t).closedInterior := by
        by_contra hno; exact hxnd ⟨hxK, hno⟩
      rw [hwx, hg_eq_on t x hxin, hq_eq x]; rfl
    · have hnorm_eq : ‖v i - w_i‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (v i x - g x) ^ 2 ∂volume := by
        rw [lp_norm_sq_eq_integral_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (v i) w_i, hg_mem.coeFn_toLp] with x hsub_x hwx
        rw [hsub_x, Pi.sub_apply, hwx, Real.norm_eq_abs, sq_abs]
      have hint_sub : IntegrableOn (fun x ↦ (v i x - g x) ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        ((Lp.memLp (v i)).sub hg_mem).integrable_sq
      have hΩ_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (v i x - g x) ^ 2 ∂volume =
          ∑ t : ι, ∫ x in interior (T t).closedInterior, (v i x - (p t).1 x) ^ 2 ∂volume := by
        calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (v i x - g x) ^ 2 ∂volume
            = ∫ x in (⋃ t : ι, interior (T t).closedInterior), (v i x - g x) ^ 2 ∂volume :=
              (setIntegral_congr_set hΩ_ae_union).symm
          _ = ∫ x in (⋃ t ∈ (Finset.univ : Finset ι), interior (T t).closedInterior),
                (v i x - g x) ^ 2 ∂volume := by simp
          _ = ∑ t : ι, ∫ x in interior (T t).closedInterior, (v i x - g x) ^ 2 ∂volume :=
              integral_biUnion_finset Finset.univ (fun _ _ ↦ isOpen_interior.measurableSet)
                (fun _ _ _ _ hne ↦ hdisj hne) (fun t _ ↦ hint_sub.mono_set (hsub t))
          _ = ∑ t : ι, ∫ x in interior (T t).closedInterior, (v i x - (p t).1 x) ^ 2 ∂volume :=
              Finset.sum_congr rfl fun t _ ↦ setIntegral_congr_fun isOpen_interior.measurableSet
                fun x hx ↦ by rw [hg_eq_on t x hx]
      rw [hnorm_eq, hΩ_eq]
      exact hp
  choose w_comp hw_poly hw_est using hcomp
  let w : VecL2 ℝ d Ω := WithLp.toLp 2 w_comp
  refine ⟨w, fun t i ↦ hw_poly i t, ?_⟩
  have hrhs_nn : 0 ≤ C * h ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s v :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hh_pos.le _)) (vecSobolevHsNorm_nonneg ..)
  refine le_of_sq_le_sq ?_ hrhs_nn
  have hv_norm_sq : vecSobolevHsNorm Ω s v ^ 2 = ∑ i : Fin d, sobolevHsNorm Ω s (v i) ^ 2 := by
    rw [vecSobolevHsNorm_def]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpow_sq : (h ^ min s ((k : ℝ) + 1)) ^ 2 = h ^ (2 * min s ((k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le, Nat.cast_ofNat, mul_comm]
  calc ‖v - w‖ ^ 2
      = ∑ i : Fin d, ‖v i - w_comp i‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
    _ ≤ ∑ i : Fin d, C ^ 2 * h ^ (2 * min s ((k : ℝ) + 1)) * sobolevHsNorm Ω s (v i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hw_est i
    _ = C ^ 2 * h ^ (2 * min s ((k : ℝ) + 1)) * ∑ i : Fin d, sobolevHsNorm Ω s (v i) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ = (C * h ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s v) ^ 2 := by
        rw [mul_pow, mul_pow, hpow_sq, hv_norm_sq]

end BrokenSimplexApprox

end PaperLib.FiniteElement
end
