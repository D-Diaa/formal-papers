/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement

/-!
# Integration Against Operator-Valued Semispectral Measures

For an operator-valued semispectral measure `F : SemispectralMeasure Ω H`, the scalar `L¹(F)`
space `MemL1 F` consists of measurable functions `f : Ω → ℂ` that are integrable with respect to
every diagonal scalar measure `F.diag ξ`. By a Baire-category argument on `H`, every `f ∈ L¹(F)`
satisfies a uniform quadratic estimate `∫ ‖f‖ d(F.diag ξ) ≤ C * ‖ξ‖²`, which together with
polarization produces the unique bounded operator integral `integral F f ∈ H →L[ℂ] H` satisfying
`⟪ξ, integral F f ξ⟫_ℂ = ∫ x, f x ∂(F.diag ξ)` for all `ξ : H`.

## Main definitions

- `PaperLib.MeasureTheory.SemispectralMeasure.MemL1`: space `L¹(F)` of measurable functions
  `f : Ω → ℂ` integrable against every diagonal scalar measure `F.diag ξ`, with closure and
  sufficiency criteria.
- `PaperLib.MeasureTheory.SemispectralMeasure.integral`: operator integral `∫ f dF ∈ H →L[ℂ] H`
  (defaulting to `0` when `¬ MemL1 F f`).
- `PaperLib.MeasureTheory.SemispectralMeasure.withDensity`: weighted semispectral measure
  `Δ ↦ ∫_Δ g dF` associated with a nonnegative real density `g ∈ L¹(F)`.

## Main results

- `PaperLib.MeasureTheory.SemispectralMeasure.MemL1.exists_bound_integral_norm`: uniform
  Baire-category quadratic bound `∫ ‖f‖ d(F.diag ξ) ≤ C * ‖ξ‖²` on `L¹(F)`.
- `PaperLib.MeasureTheory.SemispectralMeasure.inner_integral_self`,
  `PaperLib.MeasureTheory.SemispectralMeasure.inner_integral_polarized`,
  `PaperLib.MeasureTheory.SemispectralMeasure.eq_integral_of_inner_self`: diagonal and polarized
  matrix elements of `integral F f`, and diagonal uniqueness.
- `PaperLib.MeasureTheory.SemispectralMeasure.adjoint_integral`: adjoint compatibility
  `(integral F f).adjoint = integral F (star f)` (alongside linearity, positivity/order, norm
  bounds, and almost-everywhere/support congruence).
- `PaperLib.MeasureTheory.SemispectralMeasure.integral_map`,
  `PaperLib.MeasureTheory.SemispectralMeasure.integral_conj`: measure transport and operator
  compression.
- `PaperLib.MeasureTheory.SemispectralMeasure.memL1_withDensity_iff`,
  `PaperLib.MeasureTheory.SemispectralMeasure.integral_withDensity`: integrability and
  change-of-density formulas for `withDensity F`.
- `PaperLib.MeasureTheory.SemispectralMeasure.integral_toSemispectralMeasure_eq`: identification of
  the semispectral operator integral against `P.toSemispectralMeasure` with `P.integral`.

## References

- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Univ. Press, 2003,
  DOI: `10.1017/cbo9780511546631`.
- E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Univ. Press, 1995,
  DOI: `10.1017/cbo9780511623721`.
- R. G. Bartle, N. Dunford, J. T. Schwartz, *Weak compactness and vector measures*,
  Canad. J. Math. **7** (1955), 289–305, DOI: `10.4153/cjm-1955-032-1`.
- A. S. Holevo, *Probabilistic and Statistical Aspects of Quantum Theory*, Edizioni della Normale,
  2011, DOI: `10.1007/978-88-7642-378-9`.
- K. Yosida, *Functional Analysis*, Springer, 1965, DOI: `10.1007/978-3-642-52814-9`.
- V. I. Bogachev, *Measure Theory*, Springer, 2007, DOI: `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set TauCeti
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace PaperLib.MeasureTheory.SemispectralMeasure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-! ### `L¹(F)` integrability -/

section MemL1

/-- A function `f : Ω → ℂ` belongs to `L¹(F)` (`MemL1 F f`) if it is measurable on `Ω` and
integrable with respect to every diagonal scalar measure `F.diag ξ`. -/
def MemL1 (F : SemispectralMeasure Ω H) (f : Ω → ℂ) : Prop :=
  Measurable f ∧ ∀ ξ : H, Integrable f (F.diag ξ)

theorem memL1_def (F : SemispectralMeasure Ω H) (f : Ω → ℂ) :
    MemL1 F f = (Measurable f ∧ ∀ ξ : H, Integrable f (F.diag ξ)) := by
  rfl

@[grind =]
theorem memL1_iff (F : SemispectralMeasure Ω H) (f : Ω → ℂ) :
    MemL1 F f ↔ Measurable f ∧ ∀ ξ : H, Integrable f (F.diag ξ) :=
  Iff.rfl

theorem MemL1.measurable {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f) :
    Measurable f :=
  hf.1

theorem MemL1.integrable {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f) (ξ : H) :
    Integrable f (F.diag ξ) :=
  hf.2 ξ

theorem MemL1.integrable_norm {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f)
    (ξ : H) : Integrable (fun x ↦ ‖f x‖) (F.diag ξ) :=
  (hf.integrable ξ).norm

theorem memL1_zero (F : SemispectralMeasure Ω H) : MemL1 F 0 :=
  ⟨measurable_zero, fun _ ↦ integrable_zero _ _ _⟩

theorem memL1_const (F : SemispectralMeasure Ω H) (c : ℂ) : MemL1 F (fun _ ↦ c) :=
  ⟨measurable_const, fun _ ↦ integrable_const c⟩

theorem MemL1.add {F : SemispectralMeasure Ω H} {f g : Ω → ℂ}
    (hf : MemL1 F f) (hg : MemL1 F g) : MemL1 F (f + g) :=
  ⟨hf.1.add hg.1, fun ξ ↦ (hf.2 ξ).add (hg.2 ξ)⟩

theorem MemL1.neg {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f) : MemL1 F (-f) :=
  ⟨hf.1.neg, fun ξ ↦ (hf.2 ξ).neg⟩

theorem MemL1.sub {F : SemispectralMeasure Ω H} {f g : Ω → ℂ}
    (hf : MemL1 F f) (hg : MemL1 F g) : MemL1 F (f - g) :=
  ⟨hf.1.sub hg.1, fun ξ ↦ (hf.2 ξ).sub (hg.2 ξ)⟩

theorem MemL1.smul {F : SemispectralMeasure Ω H} (c : ℂ) {f : Ω → ℂ} (hf : MemL1 F f) :
    MemL1 F (c • f) :=
  ⟨measurable_const.mul hf.1, fun ξ ↦ (hf.2 ξ).smul c⟩

theorem MemL1.star {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f) :
    MemL1 F (star f) :=
  ⟨Complex.continuous_conj.measurable.comp hf.1, fun ξ ↦ by
    simpa [Pi.star_def, RCLike.star_def] using
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (hf.2 ξ)⟩

theorem MemL1.indicator {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : MemL1 F f)
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) : MemL1 F (Δ.indicator f) :=
  ⟨hf.1.indicator hΔ, fun ξ ↦ (hf.2 ξ).indicator hΔ⟩

theorem MemL1.of_bdd {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : Measurable f)
    (C : ℝ) (hbdd : ∀ x, ‖f x‖ ≤ C) : MemL1 F f :=
  ⟨hf, fun _ ↦ Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbdd)⟩

theorem MemL1.of_norm_le {F : SemispectralMeasure Ω H} {f g : Ω → ℂ}
    (hf : Measurable f) (hg : MemL1 F g) (hle : ∀ x, ‖f x‖ ≤ ‖g x‖) : MemL1 F f :=
  ⟨hf, fun ξ ↦ (hg.2 ξ).norm.mono' hf.aestronglyMeasurable (ae_of_all _ hle)⟩

theorem MemL1.of_integrable_sq {F : SemispectralMeasure Ω H} {f : Ω → ℂ} (hf : Measurable f)
    (hsq : ∀ ξ : H, Integrable (fun x ↦ ‖f x‖ ^ 2) (F.diag ξ)) : MemL1 F f := by
  refine ⟨hf, fun ξ ↦ ?_⟩
  have hdom : Integrable (fun x ↦ (1 : ℝ) + ‖f x‖ ^ 2) (F.diag ξ) :=
    (integrable_const 1).add (hsq ξ)
  refine hdom.mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h1 : ‖f x‖ ≤ 1 + ‖f x‖ ^ 2 := by nlinarith [norm_nonneg (f x)]
  simpa [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖f x‖ ^ 2)] using h1

/-- Any measurable function continuous on a compact supporting set `K` of `F` lies in `L¹(F)`. -/
theorem memL1_of_isSupportedIn_compact [TopologicalSpace Ω]
    {F : SemispectralMeasure Ω H} {K : Set Ω} (hK : IsCompact K)
    (hsupp : F.IsSupportedIn K) {f : Ω → ℂ} (hf : Measurable f) (hfc : ContinuousOn f K) :
    MemL1 F f := by
  refine ⟨hf, fun ξ ↦ ?_⟩
  have hsupp' : F.diag ξ Kᶜ = 0 := (F.isSupportedIn_iff K).mp hsupp ξ
  rcases eq_empty_or_nonempty K with rfl | _
  · have hzero : F.diag ξ = 0 := by simpa using hsupp'
    rw [hzero]; exact integrable_zero_measure
  · obtain ⟨M, hM⟩ := hK.bddAbove_image hfc.norm
    refine Integrable.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [mem_ae_iff.mpr hsupp'] with x hx
    exact hM ⟨x, hx, rfl⟩

/-- Every continuous function on `Ω` lies in `L¹(F)` whenever `F` has compact support. -/
theorem memL1_of_continuous_of_hasCompactSupport [TopologicalSpace Ω]
    {F : SemispectralMeasure Ω H} (hsupp : F.HasCompactSupport) {f : Ω → ℂ}
    (hf_meas : Measurable f) (hf_cont : Continuous f) : MemL1 F f := by
  obtain ⟨_, hKc, hKs⟩ := F.hasCompactSupport_iff.mp hsupp
  exact memL1_of_isSupportedIn_compact hKc hKs hf_meas hf_cont.continuousOn

theorem memL1_map_iff (F : SemispectralMeasure Ω H) {κ : Ω → Ω'} (hκ : Measurable κ)
    {g : Ω' → ℂ} (hg : Measurable g) :
    MemL1 (F.map κ hκ) g ↔ MemL1 F (g ∘ κ) := by
  simp only [memL1_iff, hg, hg.comp hκ, true_and, SemispectralMeasure.map_diag]
  exact forall_congr' fun ξ ↦ integrable_map_measure hg.aestronglyMeasurable hκ.aemeasurable

theorem MemL1.conj {F : SemispectralMeasure Ω H} (V : H' →L[ℂ] H) {f : Ω → ℂ}
    (hf : MemL1 F f) : MemL1 (F.conj V) f :=
  ⟨hf.1, fun ξ ↦ by simpa only [SemispectralMeasure.conj_diag] using hf.2 (V ξ)⟩

end MemL1

/-! ### Variation domination and bounded Borel integral -/

section BoundedAndBaire

private lemma diag_zero_eq_zero (F : SemispectralMeasure Ω H) : F.diag 0 = 0 := by
  have h := F.inner_op Set.univ MeasurableSet.univ 0
  simp only [map_zero, inner_zero_left] at h
  have hreal : (F.diag 0).real Set.univ = 0 := by
    rw [measureReal_def]; exact_mod_cast h.symm
  exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal)

theorem variation_polarizedComplexMeasure_le (F : SemispectralMeasure Ω H) (ψ ξ : H) :
    (F.polarizedComplexMeasure ψ ξ).variation ≤
      (Real.toNNReal (‖ξ‖ / (2 * ‖ψ‖))) • F.diag ψ +
        (Real.toNNReal (‖ψ‖ / (2 * ‖ξ‖))) • F.diag ξ := by
  let a : ℝ≥0 := Real.toNNReal (‖ξ‖ / (2 * ‖ψ‖))
  let b : ℝ≥0 := Real.toNNReal (‖ψ‖ / (2 * ‖ξ‖))
  let m : Measure Ω := a • F.diag ψ + b • F.diag ξ
  have hm : ∀ Δ : Set Ω, m.real Δ = (a : ℝ) * (F.diag ψ).real Δ + (b : ℝ) * (F.diag ξ).real Δ :=
    fun Δ ↦ by
      have ha_top : a • F.diag ψ Δ ≠ ⊤ := by
        simpa [smul_apply] using measure_ne_top (a • F.diag ψ) Δ
      have hb_top : b • F.diag ξ Δ ≠ ⊤ := by
        simpa [smul_apply] using measure_ne_top (b • F.diag ξ) Δ
      rw [Measure.real]
      dsimp only [m]
      rw [add_apply, smul_apply, smul_apply, ENNReal.toReal_add ha_top hb_top,
        ENNReal.toReal_smul, ENNReal.toReal_smul, NNReal.smul_def, NNReal.smul_def,
        smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def]
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun Δ hΔ ↦ ?_
  have hbound : ‖F.polarizedComplexMeasure ψ ξ Δ‖ ≤ m.real Δ := by
    refine (F.norm_polarizedComplexMeasure_apply_le Δ hΔ).trans_eq ?_
    rw [hm Δ]
    have hnn : 0 ≤ ‖ξ‖ / (2 * ‖ψ‖) := by positivity
    have hnn' : 0 ≤ ‖ψ‖ / (2 * ‖ξ‖) := by positivity
    simp [a, b, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hnn']
  simpa only [measureReal_def, ofReal_norm] using ENNReal.ofReal_le_of_le_toReal hbound

theorem integrable_polarizedComplexMeasure (F : SemispectralMeasure Ω H) {f : Ω → ℂ}
    (hf : MemL1 F f) (ψ ξ : H) : (F.polarizedComplexMeasure ψ ξ).Integrable f := by
  refine Integrable.mono_measure ?_ (variation_polarizedComplexMeasure_le F ψ ξ)
  exact ((hf.integrable ψ).smul_measure ENNReal.coe_ne_top).add_measure
    ((hf.integrable ξ).smul_measure ENNReal.coe_ne_top)

theorem norm_integral_polarizedComplexMeasure_le_of_quad (F : SemispectralMeasure Ω H)
    {f : Ω → ℂ} (hf : MemL1 F f) {C : ℝ}
    (hC : ∀ ξ : H, ∫ x, ‖f x‖ ∂(F.diag ξ) ≤ C * ‖ξ‖ ^ 2) (ψ ξ : H) :
    ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ψ ξ]‖ ≤
      C * ‖ψ‖ * ‖ξ‖ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let a : ℝ≥0 := Real.toNNReal (‖ξ‖ / (2 * ‖ψ‖))
  let b : ℝ≥0 := Real.toNNReal (‖ψ‖ / (2 * ‖ξ‖))
  have hmajor := variation_polarizedComplexMeasure_le F ψ ξ
  have hint_a : Integrable (fun x ↦ ‖f x‖) (a • F.diag ψ) :=
    (hf.integrable_norm ψ).smul_measure ENNReal.coe_ne_top
  have hint_b : Integrable (fun x ↦ ‖f x‖) (b • F.diag ξ) :=
    (hf.integrable_norm ξ).smul_measure ENNReal.coe_ne_top
  calc ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ψ ξ]‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ *
          ∫ x, ‖f x‖ ∂(F.polarizedComplexMeasure ψ ξ).variation :=
        VectorMeasure.norm_integral_le_integral_norm
    _ ≤ 1 * ∫ x, ‖f x‖ ∂(F.polarizedComplexMeasure ψ ξ).variation :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
          (integral_nonneg fun _ ↦ norm_nonneg _)
    _ = ∫ x, ‖f x‖ ∂(F.polarizedComplexMeasure ψ ξ).variation := one_mul _
    _ ≤ ∫ x, ‖f x‖ ∂(a • F.diag ψ + b • F.diag ξ) :=
        integral_mono_measure hmajor (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hint_a.add_measure hint_b)
    _ = (a : ℝ) * ∫ x, ‖f x‖ ∂(F.diag ψ) + (b : ℝ) * ∫ x, ‖f x‖ ∂(F.diag ξ) := by
        rw [integral_add_measure hint_a hint_b, integral_smul_nnreal_measure,
          integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def]
        rfl
    _ ≤ (a : ℝ) * (C * ‖ψ‖ ^ 2) + (b : ℝ) * (C * ‖ξ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hC ψ) a.2) (mul_le_mul_of_nonneg_left (hC ξ) b.2)
    _ = C * ‖ψ‖ * ‖ξ‖ := by
        have ha : (a : ℝ) = ‖ξ‖ / (2 * ‖ψ‖) := Real.coe_toNNReal _ (by positivity)
        have hb : (b : ℝ) = ‖ψ‖ / (2 * ‖ξ‖) := Real.coe_toNNReal _ (by positivity)
        rw [ha, hb]
        field_simp [hψ_pos.ne', hξ_pos.ne']
        ring

private def boundedIntegralAux (F : SemispectralMeasure Ω H) {u : Ω → ℂ} (hu : Measurable u)
    {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) : H →L[ℂ] H :=
  have huL1 : MemL1 F u := MemL1.of_bdd hu M hM
  have hC : ∀ ξ : H,
      ∫ x, ‖u x‖ ∂(F.diag ξ) ≤ max M 0 * ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 :=
    fun ξ ↦ by
      have hle : ∫ x, ‖u x‖ ∂(F.diag ξ) ≤ ∫ _, max M 0 ∂(F.diag ξ) :=
        integral_mono (huL1.integrable_norm ξ) (integrable_const _) fun x ↦
          (hM x).trans (le_max_left M 0)
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm] at hle
      exact hle.trans (by
        calc max M 0 * (F.diag ξ).real Set.univ
            ≤ max M 0 * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (F.diag_real_univ_le ξ) (le_max_right M 0)
          _ = max M 0 * ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 := by ring)
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun ψ ξ ↦ ∫ᵛ x, u x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ψ ξ])
      (fun ψ ψ' ξ ↦ by
        rw [F.polarizedComplexMeasure_add_left,
          VectorMeasure.integral_add_vectorMeasure (integrable_polarizedComplexMeasure F huL1 ψ ξ)
            (integrable_polarizedComplexMeasure F huL1 ψ' ξ)])
      (fun c ψ ξ ↦ by
        rw [F.polarizedComplexMeasure_smul_left, VectorMeasure.integral_smul_vectorMeasure_mul,
          smul_eq_mul, starRingEnd_apply])
      (fun ψ ξ ξ' ↦ by
        rw [F.polarizedComplexMeasure_add_right,
          VectorMeasure.integral_add_vectorMeasure (integrable_polarizedComplexMeasure F huL1 ψ ξ)
            (integrable_polarizedComplexMeasure F huL1 ψ ξ')])
      (fun c ψ ξ ↦ by
        rw [F.polarizedComplexMeasure_smul_right, VectorMeasure.integral_smul_vectorMeasure_mul,
          smul_eq_mul, RingHom.id_apply])).mkContinuous₂
      (max M 0 * ‖F.op Set.univ MeasurableSet.univ‖)
      (norm_integral_polarizedComplexMeasure_le_of_quad F huL1 hC)
  (InnerProductSpace.continuousLinearMapOfBilin B).adjoint

private lemma inner_boundedIntegralAux_self (F : SemispectralMeasure Ω H) {u : Ω → ℂ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) (ξ : H) :
    ⟪ξ, boundedIntegralAux F hu hM ξ⟫_ℂ = ∫ x, u x ∂(F.diag ξ) := by
  dsimp only [boundedIntegralAux]
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact F.integral_polarizedComplexMeasure_self u ξ

/-- **Baire-category uniform quadratic estimate for `L¹(F)`**: every `f ∈ L¹(F)` admits a
constant `C ≥ 0` such that `∫ ‖f‖ d(F.diag ξ) ≤ C * ‖ξ‖²` for all `ξ : H`. -/
theorem MemL1.exists_bound_integral_norm {F : SemispectralMeasure Ω H} {f : Ω → ℂ}
    (hf : MemL1 F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : H, ∫ x, ‖f x‖ ∂(F.diag ξ) ≤ C * ‖ξ‖ ^ 2 := by
  let S : ℕ → Set Ω := fun k ↦ {x : Ω | ‖f x‖ ≤ (k : ℝ)}
  have hS : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    measurableSet_le hf.1.norm measurable_const
  let g : ℕ → Ω → ℂ := fun k ↦ (S k).indicator fun x ↦ ((‖f x‖ : ℝ) : ℂ)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (Complex.measurable_ofReal.comp hf.1.norm).indicator (hS k)
  have hg_bdd : ∀ k : ℕ, ∀ x : Ω, ‖g k x‖ ≤ (k : ℝ) := fun k x ↦ by
    by_cases hx : x ∈ S k
    · have hx' : ‖f x‖ ≤ (k : ℝ) := hx
      simpa [g, hx] using hx'
    · simp [g, hx, Nat.cast_nonneg]
  let T : ℕ → H →L[ℂ] H := fun k ↦ boundedIntegralAux F (hg_meas k) (hg_bdd k)
  let p : ℕ → H → ℝ := fun k ξ ↦ (⟪ξ, T k ξ⟫_ℂ).re
  have hp_eq : ∀ k ξ, p k ξ = ∫ x, (S k).indicator (fun y ↦ ‖f y‖) x ∂(F.diag ξ) := fun k ξ ↦ by
    dsimp only [p, T]
    rw [inner_boundedIntegralAux_self]
    have hre : (fun x ↦ g k x) = fun x ↦ (((S k).indicator (fun y ↦ ‖f y‖) x : ℝ) : ℂ) := by
      ext x; by_cases hx : x ∈ S k <;> simp [g, hx]
    rw [hre, integral_complex_ofReal, Complex.ofReal_re]
  have hp_nonneg : ∀ k ξ, 0 ≤ p k ξ := fun k ξ ↦ by
    rw [hp_eq]
    exact integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  have hp_cont : ∀ k, Continuous (p k) := fun k ↦
    Complex.continuous_re.comp (continuous_id.inner (T k).continuous)
  have hp_para : ∀ k (u v : H), p k (u - v) ≤ 2 * p k u + 2 * p k v := fun k u v ↦ by
    have hid : ⟪u - v, T k (u - v)⟫_ℂ + ⟪u + v, T k (u + v)⟫_ℂ =
        2 * ⟪u, T k u⟫_ℂ + 2 * ⟪v, T k v⟫_ℂ := by
      simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left,
        inner_add_right]
      ring
    have hre := congrArg Complex.re hid
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hre
    linarith [hp_nonneg k (u + v)]
  have hp_smul : ∀ k (r : ℝ) (ξ : H), p k ((r : ℂ) • ξ) = r ^ 2 * p k ξ := fun k r ξ ↦ by
    have h1 : ⟪(r : ℂ) • ξ, T k ((r : ℂ) • ξ)⟫_ℂ = (r : ℂ) ^ 2 * ⟪ξ, T k ξ⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    have h2 := congrArg Complex.re h1
    simpa [p, ← Complex.ofReal_pow] using h2
  let Cset : ℕ → Set H := fun n ↦ ⋂ k : ℕ, {ξ : H | p k ξ ≤ (n : ℝ)}
  have hC_closed : ∀ n : ℕ, IsClosed (Cset n) := fun n ↦
    isClosed_iInter fun k ↦ isClosed_le (hp_cont k) continuous_const
  have hC_cover : ⋃ n : ℕ, Cset n = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun ξ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∫ x, ‖f x‖ ∂(F.diag ξ))
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr fun k ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hp_eq]
    refine (integral_mono (Integrable.indicator (hf.integrable_norm ξ) (hS k))
      (hf.integrable_norm ξ) fun x ↦ ?_).trans hn
    by_cases hx : x ∈ S k <;> simp [hx]
  obtain ⟨n₀, ξ₀, hξ₀⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_cover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ₀ hξ₀
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb : Metric.closedBall ξ₀ r ⊆ Cset n₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)
  let C : ℝ := 4 * (n₀ : ℝ) / r ^ 2
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp [diag_zero_eq_zero]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let t : ℝ := r / ‖ξ‖
    have ht_ne : t ≠ 0 := by positivity
    let w : H := (t : ℂ) • ξ
    have hw_norm : ‖w‖ = r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      dsimp only [t]
      exact div_mul_cancel₀ r hξ_pos.ne'
    have hξ₀_mem : ξ₀ ∈ Cset n₀ := hcb (Metric.mem_closedBall_self hr.le)
    have hξ₀w_mem : ξ₀ + w ∈ Cset n₀ := hcb (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw_norm])
    have hp_le : ∀ k : ℕ, p k ξ ≤ C * ‖ξ‖ ^ 2 := fun k ↦ by
      have h1 : p k (ξ₀ + w) ≤ (n₀ : ℝ) := Set.mem_iInter.mp hξ₀w_mem k
      have h2 : p k ξ₀ ≤ (n₀ : ℝ) := Set.mem_iInter.mp hξ₀_mem k
      have hw_eq : w = (ξ₀ + w) - ξ₀ := (add_sub_cancel_left ξ₀ w).symm
      have hpk_w : p k w ≤ 4 * (n₀ : ℝ) := by
        rw [hw_eq]
        linarith [hp_para k (ξ₀ + w) ξ₀]
      rw [hp_smul] at hpk_w
      have ht_pos : 0 < t ^ 2 := by positivity
      calc p k ξ = (t ^ 2 * p k ξ) / t ^ 2 := by field_simp [ht_ne]
        _ ≤ (4 * (n₀ : ℝ)) / t ^ 2 := div_le_div_of_nonneg_right hpk_w ht_pos.le
        _ = C * ‖ξ‖ ^ 2 := by
            dsimp only [C, t]
            field_simp [hr.ne', hξ_pos.ne']
    have htend : Tendsto (fun k : ℕ ↦ p k ξ) atTop (𝓝 (∫ x, ‖f x‖ ∂(F.diag ξ))) := by
      simp_rw [hp_eq]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (hf.1.norm.indicator (hS k)).aestronglyMeasurable) (hf.integrable_norm ξ)
        (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)]
        by_cases hx : x ∈ S k <;> simp [hx]
      · obtain ⟨K, hK⟩ := exists_nat_ge ‖f x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
        have hxk : x ∈ S k := hK.trans (Nat.cast_le.mpr hk)
        simp [hxk]
    exact le_of_tendsto htend (Eventually.of_forall hp_le)

end BoundedAndBaire

/-! ### Semispectral operator integral and calculus -/

section OperatorIntegral

/-- Operator integral `∫ f dF ∈ H →L[ℂ] H` of a function `f : Ω → ℂ` with respect to a
semispectral measure `F`. Returns `0` when `¬ MemL1 F f`, and otherwise returns the unique bounded
operator satisfying `⟪ξ, integral F f ξ⟫_ℂ = ∫ x, f x ∂(F.diag ξ)`. -/
def integral (F : SemispectralMeasure Ω H) (f : Ω → ℂ) : H →L[ℂ] H := by
  classical
  exact if hf : MemL1 F f then
    let hC := hf.exists_bound_integral_norm
    let B : H →L⋆[ℂ] H →L[ℂ] ℂ :=
      (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
        (fun ψ ξ ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ψ ξ])
        (fun ψ ψ' ξ ↦ by
          rw [F.polarizedComplexMeasure_add_left,
            VectorMeasure.integral_add_vectorMeasure (integrable_polarizedComplexMeasure F hf ψ ξ)
              (integrable_polarizedComplexMeasure F hf ψ' ξ)])
        (fun c ψ ξ ↦ by
          rw [F.polarizedComplexMeasure_smul_left, VectorMeasure.integral_smul_vectorMeasure_mul,
            smul_eq_mul, starRingEnd_apply])
        (fun ψ ξ ξ' ↦ by
          rw [F.polarizedComplexMeasure_add_right,
            VectorMeasure.integral_add_vectorMeasure (integrable_polarizedComplexMeasure F hf ψ ξ)
              (integrable_polarizedComplexMeasure F hf ψ ξ')])
        (fun c ψ ξ ↦ by
          rw [F.polarizedComplexMeasure_smul_right, VectorMeasure.integral_smul_vectorMeasure_mul,
            smul_eq_mul, RingHom.id_apply])).mkContinuous₂
        hC.choose
        (norm_integral_polarizedComplexMeasure_le_of_quad F hf hC.choose_spec.2)
    (InnerProductSpace.continuousLinearMapOfBilin B).adjoint
  else 0

theorem integral_of_not_memL1 (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : ¬ MemL1 F f) :
    integral F f = 0 := by
  classical
  dsimp only [integral]
  split_ifs
  rfl

theorem inner_integral_polarized (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f)
    (ψ ξ : H) :
    ⟪ψ, integral F f ξ⟫_ℂ =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ψ ξ] := by
  classical
  dsimp only [integral]
  split_ifs
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- Diagonal matrix elements of `integral F f` recover the Bochner integrals against `F.diag ξ`. -/
theorem inner_integral_self (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f) (ξ : H) :
    ⟪ξ, integral F f ξ⟫_ℂ = ∫ x, f x ∂(F.diag ξ) := by
  rw [inner_integral_polarized F hf ξ ξ, F.integral_polarizedComplexMeasure_self f ξ]

/-- Uniqueness of the semispectral integral: any bounded operator `T` with `⟪ξ, T ξ⟫_ℂ = ∫ f dμ_ξ`
for all `ξ : H` equals `integral F f` whenever `f ∈ L¹(F)`. -/
theorem eq_integral_of_inner_self (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f)
    {T : H →L[ℂ] H} (hT : ∀ ξ : H, ⟪ξ, T ξ⟫_ℂ = ∫ x, f x ∂(F.diag ξ)) :
    T = integral F f :=
  ContinuousLinearMap.eq_of_diagonal T (integral F f) fun ξ ↦
    (hT ξ).trans (inner_integral_self F hf ξ).symm

@[simp]
theorem integral_zero (F : SemispectralMeasure Ω H) : integral F 0 = 0 := by
  symm
  exact eq_integral_of_inner_self F (memL1_zero F) fun ξ ↦ by simp

@[simp]
theorem integral_const (F : SemispectralMeasure Ω H) (c : ℂ) :
    integral F (fun _ ↦ c) = c • F.op Set.univ MeasurableSet.univ := by
  symm
  refine eq_integral_of_inner_self F (memL1_const F c) fun ξ ↦ ?_
  rw [smul_apply, inner_smul_right, F.inner_op, MeasureTheory.integral_const, measureReal_def,
    Complex.real_smul, mul_comm]

@[simp]
theorem integral_one (F : SemispectralMeasure Ω H) :
    integral F 1 = F.op Set.univ MeasurableSet.univ := by
  simpa only [Pi.one_def, one_smul] using integral_const F 1

theorem integral_indicator_one (F : SemispectralMeasure Ω H) {Δ : Set Ω}
    (hΔ : MeasurableSet Δ) :
    integral F (Δ.indicator 1) = F.op Δ hΔ := by
  symm
  refine eq_integral_of_inner_self F ((memL1_const F 1).indicator hΔ) fun ξ ↦ ?_
  rw [F.inner_op Δ hΔ ξ, MeasureTheory.integral_indicator hΔ, setIntegral_const,
    Complex.real_smul, mul_one, measureReal_def]

theorem integral_add (F : SemispectralMeasure Ω H) {f g : Ω → ℂ}
    (hf : MemL1 F f) (hg : MemL1 F g) :
    integral F (f + g) = integral F f + integral F g := by
  symm
  refine eq_integral_of_inner_self F (hf.add hg) fun ξ ↦ ?_
  rw [add_apply, inner_add_right, inner_integral_self F hf ξ, inner_integral_self F hg ξ,
    ← MeasureTheory.integral_add (hf.integrable ξ) (hg.integrable ξ)]
  rfl

theorem integral_neg (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f) :
    integral F (-f) = -integral F f := by
  symm
  refine eq_integral_of_inner_self F hf.neg fun ξ ↦ ?_
  rw [neg_apply, inner_neg_right, inner_integral_self F hf ξ, ← MeasureTheory.integral_neg]
  rfl

theorem integral_sub (F : SemispectralMeasure Ω H) {f g : Ω → ℂ}
    (hf : MemL1 F f) (hg : MemL1 F g) :
    integral F (f - g) = integral F f - integral F g := by
  symm
  refine eq_integral_of_inner_self F (hf.sub hg) fun ξ ↦ ?_
  rw [sub_apply, inner_sub_right, inner_integral_self F hf ξ, inner_integral_self F hg ξ,
    ← MeasureTheory.integral_sub (hf.integrable ξ) (hg.integrable ξ)]
  rfl

theorem integral_smul (F : SemispectralMeasure Ω H) (c : ℂ) {f : Ω → ℂ} (hf : MemL1 F f) :
    integral F (c • f) = c • integral F f := by
  symm
  refine eq_integral_of_inner_self F (hf.smul c) fun ξ ↦ ?_
  rw [smul_apply, inner_smul_right, inner_integral_self F hf ξ, ← integral_const_mul]
  rfl

theorem integral_finset_sum {ι : Type*} (F : SemispectralMeasure Ω H) (s : Finset ι)
    (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, MemL1 F (f i)) :
    integral F (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, integral F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmem : MemL1 F (f a) := hf a (Finset.mem_insert_self a s)
    have hsum : MemL1 F (fun x ↦ ∑ i ∈ s, f i x) :=
      ⟨Finset.measurable_sum s fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1,
        fun ξ ↦ MeasureTheory.integrable_finsetSum s fun i hi ↦
          (hf i (Finset.mem_insert_of_mem hi)).2 ξ⟩
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, integral_add F hmem hsum, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem adjoint_integral (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f) :
    (integral F f).adjoint = integral F (star f) := by
  refine eq_integral_of_inner_self F hf.star fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    inner_integral_self F hf ξ, ← integral_conj]
  rfl

theorem isSelfAdjoint_integral_ofReal (F : SemispectralMeasure Ω H) {g : Ω → ℝ}
    (hg : MemL1 F (fun x ↦ (g x : ℂ))) :
    IsSelfAdjoint (integral F fun x ↦ (g x : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_integral F hg]
  congr 1; ext x; simp

theorem isPositive_integral_ofReal_of_nonneg (F : SemispectralMeasure Ω H) {g : Ω → ℝ}
    (hg : MemL1 F (fun x ↦ (g x : ℂ))) (hnn : ∀ x, 0 ≤ g x) :
    (integral F fun x ↦ (g x : ℂ)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro ξ
  have hsym : ⟪(integral F fun x ↦ (g x : ℂ)) ξ, ξ⟫_ℂ =
      ⟪ξ, (integral F fun x ↦ (g x : ℂ)) ξ⟫_ℂ :=
    (isSelfAdjoint_integral_ofReal F hg).isSymmetric ξ ξ
  rw [hsym, inner_integral_self F hg ξ, integral_complex_ofReal]
  exact ⟨rfl, integral_nonneg hnn⟩

theorem integral_ofReal_nonneg (F : SemispectralMeasure Ω H) {g : Ω → ℝ}
    (hg : MemL1 F (fun x ↦ (g x : ℂ))) (hnn : ∀ x, 0 ≤ g x) :
    0 ≤ integral F fun x ↦ (g x : ℂ) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_integral_ofReal_of_nonneg F hg hnn)

theorem integral_ofReal_mono (F : SemispectralMeasure Ω H) {g₁ g₂ : Ω → ℝ}
    (hg₁ : MemL1 F (fun x ↦ (g₁ x : ℂ))) (hg₂ : MemL1 F (fun x ↦ (g₂ x : ℂ)))
    (hle : ∀ x, g₁ x ≤ g₂ x) :
    (integral F fun x ↦ (g₁ x : ℂ)) ≤ integral F fun x ↦ (g₂ x : ℂ) := by
  have hsub :
      (fun x ↦ ((g₂ x - g₁ x : ℝ) : ℂ)) = (fun x ↦ (g₂ x : ℂ)) - (fun x ↦ (g₁ x : ℂ)) := by
    ext x; simp
  have hg_sub : MemL1 F fun x ↦ ((g₂ x - g₁ x : ℝ) : ℂ) := hsub ▸ hg₂.sub hg₁
  rw [ContinuousLinearMap.le_def, ← integral_sub F hg₂ hg₁, ← hsub]
  exact isPositive_integral_ofReal_of_nonneg F hg_sub fun x ↦ sub_nonneg.mpr (hle x)

theorem norm_integral_le_of_quad (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf : MemL1 F f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ : H, ∫ x, ‖f x‖ ∂(F.diag ξ) ≤ C * ‖ξ‖ ^ 2) :
    ‖integral F f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun ξ ↦ ?_
  by_cases hz : integral F f ξ = 0
  · rw [hz, norm_zero]; positivity
  have hpos : 0 < ‖integral F f ξ‖ := norm_pos_iff.mpr hz
  have h1 : ‖integral F f ξ‖ ^ 2 ≤ C * ‖integral F f ξ‖ * ‖ξ‖ := by
    have hpol := inner_integral_polarized F hf (integral F f ξ) ξ
    have hre : ‖integral F f ξ‖ ^ 2 = ‖⟪integral F f ξ, integral F f ξ⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hre, hpol]
    exact norm_integral_polarizedComplexMeasure_le_of_quad F hf hC (integral F f ξ) ξ
  exact le_of_mul_le_mul_left (by nlinarith) hpos

theorem norm_integral_le_of_bdd (F : SemispectralMeasure Ω H) {f : Ω → ℂ} (hf_meas : Measurable f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) :
    ‖integral F f‖ ≤ M * ‖F.op Set.univ MeasurableSet.univ‖ := by
  refine norm_integral_le_of_quad F (MemL1.of_bdd hf_meas M hM) (by positivity) fun ξ ↦ ?_
  have hle : ∫ x, ‖f x‖ ∂(F.diag ξ) ≤ ∫ _, M ∂(F.diag ξ) :=
    integral_mono ((MemL1.of_bdd hf_meas M hM).integrable_norm ξ) (integrable_const _) hM
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm] at hle
  calc ∫ x, ‖f x‖ ∂(F.diag ξ)
      ≤ M * (F.diag ξ).real Set.univ := hle
    _ ≤ M * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (F.diag_real_univ_le ξ) hM0
    _ = M * ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 := by ring

theorem integral_congr_ae (F : SemispectralMeasure Ω H) {f g : Ω → ℂ}
    (hf : MemL1 F f) (hg_meas : Measurable g) (hae : ∀ ξ : H, f =ᵐ[F.diag ξ] g) :
    integral F f = integral F g := by
  have hg : MemL1 F g :=
    ⟨hg_meas, fun ξ ↦ (hf.integrable ξ).congr (hae ξ)⟩
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ ?_
  rw [inner_integral_self F hf ξ, inner_integral_self F hg ξ]
  exact MeasureTheory.integral_congr_ae (hae ξ)

theorem integral_congr_of_isSupportedIn {F : SemispectralMeasure Ω H} {K : Set Ω}
    (hsupp : F.IsSupportedIn K) {f g : Ω → ℂ} (hf : MemL1 F f) (hg_meas : Measurable g)
    (heq : ∀ x ∈ K, f x = g x) :
    integral F f = integral F g :=
  integral_congr_ae F hf hg_meas fun ξ ↦ by
    have hae : ∀ᵐ x ∂(F.diag ξ), x ∈ K := mem_ae_iff.mpr ((F.isSupportedIn_iff K).mp hsupp ξ)
    exact hae.mono fun x hx ↦ heq x hx

theorem integral_indicator_eq_of_isSupportedIn {F : SemispectralMeasure Ω H} {K : Set Ω}
    (hsupp : F.IsSupportedIn K) {Δ : Set Ω} (hΔ : MeasurableSet Δ) (hKΔ : K ⊆ Δ)
    {f : Ω → ℂ} (hf : MemL1 F f) :
    integral F (Δ.indicator f) = integral F f :=
  integral_congr_of_isSupportedIn hsupp (hf.indicator hΔ) hf.1 fun _ hx ↦
    Set.indicator_of_mem (hKΔ hx) f

/-- **Measure transport for semispectral operator integrals**: integrating `g` against
`F.map κ hκ` equals integrating `g ∘ κ` against `F`. -/
theorem integral_map (F : SemispectralMeasure Ω H) (κ : Ω → Ω') (hκ : Measurable κ)
    {g : Ω' → ℂ} (hg : Measurable g) (hgL1 : MemL1 F (g ∘ κ)) :
    integral (F.map κ hκ) g = integral F (g ∘ κ) := by
  have hmapL1 : MemL1 (F.map κ hκ) g := (memL1_map_iff F hκ hg).mpr hgL1
  symm
  refine eq_integral_of_inner_self (F.map κ hκ) hmapL1 fun ξ ↦ ?_
  rw [inner_integral_self F hgL1 ξ, SemispectralMeasure.map_diag,
    MeasureTheory.integral_map hκ.aemeasurable hg.aestronglyMeasurable]
  rfl

/-- Compression commutes with operator integration: `∫ f d(V† F V) = V† (∫ f dF) V`. -/
theorem integral_conj (F : SemispectralMeasure Ω H) (V : H' →L[ℂ] H) {f : Ω → ℂ}
    (hf : MemL1 F f) :
    integral (F.conj V) f = V.adjoint ∘L integral F f ∘L V := by
  symm
  refine eq_integral_of_inner_self (F.conj V) (hf.conj V) fun ξ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, SemispectralMeasure.conj_diag,
    inner_integral_self F hf (V ξ)]

/-- Integrating a bounded Borel symbol against `P.toSemispectralMeasure` agrees with
`P.integral`. -/
theorem integral_toSemispectralMeasure_eq (P : ProjValMeasure Ω H)
    (f : BoundedBorelFunction Ω) :
    integral P.toSemispectralMeasure f = P.integral f := by
  have hf : MemL1 P.toSemispectralMeasure f :=
    MemL1.of_bdd f.measurable ‖f‖ f.norm_coe_le_norm
  symm
  refine eq_integral_of_inner_self P.toSemispectralMeasure hf fun ξ ↦ ?_
  rw [TauCeti.ProjValMeasure.toSemispectralMeasure_diag,
    P.integral_diag_eq_inner_integral f ξ]

end OperatorIntegral

/-! ### Weighted semispectral measures (`withDensity F`) -/

section WithDensity

/-- Weighted semispectral measure `Δ ↦ ∫_Δ g dF` associated with a nonnegative real density
`g ∈ L¹(F)`. -/
def withDensity (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ))) :
    SemispectralMeasure Ω H where
  op Δ _ := integral F (Δ.indicator fun x ↦ (g x : ℂ))
  diag ξ := (F.diag ξ).withDensity fun x ↦ ENNReal.ofReal (g x)
  diag_finite ξ := by
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
    have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂(F.diag ξ) < ∞ := by
      have hint := (hg_int.integrable_norm ξ).2
      rw [hasFiniteIntegral_iff_eNorm] at hint
      simpa only [Complex.norm_real, Real.norm_of_nonneg (hg_nn _), Real.eNorm_eq_ofReal (hg_nn _)]
        using hint
    simpa using hfin
  inner_op Δ hΔ ξ := by
    rw [inner_integral_self F (hg_int.indicator hΔ) ξ, MeasureTheory.integral_indicator hΔ,
      integral_complex_ofReal, MeasureTheory.withDensity_apply _ hΔ]
    have hint_on : IntegrableOn g Δ (F.diag ξ) := by
      have := (hg_int.integrable ξ).integrableOn (s := Δ)
      simpa [IntegrableOn] using this.re
    have hnn_ae : ∀ᵐ x ∂((F.diag ξ).restrict Δ), 0 ≤ g x := ae_of_all _ hg_nn
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae
    rw [← hlint, ENNReal.toReal_ofReal (setIntegral_nonneg hΔ fun x _ ↦ hg_nn x)]

@[simp]
theorem withDensity_op (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ)))
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (withDensity F g hg_nn hg_int).op Δ hΔ = integral F (Δ.indicator fun x ↦ (g x : ℂ)) := by
  rfl

@[simp]
theorem withDensity_diag (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ))) (ξ : H) :
    (withDensity F g hg_nn hg_int).diag ξ =
      (F.diag ξ).withDensity fun x ↦ ENNReal.ofReal (g x) := by
  rfl

theorem memL1_withDensity_iff (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ)))
    {f : Ω → ℂ} (hf : Measurable f) :
    MemL1 (withDensity F g hg_nn hg_int) f ↔ MemL1 F (fun x ↦ (g x : ℂ) * f x) := by
  have hg_meas : Measurable g := Complex.continuous_re.measurable.comp hg_int.measurable
  have hmf : Measurable fun x ↦ (g x : ℂ) * f x := hg_int.measurable.mul hf
  let g_nnr : Ω → ℝ≥0 := fun x ↦ ⟨g x, hg_nn x⟩
  have hg_nnr : Measurable g_nnr := hg_meas.subtype_mk
  have hcoe : (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ (g_nnr x : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (hg_nn x)]; rfl
  simp only [memL1_iff, hf, hmf, true_and, withDensity_diag, hcoe]
  refine forall_congr' fun ξ ↦ ?_
  rw [integrable_withDensity_iff_integrable_smul hg_nnr]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  change (g_nnr x : ℝ) • f x = (g x : ℂ) * f x
  rw [Complex.real_smul]
  rfl

theorem integral_withDensity (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ)))
    {f : Ω → ℂ} (hf : Measurable f) (hfg : MemL1 F (fun x ↦ (g x : ℂ) * f x)) :
    integral (withDensity F g hg_nn hg_int) f = integral F (fun x ↦ (g x : ℂ) * f x) := by
  have hf' : MemL1 (withDensity F g hg_nn hg_int) f :=
    (memL1_withDensity_iff F g hg_nn hg_int hf).mpr hfg
  have hg_meas : Measurable g := Complex.continuous_re.measurable.comp hg_int.measurable
  let g_nnr : Ω → ℝ≥0 := fun x ↦ ⟨g x, hg_nn x⟩
  have hg_nnr : Measurable g_nnr := hg_meas.subtype_mk
  have hcoe : (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ (g_nnr x : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (hg_nn x)]; rfl
  symm
  refine eq_integral_of_inner_self (withDensity F g hg_nn hg_int) hf' fun ξ ↦ ?_
  rw [inner_integral_self F hfg ξ, withDensity_diag, hcoe,
    integral_withDensity_eq_integral_smul hg_nnr]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (g x : ℂ) * f x = (g_nnr x : ℝ) • f x
  rw [Complex.real_smul]
  rfl

theorem withDensity_isSupportedIn (F : SemispectralMeasure Ω H) (g : Ω → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : MemL1 F (fun x ↦ (g x : ℂ)))
    {K : Set Ω} (hsupp : F.IsSupportedIn K) :
    (withDensity F g hg_nn hg_int).IsSupportedIn K := by
  rw [SemispectralMeasure.isSupportedIn_iff] at hsupp ⊢
  intro ξ
  rw [withDensity_diag]
  exact (withDensity_absolutelyContinuous _ _) (hsupp ξ)

theorem withDensity_hasCompactSupport [TopologicalSpace Ω] (F : SemispectralMeasure Ω H)
    (g : Ω → ℝ) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : MemL1 F (fun x ↦ (g x : ℂ))) (hsupp : F.HasCompactSupport) :
    (withDensity F g hg_nn hg_int).HasCompactSupport := by
  obtain ⟨K, hKc, hKs⟩ := (SemispectralMeasure.hasCompactSupport_iff F).mp hsupp
  exact (SemispectralMeasure.hasCompactSupport_iff _).mpr
    ⟨K, hKc, withDensity_isSupportedIn F g hg_nn hg_int hKs⟩

end WithDensity

end PaperLib.MeasureTheory.SemispectralMeasure
