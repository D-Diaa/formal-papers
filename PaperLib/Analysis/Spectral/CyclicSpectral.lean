module

public import PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Cyclic Spectral Theorem for Bounded Self-Adjoint Operators

This module establishes the spectral representation of a bounded self-adjoint operator `T` on a
complex Hilbert space `H` with a cyclic vector as the canonical multiplication operator on
`L²([-‖T‖, ‖T‖], μ)` for a Borel probability measure `μ`, together with the countable orthogonal
cyclic decomposition on separable complex Hilbert spaces.

## Main declarations

- **Canonical interval multiplication operator (`ContinuousLinearMap`)**: `mulSymbol`,
  `mulSymbol_ae_apply`, `star_mulSymbol`, `mulRealCLM`, `mulRealCLM_def`,
  `mulRealCLM_ae_apply`, `norm_mulRealCLM_le`, `isSelfAdjoint_mulRealCLM`.
- **Cyclic and separable spectral theorems (`ContinuousLinearMap`)**:
  `exists_probMeasure_cyclic_spectral_equiv_of_norm_le`,
  `exists_probMeasure_cyclic_spectral_equiv`, `exists_countable_cyclic_spectral_decomp`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

section IntervalMultiplication

variable {a b : ℝ} (μ : Measure (Set.Icc a b))

private lemma memLp_realCoord_top :
    MemLp (fun t : Set.Icc a b ↦ ((t : ℝ) : ℂ)) ⊤ μ := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable
    (max |a| |b|) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have ht := t.2
  have ha : -max |a| |b| ≤ a := by
    have h1 := neg_abs_le a
    have h2 := le_max_left |a| |b|
    linarith
  have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
  exact ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- The essentially bounded coordinate symbol $t \mapsto (t : \mathbb{C})$
in $L^\infty([a, b], \mu)$. -/
def mulSymbol : Lp ℂ ⊤ μ :=
  (memLp_realCoord_top μ).toLp (fun t : Set.Icc a b ↦ ((t : ℝ) : ℂ))

/-- Pointwise almost-everywhere evaluation of `ContinuousLinearMap.mulSymbol`. -/
@[simp]
theorem mulSymbol_ae_apply :
    (mulSymbol μ : Set.Icc a b → ℂ) =ᵐ[μ] fun t : Set.Icc a b ↦ ((t : ℝ) : ℂ) :=
  MemLp.coeFn_toLp (memLp_realCoord_top μ)

/-- The coordinate symbol `mulSymbol μ` is self-adjoint (`star (mulSymbol μ) = mulSymbol μ`). -/
@[simp]
theorem star_mulSymbol : star (mulSymbol μ) = mulSymbol μ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (mulSymbol μ), mulSymbol_ae_apply μ] with t hstar hval
  simp [hstar, hval]

/-- The canonical bounded multiplication operator $(M f)(t) = t \, f(t)$ on $L^2([a, b], \mu)$. -/
@[expose] def mulRealCLM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  MeasureTheory.Lp.multiplicationOperator (mulSymbol μ)

/-- Unfolds `ContinuousLinearMap.mulRealCLM` as `MeasureTheory.Lp.multiplicationOperator`. -/
theorem mulRealCLM_def :
    mulRealCLM μ = MeasureTheory.Lp.multiplicationOperator (mulSymbol μ) := rfl

/-- Almost-everywhere evaluation of `ContinuousLinearMap.mulRealCLM`. -/
@[simp]
theorem mulRealCLM_ae_apply (f : Lp ℂ 2 μ) :
    (mulRealCLM μ f : Set.Icc a b → ℂ) =ᵐ[μ] fun t : Set.Icc a b ↦ ((t : ℝ) : ℂ) * f t := by
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (mulSymbol μ) f,
    mulSymbol_ae_apply μ] with t hm hs
  simp [mulRealCLM_def, hm, hs]

/-- The operator norm of `ContinuousLinearMap.mulRealCLM μ` is bounded by `max |a| |b|`. -/
theorem norm_mulRealCLM_le : ‖mulRealCLM μ‖ ≤ max |a| |b| := by
  refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hpoint : ∀ᵐ t ∂μ, ‖(mulRealCLM μ f : Set.Icc a b → ℂ) t‖ ≤ ‖(max |a| |b| • f) t‖ := by
    filter_upwards [mulRealCLM_ae_apply μ f, Lp.coeFn_smul (max |a| |b|) f] with t hm hsmul
    simp only [hm, hsmul, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ max |a| |b|)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_le]
    have ht := t.2
    have ha : -max |a| |b| ≤ a := by
      have h1 := neg_abs_le a
      have h2 := le_max_left |a| |b|
      linarith
    have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  calc ‖mulRealCLM μ f‖
      ≤ ‖max |a| |b| • f‖ := Lp.norm_le_norm_of_ae_le hpoint
    _ = max |a| |b| * ‖f‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The canonical multiplication operator `ContinuousLinearMap.mulRealCLM μ` is self-adjoint. -/
theorem isSelfAdjoint_mulRealCLM : IsSelfAdjoint (mulRealCLM μ) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, mulRealCLM_def,
    MeasureTheory.Lp.adjoint_multiplicationOperator, star_mulSymbol]

end IntervalMultiplication

section CyclicSpectralHelpers

private def intervalBoundedBorel {a b : ℝ} (s : SimpleFunc (Set.Icc a b) ℂ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (Function.extend Subtype.val (⇑s) 0)
    ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
      s.measurable measurable_const)
    (by
      obtain ⟨C, hC⟩ := s.exists_forall_norm_le
      refine ⟨max C 0, le_max_right C 0, fun t ↦ ?_⟩
      by_cases ht : t ∈ Set.Icc a b
      · have heq : Function.extend Subtype.val (⇑s) 0 t = s ⟨t, ht⟩ :=
          Subtype.val_injective.extend_apply (⇑s) 0 ⟨t, ht⟩
        rw [heq]
        exact (hC ⟨t, ht⟩).trans (le_max_left C 0)
      · have hnot : t ∉ Set.range (Subtype.val : Set.Icc a b → ℝ) := by
          rintro ⟨x, rfl⟩; exact ht x.2
        rw [Function.extend_apply' _ _ _ hnot]
        simp)

private lemma intervalBoundedBorel_apply_mem {a b : ℝ} (s : SimpleFunc (Set.Icc a b) ℂ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    intervalBoundedBorel s t = s ⟨t, ht⟩ := by
  rw [intervalBoundedBorel, TauCeti.BoundedBorelFunction.ofFunction_apply]
  exact Subtype.val_injective.extend_apply (⇑s) 0 ⟨t, ht⟩

private lemma intervalBoundedBorel_apply_notMem {a b : ℝ} (s : SimpleFunc (Set.Icc a b) ℂ)
    {t : ℝ} (ht : t ∉ Set.Icc a b) :
    intervalBoundedBorel s t = 0 := by
  rw [intervalBoundedBorel, TauCeti.BoundedBorelFunction.ofFunction_apply]
  have hnot : t ∉ Set.range (Subtype.val : Set.Icc a b → ℝ) := by
    rintro ⟨x, rfl⟩; exact ht x.2
  rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply]

private lemma intervalBoundedBorel_ae_eq_of_ae_eq {a b : ℝ} {ν : Measure ℝ}
    (hν : ν (Set.Icc a b)ᶜ = 0) {s₁ s₂ : SimpleFunc (Set.Icc a b) ℂ}
    (hs : (s₁ : Set.Icc a b → ℂ) =ᵐ[ν.comap Subtype.val] s₂) :
    (intervalBoundedBorel s₁ : ℝ → ℂ) =ᵐ[ν] intervalBoundedBorel s₂ := by
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Filter.EventuallyEq, ae_iff] at hs ⊢
  have hsub : {t : ℝ | intervalBoundedBorel s₁ t ≠ intervalBoundedBorel s₂ t} ⊆
      (Set.Icc a b)ᶜ ∪ Subtype.val '' {x : Set.Icc a b | s₁ x ≠ s₂ x} := by
    intro t ht
    by_cases htI : t ∈ Set.Icc a b
    · right
      refine ⟨⟨t, htI⟩, ?_, rfl⟩
      simpa only [Set.mem_ofPred_eq, intervalBoundedBorel_apply_mem _ htI] using ht
    · exact Or.inl htI
  refine measure_mono_null hsub (measure_union_null hν ?_)
  rwa [← hmeas_emb.comap_apply]

private lemma lp_two_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : α, ‖f x‖ ^ 2 ∂μ := by
  have hinner : RCLike.re ⟪f, f⟫_ℂ = ∫ x : α, RCLike.re ⟪f x, f x⟫_ℂ ∂μ := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner f f)).symm
  simp only [inner_self_eq_norm_sq] at hinner
  exact hinner

private lemma norm_sq_integral_intervalBoundedBorel_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} {P : TauCeti.ProjValMeasure ℝ H}
    {w₀ : H} (hν : (P.diag w₀) (Set.Icc a b)ᶜ = 0) (s : SimpleFunc (Set.Icc a b) ℂ)
    (hs_mem : MemLp s 2 ((P.diag w₀).comap Subtype.val)) :
    ‖P.integral (intervalBoundedBorel s) w₀‖ ^ 2 = ‖hs_mem.toLp s‖ ^ 2 := by
  let ν : Measure ℝ := P.diag w₀
  let μ : Measure (Set.Icc a b) := ν.comap Subtype.val
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : Set.Icc a b → ℝ) μ = ν := by
    rw [hmeas_emb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]; exact hν
  rw [P.norm_sq_integral_apply (intervalBoundedBorel s) w₀]
  have hint_eq : ∫ t : ℝ, ‖intervalBoundedBorel s t‖ ^ 2 ∂ν =
      ∫ x : Set.Icc a b, ‖s x‖ ^ 2 ∂μ := by
    rw [← hmap, integral_map hmeas_emb.measurable.aemeasurable
      ((TauCeti.BoundedBorelFunction.measurable _).norm.pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [intervalBoundedBorel_apply_mem _ x.2]
  rw [hint_eq, lp_two_norm_sq_eq_integral (hs_mem.toLp s)]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hs_mem] with x hx
  rw [hx]

private def cutoffSymbol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    ((Set.Icc (-‖T‖) ‖T‖).indicator fun x : ℝ ↦ (x : ℂ))
    (Complex.continuous_ofReal.measurable.indicator measurableSet_Icc)
    (by
      refine ⟨‖T‖, norm_nonneg T, fun x ↦ ?_⟩
      by_cases hx : x ∈ Set.Icc (-‖T‖) ‖T‖
      · simp only [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
      · simp [indicator_of_notMem hx, norm_nonneg T])

private lemma cutoffSymbol_apply_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {x : ℝ} (hx : x ∈ Set.Icc (-‖T‖) ‖T‖) :
    cutoffSymbol T x = (x : ℂ) := by
  rw [cutoffSymbol, TauCeti.BoundedBorelFunction.ofFunction_apply, indicator_of_mem hx]

private lemma diag_realSpectralPVM_compl_Icc_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (w : H) :
    ((T.realSpectralPVM hT).diag w) (Set.Icc (-‖T‖) ‖T‖)ᶜ = 0 := by
  have := hT.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [T.realSpectralPVM_diag hT w, Measure.map_apply hκ measurableSet_Icc.compl]
  have hemp : ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' (Set.Icc (-‖T‖) ‖T‖)ᶜ) = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_not]
    exact abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2))
  rw [hemp, measure_empty]

private lemma integral_realSpectralPVM_cutoffSymbol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    (T.realSpectralPVM hT).integral (cutoffSymbol T) = T := by
  have := hT.isStarNormal
  rw [T.integral_realSpectralPVM hT (cutoffSymbol T)]
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : spectrum ℂ T ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe) (cutoffSymbol T) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) := by
    ext z
    by_cases hH : Nontrivial H
    · have hnorm : |(z : ℂ).re| ≤ ‖T‖ :=
        (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
      have hzIcc : (z : ℂ).re ∈ Set.Icc (-‖T‖) ‖T‖ := abs_le.1 hnorm
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, cutoffSymbol_apply_mem T hzIcc]
      exact (hT.mem_spectrum_eq_re z.2).symm
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)
  rw [hcomp, T.borelCalculus_restrict_id]

private instance instModuleLpSimpleFunc {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Module ℂ (Lp.simpleFunc ℂ 2 μ) :=
  MeasureTheory.Lp.simpleFunc.module

/-- **Cyclic Spectral Theorem on `[-R, R]`**: if `T : H →L[ℂ] H` is a bounded self-adjoint
operator on a complex Hilbert space `H` with a cyclic vector `w` and `‖T‖ ≤ R`, then there exist
a Borel probability measure `μ` on `[-R, R]` and a unitary equivalence `U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ`
such that `U (T (U.symm f)) = mulRealCLM μ f` for all `f`. -/
theorem exists_probMeasure_cyclic_spectral_equiv_of_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {w : H} (hw : IsCyclicVector T w)
    {R : ℝ} (hR : ‖T‖ ≤ R) :
    ∃ (μ : Measure (Set.Icc (-R) R)) (_ : IsProbabilityMeasure μ)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ), ∀ f : Lp ℂ 2 μ, U (T (U.symm f)) = mulRealCLM μ f := by
  have : Nontrivial H := ⟨⟨w, 0, hw.1⟩⟩
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
  let w₀ : H := ((‖w‖ : ℂ)⁻¹) • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hw₀_cyc : cyclicSubspace T w₀ = ⊤ := by
    rw [eq_top_iff, ← hw.2, cyclicSubspace_def T w]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_cyclicSubspace T w₀)
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hk : (T ^ k) w = (‖w‖ : ℂ) • (T ^ k) w₀ := by
      simp only [w₀, map_smul, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul]
    rw [hk]
    exact (cyclicSubspace T w₀).smul_mem _ (pow_apply_mem_cyclicSubspace T w₀ k)
  let P : TauCeti.ProjValMeasure ℝ H := T.realSpectralPVM hT
  let ν : Measure ℝ := P.diag w₀
  have hν_compl_T : ν (Set.Icc (-‖T‖) ‖T‖)ᶜ = 0 := diag_realSpectralPVM_compl_Icc_eq_zero T hT w₀
  have hν_compl : ν (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg hR) hR))
      hν_compl_T
  let μ : Measure (Set.Icc (-R) R) := ν.comap Subtype.val
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Set.Icc (-R) R → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hμ_univ : μ Set.univ = 1 := by
    rw [hmeas_emb.comap_apply, Set.image_univ, Subtype.range_coe]
    have h1 : ‖w₀‖₊ = 1 := by ext; simp [hw₀_norm]
    have hnu : ν Set.univ = 1 := by
      rw [P.diag_univ w₀, eNorm_eq_nnNorm, h1, ENNReal.coe_one, one_pow]
    have hsplit : ν Set.univ = ν (Set.Icc (-R) R) + ν (Set.Icc (-R) R)ᶜ :=
      (measure_add_measure_compl measurableSet_Icc).symm
    rw [hnu, hν_compl, add_zero] at hsplit
    exact hsplit.symm
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hae_T : ∀ᵐ x : Set.Icc (-R) R ∂μ, (x : ℝ) ∈ Set.Icc (-‖T‖) ‖T‖ := by
    rw [ae_iff]
    have hsub : Subtype.val '' {x : Set.Icc (-R) R | ¬(x : ℝ) ∈ Set.Icc (-‖T‖) ‖T‖} ⊆
        (Set.Icc (-‖T‖) ‖T‖)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hzero : ν (Subtype.val '' {x : Set.Icc (-R) R | ¬(x : ℝ) ∈ Set.Icc (-‖T‖) ‖T‖}) = 0 :=
      measure_mono_null hsub hν_compl_T
    dsimp only [μ]
    rw [show {a : Set.Icc (-R) R | (a : ℝ) ∉ Set.Icc (-‖T‖) ‖T‖} =
          (Subtype.val ⁻¹' Set.Icc (-‖T‖) ‖T‖)ᶜ from rfl,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ hmeas_emb.measurableSet_image.mpr hs) _
        (measurableSet_Icc.preimage measurable_subtype_coe).compl]
    exact hzero
  have hint_congr : ∀ {s₁ s₂ : SimpleFunc (Set.Icc (-R) R) ℂ},
      (s₁ : Set.Icc (-R) R → ℂ) =ᵐ[μ] s₂ →
        P.integral (intervalBoundedBorel s₁) w₀ = P.integral (intervalBoundedBorel s₂) w₀ := by
    intro s₁ s₂ hs
    rw [← sub_eq_zero, ← sub_apply, ← map_sub, P.integral_apply_eq_zero_iff]
    filter_upwards [intervalBoundedBorel_ae_eq_of_ae_eq hν_compl hs] with t ht
    simp [ht]
  let V₀ : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] H :=
    { toFun := fun s ↦ P.integral (intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s)) w₀
      map_add' := fun s₁ s₂ ↦ by
        have hae : (Lp.simpleFunc.toSimpleFunc (s₁ + s₂) : Set.Icc (-R) R → ℂ) =ᵐ[μ]
            (Lp.simpleFunc.toSimpleFunc s₁ + Lp.simpleFunc.toSimpleFunc s₂ :
              SimpleFunc (Set.Icc (-R) R) ℂ) := by
          filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (s₁ + s₂),
            Lp.simpleFunc.toSimpleFunc_eq_toFun s₁,
            Lp.simpleFunc.toSimpleFunc_eq_toFun s₂,
            Lp.coeFn_add (s₁ : Lp ℂ 2 μ) (s₂ : Lp ℂ 2 μ)] with x h12 h1 h2 hadd
          have hcoe_add : ((s₁ + s₂ : Lp.simpleFunc ℂ 2 μ) : Lp ℂ 2 μ) =
              (s₁ : Lp ℂ 2 μ) + (s₂ : Lp ℂ 2 μ) := rfl
          rw [h12, add_apply, h1, h2, hcoe_add]
          exact hadd
        rw [hint_congr hae]
        have hfun : intervalBoundedBorel
            (Lp.simpleFunc.toSimpleFunc s₁ + Lp.simpleFunc.toSimpleFunc s₂) =
            intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s₁) +
              intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s₂) := by
          ext t
          by_cases ht : t ∈ Set.Icc (-R) R
          · simp [intervalBoundedBorel_apply_mem _ ht]
          · simp [intervalBoundedBorel_apply_notMem _ ht]
        rw [hfun, map_add, add_apply]
      map_smul' := fun c s ↦ by
        have hae : (Lp.simpleFunc.toSimpleFunc (c • s) : Set.Icc (-R) R → ℂ) =ᵐ[μ]
            (c • Lp.simpleFunc.toSimpleFunc s : SimpleFunc (Set.Icc (-R) R) ℂ) := by
          filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (c • s),
            Lp.simpleFunc.toSimpleFunc_eq_toFun s,
            Lp.coeFn_smul c (s : Lp ℂ 2 μ)] with x hcs hs hsmul
          have hcoe_smul : ((c • s : Lp.simpleFunc ℂ 2 μ) : Lp ℂ 2 μ) = c • (s : Lp ℂ 2 μ) := rfl
          simp only [hcs, hs, smul_apply, smul_eq_mul, hcoe_smul, hsmul, Pi.smul_apply]
        rw [RingHom.id_apply, hint_congr hae]
        have hfun : intervalBoundedBorel (c • Lp.simpleFunc.toSimpleFunc s) =
            c • intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s) := by
          ext t
          by_cases ht : t ∈ Set.Icc (-R) R
          · simp [intervalBoundedBorel_apply_mem _ ht]
          · simp [intervalBoundedBorel_apply_notMem _ ht]
        rw [hfun]
        exact DFunLike.congr_fun (map_smul P.integral c _) w₀ }
  have hV₀_norm : ∀ s : Lp.simpleFunc ℂ 2 μ, ‖V₀ s‖ = ‖(s : Lp ℂ 2 μ)‖ := by
    intro s
    have hsq := norm_sq_integral_intervalBoundedBorel_eq (P := P) (w₀ := w₀) hν_compl
      (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)
    have hcoe : ((Lp.simpleFunc.memLp s).toLp (Lp.simpleFunc.toSimpleFunc s)) =
        (s : Lp ℂ 2 μ) := by
      rw [← Lp.simpleFunc.toLp_eq_toLp, Lp.simpleFunc.toLp_toSimpleFunc]
    rw [hcoe] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdense := MeasureTheory.Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top
  let V_clm : Lp ℂ 2 μ →L[ℂ] H :=
    V₀.extendOfNorm (Lp.simpleFunc.coeToLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ)).toLinearMap
  have hV_clm_eq : ∀ s : Lp.simpleFunc ℂ 2 μ, V_clm (s : Lp ℂ 2 μ) = V₀ s :=
    LinearMap.extendOfNorm_eq hdense ⟨1, fun s ↦ by rw [one_mul]; exact (hV₀_norm s).le⟩
  have hV_norm : ∀ f : Lp ℂ 2 μ, ‖V_clm f‖ = ‖f‖ := fun g ↦
    hdense.induction_on g (p := fun x ↦ ‖V_clm x‖ = ‖x‖)
      (isClosed_eq (continuous_norm.comp V_clm.continuous) continuous_norm)
      fun s ↦ by rw [hV_clm_eq s, hV₀_norm s]
  let V : Lp ℂ 2 μ →ₗᵢ[ℂ] H :=
    { toLinearMap := V_clm.toLinearMap
      norm_map' := hV_norm }
  have hV_apply : ∀ f : Lp ℂ 2 μ, V f = V_clm f := fun _ ↦ rfl
  have hV_surj : Function.Surjective V := by
    change Function.Surjective V.toLinearMap
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hclosed : IsClosed (LinearMap.range V.toLinearMap : Set H) :=
      V.isometry.isClosedEmbedding.isClosed_range
    have hproj_mem : ∀ (B : Set ℝ) (hB : MeasurableSet B),
        P.proj B hB w₀ ∈ LinearMap.range V.toLinearMap := by
      intro B hB
      let B' : Set (Set.Icc (-R) R) := Subtype.val ⁻¹' B
      have hB' : MeasurableSet B' := hB.preimage measurable_subtype_coe
      let sB : Lp.simpleFunc ℂ 2 μ :=
        Lp.simpleFunc.indicatorConst 2 hB' (measure_ne_top μ B') (1 : ℂ)
      refine ⟨(sB : Lp ℂ 2 μ), ?_⟩
      change V (sB : Lp ℂ 2 μ) = P.proj B hB w₀
      rw [hV_apply, hV_clm_eq]
      dsimp [V₀]
      have hae_sB : (Lp.simpleFunc.toSimpleFunc sB : Set.Icc (-R) R → ℂ) =ᵐ[μ]
          ((SimpleFunc.const _ (1 : ℂ)).piecewise B' hB' (SimpleFunc.const _ 0)) :=
        Lp.simpleFunc.toSimpleFunc_indicatorConst hB' (measure_ne_top μ B') (1 : ℂ)
      rw [hint_congr hae_sB, ← P.integral_indicator hB,
        ← sub_eq_zero, ← sub_apply, ← map_sub, P.integral_apply_eq_zero_iff]
      filter_upwards [ae_iff.mpr hν_compl] with t ht
      by_cases htB : t ∈ B
      · have htB' : (⟨t, ht⟩ : Set.Icc (-R) R) ∈ B' := htB
        simp [intervalBoundedBorel_apply_mem _ ht, htB', htB]
      · have htB' : (⟨t, ht⟩ : Set.Icc (-R) R) ∉ B' := htB
        simp [intervalBoundedBorel_apply_mem _ ht, htB', htB]
    have hset : {w : H | ∃ k : ℕ, w = (T ^ k) w₀} = Set.range fun k : ℕ ↦ (T ^ k) w₀ := by
      ext w; simp [eq_comm]
    have hcyc_proj := T.topologicalClosure_span_realSpectralPVM_proj_eq_top_of_pow hT (S := {w₀})
      (by simpa [PaperLib.ContinuousLinearMap.cyclicSubspace_def, hset] using hw₀_cyc)
    rw [← hcyc_proj]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed
    rintro _ ⟨B, hB, _, rfl, rfl⟩
    exact hproj_mem B hB
  let V_eq : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective V hV_surj
  let U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ := V_eq.symm
  refine ⟨μ, hμ_prob, U, fun f ↦ ?_⟩
  have hcomm : T (V_eq f) = V_eq (mulRealCLM μ f) := by
    have hcont1 : Continuous (fun x : Lp ℂ 2 μ ↦ T (V_eq x)) :=
      T.continuous.comp V_eq.continuous
    have hcont2 : Continuous (fun x : Lp ℂ 2 μ ↦ V_eq (mulRealCLM μ x)) :=
      V_eq.continuous.comp (mulRealCLM μ).continuous
    refine hdense.induction_on f (p := fun x ↦ T (V_eq x) = V_eq (mulRealCLM μ x))
      (isClosed_eq hcont1 hcont2) fun s ↦ ?_
    have hV_s : V_eq (s : Lp ℂ 2 μ) =
        P.integral (intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s)) w₀ := by
      change V (s : Lp ℂ 2 μ) = _
      rw [hV_apply, hV_clm_eq]
      rfl
    have hTV : T (V_eq (s : Lp ℂ 2 μ)) =
        P.integral (cutoffSymbol T * intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s)) w₀ := by
      conv_lhs => rw [hV_s, ← integral_realSpectralPVM_cutoffSymbol T hT]
      rw [← mul_apply_eq_comp, ← map_mul]
    obtain ⟨u, hu_mem, hu_lim⟩ :=
      mem_closure_iff_seq_limit.mp (hdense (mulRealCLM μ (s : Lp ℂ 2 μ)))
    choose seq hseq using hu_mem
    have hseq_lim : Tendsto (fun n ↦ (seq n : Lp ℂ 2 μ)) atTop
        (nhds (mulRealCLM μ (s : Lp ℂ 2 μ))) := by
      simpa only [hseq] using hu_lim
    have hlim1 : Tendsto (fun n ↦ V_eq (seq n : Lp ℂ 2 μ)) atTop
        (nhds (V_eq (mulRealCLM μ (s : Lp ℂ 2 μ)))) :=
      (V_eq.continuous.tendsto _).comp hseq_lim
    have hlim2 : Tendsto (fun n ↦ V_eq (seq n : Lp ℂ 2 μ)) atTop
        (nhds (P.integral
          (cutoffSymbol T * intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s)) w₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ n : ℕ,
          ‖V_eq (seq n : Lp ℂ 2 μ) -
              P.integral
                (cutoffSymbol T * intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc s)) w₀‖ =
            ‖(seq n : Lp ℂ 2 μ) - mulRealCLM μ (s : Lp ℂ 2 μ)‖ := by
        intro n
        have hVn : V_eq (seq n : Lp ℂ 2 μ) =
            P.integral (intervalBoundedBorel (Lp.simpleFunc.toSimpleFunc (seq n))) w₀ := by
          change V (seq n : Lp ℂ 2 μ) = _; rw [hV_apply, hV_clm_eq]; rfl
        rw [hVn, ← sub_apply, ← map_sub]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [P.norm_sq_integral_apply _ w₀, lp_two_norm_sq_eq_integral]
        have hmap : Measure.map (Subtype.val : Set.Icc (-R) R → ℝ) μ = ν := by
          rw [hmeas_emb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
          rw [ae_iff]; exact hν_compl
        change ∫ x : ℝ, _ ∂ν = _
        rw [← hmap, integral_map hmeas_emb.measurable.aemeasurable
          ((TauCeti.BoundedBorelFunction.measurable _).norm.pow_const 2).aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (seq n),
          Lp.simpleFunc.toSimpleFunc_eq_toFun s,
          mulRealCLM_ae_apply μ (s : Lp ℂ 2 μ),
          Lp.coeFn_sub (seq n : Lp ℂ 2 μ) (mulRealCLM μ (s : Lp ℂ 2 μ)),
          hae_T] with x hsn hs hmul hsub hxT
        simp only [TauCeti.BoundedBorelFunction.sub_apply,
          TauCeti.BoundedBorelFunction.mul_apply, intervalBoundedBorel_apply_mem _ x.2,
          cutoffSymbol_apply_mem T hxT, hsn, hs, hmul, hsub, Pi.sub_apply]
      simp_rw [hnorm_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hseq_lim
    rw [hTV]
    exact tendsto_nhds_unique hlim2 hlim1
  have h1 := congr_arg U hcomm.symm
  simpa [U] using h1.symm

private def lpIsoCongr {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) :
    lp E 2 ≃ₗᵢ[𝕜] lp F 2 :=
  let fwd : lp E 2 →L[𝕜] lp F 2 :=
    lp.mapCLM 2 (fun i ↦ (e i).toLinearIsometry.toContinuousLinearMap) zero_le_one
      (fun i ↦ (e i).toLinearIsometry.norm_toContinuousLinearMap_le)
  let inv : lp F 2 →L[𝕜] lp E 2 :=
    lp.mapCLM 2 (fun i ↦ (e i).symm.toLinearIsometry.toContinuousLinearMap) zero_le_one
      (fun i ↦ (e i).symm.toLinearIsometry.norm_toContinuousLinearMap_le)
  { toLinearEquiv :=
      { toFun := fwd
        invFun := inv
        map_add' := map_add fwd
        map_smul' := map_smul fwd
        left_inv := fun x ↦ by
          ext i
          change (e i).symm ((e i) (x i)) = x i
          simp
        right_inv := fun y ↦ by
          ext i
          change (e i) ((e i).symm (y i)) = y i
          simp }
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖fwd x‖ ^ 2 = ‖x‖ ^ 2
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h1 := lp.norm_rpow_eq_tsum hp (fwd x)
      have h2 := lp.norm_rpow_eq_tsum hp x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      rw [h1, h2]
      refine tsum_congr fun i ↦ ?_
      change ‖(e i) (x i)‖ ^ 2 = ‖x i‖ ^ 2
      simp }

private lemma orthogonal_mapsTo_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {M : Submodule ℂ H} (hM : ∀ x ∈ M, T x ∈ M) :
    ∀ x ∈ Mᗮ, T x ∈ Mᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  calc ⟪y, T x⟫_ℂ = ⟪T.adjoint y, x⟫_ℂ := (T.adjoint_inner_left x y).symm
    _ = ⟪T y, x⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    _ = 0 := hx (T y) (hM y hy)

private lemma isSelfAdjoint_restrict {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {M : Submodule ℂ H}
    [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    IsSelfAdjoint (T.restrict hM) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪T (u : H), (v : H)⟫_ℂ = ⟪(u : H), T v⟫_ℂ
  rw [← T.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]

private lemma isCyclicVector_restrict {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {v : H} (hv : v ≠ 0) :
    IsCyclicVector (T.restrict (mapsTo_cyclicSubspace T v))
      ⟨v, self_mem_cyclicSubspace T v⟩ := by
  refine ⟨fun h0 ↦ hv (congr_arg Subtype.val h0), ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  let M : Submodule ℂ H := cyclicSubspace T v
  let hf : ∀ y ∈ M, T y ∈ M := fun y hy ↦ mapsTo_cyclicSubspace T v hy
  let Tr : M →L[ℂ] M := T.restrict hf
  let S : Submodule ℂ M := (Submodule.span ℂ (Set.range fun k : ℕ ↦ (Tr ^ k)
    ⟨v, self_mem_cyclicSubspace T v⟩)).topologicalClosure
  have hpow_val : ∀ k : ℕ, ((Tr ^ k) ⟨v, self_mem_cyclicSubspace T v⟩ : H) = (T ^ k) v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change ((T.restrict hf) ((Tr ^ k) ⟨v, self_mem_cyclicSubspace T v⟩) : H) = T ((T ^ k) v)
      rw [coe_restrict_apply, ih]
  have hS_closed : IsClosed (S : Set M) := Submodule.isClosed_topologicalClosure _
  have hmap_closed : IsClosed {y : H | ∃ hy : y ∈ M, (⟨y, hy⟩ : M) ∈ S} := by
    have heq : {y : H | ∃ hy : y ∈ M, (⟨y, hy⟩ : M) ∈ S} =
        Subtype.val '' (S : Set M) := by
      ext y; simp [Set.mem_ofPred_eq]
    rw [heq]
    exact (isClosed_cyclicSubspace T v).isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed
  have hsub_span : (Submodule.span ℂ (Set.range fun k : ℕ ↦ (T ^ k) v) : Set H) ⊆
      {y : H | ∃ hy : y ∈ M, (⟨y, hy⟩ : M) ∈ S} := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      refine ⟨pow_apply_mem_cyclicSubspace T v k, ?_⟩
      have heq : (⟨(T ^ k) v, pow_apply_mem_cyclicSubspace T v k⟩ : M) =
          (Tr ^ k) ⟨v, self_mem_cyclicSubspace T v⟩ := Subtype.ext (hpow_val k).symm
      rw [heq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
    · exact ⟨zero_mem M, zero_mem S⟩
    · rintro u w _ _ ⟨huM, huS⟩ ⟨hwM, hwS⟩
      exact ⟨add_mem huM hwM, add_mem huS hwS⟩
    · rintro c u _ ⟨huM, huS⟩
      exact ⟨M.smul_mem c huM, S.smul_mem c huS⟩
  have hx' : x ∈ (Submodule.span ℂ (Set.range fun k : ℕ ↦ (T ^ k) v)).topologicalClosure := by
    rw [← cyclicSubspace_def T v]; exact hx
  obtain ⟨_, hxS⟩ := closure_minimal hsub_span hmap_closed hx'
  exact (SetLike.ext_iff.mp
    (cyclicSubspace_def Tr ⟨v, self_mem_cyclicSubspace T v⟩) ⟨x, hx⟩).mpr hxS

private def cyclicChainStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (d : ℕ → H) : ℕ → Submodule ℂ H
  | 0 => ⊥
  | n + 1 =>
    let P := cyclicChainStep T d n
    have : Pᗮ.HasOrthogonalProjection :=
      (Submodule.hasOrthogonalProjection_iff_isClosed).mpr P.isClosed_orthogonal
    (P ⊔ cyclicSubspace T (Pᗮ.starProjection (d n))).topologicalClosure

end CyclicSpectralHelpers

section CyclicSpectralTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Cyclic Spectral Theorem for Bounded Self-Adjoint Operators**: if `T : H →L[ℂ] H` is a
bounded self-adjoint operator on a complex Hilbert space `H` with a cyclic vector `w`, then there
exist a Borel probability measure `μ` on `[-‖T‖, ‖T‖]` and a unitary operator
`U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ` such that `U (T (U.symm f)) = mulRealCLM μ f` for all `f`. -/
theorem exists_probMeasure_cyclic_spectral_equiv (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {w : H} (hw : IsCyclicVector T w) :
    ∃ (μ : Measure (Set.Icc (-‖T‖) ‖T‖)) (_ : IsProbabilityMeasure μ)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ), ∀ f : Lp ℂ 2 μ, U (T (U.symm f)) = mulRealCLM μ f :=
  exists_probMeasure_cyclic_spectral_equiv_of_norm_le T hT hw le_rfl

/-- **Countable Cyclic Spectral Decomposition on Separable Hilbert Spaces**: for any bounded
self-adjoint operator `T : H →L[ℂ] H` on a separable complex Hilbert space `H`, there exist a
countable index type `ι`, Borel probability measures `μ i` on `[-‖T‖, ‖T‖]`, and a unitary
equivalence `U : H ≃ₗᵢ[ℂ] lp (fun i : ι ↦ Lp ℂ 2 (μ i)) 2` conjugating `T` to the Hilbert direct
sum of the canonical multiplication operators `mulRealCLM (μ i)`. -/
theorem exists_countable_cyclic_spectral_decomp [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ (ι : Type) (_ : Countable ι) (μ : ι → Measure (Set.Icc (-‖T‖) ‖T‖))
      (_ : ∀ i, IsProbabilityMeasure (μ i))
      (U : H ≃ₗᵢ[ℂ] lp (fun i : ι ↦ Lp ℂ 2 (μ i)) 2),
      ∀ f : lp (fun i : ι ↦ Lp ℂ 2 (μ i)) 2,
        U (T (U.symm f)) =
          lp.mapCLM 2 (fun i : ι ↦ mulRealCLM (μ i)) (norm_nonneg T)
            (fun i ↦ (norm_mulRealCLM_le (μ i)).trans
              (by simp [abs_of_nonneg (norm_nonneg T)])) f := by
  by_cases hH : Nontrivial H
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    let F : ℕ → Submodule ℂ H := cyclicChainStep T d
    have hF_closed : ∀ n : ℕ, IsClosed ((F n : Submodule ℂ H) : Set H) := fun n ↦ by
      cases n with
      | zero => exact isClosed_singleton
      | succ n => exact Submodule.isClosed_topologicalClosure _
    have hF_proj : ∀ n : ℕ, (F n)ᗮ.HasOrthogonalProjection := fun n ↦
      (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (F n).isClosed_orthogonal
    let v : ℕ → H := fun n ↦
      have := hF_proj n
      (F n)ᗮ.starProjection (d n)
    let Z : ℕ → Submodule ℂ H := fun n ↦ cyclicSubspace T (v n)
    have hF_succ : ∀ n : ℕ, F (n + 1) = (F n ⊔ Z n).topologicalClosure := fun _ ↦ rfl
    have hF_inv : ∀ n : ℕ, ∀ x ∈ F n, T x ∈ F n := by
      intro n
      induction n with
      | zero => simp [F, cyclicChainStep]
      | succ n ih =>
        rw [hF_succ]
        intro x hx
        have hsup : ((F n ⊔ Z n : Submodule ℂ H) : Set H) ⊆
            T ⁻¹' (((F n ⊔ Z n).topologicalClosure : Submodule ℂ H) : Set H) := by
          intro y hy
          rw [SetLike.mem_coe, Submodule.mem_sup] at hy
          rcases hy with ⟨a, ha, b, hb, rfl⟩
          rw [Set.mem_preimage, map_add]
          exact Submodule.le_topologicalClosure _
            (Submodule.add_mem_sup (ih a ha) (mapsTo_cyclicSubspace T (v n) hb))
        exact closure_minimal hsup
          ((Submodule.isClosed_topologicalClosure _).preimage T.continuous) hx
    have hZ_le_orth : ∀ n : ℕ, Z n ≤ (F n)ᗮ := by
      intro n
      have := hF_proj n
      have hv_mem : v n ∈ (F n)ᗮ := (F n)ᗮ.starProjection_apply_mem (d n)
      have horth_inv : ∀ x ∈ (F n)ᗮ, T x ∈ (F n)ᗮ :=
        orthogonal_mapsTo_of_isSelfAdjoint hT (hF_inv n)
      dsimp only [Z]; rw [cyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (F n).isClosed_orthogonal
      rintro _ ⟨k, rfl⟩
      dsimp only
      induction k with
      | zero => simpa using hv_mem
      | succ k ih =>
        rw [pow_succ']
        exact horth_inv _ ih
    have hF_mono : Monotone F := monotone_nat_of_le_succ fun n ↦ by
      rw [hF_succ]
      exact le_sup_left.trans (Submodule.le_topologicalClosure _)
    have hZ_le_F : ∀ {k n : ℕ}, k < n → Z k ≤ F n := by
      intro k n hkn
      have h1 : Z k ≤ F (k + 1) := by
        rw [hF_succ]
        exact le_sup_right.trans (Submodule.le_topologicalClosure _)
      exact h1.trans (hF_mono hkn)
    have hZ_ortho : OrthogonalFamily ℂ (fun n : ℕ ↦ ↥(Z n)) (fun n : ℕ ↦ (Z n).subtypeₗᵢ) := by
      intro i j hij u w
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hw : (w : H) ∈ (Z i)ᗮ :=
          (Submodule.orthogonal_le (hZ_le_F hlt)) (hZ_le_orth j w.2)
        exact (Submodule.mem_orthogonal _ _).mp hw (u : H) u.2
      · have hu : (u : H) ∈ (Z j)ᗮ :=
          (Submodule.orthogonal_le (hZ_le_F hgt)) (hZ_le_orth i u.2)
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu (w : H) w.2)
    have hd_mem_iSup : ∀ n : ℕ, d n ∈ (⨆ k : ℕ, Z k).topologicalClosure := by
      intro n
      have hF_le : F n ≤ (⨆ k : ℕ, Z k).topologicalClosure := by
        induction n with
        | zero => simp [F, cyclicChainStep]
        | succ n ih =>
          rw [hF_succ]
          refine Submodule.topologicalClosure_minimal _ (sup_le ih ?_)
            (Submodule.isClosed_topologicalClosure _)
          exact (le_iSup Z n).trans (Submodule.le_topologicalClosure _)
      have : (F n).HasOrthogonalProjection :=
        (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (hF_closed n)
      have := hF_proj n
      have hdecomp : d n = (F n).starProjection (d n) + v n :=
        (Submodule.starProjection_add_starProjection_orthogonal (K := F n) (w := d n)).symm
      rw [hdecomp]
      exact add_mem (hF_le ((F n).starProjection_apply_mem (d n)))
        ((le_iSup Z n).trans (Submodule.le_topologicalClosure _)
          (self_mem_cyclicSubspace T (v n)))
    have hiSup_top : (⨆ k : ℕ, Z k).topologicalClosure = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact closure_minimal (Set.range_subset_iff.mpr hd_mem_iSup)
        (Submodule.isClosed_topologicalClosure _) (hd x)
    let ι := {n : ℕ // v n ≠ 0}
    have hiSup_sub : (⨆ i : ι, Z i.1) = ⨆ k : ℕ, Z k := by
      refine le_antisymm (iSup_le fun i ↦ le_iSup Z i.1) (iSup_le fun k ↦ ?_)
      by_cases hvk : v k = 0
      · simp [Z, hvk]
      · exact le_iSup (fun i : ι ↦ Z i.1) ⟨k, hvk⟩
    have hiSup_orth : (⨆ i : ι, Z i.1)ᗮ = ⊥ := by
      rw [hiSup_sub, ← Submodule.topologicalClosure_eq_top_iff]
      exact hiSup_top
    have hZ_sub_ortho : OrthogonalFamily ℂ (fun i : ι ↦ ↥(Z i.1))
        (fun i : ι ↦ (Z i.1).subtypeₗᵢ) :=
      fun i j hij ↦ hZ_ortho (Subtype.coe_ne_coe.mpr hij)
    have hZ_comp : ∀ i : ι, CompleteSpace (Z i.1) := by
      intro i
      have : (Z i.1).HasOrthogonalProjection :=
        (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (isClosed_cyclicSubspace T (v i.1))
      exact (Z i.1).completeSpace_coe_of_hasOrthogonalProjection
    have h_ex : ∀ i : ι,
        ∃ (μi : Measure (Set.Icc (-‖T‖) ‖T‖)) (_ : IsProbabilityMeasure μi)
          (Ui : ↥(Z i.1) ≃ₗᵢ[ℂ] Lp ℂ 2 μi),
          ∀ g : Lp ℂ 2 μi,
            Ui ((T.restrict (mapsTo_cyclicSubspace T (v i.1))) (Ui.symm g)) =
              mulRealCLM μi g := fun i ↦ by
      have := hZ_comp i
      exact exists_probMeasure_cyclic_spectral_equiv_of_norm_le
        (T.restrict (mapsTo_cyclicSubspace T (v i.1)))
        (isSelfAdjoint_restrict hT (mapsTo_cyclicSubspace T (v i.1)))
        (isCyclicVector_restrict T i.2)
        (T.norm_restrict_le (mapsTo_cyclicSubspace T (v i.1)))
    choose μ hμ_prob U_sub hU_conj using h_ex
    let U_sum : H ≃ₗᵢ[ℂ] lp (fun i : ι ↦ ↥(Z i.1)) 2 :=
      Submodule.hilbertSumEquiv (fun i : ι ↦ Z i.1) hZ_sub_ortho hiSup_orth
    let U_lp : lp (fun i : ι ↦ ↥(Z i.1)) 2 ≃ₗᵢ[ℂ] lp (fun i : ι ↦ Lp ℂ 2 (μ i)) 2 :=
      lpIsoCongr U_sub
    let U : H ≃ₗᵢ[ℂ] lp (fun i : ι ↦ Lp ℂ 2 (μ i)) 2 := U_sum.trans U_lp
    refine ⟨ι, inferInstance, μ, hμ_prob, U, fun f ↦ ?_⟩
    have hconj1 : U_sum (T (U_sum.symm (U_lp.symm f))) =
        lp.mapCLM 2 (fun i : ι ↦ T.restrict (mapsTo_cyclicSubspace T (v i.1))) (norm_nonneg T)
          (fun i ↦ T.norm_restrict_le (mapsTo_cyclicSubspace T (v i.1))) (U_lp.symm f) :=
      DFunLike.congr_fun
        (T.conj_hilbertSumEquiv_eq_mapCLM hZ_sub_ortho hiSup_orth
          (fun i : ι ↦ mapsTo_cyclicSubspace T (v i.1)))
        (U_lp.symm f)
    apply lp.ext
    refine funext fun i ↦ ?_
    change U_sub i ((U_sum (T (U_sum.symm (U_lp.symm f)))) i) = mulRealCLM (μ i) (f i)
    rw [hconj1]
    exact hU_conj i (f i)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    let μ₀ : Empty → Measure (Set.Icc (-‖T‖) ‖T‖) := Empty.elim
    let U : H ≃ₗᵢ[ℂ] lp (fun i : Empty ↦ Lp ℂ 2 (μ₀ i)) 2 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
    exact ⟨Empty, inferInstance, μ₀, fun i ↦ Empty.elim i, U,
      fun _ ↦ Subsingleton.elim _ _⟩

end CyclicSpectralTheorem

end ContinuousLinearMap
