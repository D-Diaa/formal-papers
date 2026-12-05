module

public import PaperLib.Analysis.VariableExponent.Lebesgue
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Variable-Exponent Sobolev Spaces $W^{1,p(\cdot)}(\Omega)$

Theory of constant-exponent embeddings on finite measure spaces and first-order variable-exponent
Sobolev spaces $W^{1,p(\cdot)}(\Omega)$ on open subsets $\Omega$ of real inner product spaces,
proved under standard Lean axioms:

* Pointwise power comparison `Real.rpow_le_one_add_rpow` and continuous linear injective embeddings
  `MeasureTheory.VariableLp.toLpL` ($L^{p(\cdot)}(\mu; F) \hookrightarrow L^q(\mu; F)$ for
  $1 \le q \le p^-$ on finite measure spaces) and `MeasureTheory.VariableLp.toL2L` (when
  $2 \le p^-$).
* First-order variable-exponent Sobolev space `MeasureTheory.VariableW1p` as a closed Banach
  subspace of $L^{p(\cdot)}(\Omega; \mathbb{R}) \times L^{p(\cdot)}(\Omega; E)$ characterized by
  distributional integration by parts against smooth compactly supported test functions
  (`MeasureTheory.mem_variableW1pSubmodule_iff`, `MeasureTheory.VariableW1p.hasWeakFDerivOn`).
* Joint Luxemburg Sobolev norm `MeasureTheory.varW1pLuxemburgNorm` and two-sided equivalence with
  the component norm sum `‖u‖ + ‖∇u‖` (`MeasureTheory.varW1pLuxemburgNorm_eq_max`,
  `MeasureTheory.half_norm_le_varW1pLuxemburgNorm_and_le_norm`).
* Smooth test-function embedding `MeasureTheory.VariableW1p.ofTestFunctionₗ`, constant-exponent
  Sobolev embeddings `MeasureTheory.VariableW1p.toW1pL`, `MeasureTheory.VariableW1p.toW1pMinL`,
  `MeasureTheory.VariableW1p.toW1pTwoL`, and `MeasureTheory.VariableW1p.toL2L`, and norm density of
  `Set.range MeasureTheory.VariableW1p.toL2L` in $L^2(\Omega)$
  (`MeasureTheory.VariableW1p.dense_range_toL2L`, `MeasureTheory.VariableW1p.denseRange_toL2L`).
-/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal InnerProductSpace

namespace Real

/-- Pointwise power domination across exponents: for `t ≥ 0` and `0 ≤ a ≤ b`,
`t ^ a ≤ 1 + t ^ b`. -/
theorem rpow_le_one_add_rpow {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    t ^ a ≤ 1 + t ^ b := by
  have hb : 0 ≤ b := ha.trans hab
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [Real.rpow_le_one ht ht1 ha, Real.rpow_nonneg ht b]
  · linarith [Real.rpow_le_rpow_of_exponent_le ht1.le hab]

end Real

namespace MeasureTheory

section ConstantExponentEmbedding

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {p : α → ℝ} {μ : Measure α} {pMin pMax q : ℝ}

private lemma memVarLp_restrict {u : α → F} (hu : MemVarLp p u μ) (s : Set α) :
    MemVarLp p u (μ.restrict s) := by
  refine ⟨hu.aestronglyMeasurable.restrict, ?_⟩
  have hle : eVarLpNorm p u (μ.restrict s) ≤ eVarLpNorm p u μ := by
    rw [eVarLpNorm_def, eVarLpNorm_def]
    exact le_iInf₂ fun r hr ↦ le_iInf fun hint ↦
      iInf₂_le_of_le r hr <| iInf_le _ <| (setLIntegral_le_lintegral s _).trans hint
  exact hle.trans_lt hu.2

/-- On a finite measure space, if `IsBoundedExponent p μ pMin pMax` and `1 ≤ q ≤ pMin`, every
`MemVarLp p u μ` function belongs to `MemLp u (ENNReal.ofReal q) μ`. -/
theorem MemVarLp.memLp_of_le [IsFiniteMeasure μ] (hp : IsBoundedExponent p μ pMin pMax)
    (hq1 : 1 ≤ q) (hq : q ≤ pMin) {u : α → F} (hu : MemVarLp p u μ) :
    MemLp u (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hint_p : Integrable (fun x ↦ ‖u x‖ ^ p x) μ :=
    ((memVarLp_iff_integrable_rpow hp).1 hu).2
  have hint_q : Integrable (fun x ↦ ‖u x‖ ^ q) μ := by
    refine ((integrable_const (1 : ℝ)).add hint_p).mono'
      (hu.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hp.ae_pMin_le] with x hpx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Pi.add_apply]
    exact Real.rpow_le_one_add_rpow (norm_nonneg _) hq0.le (hq.trans hpx)
  rw [MemLp, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hu.1,
    ENNReal.toReal_ofReal hq0.le, eLpNorm'_eq_lintegral_eNorm]
  have hl : ∫⁻ x, ‖u x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, ‖u x‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_q
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [hl]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hq0).le ENNReal.ofReal_ne_top

/-- Quantitative constant-exponent norm bound on a finite measure space:
`(eLpNorm u (.ofReal q) μ).toReal ≤ (1 + μ.real univ) ^ (1 / q) * varLpNorm p u μ`. -/
theorem MemVarLp.eLpNorm_toReal_le_of_le [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hq1 : 1 ≤ q) (hq : q ≤ pMin)
    {u : α → F} (hu : MemVarLp p u μ) :
    (eLpNorm u (ENNReal.ofReal q) μ).toReal ≤
      (1 + μ.real Set.univ) ^ (1 / q) * varLpNorm p u μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  rcases eq_or_lt_of_le (varLpNorm_nonneg p u μ) with hA0 | hA
  · have he0 : eVarLpNorm p u μ = 0 := by
      have h := hA0.symm
      rwa [varLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.2.ne] at h
    have hae0 : u =ᵐ[μ] 0 := (eVarLpNorm_eq_zero_iff_ae_eq_zero hp hu.1).1 he0
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero, ENNReal.toReal_zero, ← hA0, mul_zero]
  · set A := varLpNorm p u μ
    have hu_norm : MemVarLp p (fun x ↦ ‖u x‖) μ := by
      refine ⟨hu.1.norm, ?_⟩
      have hcongr : eVarLpNorm p (fun x ↦ ‖u x‖) μ = eVarLpNorm p u μ :=
        eVarLpNorm_congr_enorm_ae (Eventually.of_forall fun _ ↦ by simp)
      exact hcongr.trans_lt hu.2
    have hint_mod : Integrable (fun x ↦ (‖u x‖ / A) ^ p x) μ := by
      have h := ((memVarLp_iff_integrable_rpow hp).1 (hu_norm.const_smul hp.ae_pos A⁻¹)).2
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hA.le) (norm_nonneg _)),
        div_eq_inv_mul]
    have hint_q : Integrable (fun x ↦ (‖u x‖ / A) ^ q) μ := by
      refine ((integrable_const (1 : ℝ)).add hint_mod).mono'
        ((hu.1.norm.aemeasurable.div_const A).pow_const q).aestronglyMeasurable ?_
      filter_upwards [hp.ae_pMin_le] with x hpx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hA.le) _),
        Pi.add_apply]
      exact Real.rpow_le_one_add_rpow (div_nonneg (norm_nonneg _) hA.le) hq0.le (hq.trans hpx)
    have hmod_eq : ∫ x, (‖u x‖ / A) ^ p x ∂μ = 1 :=
      varLpModular_div_varLpNorm_eq_one hp hu hA.ne'
    have hint_le : ∫ x, (‖u x‖ / A) ^ q ∂μ ≤ 1 + μ.real Set.univ := by
      calc ∫ x, (‖u x‖ / A) ^ q ∂μ
          ≤ ∫ x, ((1 : ℝ) + (‖u x‖ / A) ^ p x) ∂μ :=
            integral_mono_ae hint_q ((integrable_const 1).add hint_mod)
              (hp.ae_pMin_le.mono fun _ hpx ↦ Real.rpow_le_one_add_rpow
                (div_nonneg (norm_nonneg _) hA.le) hq0.le (hq.trans hpx))
        _ = μ.real Set.univ + 1 := by
            rw [integral_add (integrable_const 1) hint_mod, integral_const, smul_eq_mul,
              mul_one, hmod_eq]
        _ = 1 + μ.real Set.univ := add_comm _ _
    have hint_u : Integrable (fun x ↦ ‖u x‖ ^ q) μ := by
      have h := hint_q.const_mul (A ^ q)
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.div_rpow (norm_nonneg _) hA.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hA q).ne']
    have hAq : A = (A ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul hA.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hnorm_rpow : (eLpNorm u (ENNReal.ofReal q) μ).toReal / A =
        (∫ x, (‖u x‖ / A) ^ q ∂μ) ^ (1 / q) := by
      rw [eLpNorm_eq_eLpNorm' hq_ne ENNReal.ofReal_ne_top hu.1, ENNReal.toReal_ofReal hq0.le,
        eLpNorm'_eq_lintegral_eNorm, ← ENNReal.toReal_rpow]
      conv_lhs => rw [hAq, ← Real.div_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hA.le q)]
      congr 1
      have hl : ∫⁻ x, ‖u x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, ‖u x‖ ^ q ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_u
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        (Real.div_rpow (norm_nonneg _) hA.le q).symm)
    refine (div_le_iff₀ hA).1 ?_
    rw [hnorm_rpow]
    exact Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hA.le) _)
      hint_le (one_div_pos.2 hq0).le

namespace VariableLp

/-- Every element of `VariableLp F p μ` on a finite measure space belongs to
`MemLp u (ENNReal.ofReal q) μ` when `1 ≤ q ≤ pMin`. -/
theorem memLp_of_le [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hq1 : 1 ≤ q) (hq : q ≤ pMin)
    (u : VariableLp F p μ) : MemLp u (ENNReal.ofReal q) μ :=
  (VariableLp.memVarLp u).memLp_of_le hp hq1 hq

/-- Continuous linear embedding `VariableLp F p μ →L[ℝ] Lp F (ENNReal.ofReal q) μ` on a finite
measure space when `1 ≤ q ≤ pMin`. -/
def toLpL [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) : VariableLp F p μ →L[ℝ] Lp F (ENNReal.ofReal q) μ :=
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 Fact.out
  LinearMap.mkContinuous
    { toFun := fun u ↦ (VariableLp.memLp_of_le hp hq1 hq u).toLp u
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(VariableLp.memLp_of_le hp hq1 hq (u + v)).coeFn_toLp,
          Lp.coeFn_add ((VariableLp.memLp_of_le hp hq1 hq u).toLp u)
            ((VariableLp.memLp_of_le hp hq1 hq v).toLp v),
          (VariableLp.memLp_of_le hp hq1 hq u).coeFn_toLp,
          (VariableLp.memLp_of_le hp hq1 hq v).coeFn_toLp,
          VariableLp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h5, h2, h3, h4]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(VariableLp.memLp_of_le hp hq1 hq (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((VariableLp.memLp_of_le hp hq1 hq u).toLp u),
          (VariableLp.memLp_of_le hp hq1 hq u).coeFn_toLp,
          VariableLp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h4, h2, h3] }
    ((1 + μ.real Set.univ) ^ (1 / q))
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, VariableLp.norm_def]
      exact (VariableLp.memVarLp u).eLpNorm_toReal_le_of_le hp hq1 hq

/-- Almost-everywhere representative agreement of `VariableLp.toLpL`. -/
theorem coeFn_toLpL [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) (u : VariableLp F p μ) :
    (VariableLp.toLpL hp hq u : α → F) =ᵐ[μ] u :=
  (VariableLp.memLp_of_le hp (ENNReal.one_le_ofReal.1 Fact.out) hq u).coeFn_toLp

/-- Explicit operator-norm bound for `VariableLp.toLpL`. -/
theorem norm_toLpL_le [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) (u : VariableLp F p μ) :
    ‖VariableLp.toLpL hp hq u‖ ≤ (1 + μ.real Set.univ) ^ (1 / q) * ‖u‖ := by
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 Fact.out
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toLpL hp hq u), VariableLp.norm_def]
  exact (VariableLp.memVarLp u).eLpNorm_toReal_le_of_le hp hq1 hq

/-- Injectivity of the constant-exponent embedding `VariableLp.toLpL`. -/
theorem toLpL_injective [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) : Function.Injective (VariableLp.toLpL (F := F) hp hq) := by
  intro u v huv
  exact VariableLp.ext <|
    (coeFn_toLpL hp hq u).symm.trans ((Lp.ext_iff.1 huv).trans (coeFn_toLpL hp hq v))

private lemma memLp_two_of_le [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hp2 : 2 ≤ pMin) (u : VariableLp F p μ) :
    MemLp u 2 μ := by
  simpa [ENNReal.ofReal_ofNat] using VariableLp.memLp_of_le hp (by norm_num : (1 : ℝ) ≤ 2) hp2 u

/-- Continuous linear embedding `VariableLp F p μ →L[ℝ] Lp F 2 μ` on a finite measure space when
`2 ≤ pMin`. -/
def toL2L [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hp2 : 2 ≤ pMin) :
    VariableLp F p μ →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_of_le hp hp2 u).toLp u
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_two_of_le hp hp2 (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_of_le hp hp2 u).toLp u) ((memLp_two_of_le hp hp2 v).toLp v),
          (memLp_two_of_le hp hp2 u).coeFn_toLp, (memLp_two_of_le hp hp2 v).coeFn_toLp,
          VariableLp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h5, h2, h3, h4]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_two_of_le hp hp2 (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_of_le hp hp2 u).toLp u),
          (memLp_two_of_le hp hp2 u).coeFn_toLp,
          VariableLp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h4, h2, h3] }
    ((1 + μ.real Set.univ) ^ (1 / 2 : ℝ))
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, VariableLp.norm_def]
      simpa [ENNReal.ofReal_ofNat] using
        (VariableLp.memVarLp u).eLpNorm_toReal_le_of_le hp (by norm_num : (1 : ℝ) ≤ 2) hp2

/-- Almost-everywhere representative agreement of `VariableLp.toL2L`. -/
theorem coeFn_toL2L [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hp2 : 2 ≤ pMin) (u : VariableLp F p μ) :
    (VariableLp.toL2L hp hp2 u : α → F) =ᵐ[μ] u :=
  (memLp_two_of_le hp hp2 u).coeFn_toLp

/-- Explicit norm bound for `VariableLp.toL2L`. -/
theorem norm_toL2L_le [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hp2 : 2 ≤ pMin) (u : VariableLp F p μ) :
    ‖VariableLp.toL2L hp hp2 u‖ ≤ (1 + μ.real Set.univ) ^ (1 / 2 : ℝ) * ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toL2L hp hp2 u), VariableLp.norm_def]
  simpa [ENNReal.ofReal_ofNat] using
    (VariableLp.memVarLp u).eLpNorm_toReal_le_of_le hp (by norm_num : (1 : ℝ) ≤ 2) hp2

/-- Injectivity of `VariableLp.toL2L`. -/
theorem toL2L_injective [NormedSpace ℝ F] [IsBoundedVarExponent p μ] [IsFiniteMeasure μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hp2 : 2 ≤ pMin) :
    Function.Injective (VariableLp.toL2L (F := F) hp hp2) := by
  intro u v huv
  exact VariableLp.ext <|
    (coeFn_toL2L hp hp2 u).symm.trans ((Lp.ext_iff.1 huv).trans (coeFn_toL2L hp hp2 v))

end VariableLp

end ConstantExponentEmbedding

section VariableSobolevSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Ambient $\ell^1$-product Banach space of variable-exponent value-gradient jets
$L^{p(\cdot)}(\Omega; \mathbb{R}) \times L^{p(\cdot)}(\Omega; E)$. -/
abbrev VariableSobolev1Jet (p : E → ℝ) (μ : Measure E) (Ω : Opens E)
    [IsBoundedVarExponent p (μ.restrict Ω)] :=
  WithLp 1 (VariableLp ℝ p (μ.restrict Ω) × VariableLp E p (μ.restrict Ω))

private def jetValueL {p : E → ℝ} {μ : Measure E} {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] :
    VariableSobolev1Jet p μ Ω →L[ℝ] VariableLp ℝ p (μ.restrict Ω) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).toContinuousLinearMap

private def jetGradientL {p : E → ℝ} {μ : Measure E} {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] :
    VariableSobolev1Jet p μ Ω →L[ℝ] VariableLp E p (μ.restrict Ω) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).toContinuousLinearMap

private lemma integrable_and_bound_testFunction_smul [OpensMeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} [hp : IsBoundedVarExponent p (μ.restrict Ω)]
    (ψ : 𝓓(Ω, ℝ)) :
    (∀ w : VariableLp F p (μ.restrict Ω), Integrable (fun x ↦ ψ x • w x) (μ.restrict Ω)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : VariableLp F p (μ.restrict Ω),
        ‖∫ x in Ω, ψ x • w x ∂μ‖ ≤ C * ‖w‖ := by
  obtain ⟨pMax, hpb⟩ := hp.exists_isBoundedExponent
  let K : Set E := tsupport (ψ : E → ℝ)
  have hK_comp : IsCompact K := ψ.hasCompactSupport
  have hμK : (μ.restrict Ω) K < ∞ := by
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact (measure_mono (μ := μ) inter_subset_left).trans_lt hK_comp.measure_lt_top
  have hfin : IsFiniteMeasure ((μ.restrict Ω).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn ψ.continuous.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hψ_le : ∀ x, ‖ψ x‖ ≤ M' := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact hM'_nn
  have hint_all : ∀ w : VariableLp F p (μ.restrict Ω),
      Integrable (fun x ↦ ψ x • w x) (μ.restrict Ω) := fun w ↦ by
    have hwK : MemLp w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K) :=
      (memVarLp_restrict (VariableLp.memVarLp w) K).memLp_of_le (hpb.restrict K) le_rfl le_rfl
    have hintK : Integrable w ((μ.restrict Ω).restrict K) := by
      rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at hwK
    have hint_smul_K : IntegrableOn (fun x ↦ ψ x • w x) K (μ.restrict Ω) := by
      refine (hintK.norm.const_mul M').mono'
        (ψ.continuous.aestronglyMeasurable.smul (VariableLp.aestronglyMeasurable w).restrict) ?_
      exact Eventually.of_forall fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hψ_le x) (norm_nonneg _)
    exact (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left (ψ : E → ℝ) w).trans (subset_tsupport _))).1 hint_smul_K
  refine ⟨hint_all, M' * (1 + ((μ.restrict Ω).restrict K).real Set.univ),
    by positivity, fun w ↦ ?_⟩
  have hwK_mem : MemVarLp p w ((μ.restrict Ω).restrict K) :=
    memVarLp_restrict (VariableLp.memVarLp w) K
  have hnorm_K : varLpNorm p w ((μ.restrict Ω).restrict K) ≤ ‖w‖ := by
    rw [VariableLp.norm_def, varLpNorm_def, varLpNorm_def]
    refine ENNReal.toReal_mono (VariableLp.eVarLpNorm_ne_top w) ?_
    rw [eVarLpNorm_def, eVarLpNorm_def]
    exact le_iInf₂ fun r hr ↦ le_iInf fun hint ↦
      iInf₂_le_of_le r hr <| iInf_le _ <| (setLIntegral_le_lintegral K _).trans hint
  have hind : K.indicator (fun x ↦ ψ x • w x) = fun x ↦ ψ x • w x :=
    Set.indicator_eq_self.2
      ((Function.support_smul_subset_left (ψ : E → ℝ) w).trans (subset_tsupport _))
  have hsupp : ∫ x in Ω, ψ x • w x ∂μ = ∫ x in K, ψ x • w x ∂(μ.restrict Ω) := by
    rw [← integral_indicator hK_comp.isClosed.measurableSet, hind]
  rw [hsupp]
  have h1 := norm_integral_le_lintegral_norm (μ := (μ.restrict Ω).restrict K)
    (fun x ↦ ψ x • w x)
  have hle_lint : ∫⁻ x, ENNReal.ofReal ‖ψ x • w x‖ ∂(μ.restrict Ω).restrict K ≤
      ENNReal.ofReal M' * eLpNorm w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K) := by
    rw [ENNReal.ofReal_one,
      eLpNorm_one_eq_lintegral_eNorm (VariableLp.aestronglyMeasurable w).restrict,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (w x)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hψ_le x)) zero_le
  have hfin_rhs : ENNReal.ofReal M' *
      eLpNorm w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K) ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hwK_mem.memLp_of_le (hpb.restrict K) le_rfl le_rfl).eLpNorm_lt_top).ne
  calc ‖∫ x in K, ψ x • w x ∂(μ.restrict Ω)‖
      ≤ (ENNReal.ofReal M' *
          eLpNorm w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K)).toReal :=
        h1.trans (ENNReal.toReal_mono hfin_rhs hle_lint)
    _ = M' * (eLpNorm w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM'_nn]
    _ ≤ M' * ((1 + ((μ.restrict Ω).restrict K).real Set.univ) ^ (1 / (1 : ℝ)) *
          varLpNorm p w ((μ.restrict Ω).restrict K)) :=
        mul_le_mul_of_nonneg_left
          (hwK_mem.eLpNorm_toReal_le_of_le (hpb.restrict K) le_rfl le_rfl) hM'_nn
    _ ≤ M' * (1 + ((μ.restrict Ω).restrict K).real Set.univ) * ‖w‖ := by
        rw [div_one, Real.rpow_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_K (by positivity)) hM'_nn

private def testFunctionPairingL [OpensMeasurableSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : E → ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] (ψ : 𝓓(Ω, ℝ)) :
    VariableLp F p (μ.restrict Ω) →L[ℝ] F := by
  let hb := integrable_and_bound_testFunction_smul (F := F) (p := p) (μ := μ) ψ
  exact LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in Ω, ψ x • w x ∂μ
      map_add' := fun u v ↦ by
        have heq : (fun x ↦ ψ x • (u + v) x) =ᵐ[μ.restrict Ω]
            fun x ↦ ψ x • u x + ψ x • v x := by
          filter_upwards [VariableLp.coeFn_add u v] with x hx
          simp only [Pi.add_apply] at hx; rw [hx, smul_add]
        rw [integral_congr_ae heq, integral_add (hb.1 u) (hb.1 v)]
      map_smul' := fun c u ↦ by
        have heq : (fun x ↦ ψ x • (c • u) x) =ᵐ[μ.restrict Ω]
            fun x ↦ c • (ψ x • u x) := by
          filter_upwards [VariableLp.coeFn_smul c u] with x hx
          simp only [Pi.smul_apply] at hx; rw [hx, smul_comm]
        simp only [RingHom.id_apply]
        rw [integral_congr_ae heq, integral_smul] }
    hb.2.choose
    hb.2.choose_spec.2

private def weakDerivTestFunctional [OpensMeasurableSpace E] {p : E → ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]
    (φ : 𝓓(Ω, ℝ)) (v : E) : VariableSobolev1Jet p μ Ω →L[ℝ] ℝ :=
  (testFunctionPairingL (F := ℝ) (p := p) (μ := μ) (TestFunction.lineDerivCLM ℝ v φ)).comp
    jetValueL +
    (innerSL ℝ v).comp
      ((testFunctionPairingL (F := E) (p := p) (μ := μ) φ).comp jetGradientL)

private lemma weakDerivTestFunctional_apply [OpensMeasurableSpace E] [CompleteSpace E]
    {p : E → ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) (v : E)
    (J : VariableSobolev1Jet p μ Ω) :
    weakDerivTestFunctional φ v J =
      ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x v * jetValueL J x +
        φ x * ⟪v, jetGradientL J x⟫_ℝ) ∂μ := by
  have h1 := (integrable_and_bound_testFunction_smul (F := ℝ) (p := p) (μ := μ)
    (TestFunction.lineDerivCLM ℝ v φ)).1 (jetValueL J)
  have h2_vec := (integrable_and_bound_testFunction_smul (F := E) (p := p) (μ := μ) φ).1
    (jetGradientL J)
  have h2_sc : Integrable (fun x ↦ innerSL ℝ v (φ x • jetGradientL J x)) (μ.restrict Ω) :=
    (innerSL ℝ v).integrable_comp h2_vec
  change (∫ x in Ω, (TestFunction.lineDerivCLM ℝ v φ) x • jetValueL J x ∂μ) +
      innerSL ℝ v (∫ x in Ω, φ x • jetGradientL J x ∂μ) = _
  rw [← (innerSL ℝ v).integral_comp_comm h2_vec, ← integral_add h1 h2_sc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]
  rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul,
    innerSL_apply_apply, inner_smul_right]

/-- Closed submodule of `VariableSobolev1Jet p μ Ω` cut out by distributional weak-gradient
identities against all test functions `φ ∈ 𝓓(Ω, ℝ)` and directions `v : E`. -/
def variableW1pSubmodule [OpensMeasurableSpace E] (p : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] (Ω : Opens E) [IsBoundedVarExponent p (μ.restrict Ω)] :
    ClosedSubmodule ℝ (VariableSobolev1Jet p μ Ω) :=
  ⨅ (φ : 𝓓(Ω, ℝ)) (v : E),
    ⟨LinearMap.ker (weakDerivTestFunctional φ v).toLinearMap,
      (weakDerivTestFunctional φ v).isClosed_ker⟩

/-- Membership in `variableW1pSubmodule` is equivalent to the distributional integration-by-parts
identity against every test function `φ ∈ 𝓓(Ω, ℝ)` and direction `v : E`. -/
theorem mem_variableW1pSubmodule_iff [OpensMeasurableSpace E] [CompleteSpace E] {p : E → ℝ}
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]
    (J : VariableSobolev1Jet p μ Ω) :
    J ∈ variableW1pSubmodule p μ Ω ↔
      ∀ (φ : 𝓓(Ω, ℝ)) (v : E),
        ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x v * J.fst x + φ x * ⟪v, J.snd x⟫_ℝ) ∂μ = 0 := by
  simp [variableW1pSubmodule, weakDerivTestFunctional_apply, jetValueL, jetGradientL]

/-- The first-order variable-exponent Sobolev space $W^{1,p(\cdot)}(\Omega)$, equipped with the
norm `‖u‖ = ‖VariableW1p.value u‖ + ‖VariableW1p.gradient u‖`. -/
abbrev VariableW1p [OpensMeasurableSpace E] (p : E → ℝ) (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) [IsBoundedVarExponent p (μ.restrict Ω)] :=
  (variableW1pSubmodule p μ Ω).toSubmodule

namespace VariableW1p

variable [OpensMeasurableSpace E] {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]

/-- `VariableW1p p μ Ω` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (VariableW1p p μ Ω) :=
  (variableW1pSubmodule p μ Ω).isClosed.completeSpace_coe

/-- Continuous linear projection onto the `VariableLp ℝ` value component. -/
def valueL : VariableW1p p μ Ω →L[ℝ] VariableLp ℝ p (μ.restrict Ω) :=
  jetValueL.comp (variableW1pSubmodule p μ Ω).toSubmodule.subtypeL

/-- The `VariableLp ℝ` value component of `u ∈ VariableW1p p μ Ω`. -/
def value (u : VariableW1p p μ Ω) : VariableLp ℝ p (μ.restrict Ω) := valueL u

@[simp] theorem valueL_apply (u : VariableW1p p μ Ω) : valueL u = value u := by rfl

/-- Continuous linear projection onto the `VariableLp E` weak-gradient component. -/
def gradientL : VariableW1p p μ Ω →L[ℝ] VariableLp E p (μ.restrict Ω) :=
  jetGradientL.comp (variableW1pSubmodule p μ Ω).toSubmodule.subtypeL

/-- The `VariableLp E` weak-gradient component of `u ∈ VariableW1p p μ Ω`. -/
def gradient (u : VariableW1p p μ Ω) : VariableLp E p (μ.restrict Ω) := gradientL u

@[simp] theorem gradientL_apply (u : VariableW1p p μ Ω) : gradientL u = gradient u := by rfl

@[simp] theorem value_zero : value (0 : VariableW1p p μ Ω) = 0 := map_zero valueL

@[simp] theorem gradient_zero : gradient (0 : VariableW1p p μ Ω) = 0 := map_zero gradientL

@[simp] theorem value_add (u v : VariableW1p p μ Ω) : value (u + v) = value u + value v :=
  map_add valueL u v

@[simp] theorem gradient_add (u v : VariableW1p p μ Ω) :
    gradient (u + v) = gradient u + gradient v := map_add gradientL u v

@[simp] theorem value_neg (u : VariableW1p p μ Ω) : value (-u) = -value u := map_neg valueL u

@[simp] theorem gradient_neg (u : VariableW1p p μ Ω) : gradient (-u) = -gradient u :=
  map_neg gradientL u

@[simp] theorem value_sub (u v : VariableW1p p μ Ω) : value (u - v) = value u - value v :=
  map_sub valueL u v

@[simp] theorem gradient_sub (u v : VariableW1p p μ Ω) :
    gradient (u - v) = gradient u - gradient v := map_sub gradientL u v

@[simp] theorem value_smul (c : ℝ) (u : VariableW1p p μ Ω) : value (c • u) = c • value u :=
  map_smul valueL c u

@[simp] theorem gradient_smul (c : ℝ) (u : VariableW1p p μ Ω) :
    gradient (c • u) = c • gradient u := map_smul gradientL c u

/-- Extensionality for `VariableW1p`: two elements coincide iff their values and weak gradients
coincide in `VariableLp`. -/
@[ext]
theorem ext {u v : VariableW1p p μ Ω} (hv : value u = value v) (hg : gradient u = gradient v) :
    u = v := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).injective
  exact Prod.ext hv hg

/-- The norm on `VariableW1p p μ Ω` is the sum `‖value u‖ + ‖gradient u‖`. -/
theorem norm_eq_add (u : VariableW1p p μ Ω) : ‖u‖ = ‖value u‖ + ‖gradient u‖ := by
  change ‖(u : VariableSobolev1Jet p μ Ω)‖ = _
  rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [value, valueL, jetValueL, gradient, gradientL, jetGradientL]

theorem norm_value_le (u : VariableW1p p μ Ω) : ‖value u‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_right (norm_nonneg _)

theorem norm_gradient_le (u : VariableW1p p μ Ω) : ‖gradient u‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- Distributional integration-by-parts identity for `u ∈ VariableW1p p μ Ω`. -/
theorem integral_lineDeriv_add_inner_eq_zero [CompleteSpace E] (u : VariableW1p p μ Ω)
    (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x v * value u x + φ x * ⟪v, gradient u x⟫_ℝ) ∂μ = 0 :=
  (mem_variableW1pSubmodule_iff u.1).1 u.2 φ v

omit [InnerProductSpace ℝ E] in
private lemma locallyIntegrableOn_variableLp [LocallyCompactSpace E] {F : Type*}
    [NormedAddCommGroup F] (w : VariableLp F p (μ.restrict Ω)) :
    LocallyIntegrableOn (w : E → F) (Ω : Set E) μ := by
  obtain ⟨pMax, hpb⟩ := ‹IsBoundedVarExponent p (μ.restrict Ω)›.exists_isBoundedExponent
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hKc
  have hμK : (μ.restrict Ω) K < ∞ := by
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact (measure_mono (μ := μ) inter_subset_left).trans_lt hKc.measure_lt_top
  have hfin : IsFiniteMeasure ((μ.restrict Ω).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hwK : MemLp w (ENNReal.ofReal 1) ((μ.restrict Ω).restrict K) :=
    (memVarLp_restrict (VariableLp.memVarLp w) K).memLp_of_le (hpb.restrict K) le_rfl le_rfl
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable, Measure.restrict_restrict_of_subset hKΩ] at hwK
  exact hwK

/-- On a locally compact complete space (in particular any finite-dimensional `E`), every
`u ∈ VariableW1p p μ Ω` satisfies `TauCeti.HasWeakFDerivOn` with weak gradient `gradient u`. -/
theorem hasWeakFDerivOn [LocallyCompactSpace E] [CompleteSpace E] (u : VariableW1p p μ Ω) :
    TauCeti.HasWeakFDerivOn μ Ω (value u) (fun x ↦ innerSL ℝ (gradient u x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hloc_u : LocallyIntegrableOn (value u : E → ℝ) (Ω : Set E) μ :=
    locallyIntegrableOn_variableLp (value u)
  have hloc_g : LocallyIntegrableOn (fun x ↦ (innerSL ℝ (gradient u x)) v) (Ω : Set E) μ := by
    have hg := locallyIntegrableOn_variableLp (gradient u)
    have hfun : (fun x ↦ (innerSL ℝ (gradient u x)) v) =
        ((innerSL ℝ v : E →L[ℝ] ℝ) ∘ (gradient u : E → E)) :=
      funext fun x ↦ by simp [real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ v).locallyIntegrableOn_comp hg
  refine ⟨inferInstance, hloc_u, hloc_g, fun φ ↦ ?_⟩
  have h1 := (integrable_and_bound_testFunction_smul (F := ℝ) (p := p) (μ := μ)
    (TestFunction.lineDerivCLM ℝ v φ)).1 (value u)
  have h2_vec := (integrable_and_bound_testFunction_smul (F := E) (p := p) (μ := μ) φ).1
    (gradient u)
  have h1' : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * value u x) (μ.restrict Ω) :=
    h1.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul])
  have h2' : Integrable (fun x ↦ φ x * ⟪v, gradient u x⟫_ℝ) (μ.restrict Ω) :=
    ((innerSL ℝ v).integrable_comp h2_vec).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_def]
      rw [innerSL_apply_apply, inner_smul_right])
  have hsum := integral_lineDeriv_add_inner_eq_zero u φ v
  rw [integral_add h1' h2'] at hsum
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul]
  simp only [smul_eq_mul, innerSL_apply_apply]
  have hcomm : (∫ x in Ω, φ x * ⟪gradient u x, v⟫_ℝ ∂μ) =
      ∫ x in Ω, φ x * ⟪v, gradient u x⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
  linarith

/-- Construct an element of `VariableW1p p μ Ω` from `VariableLp` value and gradient components
satisfying `TauCeti.HasWeakFDerivOn`. -/
def mk [CompleteSpace E] (u : VariableLp ℝ p (μ.restrict Ω))
    (g : VariableLp E p (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) : VariableW1p p μ Ω :=
  ⟨WithLp.toLp 1 (u, g), (mem_variableW1pSubmodule_iff _).2 fun φ v ↦ by
    have hv := (TauCeti.hasWeakFDerivOn_iff.1 h v).integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul] at hv
    simp only [smul_eq_mul, innerSL_apply_apply] at hv
    have hcomm : (∫ x in Ω, φ x * ⟪g x, v⟫_ℝ ∂μ) = ∫ x in Ω, φ x * ⟪v, g x⟫_ℝ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
    have h1 := (integrable_and_bound_testFunction_smul (F := ℝ) (p := p) (μ := μ)
      (TestFunction.lineDerivCLM ℝ v φ)).1 u
    have h2_vec := (integrable_and_bound_testFunction_smul (F := E) (p := p) (μ := μ) φ).1 g
    have h1' : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * u x) (μ.restrict Ω) :=
      h1.congr (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul])
    have h2' : Integrable (fun x ↦ φ x * ⟪v, g x⟫_ℝ) (μ.restrict Ω) :=
      ((innerSL ℝ v).integrable_comp h2_vec).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_def]
        rw [innerSL_apply_apply, inner_smul_right])
    change ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x v * u x + φ x * ⟪v, g x⟫_ℝ) ∂μ = 0
    rw [integral_add h1' h2']
    linarith⟩

@[simp]
theorem value_mk [CompleteSpace E] (u : VariableLp ℝ p (μ.restrict Ω))
    (g : VariableLp E p (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    value (mk u g h) = u := by rfl

@[simp]
theorem gradient_mk [CompleteSpace E] (u : VariableLp ℝ p (μ.restrict Ω))
    (g : VariableLp E p (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    gradient (mk u g h) = g := by rfl

/-- On a finite-dimensional inner product space, an element of `VariableW1p p μ Ω` is uniquely
determined by its `VariableLp` value component alone. -/
theorem ext_value [BorelSpace E] [FiniteDimensional ℝ E] {u v : VariableW1p p μ Ω}
    (hv : value u = value v) : u = v := by
  refine ext hv (VariableLp.ext ?_)
  have hu := hasWeakFDerivOn u
  have hv' := (hasWeakFDerivOn v).congr_ae (VariableLp.ext_iff.1 hv.symm)
  filter_upwards [hu.ae_eq hv'] with x hx
  exact (InnerProductSpace.toDual ℝ E).injective hx

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
/-- On a proper measurable space (in particular any finite-dimensional real inner product space),
every bounded open set has finite restricted Haar measure. -/
theorem isFiniteMeasure_restrict [ProperSpace E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) : IsFiniteMeasure (μ.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

end VariableW1p

/-- Joint Luxemburg Sobolev norm on `VariableW1p p μ Ω`:
`sInf {t > 0 | varLpModular p (t⁻¹ • value u) ≤ 1 ∧ varLpModular p (t⁻¹ • gradient u) ≤ 1}`. -/
def varW1pLuxemburgNorm [OpensMeasurableSpace E] (p : E → ℝ) {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]
    (u : VariableW1p p μ Ω) : ℝ :=
  sInf {t : ℝ | 0 < t ∧
    varLpModular p (t⁻¹ • (VariableW1p.value u : E → ℝ)) (μ.restrict Ω) ≤ 1 ∧
    varLpModular p (t⁻¹ • (VariableW1p.gradient u : E → E)) (μ.restrict Ω) ≤ 1}

theorem varW1pLuxemburgNorm_def [OpensMeasurableSpace E] {p : E → ℝ} {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]
    (u : VariableW1p p μ Ω) :
    varW1pLuxemburgNorm p u =
      sInf {t : ℝ | 0 < t ∧
        varLpModular p (t⁻¹ • (VariableW1p.value u : E → ℝ)) (μ.restrict Ω) ≤ 1 ∧
        varLpModular p (t⁻¹ • (VariableW1p.gradient u : E → E)) (μ.restrict Ω) ≤ 1} := by rfl

omit [InnerProductSpace ℝ E] in
private lemma varLpModular_inv_smul_le_one_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : E → ℝ} {μ : Measure E} {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] {pMin pMax : ℝ}
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (w : VariableLp F p (μ.restrict Ω)) {t : ℝ} (ht : 0 < t) :
    varLpModular p (t⁻¹ • (w : E → F)) (μ.restrict Ω) ≤ 1 ↔ ‖w‖ ≤ t := by
  let r : ℝ≥0 := ⟨t, ht.le⟩
  have hr : 0 < r := ht
  have hw := VariableLp.memVarLp w
  have hsmul : MemVarLp p (t⁻¹ • (w : E → F)) (μ.restrict Ω) := hw.const_smul hp.ae_pos t⁻¹
  have hint : Integrable (fun x ↦ ‖(t⁻¹ • (w : E → F)) x‖ ^ p x) (μ.restrict Ω) :=
    ((memVarLp_iff_integrable_rpow hp).1 hsmul).2
  have hl : ENNReal.ofReal (varLpModular p (t⁻¹ • (w : E → F)) (μ.restrict Ω)) =
      ∫⁻ x, (‖w x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂(μ.restrict Ω) := by
    rw [← eVarLpModular_eq_ofReal_varLpModular hint hp.ae_nonneg, eVarLpModular_def]
    refine lintegral_congr_ae (hp.ae_nonneg.mono fun x hpx ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpx, Pi.smul_apply,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), ← div_eq_inv_mul,
      ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) ht.le) hpx,
      ENNReal.ofReal_div_of_pos ht, ofReal_norm,
      show ENNReal.ofReal t = (r : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := r)]
  rw [← ENNReal.ofReal_le_one, hl, ← eVarLpNorm_le_coe_iff hp hw.1 hr,
    ← VariableLp.enorm_def, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  rfl

/-- The joint Luxemburg Sobolev norm coincides with `max ‖value u‖ ‖gradient u‖`. -/
theorem varW1pLuxemburgNorm_eq_max [OpensMeasurableSpace E] {p : E → ℝ} {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] {pMin pMax : ℝ}
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (u : VariableW1p p μ Ω) :
    varW1pLuxemburgNorm p u = max ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖ := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧
    varLpModular p (t⁻¹ • (VariableW1p.value u : E → ℝ)) (μ.restrict Ω) ≤ 1 ∧
    varLpModular p (t⁻¹ • (VariableW1p.gradient u : E → E)) (μ.restrict Ω) ≤ 1}
  set m := max ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖
  have hS_iff : ∀ {t : ℝ}, 0 < t → (t ∈ S ↔ m ≤ t) := fun {t} ht ↦ by
    simp only [S, mem_ofPred_eq, ht, true_and,
      varLpModular_inv_smul_le_one_iff hp (VariableW1p.value u) ht,
      varLpModular_inv_smul_le_one_iff hp (VariableW1p.gradient u) ht, max_le_iff, m]
  have hm_nn : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have hS_ne : S.Nonempty := ⟨m + 1, (hS_iff (by linarith)).2 (by linarith)⟩
  rw [varW1pLuxemburgNorm_def]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf hS_ne fun t ht ↦ (hS_iff ht.1).1 ht)
  exact csInf_le ⟨0, fun t ht ↦ ht.1.le⟩ ((hS_iff (by linarith)).2 (by linarith))

/-- Two-sided norm equivalence between `varW1pLuxemburgNorm p u` and
`‖u‖ = ‖VariableW1p.value u‖ + ‖VariableW1p.gradient u‖`. -/
theorem half_norm_le_varW1pLuxemburgNorm_and_le_norm [OpensMeasurableSpace E] {p : E → ℝ}
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)]
    {pMin pMax : ℝ} (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (u : VariableW1p p μ Ω) :
    (1 / 2 : ℝ) * (‖VariableW1p.value u‖ + ‖VariableW1p.gradient u‖) ≤
        varW1pLuxemburgNorm p u ∧
      varW1pLuxemburgNorm p u ≤ ‖VariableW1p.value u‖ + ‖VariableW1p.gradient u‖ := by
  rw [varW1pLuxemburgNorm_eq_max hp u]
  refine ⟨?_, max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))⟩
  linarith [le_max_left ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖,
    le_max_right ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖]

end VariableSobolevSpace

section TestFunctionEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma memVarLp_of_continuous_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {p : E → ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {Ω : Opens E} [hp : IsBoundedVarExponent p (μ.restrict Ω)] {f : E → F}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) : MemVarLp p f (μ.restrict Ω) := by
  obtain ⟨pMax', hpb⟩ := hp.exists_isBoundedExponent
  let K : Set E := tsupport f
  have hKc : IsCompact K := hf_supp
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf_cont.continuousOn
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hμK : (μ.restrict Ω) K < ∞ := by
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact (measure_mono (μ := μ) inter_subset_left).trans_lt hKc.measure_lt_top
  have hdom : Integrable (K.indicator fun _ : E ↦ M ^ pMax') (μ.restrict Ω) :=
    (integrableOn_const (C := M ^ pMax') (hs := hμK.ne)).integrable_indicator
      hKc.isClosed.measurableSet
  refine (memVarLp_iff_integrable_rpow hpb).2 ⟨hf_cont.aestronglyMeasurable, ?_⟩
  refine hdom.mono' (hf_cont.norm.aemeasurable.pow hpb.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hpb.ae_mem_Icc] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    exact (Real.rpow_le_rpow (norm_nonneg _) ((hC x hxK).trans (le_max_left C 1))
      (zero_le_one.trans hx.1)).trans (Real.rpow_le_rpow_of_exponent_le hM1 hx.2)
  · rw [Set.indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK, norm_zero,
      Real.zero_rpow (zero_lt_one.trans_le hx.1).ne']

namespace VariableW1p

omit [FiniteDimensional ℝ E] in
private lemma memVarLp_testFunction {p : E → ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    MemVarLp p (φ : E → ℝ) (μ.restrict Ω) :=
  memVarLp_of_continuous_hasCompactSupport φ.continuous φ.hasCompactSupport

private lemma memVarLp_gradient_testFunction {p : E → ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    MemVarLp p (_root_.gradient (φ : E → ℝ)) (μ.restrict Ω) := by
  have hcont : Continuous (_root_.gradient (φ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hsupp : HasCompactSupport (_root_.gradient (φ : E → ℝ)) := by
    refine (φ.hasCompactSupport.fderiv ℝ).mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hf0
    apply hx
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φ : E → ℝ) x) = 0
    rw [hf0, map_zero]
  exact memVarLp_of_continuous_hasCompactSupport hcont hsupp

private def ofTestFunctionAux (p : E → ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) : VariableW1p p μ Ω :=
  VariableW1p.mk ((memVarLp_testFunction (p := p) (μ := μ) φ).toVariableLp φ)
    ((memVarLp_gradient_testFunction (p := p) (μ := μ) φ).toVariableLp
      (_root_.gradient (φ : E → ℝ))) <| by
      refine ((TauCeti.hasWeakFDerivOn_testFunction (μ := μ) φ).congr_ae
        (VariableLp.coeFn_toVariableLp (memVarLp_testFunction (p := p) (μ := μ) φ)).symm
          ).congr_ae_deriv ?_
      filter_upwards [VariableLp.coeFn_toVariableLp
        (memVarLp_gradient_testFunction (p := p) (μ := μ) φ)] with x hx
      rw [hx]

private lemma value_ofTestFunctionAux_ae {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    (value (ofTestFunctionAux p μ Ω φ) : E → ℝ) =ᵐ[μ.restrict Ω] (φ : E → ℝ) :=
  VariableLp.coeFn_toVariableLp (memVarLp_testFunction (p := p) (μ := μ) φ)

private lemma gradient_ofTestFunctionAux_ae {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    (gradient (ofTestFunctionAux p μ Ω φ) : E → E) =ᵐ[μ.restrict Ω]
      _root_.gradient (φ : E → ℝ) :=
  VariableLp.coeFn_toVariableLp (memVarLp_gradient_testFunction (p := p) (μ := μ) φ)

/-- Linear embedding of smooth compactly supported test functions `𝓓(Ω, ℝ)` into
`VariableW1p p μ Ω`. -/
def ofTestFunctionₗ (p : E → ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsBoundedVarExponent p (μ.restrict Ω)] : 𝓓(Ω, ℝ) →ₗ[ℝ] VariableW1p p μ Ω where
  toFun := ofTestFunctionAux p μ Ω
  map_add' φ ψ := by
    apply VariableW1p.ext_value
    apply VariableLp.ext
    rw [value_add]
    filter_upwards [value_ofTestFunctionAux_ae (p := p) (μ := μ) (φ + ψ),
      VariableLp.coeFn_add (value (ofTestFunctionAux p μ Ω φ))
        (value (ofTestFunctionAux p μ Ω ψ)),
      value_ofTestFunctionAux_ae (p := p) (μ := μ) φ,
      value_ofTestFunctionAux_ae (p := p) (μ := μ) ψ] with x h1 h2 h3 h4
    simp only [Pi.add_apply, FunLike.coe_add] at h1 h2 ⊢
    rw [h1, h2, h3, h4]
  map_smul' c φ := by
    apply VariableW1p.ext_value
    apply VariableLp.ext
    simp only [RingHom.id_apply, value_smul]
    filter_upwards [value_ofTestFunctionAux_ae (p := p) (μ := μ) (c • φ),
      VariableLp.coeFn_smul c (value (ofTestFunctionAux p μ Ω φ)),
      value_ofTestFunctionAux_ae (p := p) (μ := μ) φ] with x h1 h2 h3
    simp only [Pi.smul_apply, FunLike.coe_smul] at h1 h2 ⊢
    rw [h1, h2, h3]

/-- The value of `ofTestFunctionₗ p μ Ω φ` agrees a.e. on `Ω` with `φ`. -/
theorem value_ofTestFunctionₗ_ae {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    (value (ofTestFunctionₗ p μ Ω φ) : E → ℝ) =ᵐ[μ.restrict Ω] (φ : E → ℝ) :=
  value_ofTestFunctionAux_ae φ

/-- The weak gradient of `ofTestFunctionₗ p μ Ω φ` agrees a.e. on `Ω` with `∇φ`. -/
theorem gradient_ofTestFunctionₗ_ae {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    (gradient (ofTestFunctionₗ p μ Ω φ) : E → E) =ᵐ[μ.restrict Ω] _root_.gradient (φ : E → ℝ) :=
  gradient_ofTestFunctionAux_ae φ

/-- Injectivity of the smooth test-function embedding `VariableW1p.ofTestFunctionₗ`. -/
theorem ofTestFunctionₗ_injective {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] :
    Function.Injective (ofTestFunctionₗ p μ Ω) := by
  intro φ ψ h
  have hae : (φ : E → ℝ) =ᵐ[μ.restrict Ω] (ψ : E → ℝ) :=
    (value_ofTestFunctionₗ_ae (p := p) φ).symm.trans
      ((VariableLp.ext_iff.1 (congrArg value h)).trans (value_ofTestFunctionₗ_ae (p := p) ψ))
  apply TauCeti.testFunctionLp_injective (nu := μ) (U := Ω) (2 : ℝ≥0∞)
  apply Lp.ext
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) 2 φ, hae,
    TauCeti.testFunctionLp_apply_ae (mu := μ) 2 ψ] with x hφ hφψ hψ
  rw [hφ, hφψ, hψ]

end VariableW1p

end TestFunctionEmbedding

section EmbeddingsAndDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [IsBoundedVarExponent p (μ.restrict Ω)] {pMin pMax q : ℝ}

namespace VariableW1p

private def mkToW1pFun {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (vL : VariableW1p p μ Ω →L[ℝ] Lp ℝ r (μ.restrict Ω))
    (gL : VariableW1p p μ Ω →L[ℝ] Lp E r (μ.restrict Ω))
    (hv_ae : ∀ u, (vL u : E → ℝ) =ᵐ[μ.restrict Ω] value u)
    (hg_ae : ∀ u, (gL u : E → E) =ᵐ[μ.restrict Ω] gradient u)
    (u : VariableW1p p μ Ω) : TauCeti.W1p μ Ω r :=
  TauCeti.W1p.mk (vL u) (gL u) <| by
    refine ((hasWeakFDerivOn u).congr_ae (hv_ae u).symm).congr_ae_deriv ?_
    filter_upwards [hg_ae u] with x hx
    rw [hx]

private lemma value_mkToW1pFun {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (vL : VariableW1p p μ Ω →L[ℝ] Lp ℝ r (μ.restrict Ω))
    (gL : VariableW1p p μ Ω →L[ℝ] Lp E r (μ.restrict Ω))
    (hv_ae : ∀ u, (vL u : E → ℝ) =ᵐ[μ.restrict Ω] value u)
    (hg_ae : ∀ u, (gL u : E → E) =ᵐ[μ.restrict Ω] gradient u)
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.value (mkToW1pFun vL gL hv_ae hg_ae u) = vL u :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_mkToW1pFun {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (vL : VariableW1p p μ Ω →L[ℝ] Lp ℝ r (μ.restrict Ω))
    (gL : VariableW1p p μ Ω →L[ℝ] Lp E r (μ.restrict Ω))
    (hv_ae : ∀ u, (vL u : E → ℝ) =ᵐ[μ.restrict Ω] value u)
    (hg_ae : ∀ u, (gL u : E → E) =ᵐ[μ.restrict Ω] gradient u)
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.gradient (mkToW1pFun vL gL hv_ae hg_ae u) = gL u :=
  TauCeti.W1p.gradient_mk _ _ _

private def mkToW1pL {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (vL : VariableW1p p μ Ω →L[ℝ] Lp ℝ r (μ.restrict Ω))
    (gL : VariableW1p p μ Ω →L[ℝ] Lp E r (μ.restrict Ω))
    (hv_ae : ∀ u, (vL u : E → ℝ) =ᵐ[μ.restrict Ω] value u)
    (hg_ae : ∀ u, (gL u : E → E) =ᵐ[μ.restrict Ω] gradient u) :
    VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω r :=
  LinearMap.mkContinuous
    { toFun := mkToW1pFun vL gL hv_ae hg_ae
      map_add' := fun u v ↦ TauCeti.W1p.ext_value <| by
        rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          value_mkToW1pFun, value_mkToW1pFun, value_mkToW1pFun, map_add]
      map_smul' := fun c u ↦ TauCeti.W1p.ext_value <| by
        rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
          map_smul, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          value_mkToW1pFun, value_mkToW1pFun, map_smul] }
    (‖vL‖ + ‖gL‖)
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖mkToW1pFun vL gL hv_ae hg_ae u‖
          ≤ ‖TauCeti.W1p.value (mkToW1pFun vL gL hv_ae hg_ae u)‖ +
              ‖TauCeti.W1p.gradient (mkToW1pFun vL gL hv_ae hg_ae u)‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖vL u‖ + ‖gL u‖ := by rw [value_mkToW1pFun, gradient_mkToW1pFun]
        _ ≤ ‖vL‖ * ‖u‖ + ‖gL‖ * ‖u‖ := add_le_add (vL.le_opNorm u) (gL.le_opNorm u)
        _ = (‖vL‖ + ‖gL‖) * ‖u‖ := by ring

/-- Continuous linear embedding `VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal q)` when
`μ.restrict Ω` is finite and `1 ≤ q ≤ pMin`. -/
def toW1pL [IsFiniteMeasure (μ.restrict Ω)] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ≤ pMin) :
    VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal q) :=
  mkToW1pL ((VariableLp.toLpL (F := ℝ) hp (q := q) hq).comp valueL)
    ((VariableLp.toLpL (F := E) hp (q := q) hq).comp gradientL)
    (fun u ↦ VariableLp.coeFn_toLpL hp hq (value u))
    (fun u ↦ VariableLp.coeFn_toLpL hp hq (gradient u))

@[simp]
theorem value_toW1pL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) (u : VariableW1p p μ Ω) :
    TauCeti.W1p.value (toW1pL hp hq u) = VariableLp.toLpL hp hq (value u) := by
  dsimp only [toW1pL, mkToW1pL]
  rw [LinearMap.mkContinuous_apply]
  exact TauCeti.W1p.value_mk _ _ _

@[simp]
theorem gradient_toW1pL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) (u : VariableW1p p μ Ω) :
    TauCeti.W1p.gradient (toW1pL hp hq u) = VariableLp.toLpL hp hq (gradient u) := by
  dsimp only [toW1pL, mkToW1pL]
  rw [LinearMap.mkContinuous_apply]
  exact TauCeti.W1p.gradient_mk _ _ _

theorem toW1pL_injective [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ pMin) : Function.Injective (toW1pL (E := E) hp hq) := by
  intro u v huv
  exact ext_value (VariableLp.toLpL_injective hp hq (by
    simpa [value_toW1pL] using congrArg TauCeti.W1p.value huv))

/-- Continuous linear embedding `VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal pMin)`
into the minimal-exponent Sobolev space on finite-measure `Ω`. -/
def toW1pMinL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal pMin)] :
    VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal pMin) :=
  toW1pL hp le_rfl

@[simp]
theorem value_toW1pMinL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal pMin)]
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.value (toW1pMinL hp u) = VariableLp.toLpL hp le_rfl (value u) :=
  value_toW1pL hp le_rfl u

@[simp]
theorem gradient_toW1pMinL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal pMin)]
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.gradient (toW1pMinL hp u) = VariableLp.toLpL hp le_rfl (gradient u) :=
  gradient_toW1pL hp le_rfl u

theorem toW1pMinL_injective [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) [Fact (1 ≤ ENNReal.ofReal pMin)] :
    Function.Injective (toW1pMinL (E := E) hp) :=
  toW1pL_injective hp le_rfl

/-- Continuous linear embedding `VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω 2` into the Hilbert
Sobolev space $W^{1,2}(\Omega)$ when `μ.restrict Ω` is finite and `2 ≤ pMin`. -/
def toW1pTwoL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    VariableW1p p μ Ω →L[ℝ] TauCeti.W1p μ Ω 2 :=
  mkToW1pL ((VariableLp.toL2L (F := ℝ) hp hp2).comp valueL)
    ((VariableLp.toL2L (F := E) hp hp2).comp gradientL)
    (fun u ↦ VariableLp.coeFn_toL2L hp hp2 (value u))
    (fun u ↦ VariableLp.coeFn_toL2L hp hp2 (gradient u))

@[simp]
theorem value_toW1pTwoL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.value (toW1pTwoL hp hp2 u) = VariableLp.toL2L hp hp2 (value u) := by
  dsimp only [toW1pTwoL, mkToW1pL]
  rw [LinearMap.mkContinuous_apply]
  exact TauCeti.W1p.value_mk _ _ _

@[simp]
theorem gradient_toW1pTwoL [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (u : VariableW1p p μ Ω) :
    TauCeti.W1p.gradient (toW1pTwoL hp hp2 u) = VariableLp.toL2L hp hp2 (gradient u) := by
  dsimp only [toW1pTwoL, mkToW1pL]
  rw [LinearMap.mkContinuous_apply]
  exact TauCeti.W1p.gradient_mk _ _ _

theorem toW1pTwoL_injective [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    Function.Injective (toW1pTwoL (E := E) hp hp2) := by
  intro u v huv
  exact ext_value (VariableLp.toL2L_injective hp hp2 (by
    simpa [value_toW1pTwoL] using congrArg TauCeti.W1p.value huv))

/-- Continuous linear value embedding `VariableW1p p μ Ω →L[ℝ] Lp ℝ 2 (μ.restrict Ω)` when
`μ.restrict Ω` is finite and `2 ≤ pMin`, defined as `W1p.valueL.comp (toW1pTwoL hp hp2)`. -/
def toL2L [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    VariableW1p p μ Ω →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  TauCeti.W1p.valueL.comp (toW1pTwoL hp hp2)

theorem toL2L_def [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    toL2L (E := E) hp hp2 = TauCeti.W1p.valueL.comp (toW1pTwoL hp hp2) := by rfl

@[simp]
theorem toL2L_apply [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (u : VariableW1p p μ Ω) :
    toL2L hp hp2 u = VariableLp.toL2L hp hp2 (value u) := by
  simp [toL2L_def]

theorem coeFn_toL2L [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (u : VariableW1p p μ Ω) :
    (toL2L hp hp2 u : E → ℝ) =ᵐ[μ.restrict Ω] value u := by
  rw [toL2L_apply]
  exact VariableLp.coeFn_toL2L hp hp2 (value u)

/-- Injectivity of the $L^2(\Omega)$ value embedding `VariableW1p.toL2L`. -/
theorem toL2L_injective [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    Function.Injective (toL2L (E := E) hp hp2) := by
  intro u v huv
  rw [toL2L_apply, toL2L_apply] at huv
  exact ext_value (VariableLp.toL2L_injective hp hp2 huv)

theorem toL2L_ofTestFunctionₗ [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) (φ : 𝓓(Ω, ℝ)) :
    toL2L hp hp2 (ofTestFunctionₗ p μ Ω φ) = TauCeti.testFunctionLp 2 φ := by
  apply Lp.ext
  filter_upwards [coeFn_toL2L hp hp2 (ofTestFunctionₗ p μ Ω φ),
    value_ofTestFunctionₗ_ae (p := p) φ,
    TauCeti.testFunctionLp_apply_ae (mu := μ) 2 φ] with x h1 h2 h3
  rw [h1, h2, h3]

/-- **Density of $W^{1,p(\cdot)}(\Omega)$ in $L^2(\Omega)$**: when `μ.restrict Ω` is finite and
`2 ≤ pMin`, `Set.range (VariableW1p.toL2L hp hp2)` is norm-dense in `Lp ℝ 2 (μ.restrict Ω)`. -/
theorem dense_range_toL2L [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    Dense (Set.range (toL2L (E := E) hp hp2)) := by
  have hsub : Set.range (TauCeti.W1p0.valueL (mu := μ) (Omega := Ω) (p := 2)) ⊆
      closure (Set.range (toL2L (E := E) hp hp2)) := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    have hw' : w ∈ (TauCeti.w1p0Submodule μ Ω 2 : Set (TauCeti.W1p μ Ω 2)) := hw
    rw [TauCeti.coe_w1p0Submodule] at hw'
    have hcont : Continuous (TauCeti.W1p.valueL (mu := μ) (Omega := Ω) (p := 2)) :=
      TauCeti.W1p.valueL.continuous
    have hmem : TauCeti.W1p.valueL w ∈
        closure (TauCeti.W1p.valueL '' Set.range (TauCeti.W1p.ofTestFunctionₗ μ Ω 2)) :=
      mem_closure_image hcont.continuousAt hw'
    rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply]
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
    exact ⟨ofTestFunctionₗ p μ Ω φ, toL2L_ofTestFunctionₗ hp hp2 φ⟩
  have hcl : closure (Set.range (TauCeti.W1p0.valueL (mu := μ) (Omega := Ω) (p := 2))) ⊆
      closure (Set.range (toL2L (E := E) hp hp2)) :=
    closure_minimal hsub isClosed_closure
  rw [(TauCeti.W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω)).closure_eq] at hcl
  exact dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset hcl)

/-- `DenseRange` form of the embedding `VariableW1p.toL2L`. -/
theorem denseRange_toL2L [IsFiniteMeasure (μ.restrict Ω)]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) :
    DenseRange (toL2L (E := E) hp hp2) :=
  dense_range_toL2L hp hp2

end VariableW1p

end EmbeddingsAndDensity

section NonVacuityWitness

/-- Concrete non-vacuity witness: on the unit interval `Ω = (0, 1) ⊆ ℝ` with smooth nonconstant
exponent `p(x) = 2 + sin²(x) ∈ [2, 3]`, the affine coordinate function `x ↦ x` defines a nonzero
element of `VariableW1p` with weak gradient `1`. -/
theorem nontrivial_variableW1p_sin :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let p : ℝ → ℝ := fun x ↦ 2 + Real.sin x ^ 2
    Nontrivial (VariableW1p p (volume : Measure ℝ) Ω) := by
  intro Ω p
  let ν : Measure ℝ := (volume : Measure ℝ).restrict Ω
  have hfin : IsFiniteMeasure ν :=
    VariableW1p.isFiniteMeasure_restrict (μ := volume) (Ω := Ω) (Metric.isBounded_Ioo 0 1)
  have hp : IsBoundedExponent p ν 2 3 := isBoundedExponent_two_add_sin_sq ν
  have hu_mem : MemVarLp p (id : ℝ → ℝ) ν := by
    refine (memVarLp_iff_integrable_rpow hp).2 ⟨continuous_id.aestronglyMeasurable, ?_⟩
    refine (integrable_const (1 : ℝ)).mono'
      (continuous_id.norm.aemeasurable.pow hp.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hp.ae_nonneg] with x hx hpx
    rw [id_eq, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
      abs_of_pos hx.1]
    exact Real.rpow_le_one hx.1.le hx.2.le hpx
  have hg_mem : MemVarLp p (fun _ : ℝ ↦ (1 : ℝ)) ν := by
    refine (memVarLp_iff_integrable_rpow hp).2 ⟨aestronglyMeasurable_const, ?_⟩
    refine (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_const.norm.aemeasurable.pow hp.aemeasurable).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x ↦ by simp
  have hfderiv : fderiv ℝ (id : ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
    funext fun _ ↦ fderiv_fun_id
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) Ω (id : ℝ → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) := by
    rw [← hfderiv]
    refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_ (fun x _ ↦ differentiableAt_id)
    rw [hfderiv]
    exact locallyIntegrableOn_const _
  have hweak' : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) Ω (hu_mem.toVariableLp id)
      (fun x ↦ innerSL ℝ ((hg_mem.toVariableLp fun _ ↦ 1) x)) := by
    refine (hweak.congr_ae (VariableLp.coeFn_toVariableLp hu_mem).symm).congr_ae_deriv ?_
    filter_upwards [VariableLp.coeFn_toVariableLp hg_mem] with x hx
    exact ContinuousLinearMap.ext fun y ↦ by simp [hx]
  let u : VariableW1p p (volume : Measure ℝ) Ω :=
    VariableW1p.mk (hu_mem.toVariableLp id) (hg_mem.toVariableLp fun _ ↦ 1) hweak'
  refine ⟨⟨u, 0, fun h0 ↦ ?_⟩⟩
  have hg0 : VariableW1p.gradient u = 0 := by rw [h0, VariableW1p.gradient_zero]
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[ν] 0 :=
    (VariableLp.coeFn_toVariableLp hg_mem).symm.trans (VariableLp.eq_zero_iff_ae_eq_zero.1 hg0)
  have hν_ne : ν ≠ 0 := fun h ↦ by
    have h1 : ν (Set.Ioo (0 : ℝ) 1) = 0 := by rw [h]; simp
    have h2 : ν (Set.Ioo (0 : ℝ) 1) = 1 := by simp [ν, Ω, Real.volume_Ioo]
    exact one_ne_zero (h2.symm.trans h1)
  have : (ae ν).NeBot := ae_neBot.2 hν_ne
  obtain ⟨_, hx⟩ := hae.exists
  exact one_ne_zero hx

end NonVacuityWitness

end MeasureTheory
