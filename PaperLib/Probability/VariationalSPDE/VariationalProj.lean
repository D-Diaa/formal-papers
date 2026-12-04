module

public import PaperLib.Probability.VariationalSPDE.GalerkinSde
public import PaperLib.Probability.VariationalSPDE.VariationalIto

import PaperLib.Probability.VariationalSPDE.GalerkinLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Galerkin Projection, Hilbert–Schmidt, and Weak-Limit Helper Lemmas

Projection, Hilbert–Schmidt, strong-progressivity, and weak-limit passage lemmas supporting
`galerkin_infdim_weak_limit` and the infinite-dimensional Minty monotonicity step.

## Main declarations

* `ProbabilityTheory.isStronglyProgressiveOn_strongDual_of_eval`
* `ProbabilityTheory.ae_eq_zero_of_forall_setIntegral_prod_eq_zero`
* `ProbabilityTheory.galerkinProj_eq_subtypeL_comp`,
  `ProbabilityTheory.hsToColumns_apply`,
  `ProbabilityTheory.hilbertSchmidtNorm_sq_eq_tsum`,
  `ProbabilityTheory.hilbertSchmidtNorm_galerkinProj_comp_eq`,
  `ProbabilityTheory.inner_hsToColumns_galerkinProj`,
  `ProbabilityTheory.tendsto_hilbertSchmidtNorm_sq_galerkinProj`,
  `ProbabilityTheory.tendsto_integral_hilbertSchmidtNorm_sq_galerkinProj`
* `ProbabilityTheory.galerkin_weak_eq_passes_to_limit`
* `ProbabilityTheory.galerkin_identify_terminal_limit`
* `ProbabilityTheory.galerkin_exp_energy_prodAmb_of_ito`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Strong progressivity into `StrongDual ℝ V` and product-measure uniqueness -/

section WeakToStrongAndProd

/-- If `V` is separable and reflexive, any `StrongDual ℝ V`-valued process whose scalar pairings
`η · · w` are strongly progressive on `[0, T]` for every `w : V` is itself strongly progressive
on `[0, T]`. -/
theorem isStronglyProgressiveOn_strongDual_of_eval {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {η : ℝ≥0 → Ω → StrongDual ℝ V}
    (hη : ∀ w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ η t ω w)) :
    IsStronglyProgressiveOn ℱ T η := by
  let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ V) :=
    separableSpace_strongDual_of_reflexive hrefl
  let _ : MeasurableSpace (StrongDual ℝ V) := borel (StrongDual ℝ V)
  let _ : BorelSpace (StrongDual ℝ V) := ⟨rfl⟩
  let dV : ℕ → V := TopologicalSpace.denseSeq V
  have hdV : DenseRange dV := TopologicalSpace.denseRange_denseSeq V
  let dD : ℕ → StrongDual ℝ V := TopologicalSpace.denseSeq (StrongDual ℝ V)
  have hdD : DenseRange dD := TopologicalSpace.denseRange_denseSeq (StrongDual ℝ V)
  intro t ht
  let m : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  let g : Iic t × Ω → StrongDual ℝ V := fun q ↦ η q.1.1 q.2
  have hball : ∀ (φ : StrongDual ℝ V) (r : ℝ),
      MeasurableSet[m] (g ⁻¹' Metric.closedBall φ r) := by
    intro φ r
    by_cases hr : 0 ≤ r
    · have heq : g ⁻¹' Metric.closedBall φ r =
          ⋂ k : ℕ, {q : Iic t × Ω | |g q (dV k) - φ (dV k)| ≤ r * ‖dV k‖} := by
        ext q
        simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq]
        constructor
        · intro h k
          have h1 : |g q (dV k) - φ (dV k)| = ‖(g q - φ) (dV k)‖ := by
            rw [Real.norm_eq_abs, sub_apply]
          rw [h1]
          exact ((g q - φ).le_opNorm (dV k)).trans
            (mul_le_mul_of_nonneg_right h (norm_nonneg _))
        · intro h
          refine ContinuousLinearMap.opNorm_le_bound (g q - φ) hr fun v ↦ ?_
          have hcl : IsClosed {w : V | ‖(g q - φ) w‖ ≤ r * ‖w‖} :=
            isClosed_le (g q - φ).continuous.norm (continuous_const.mul continuous_norm)
          have hsub : range dV ⊆ {w : V | ‖(g q - φ) w‖ ≤ r * ‖w‖} := by
            rintro _ ⟨k, rfl⟩
            change ‖(g q - φ) (dV k)‖ ≤ r * ‖dV k‖
            rw [Real.norm_eq_abs, sub_apply]
            exact h k
          have huniv : {w : V | ‖(g q - φ) w‖ ≤ r * ‖w‖} = univ := by
            rw [← hcl.closure_eq]
            exact subset_antisymm (subset_univ _) (hdV.closure_eq ▸ closure_mono hsub)
          have hv : v ∈ {w : V | ‖(g q - φ) w‖ ≤ r * ‖w‖} := huniv.symm ▸ mem_univ v
          exact hv
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ ?_
      have hmk : Measurable[m] (fun q : Iic t × Ω ↦ |g q (dV k) - φ (dV k)|) :=
        continuous_abs.measurable.comp (((hη (dV k) t ht).measurable).sub measurable_const)
      exact hmk measurableSet_Iic
    · push Not at hr
      have hempty : Metric.closedBall φ r = ∅ := Metric.closedBall_eq_empty.mpr hr
      rw [hempty, preimage_empty]
      exact MeasurableSet.empty
  have hg_meas : @Measurable (Iic t × Ω) (StrongDual ℝ V) m (borel (StrongDual ℝ V)) g := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    let I : Set (ℕ × ℕ) := {p | Metric.closedBall (dD p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
    have hU_eq : U = ⋃ p ∈ I, Metric.closedBall (dD p.1) (1 / ((p.2 : ℝ) + 1)) := by
      ext ψ
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hψ
        obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU ψ hψ
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
        have hrad_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨m₀, hm₀⟩ := Metric.denseRange_iff.mp hdD ψ (1 / ((n : ℝ) + 1)) hrad_pos
        refine ⟨(m₀, n), ?_, ?_⟩
        · intro χ hχ
          refine hεU ?_
          rw [Metric.mem_ball]
          have h1 : dist χ (dD m₀) ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.mp hχ
          calc dist χ ψ ≤ dist χ (dD m₀) + dist (dD m₀) ψ := dist_triangle _ _ _
            _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
                add_lt_add_of_le_of_lt h1 (dist_comm (dD m₀) ψ ▸ hm₀)
            _ < ε := by linarith
        · exact Metric.mem_closedBall.mpr hm₀.le
      · rintro ⟨p, hpI, hψp⟩; exact hpI hψp
    rw [hU_eq, preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦ hball (dD p.1) _
  exact hg_meas.stronglyMeasurable

/-- If an integrable real-valued function on a finite product space integrates to `0` over every
measurable rectangle `A ×ˢ B`, then it vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_setIntegral_prod_eq_zero {α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β}
    {F : α × β → ℝ} (hF : Integrable F (μ.prod ν))
    (hrect : ∀ ⦃A : Set α⦄, MeasurableSet A → ∀ ⦃B : Set β⦄, MeasurableSet B →
      ∫ q in A ×ˢ B, F q ∂(μ.prod ν) = 0) :
    F =ᵐ[μ.prod ν] 0 := by
  let fp : α × β → ℝ := fun q ↦ max (F q) 0
  let fm : α × β → ℝ := fun q ↦ max (-F q) 0
  have hfp_int : Integrable fp (μ.prod ν) := hF.pos_part
  have hfm_int : Integrable fm (μ.prod ν) := hF.neg.pos_part
  have hfp_nn : ∀ q, 0 ≤ fp q := fun q ↦ le_max_right _ _
  have hfm_nn : ∀ q, 0 ≤ fm q := fun q ↦ le_max_right _ _
  have hfp_sub : ∀ q, fp q - fm q = F q := fun q ↦ by
    dsimp only [fp, fm]
    rcases le_total (F q) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hlin_fin : ∫⁻ q, ENNReal.ofReal (fp q) ∂(μ.prod ν) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfp_int (Eventually.of_forall hfp_nn)]
    exact ENNReal.ofReal_ne_top
  have hlin_eq : ∀ ⦃A : Set α⦄, MeasurableSet A → ∀ ⦃B : Set β⦄, MeasurableSet B →
      ∫⁻ q in A ×ˢ B, ENNReal.ofReal (fp q) ∂(μ.prod ν) =
        ∫⁻ q in A ×ˢ B, ENNReal.ofReal (fm q) ∂(μ.prod ν) := by
    intro A hA B hB
    rw [← ofReal_integral_eq_lintegral_ofReal hfp_int.integrableOn (Eventually.of_forall hfp_nn),
      ← ofReal_integral_eq_lintegral_ofReal hfm_int.integrableOn (Eventually.of_forall hfm_nn)]
    congr 1
    have hsub : (∫ q in A ×ˢ B, fp q ∂(μ.prod ν)) - (∫ q in A ×ˢ B, fm q ∂(μ.prod ν)) = 0 := by
      rw [← integral_sub hfp_int.integrableOn hfm_int.integrableOn]
      have hcon : (fun q ↦ fp q - fm q) = F := funext hfp_sub
      rw [hcon]; exact hrect hA hB
    linarith
  have hae := MeasureTheory.ae_eq_of_setLIntegral_prod_eq
    (ENNReal.measurable_ofReal.comp_aemeasurable hfp_int.aestronglyMeasurable.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable hfm_int.aestronglyMeasurable.aemeasurable)
    hlin_fin hlin_eq
  filter_upwards [hae] with q hq
  have heq : fp q = fm q := (ENNReal.ofReal_eq_ofReal_iff (hfp_nn q) (hfm_nn q)).mp hq
  rw [Pi.zero_apply, ← hfp_sub q, heq, sub_self]

end WeakToStrongAndProd

/-! ### Galerkin projection and Hilbert–Schmidt operator lemmas -/

section GalerkinProjectionHS

variable {κ U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The ambient orthogonal projection `galerkinProj ι d n : H →L[ℝ] H` factors through the
subspace inclusion `subtypeL` and `orthogonalProjectionOnto`. -/
theorem galerkinProj_eq_subtypeL_comp (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) :
    galerkinProj ι d n =
      (galerkinHilbert ι d n).subtypeL.comp (galerkinHilbert ι d n).orthogonalProjectionOnto := by
  have hdef : galerkinProj ι d n = (galerkinHilbert ι d n).starProjection := rfl
  ext x
  rw [hdef]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.starProjection_apply]

/-- Evaluation of `hsToColumns e T` at basis index `k` recovers `T (e k)` whenever `T` is
Hilbert–Schmidt. -/
theorem hsToColumns_apply (e : HilbertBasis κ ℝ U) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt)
    (k : κ) : hsToColumns e T k = T (e k) := by
  rw [← e.columnOperator_apply_self, columnOperator_hsToColumns e hT]

/-- Parseval formula for the squared Hilbert–Schmidt norm in terms of any Hilbert basis `e`. -/
theorem hilbertSchmidtNorm_sq_eq_tsum (e : HilbertBasis κ ℝ U) {T : U →L[ℝ] H}
    (hT : T.IsHilbertSchmidt) :
    T.hilbertSchmidtNorm ^ 2 = ∑' k : κ, ‖T (e k)‖ ^ 2 := by
  rw [← norm_hsToColumns e hT, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1; ext k
  rw [hsToColumns_apply e hT k, real_inner_self_eq_norm_sq]

/-- Composing a Hilbert–Schmidt operator with `galerkinProj` preserves the Hilbert–Schmidt norm
of its `orthogonalProjectionOnto` counterpart on `galerkinHilbert`. -/
theorem hilbertSchmidtNorm_galerkinProj_comp_eq (e : HilbertBasis κ ℝ U)
    (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    ((galerkinProj ι d n).comp T).hilbertSchmidtNorm =
      ((galerkinHilbert ι d n).orthogonalProjectionOnto.comp T).hilbertSchmidtNorm := by
  have h1 := hT.comp_left (galerkinProj ι d n)
  have h2 := hT.comp_left (galerkinHilbert ι d n).orthogonalProjectionOnto
  have hsq : ((galerkinProj ι d n).comp T).hilbertSchmidtNorm ^ 2 =
      ((galerkinHilbert ι d n).orthogonalProjectionOnto.comp T).hilbertSchmidtNorm ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_tsum e h1, hilbertSchmidtNorm_sq_eq_tsum e h2]
    refine tsum_congr fun k ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, galerkinProj_eq_subtypeL_comp,
      Submodule.subtypeL_apply, Submodule.norm_coe]
  nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg ((galerkinProj ι d n).comp T),
    ContinuousLinearMap.hilbertSchmidtNorm_nonneg
      ((galerkinHilbert ι d n).orthogonalProjectionOnto.comp T)]

/-- Self-adjoint idempotence of `galerkinProj` inside the `ℓ²(κ, H)` Hilbert–Schmidt inner
product. -/
theorem inner_hsToColumns_galerkinProj (e : HilbertBasis κ ℝ U)
    (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) {T₁ T₂ : U →L[ℝ] H}
    (hT₁ : T₁.IsHilbertSchmidt) (hT₂ : T₂.IsHilbertSchmidt) :
    ⟪hsToColumns e ((galerkinProj ι d n).comp T₁),
      hsToColumns e ((galerkinProj ι d n).comp T₂)⟫_ℝ =
    ⟪hsToColumns e ((galerkinProj ι d n).comp T₁), hsToColumns e T₂⟫_ℝ := by
  have h1 := hT₁.comp_left (galerkinProj ι d n)
  have h2 := hT₂.comp_left (galerkinProj ι d n)
  have hdef : galerkinProj ι d n = (galerkinHilbert ι d n).starProjection := rfl
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext k
  rw [hsToColumns_apply e h1 k, hsToColumns_apply e h2 k, hsToColumns_apply e hT₂ k]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hdef, ← Submodule.inner_starProjection_left_eq_right,
    (galerkinHilbert ι d n).starProjection_eq_self_iff.mpr
      ((galerkinHilbert ι d n).starProjection_apply_mem _)]

/-- Pointwise convergence `‖Q_n ∘ T‖_HS ^ 2 → ‖T‖_HS ^ 2` along a dense Galerkin sequence. -/
theorem tendsto_hilbertSchmidtNorm_sq_galerkinProj (e : HilbertBasis κ ℝ U)
    (ι : V →L[ℝ] H) (d : ℕ → V) (hd : DenseRange d) (hι_dense : DenseRange ι)
    {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    Tendsto (fun n ↦ ((galerkinProj ι d n).comp T).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 (T.hilbertSchmidtNorm ^ 2)) := by
  have heq : ∀ n, ((galerkinProj ι d n).comp T).hilbertSchmidtNorm ^ 2 =
      ∑' k : κ, ‖galerkinProj ι d n (T (e k))‖ ^ 2 := fun n ↦
    hilbertSchmidtNorm_sq_eq_tsum e (hT.comp_left (galerkinProj ι d n))
  simp_rw [heq, hilbertSchmidtNorm_sq_eq_tsum e hT]
  have hsum : Summable (fun k : κ ↦ ‖T (e k)‖ ^ 2) := by
    have hs := lp.summable_inner (𝕜 := ℝ) (hsToColumns e T) (hsToColumns e T)
    refine hs.congr fun k ↦ ?_
    rw [hsToColumns_apply e hT k, real_inner_self_eq_norm_sq]
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun k ↦ ((continuous_norm.pow 2).tendsto _).comp
      (tendsto_galerkinProj ι d hd hι_dense (T (e k))))
    (Eventually.of_forall fun n k ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖galerkinProj ι d n (T (e k))‖ ≤ ‖T (e k)‖ :=
    ((galerkinProj ι d n).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_galerkinProj_le_one ι d n))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Dominated convergence of the exponentially weighted `L^2(prodAmbMeasure P T; HS)` norm under
Galerkin projection `Q_n`. -/
theorem tendsto_integral_hilbertSchmidtNorm_sq_galerkinProj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H) (d : ℕ → V)
    (hd : DenseRange d) (hι_dense : DenseRange ι) (K : ℝ)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΨ_prog : IsStronglyProgressiveOn ℱ T Ψ)
    (hΨ_hs : ∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt)
    (hΨ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) T))
    (hΨ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      P) :
    Tendsto (fun n ↦ ∫ q : Set.Iic T × Ω,
        Real.exp (-K * (q.1.1 : ℝ)) *
          ((galerkinProj ι d n).comp (Ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2
        ∂(prodAmbMeasure P T))
      atTop
      (𝓝 (∫ q : Set.Iic T × Ω,
        Real.exp (-K * (q.1.1 : ℝ)) * (Ψ q.1.1 q.2).hilbertSchmidtNorm ^ 2
        ∂(prodAmbMeasure P T))) := by
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hCe_nn : 0 ≤ C_e := le_trans zero_le_one (le_max_left _ _)
  have hexp_le : ∀ r : ℝ≥0, r ≤ T → Real.exp (-K * (r : ℝ)) ≤ C_e := fun r hr ↦ by
    by_cases hK : 0 ≤ K
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r])).trans (le_max_left _ _)
    · push Not at hK
      exact (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hr])).trans (le_max_right _ _)
  have hexp_prog : IsStronglyProgressiveOn ℱ T (fun r _ ↦ Real.exp (-K * (r : ℝ))) := fun t _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
      continuous_subtype_val).measurable.comp
        (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  have hbound_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ Real.exp (-K * (r : ℝ)) * (Ψ r ω).hilbertSchmidtNorm ^ 2) := fun t ht ↦
    (hexp_prog t ht).mul (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΨ_prog hΨ_hs t ht)
  have hbound_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ |Real.exp (-K * (s.toNNReal : ℝ)) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2|)
      (Icc (0 : ℝ) T) := by
    filter_upwards [hΨ_ae] with ω hω
    refine (hω.const_mul C_e).mono' (stronglyMeasurable_eval_of_progressive hbound_prog ω).norm
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [Real.norm_of_nonneg (abs_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hexp_le s.toNNReal hsT) (sq_nonneg _)
  have hbound_int_iter : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |Real.exp (-K * (s.toNNReal : ℝ)) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2|) P := by
    have hsm := (hbound_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hΨ_int.const_mul C_e).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hΨ_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul]
    refine setIntegral_mono_on (by
        refine (hω.const_mul C_e).mono' (stronglyMeasurable_eval_of_progressive hbound_prog ω).norm
          (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _),
          abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hexp_le s.toNNReal
          (Real.toNNReal_le_iff_le_coe.mpr hs.2)) (sq_nonneg _))
      (hω.const_mul C_e) measurableSet_Icc fun s hs ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hexp_le s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)) (sq_nonneg _)
  have hbound_int : Integrable (fun q : Set.Iic T × Ω ↦
      Real.exp (-K * (q.1.1 : ℝ)) * (Ψ q.1.1 q.2).hilbertSchmidtNorm ^ 2) μa :=
    (integrable_prodAmb_of_iterated_abs hbound_prog hbound_ae hbound_int_iter).1
  refine tendsto_integral_of_dominated_convergence
    (fun q ↦ Real.exp (-K * (q.1.1 : ℝ)) * (Ψ q.1.1 q.2).hilbertSchmidtNorm ^ 2)
    (fun n ↦ ?_) hbound_int (fun n ↦ Eventually.of_forall fun q ↦ ?_)
    (Eventually.of_forall fun q ↦ ?_)
  · have hcomp_prog : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ (galerkinProj ι d n).comp (Ψ r ω)) :=
      hΨ_prog.comp_continuous
        ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := U) (F := H) (G := H)).continuous_right)
    have hprog_n : IsStronglyProgressiveOn ℱ T (fun r ω ↦
        Real.exp (-K * (r : ℝ)) * ((galerkinProj ι d n).comp (Ψ r ω)).hilbertSchmidtNorm ^ 2) :=
      fun t ht ↦ (hexp_prog t ht).mul (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hcomp_prog
        (fun s hs ω ↦ (hΨ_hs s hs ω).comp_left _) t ht)
    exact (hprog_n.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    have hle := (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d n)
      (hΨ_hs q.1.1 q.1.2 q.2)).2
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2)
      (Real.exp_nonneg _)
  · exact tendsto_const_nhds.mul
      (tendsto_hilbertSchmidtNorm_sq_galerkinProj e ι d hd hι_dense (hΨ_hs q.1.1 q.1.2 q.2))

end GalerkinProjectionHS

/-! ### Infinite-dimensional Galerkin weak limit extraction -/

section GalerkinWeakLimit

/-- 1D Fubini swap `∫_{A ∩ [0, T]} (∫_{[0, t]} g) dt = ∫_{[0, T]} vol(A ∩ [r, T]) g(r) dr`. -/
private lemma setIntegral_setIntegral_Icc_swap {T : ℝ≥0} {A : Set ℝ} (hA : MeasurableSet A)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ∫ t in A ∩ Icc (0 : ℝ) T, (∫ r in Icc (0 : ℝ) t, g r) =
      ∫ r in Icc (0 : ℝ) T, volume.real (A ∩ Icc r (T : ℝ)) * g r := by
  let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  let _ : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ A ∧ p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (measurable_fst hA).inter (measurableSet_le measurable_snd measurable_fst)
  have hf_int : Integrable (S.indicator (fun p : ℝ × ℝ ↦ g p.2)) (μT.prod μT) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.2) (μT.prod μT) :=
      integrable_const (1 : ℝ) |>.mul_prod hg |>.congr (Eventually.of_forall fun p ↦ one_mul _)
    exact hprod.indicator hS_meas
  have h1 := integral_prod (S.indicator (fun p : ℝ × ℝ ↦ g p.2)) hf_int
  have h2 := integral_prod_symm (S.indicator (fun p : ℝ × ℝ ↦ g p.2)) hf_int
  have hLHS : ∫ t, (∫ r, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r) ∂μT) ∂μT =
      ∫ t in A ∩ Icc (0 : ℝ) T, (∫ r in Icc (0 : ℝ) t, g r) := by
    have hcon : ∀ t ∈ Icc (0 : ℝ) T,
        (∫ r, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r) ∂μT) =
          A.indicator (fun t ↦ ∫ r in Icc (0 : ℝ) t, g r) t := by
      intro t ht
      by_cases htA : t ∈ A
      · rw [Set.indicator_of_mem htA]
        have hsub : (fun r ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r)) =
            (Iic t).indicator g := by
          ext r
          by_cases hrt : r ≤ t
          · have hmem : (t, r) ∈ S := ⟨htA, hrt⟩
            simp [hmem, hrt]
          · have hmem : (t, r) ∉ S := fun h ↦ hrt h.2
            simp [hmem, hrt]
        rw [hsub, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hcap : Iic t ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) t := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
        rw [hcap]
      · rw [Set.indicator_of_notMem htA]
        have h0 : (fun r ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r)) = fun _ ↦ 0 := by
          ext r; exact Set.indicator_of_notMem (fun h : (t, r) ∈ S ↦ htA h.1) _
        rw [h0, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Icc hcon, integral_indicator hA,
      Measure.restrict_restrict hA]
  have hRHS : ∫ r, (∫ t, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r) ∂μT) ∂μT =
      ∫ r in Icc (0 : ℝ) T, volume.real (A ∩ Icc r (T : ℝ)) * g r := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    have hsub : (fun t ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, r)) =
        (A ∩ Ici r).indicator (fun _ ↦ g r) := by
      ext t
      by_cases h : t ∈ A ∧ r ≤ t
      · simp [S, h, mem_inter_iff, mem_Ici]
      · simp [S, h, mem_inter_iff, mem_Ici]
    rw [hsub, integral_indicator (hA.inter measurableSet_Ici), setIntegral_const, smul_eq_mul]
    have hcap : A ∩ Ici r ∩ Icc (0 : ℝ) T = A ∩ Icc r (T : ℝ) := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, hr.1.trans h2, h3⟩⟩
    dsimp only [μT]
    rw [Measure.real, Measure.real, Measure.restrict_apply (hA.inter measurableSet_Ici), hcap]
  rw [← hLHS, ← h1, h2, hRHS]

/-- Passes to the limit in the finite-dimensional Galerkin weak evolution equation on rectangles
and extends from the dense sequence `d` to every test vector `v : V`. -/
theorem galerkin_weak_eq_passes_to_limit {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {p CB : ℝ} (hp : 1 < p)
    {d : ℕ → V} (hd : DenseRange d) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P)
    {un : ℕ → ℝ≥0 → Ω → V} {ηn : ℕ → ℝ≥0 → Ω → StrongDual ℝ V}
    {Zn : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H)} {In : ℕ → ℝ≥0 → Ω → H}
    {u : ℝ≥0 → Ω → V} {η : ℝ≥0 → Ω → StrongDual ℝ V}
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I_Z : ℝ≥0 → Ω → H}
    (hun_prog : ∀ m, IsStronglyProgressiveOn ℱ T (un m))
    (hun_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖un m s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hun_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖un m s.toNNReal ω‖ ^ p) P)
    (hηn_prog : ∀ m, IsStronglyProgressiveOn ℱ T (ηn m))
    (hηn_ae : ∀ m, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖ηn m s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hηn_int : ∀ m, Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, ‖ηn m s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIn : ∀ m, IsCylindricalHSWienerIntegral ℱ P β e T (Zn m) (In m))
    (hZn_bd : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T, (Zn m s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ CB)
    (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIZ : IsCylindricalHSWienerIntegral ℱ P β e T Z I_Z)
    (hgal : ∀ m k, k < φ m → ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪ι (un m t ω), ι (d k)⟫_ℝ = ⟪X₀ ω, ι (d k)⟫_ℝ +
        (∫ r in Icc (0 : ℝ) t, ηn m r.toNNReal ω (d k)) + ⟪In m t ω, ι (d k)⟫_ℝ)
    (hweak_u : ∀ ψ : Set.Iic T × Ω → StrongDual ℝ V,
      MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
      Tendsto (fun m ↦ ∫ q, ψ q (un m q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ψ q (u q.1.1 q.2) ∂(prodAmbMeasure P T))))
    (hweak_η : ∀ v : Set.Iic T × Ω → V,
      MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun m ↦ ∫ q, ηn m q.1.1 q.2 (v q) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, η q.1.1 q.2 (v q) ∂(prodAmbMeasure P T))))
    (hweak_I : ∀ t ≤ T, ∀ Y : Ω → H, MemLp Y 2 P →
      Tendsto (fun m ↦ ∫ ω, ⟪In m t ω, Y ω⟫_ℝ ∂P) atTop (𝓝 (∫ ω, ⟪I_Z t ω, Y ω⟫_ℝ ∂P))) :
    ∀ v : V, ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
      ⟪ι (u q.1.toNNReal q.2), ι v⟫_ℝ = ⟪X₀ q.2, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 v) + ⟪I_Z q.1.toNNReal q.2, ι v⟫_ℝ := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  let _ : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  let μprod : Measure (ℝ × Ω) := μT.prod P
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let _ : IsFiniteMeasure μa := isFiniteMeasure_prodAmbMeasure P T
  have hp_pos : 0 < p := by linarith
  let q_exp : ℝ := p / (p - 1)
  have hq_gt : 1 < q_exp := by dsimp only [q_exp]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q_exp := by linarith
  have hmem_Icc_ae : ∀ᵐ q : ℝ × Ω ∂μprod, q.1 ∈ Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  -- Helper: integrability of `q ↦ ⟪ι (w q.1.toNNReal q.2), ι v⟫_ℝ` on `μprod`
  have hu_prod_int : ∀ (w : ℝ≥0 → Ω → V), IsStronglyProgressiveOn ℱ T w →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ p) P →
      ∀ v : V, Integrable (fun q : ℝ × Ω ↦ ⟪ι (w q.1.toNNReal q.2), ι v⟫_ℝ) μprod := by
    intro w hw_p hw_ae hw_i v
    have hlp := (memLp_prog_and_amb_of_iterated_rpow hp_pos hw_p hw_ae hw_i).2
    have hint1 : Integrable (fun r : Set.Iic T × Ω ↦ ⟪ι (w r.1.1 r.2), ι v⟫_ℝ) μa := by
      have h1 : Integrable (fun r : Set.Iic T × Ω ↦ w r.1.1 r.2) μa :=
        hlp.integrable (by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal hp.le)
      exact ((innerSL ℝ (ι v)).comp ι).integrable_comp h1 |>.congr
        (Eventually.of_forall fun r ↦ by simp [real_inner_comm])
    dsimp only [μa] at hint1; rw [prodAmbMeasure_eq_map P T] at hint1
    have hsm : AEStronglyMeasurable (fun r : Set.Iic T × Ω ↦ ⟪ι (w r.1.1 r.2), ι v⟫_ℝ)
        (μprod.map (Prod.map (toIic T) id)) := hint1.aestronglyMeasurable
    have hint2 := (integrable_map_measure hsm
      ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hint1
    exact hint2.congr (hmem_Icc_ae.mono fun q hq ↦ by
      dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [toIic_val_of_mem hq])
  -- Helper: integrability of `q ↦ ∫ r in Icc 0 q.1, g r.toNNReal q.2 v` on `μprod`
  have hdrift_prod_int : ∀ (g : ℝ≥0 → Ω → StrongDual ℝ V), IsStronglyProgressiveOn ℱ T g →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ q_exp) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ q_exp) P →
      ∀ v : V, Integrable (fun q : ℝ × Ω ↦ ∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 v) μprod := by
    intro g hg_p hg_ae hg_i v
    have hgv_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ g s ω v) :=
      hg_p.comp_continuous (ContinuousLinearMap.apply ℝ ℝ v).continuous
    have hgv_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g s.toNNReal ω v|) (Icc (0 : ℝ) T) := by
      filter_upwards [hg_ae] with ω hω
      have h1 := integrableOn_of_integrableOn_rpow hq_gt
        (stronglyMeasurable_eval_of_progressive hg_p ω) hω
      exact ((h1.norm.const_mul ‖v‖).mono'
        (stronglyMeasurable_eval_of_progressive hgv_p ω).norm
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), mul_comm]
          exact (g s.toNNReal ω).le_opNorm v))
    have hgv_i : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω v|) P := by
      have hglp := (memLp_prog_and_amb_of_iterated_rpow hq_pos hg_p hg_ae hg_i).2
      have hg1 : Integrable (fun r : Set.Iic T × Ω ↦ |g r.1.1 r.2 v|) μa := by
        have h1 := hglp.integrable (by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal hq_gt.le)
        exact ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp h1).norm
      have hprod1 : Integrable (fun q : ℝ × Ω ↦ |g (toIic T q.1).1 q.2 v|) μprod := by
        dsimp only [μa] at hg1; rw [prodAmbMeasure_eq_map P T] at hg1
        exact (integrable_map_measure hg1.aestronglyMeasurable
          ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hg1
      refine hprod1.integral_prod_right.congr (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [toIic_val_of_mem hs]
    have hsm_prod : AEStronglyMeasurable
        (fun q : ℝ × Ω ↦ ∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 v) μprod := by
      have hS_le : MeasurableSet {p : (ℝ × Ω) × ℝ | p.2 ≤ p.1.1} :=
        measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
      have hker : StronglyMeasurable (fun p : (ℝ × Ω) × ℝ ↦
          if p.2 ≤ p.1.1 then
            (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal p.1.2 v) p.2
          else 0) :=
        (hgv_p.stronglyMeasurable_indicator_Icc.comp_measurable
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ite hS_le
          stronglyMeasurable_const
      refine (hker.integral_prod_right' (ν := μT)).aestronglyMeasurable.congr
        (hmem_Icc_ae.mono fun q hq ↦ ?_)
      dsimp only [μT]
      have heq_f : (fun r : ℝ ↦ if r ≤ q.1 then
            (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal q.2 v) r else 0) =
          (Iic q.1).indicator
            (fun r ↦ (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal q.2 v) r) := by
        ext r; by_cases hr : r ≤ q.1 <;> simp [hr]
      rw [heq_f, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hcap : Iic q.1 ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) q.1 := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hq.2⟩⟩
      rw [hcap]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      exact Set.indicator_of_mem (show r ∈ Icc (0 : ℝ) T from ⟨hr.1, hr.2.trans hq.2⟩) _
    have hdom : Integrable (fun q : ℝ × Ω ↦ ∫ r in Icc (0 : ℝ) T, |g r.toNNReal q.2 v|) μprod :=
      integrable_const (1 : ℝ) |>.mul_prod hgv_i |>.congr (Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' hsm_prod ?_
    filter_upwards [hmem_Icc_ae, Measure.quasiMeasurePreserving_snd.ae hgv_ae] with q hq hω
    calc ‖∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 v‖
        ≤ ∫ r in Icc (0 : ℝ) q.1, ‖g r.toNNReal q.2 v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Icc (0 : ℝ) T, |g r.toNNReal q.2 v| :=
          setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right hq.2))
  -- Helper: integrability of `q ↦ ⟪J q.1.toNNReal q.2, ι v⟫_ℝ` on `μprod`
  have hI_prod_int : ∀ (J : ℝ≥0 → Ω → H), HasContinuousSupMoment ℱ P T 2 J →
      ∀ v : V, Integrable (fun q : ℝ × Ω ↦ ⟪J q.1.toNNReal q.2, ι v⟫_ℝ) μprod := by
    intro J hJ v
    have hsm_J : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ ⟪J q.1.1 q.2, ι v⟫_ℝ) := by
      have h1 := (hJ.isStronglyProgressiveOn.comp_continuous
          (innerSL ℝ (ι v)).continuous).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
      have heq : (fun q : Set.Iic T × Ω ↦ innerSL ℝ (ι v) (J q.1.1 q.2)) =
          fun q ↦ ⟪J q.1.1 q.2, ι v⟫_ℝ := by ext q; simp [real_inner_comm]
      rwa [heq] at h1
    have hsm_prod : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ⟪J q.1.toNNReal q.2, ι v⟫_ℝ) μprod :=
      (hsm_J.comp_measurable
          ((measurable_toIic T).prodMap measurable_id)).aestronglyMeasurable.congr
        (hmem_Icc_ae.mono fun q hq ↦ by
          dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
          rw [toIic_val_of_mem hq])
    have hdom_P : Integrable (fun ω ↦
        ‖ι v‖ * sSup ((fun t : ℝ≥0 ↦ ‖J t ω‖) '' Iic T)) P :=
      (hJ.memLp_sSup_norm.integrable one_le_two).const_mul ‖ι v‖
    have hdom : Integrable (fun q : ℝ × Ω ↦
        ‖ι v‖ * sSup ((fun t : ℝ≥0 ↦ ‖J t q.2‖) '' Iic T)) μprod :=
      integrable_const (1 : ℝ) |>.mul_prod hdom_P |>.congr (Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' hsm_prod (hmem_Icc_ae.mono fun q hq ↦ ?_)
    have hqT : q.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hq.2
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_sSup_image_Iic hqT (hJ.continuousOn_path q.2))
        (norm_nonneg _))
  -- Step 1: prove the weak equation `(dt ⊗ P)`-a.e. for each `d k`
  have hdk : ∀ k : ℕ, ∀ᵐ q : ℝ × Ω ∂μprod,
      ⟪ι (u q.1.toNNReal q.2), ι (d k)⟫_ℝ = ⟪X₀ q.2, ι (d k)⟫_ℝ +
        (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 (d k)) + ⟪I_Z q.1.toNNReal q.2, ι (d k)⟫_ℝ := by
    intro k
    have hX0_prod : Integrable (fun q : ℝ × Ω ↦ ⟪X₀ q.2, ι (d k)⟫_ℝ) μprod := by
      have h1 : Integrable (fun ω ↦ ⟪X₀ ω, ι (d k)⟫_ℝ) P :=
        ((innerSL ℝ (ι (d k))).integrable_comp (hX₀_lp.integrable one_le_two)).congr
          (Eventually.of_forall fun ω ↦ by simp [real_inner_comm])
      exact (integrable_const (1 : ℝ)).mul_prod h1 |>.congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    let F : ℝ × Ω → ℝ := fun q ↦ ⟪ι (u q.1.toNNReal q.2), ι (d k)⟫_ℝ -
      (⟪X₀ q.2, ι (d k)⟫_ℝ + (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 (d k)) +
        ⟪I_Z q.1.toNNReal q.2, ι (d k)⟫_ℝ)
    have hF_int : Integrable F μprod :=
      (hu_prod_int u hu_prog hu_ae hu_int (d k)).sub
        ((hX0_prod.fun_add (hdrift_prod_int η hη_prog hη_ae hη_int (d k))).fun_add
          (hI_prod_int I_Z hIZ.hasContinuousSupMoment (d k)))
    suffices h0 : F =ᵐ[μprod] 0 by
      filter_upwards [h0] with q hq; exact sub_eq_zero.mp hq
    refine ae_eq_zero_of_forall_setIntegral_prod_eq_zero hF_int fun A hA B hB ↦ ?_
    -- Show LHS_m → LHS and RHS_m → RHS for rectangles A ×ˢ B
    let ψ_AB : Set.Iic T × Ω → StrongDual ℝ V := fun r ↦
      if (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B then (innerSL ℝ (ι (d k))).comp ι else 0
    have hψ_lp : MemLp ψ_AB (ENNReal.ofReal q_exp) μa := by
      have hS_m : MeasurableSet {r : Set.Iic T × Ω | (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B} :=
        ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
          measurable_fst hA).inter (measurable_snd hB)
      have hsm : StronglyMeasurable ψ_AB :=
        stronglyMeasurable_const.ite hS_m stronglyMeasurable_const
      refine MemLp.of_bound hsm.aestronglyMeasurable ‖(innerSL ℝ (ι (d k))).comp ι‖
        (Eventually.of_forall fun r ↦ ?_)
      dsimp only [ψ_AB]; split_ifs <;> simp [norm_nonneg]
    have hLHS_eq : ∀ (w : ℝ≥0 → Ω → V), IsStronglyProgressiveOn ℱ T w →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ p) P →
        ∫ q in A ×ˢ B, ⟪ι (w q.1.toNNReal q.2), ι (d k)⟫_ℝ ∂μprod =
          ∫ r, ψ_AB r (w r.1.1 r.2) ∂μa := by
      intro w hw_p hw_ae hw_i
      have hsm_w : StronglyMeasurable (fun r : Set.Iic T × Ω ↦ ψ_AB r (w r.1.1 r.2)) := by
        have hS_m : MeasurableSet {r : Set.Iic T × Ω | (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B} :=
          ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
            measurable_fst hA).inter (measurable_snd hB)
        have h1 : StronglyMeasurable (fun r : Set.Iic T × Ω ↦
            ((innerSL ℝ (ι (d k))).comp ι) (w r.1.1 r.2)) :=
          ((innerSL ℝ (ι (d k))).comp ι).continuous.comp_stronglyMeasurable
            (hw_p.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
        have h2 : StronglyMeasurable
            (Set.indicator {r : Set.Iic T × Ω | (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B}
              (fun r ↦ ((innerSL ℝ (ι (d k))).comp ι) (w r.1.1 r.2))) :=
          h1.indicator hS_m
        have heq : Set.indicator {r : Set.Iic T × Ω | (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B}
              (fun r ↦ ((innerSL ℝ (ι (d k))).comp ι) (w r.1.1 r.2)) =
            fun r ↦ ψ_AB r (w r.1.1 r.2) := by
          ext r; dsimp only [ψ_AB]
          by_cases hr : (r.1.1 : ℝ) ∈ A ∧ r.2 ∈ B <;> simp [hr]
        rwa [heq] at h2
      rw [integral_prodAmbMeasure hsm_w.aestronglyMeasurable,
        ← integral_indicator (hA.prod hB)]
      refine integral_congr_ae (hmem_Icc_ae.mono fun q hq ↦ ?_)
      have hval : ((toIic T q.1).1 : ℝ) = q.1 := by
        rw [toIic_val_of_mem hq, Real.coe_toNNReal _ hq.1]
      dsimp only [ψ_AB]
      by_cases hmem : q ∈ A ×ˢ B
      · have h1 : ((toIic T q.1).1 : ℝ) ∈ A ∧ q.2 ∈ B := ⟨hval.symm ▸ hmem.1, hmem.2⟩
        rw [Set.indicator_of_mem hmem]
        simp only [h1]
        rw [toIic_val_of_mem hq]
        simp [real_inner_comm]
      · have h1 : ¬(((toIic T q.1).1 : ℝ) ∈ A ∧ q.2 ∈ B) := fun h ↦ hmem ⟨hval ▸ h.1, h.2⟩
        rw [Set.indicator_of_notMem hmem]; simp [h1]
    have hlim_LHS : Tendsto
        (fun m ↦ ∫ q in A ×ˢ B, ⟪ι (un m q.1.toNNReal q.2), ι (d k)⟫_ℝ ∂μprod)
        atTop (𝓝 (∫ q in A ×ˢ B, ⟪ι (u q.1.toNNReal q.2), ι (d k)⟫_ℝ ∂μprod)) := by
      simp_rw [hLHS_eq (un _) (hun_prog _) (hun_ae _) (hun_int _), hLHS_eq u hu_prog hu_ae hu_int]
      exact hweak_u ψ_AB hψ_lp
    -- Drift term via 1D Fubini swap
    let wA : ℝ → ℝ := fun r ↦ volume.real (A ∩ Icc r (T : ℝ))
    have hwA_meas : Measurable wA := by
      have hanti : Antitone wA := fun r₁ r₂ hr ↦
        ENNReal.toReal_mono
          ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
          (measure_mono (inter_subset_inter_right A (Icc_subset_Icc_left hr)))
      exact hanti.measurable
    have hwA_bd : ∀ r : ℝ, 0 ≤ r → |wA r| ≤ (T : ℝ) := fun r hr ↦ by
      dsimp only [wA]
      rw [Measure.real, abs_of_nonneg ENNReal.toReal_nonneg]
      calc (volume (A ∩ Icc r (T : ℝ))).toReal ≤ (volume (Icc (0 : ℝ) T)).toReal :=
            ENNReal.toReal_mono measure_Icc_lt_top.ne
              (measure_mono (inter_subset_right.trans (Icc_subset_Icc_left hr)))
        _ = (T : ℝ) := by simp
    let v_AB : Set.Iic T × Ω → V := fun r ↦
      (if r.2 ∈ B then wA (r.1.1 : ℝ) else 0) • d k
    have hv_lp : MemLp v_AB (ENNReal.ofReal p) μa := by
      have hsm_c : Measurable (fun r : Set.Iic T × Ω ↦ if r.2 ∈ B then wA (r.1.1 : ℝ) else 0) :=
        (hwA_meas.comp ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
          measurable_fst)).ite (measurable_snd hB) measurable_const
      have hsm : StronglyMeasurable v_AB := hsm_c.stronglyMeasurable.smul stronglyMeasurable_const
      refine MemLp.of_bound hsm.aestronglyMeasurable ((T : ℝ) * ‖d k‖)
        (Eventually.of_forall fun r ↦ ?_)
      dsimp only [v_AB]
      rw [norm_smul, Real.norm_eq_abs]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hwA_bd _ (NNReal.coe_nonneg _)) (norm_nonneg _)
      · simp [mul_nonneg (NNReal.coe_nonneg T) (norm_nonneg (d k))]
    have hDrift_eq : ∀ (g : ℝ≥0 → Ω → StrongDual ℝ V), IsStronglyProgressiveOn ℱ T g →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ q_exp) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ q_exp) P →
        ∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 (d k)) ∂μprod =
          ∫ r, g r.1.1 r.2 (v_AB r) ∂μa := by
      intro g hg_p hg_ae hg_i
      have hint_g := hdrift_prod_int g hg_p hg_ae hg_i (d k)
      have hswap1 : ∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 (d k)) ∂μprod =
          ∫ ω in B, (∫ t in A ∩ Icc (0 : ℝ) T, ∫ r in Icc (0 : ℝ) t, g r.toNNReal ω (d k)) ∂P := by
        rw [← integral_indicator (hA.prod hB),
          integral_prod_symm _ (hint_g.indicator (hA.prod hB)), ← integral_indicator hB]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hωB : ω ∈ B
        · rw [Set.indicator_of_mem hωB, ← Measure.restrict_restrict hA, ← integral_indicator hA]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases htA : t ∈ A <;> simp [htA, hωB]
        · rw [Set.indicator_of_notMem hωB]
          have h0 : ∀ t, (A ×ˢ B).indicator
              (fun q : ℝ × Ω ↦ ∫ r in Icc (0 : ℝ) q.1, g r.toNNReal q.2 (d k)) (t, ω) = 0 :=
            fun t ↦ by simp [hωB]
          simp only [h0, integral_zero]
      rw [hswap1]
      have hswap2 : ∫ ω in B, (∫ t in A ∩ Icc (0 : ℝ) T,
            ∫ r in Icc (0 : ℝ) t, g r.toNNReal ω (d k)) ∂P =
          ∫ ω in B, (∫ r in Icc (0 : ℝ) T, wA r * g r.toNNReal ω (d k)) ∂P := by
        refine setIntegral_congr_ae hB ?_
        filter_upwards [hg_ae] with ω hω _
        have hg1 := integrableOn_of_integrableOn_rpow hq_gt
          (stronglyMeasurable_eval_of_progressive hg_p ω) hω
        have hgv : IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω (d k)) (Icc (0 : ℝ) T) :=
          (ContinuousLinearMap.apply ℝ ℝ (d k)).integrable_comp hg1
        exact setIntegral_setIntegral_Icc_swap hA hgv
      rw [hswap2]
      have hsm_gv : StronglyMeasurable (fun r : Set.Iic T × Ω ↦ g r.1.1 r.2 (v_AB r)) := by
        have hsm_c : Measurable (fun r : Set.Iic T × Ω ↦ if r.2 ∈ B then wA (r.1.1 : ℝ) else 0) :=
          (hwA_meas.comp ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
            measurable_fst)).ite (measurable_snd hB) measurable_const
        have hsm_e : StronglyMeasurable (fun r : Set.Iic T × Ω ↦ g r.1.1 r.2 (d k)) :=
          ((hg_p.comp_continuous
              (ContinuousLinearMap.apply ℝ ℝ (d k)).continuous).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))
        have hmul := hsm_c.stronglyMeasurable.mul hsm_e
        have heq : ((fun r : Set.Iic T × Ω ↦ if r.2 ∈ B then wA (r.1.1 : ℝ) else 0) *
              fun r ↦ g r.1.1 r.2 (d k)) = fun r ↦ g r.1.1 r.2 (v_AB r) := by
          ext r; dsimp only [Pi.mul_apply, v_AB]; rw [map_smul, smul_eq_mul]
        rwa [heq] at hmul
      have hint_amb : Integrable (fun r : Set.Iic T × Ω ↦ g r.1.1 r.2 (v_AB r)) μa := by
        have hglp := (memLp_prog_and_amb_of_iterated_rpow hq_pos hg_p hg_ae hg_i).2
        have h1 : Integrable (fun r : Set.Iic T × Ω ↦ ‖g r.1.1 r.2‖) μa :=
          (hglp.integrable (by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal hq_gt.le)).norm
        refine (h1.const_mul ((T : ℝ) * ‖d k‖)).mono' hsm_gv.aestronglyMeasurable
          (Eventually.of_forall fun r ↦ ?_)
        have hnb : ‖v_AB r‖ ≤ (T : ℝ) * ‖d k‖ := by
          dsimp only [v_AB]; rw [norm_smul, Real.norm_eq_abs]
          split_ifs
          · exact mul_le_mul_of_nonneg_right (hwA_bd _ (NNReal.coe_nonneg _)) (norm_nonneg _)
          · simp [mul_nonneg (NNReal.coe_nonneg T) (norm_nonneg (d k))]
        exact ((g r.1.1 r.2).le_opNorm (v_AB r)).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
      rw [integral_prodAmbMeasure hsm_gv.aestronglyMeasurable]
      have hint_pr : Integrable (fun q : ℝ × Ω ↦ g (toIic T q.1).1 q.2 (v_AB (toIic T q.1, q.2)))
          μprod := by
        dsimp only [μa] at hint_amb; rw [prodAmbMeasure_eq_map P T] at hint_amb
        exact (integrable_map_measure hsm_gv.aestronglyMeasurable
          ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hint_amb
      rw [integral_prod_symm _ hint_pr, ← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
        dsimp only [v_AB]
        simp only [hωB, ↓reduceIte, toIic_val_of_mem hr, Real.coe_toNNReal _ hr.1,
          map_smul, smul_eq_mul]
      · rw [Set.indicator_of_notMem hωB]
        have h0 : ∀ r ∈ Icc (0 : ℝ) T, g (toIic T r).1 ω (v_AB (toIic T r, ω)) = 0 := fun r _ ↦ by
          dsimp only [v_AB]; simp only [hωB, ↓reduceIte, zero_smul, map_zero]
        dsimp only [μT]
        rw [setIntegral_congr_fun measurableSet_Icc h0, integral_zero]
    have hlim_Drift : Tendsto
        (fun m ↦ ∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, ηn m r.toNNReal q.2 (d k)) ∂μprod)
        atTop (𝓝 (∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 (d k)) ∂μprod)) := by
      simp_rw [hDrift_eq (ηn _) (hηn_prog _) (hηn_ae _) (hηn_int _),
        hDrift_eq η hη_prog hη_ae hη_int]
      exact hweak_η v_AB hv_lp
    -- Stochastic integral term via fixed-time weak convergence + DCT
    let YB : Ω → H := B.indicator (fun _ ↦ ι (d k))
    have hYB_lp : MemLp YB 2 P :=
      MemLp.of_bound (stronglyMeasurable_const.indicator hB).aestronglyMeasurable ‖ι (d k)‖
        (Eventually.of_forall fun ω ↦ by
          dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h, norm_nonneg])
    have hI_rect : ∀ (J : ℝ≥0 → Ω → H), HasContinuousSupMoment ℱ P T 2 J →
        ∫ q in A ×ˢ B, ⟪J q.1.toNNReal q.2, ι (d k)⟫_ℝ ∂μprod =
          ∫ t in A ∩ Icc (0 : ℝ) T, (∫ ω, ⟪J t.toNNReal ω, YB ω⟫_ℝ ∂P) := by
      intro J hJ
      rw [setIntegral_prod _ (hI_prod_int J hJ (d k)).integrableOn, Measure.restrict_restrict hA]
      refine setIntegral_congr_fun (hA.inter measurableSet_Icc) fun t _ ↦ ?_
      rw [← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h]
    have hlim_I : Tendsto
        (fun m ↦ ∫ q in A ×ˢ B, ⟪In m q.1.toNNReal q.2, ι (d k)⟫_ℝ ∂μprod)
        atTop (𝓝 (∫ q in A ×ˢ B, ⟪I_Z q.1.toNNReal q.2, ι (d k)⟫_ℝ ∂μprod)) := by
      simp_rw [hI_rect (In _) (hIn _).hasContinuousSupMoment,
        hI_rect I_Z hIZ.hasContinuousSupMoment]
      let μA : Measure ℝ := volume.restrict (A ∩ Icc (0 : ℝ) T)
      have hμA_fin : IsFiniteMeasure μA := ⟨by
        dsimp only [μA]; rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top⟩
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ ‖ι (d k)‖ * Real.sqrt CB) (fun m ↦ ?_) (integrable_const _)
        (fun m ↦ Eventually.mono (ae_restrict_mem (hA.inter measurableSet_Icc)) fun t ht ↦ ?_)
        (Eventually.mono (ae_restrict_mem (hA.inter measurableSet_Icc)) fun t ht ↦ ?_)
      · refine (((hI_prod_int (In m) (hIn m).hasContinuousSupMoment (d k)).indicator
            (MeasurableSet.univ.prod hB)).integral_prod_left.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono inter_subset_right le_rfl)).congr
          (Eventually.of_forall fun t ↦ ?_)
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h]
      · have htT : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2.2
        have hcs : ∫ ω, ‖In m t.toNNReal ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖In m t.toNNReal ω‖ ^ 2 ∂P) := by
          have hlp := ((hIn m).hasContinuousSupMoment.memLp_eval htT).norm
          have hf1 : Integrable (fun ω ↦ ‖In m t.toNNReal ω‖) P := hlp.integrable one_le_two
          have hf2 : Integrable (fun ω ↦ ‖In m t.toNNReal ω‖ ^ 2) P := hlp.integrable_sq
          set s := ∫ ω, ‖In m t.toNNReal ω‖ ∂P with hs
          have hnn : 0 ≤ ∫ ω, (‖In m t.toNNReal ω‖ ^ 2 - 2 * s * ‖In m t.toNNReal ω‖ + s ^ 2) ∂P :=
            integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ by
              nlinarith [sq_nonneg (‖In m t.toNNReal ω‖ - s)]
          have hsub : Integrable
              (fun ω ↦ ‖In m t.toNNReal ω‖ ^ 2 - 2 * s * ‖In m t.toNNReal ω‖) P :=
            hf2.sub (hf1.const_mul (2 * s))
          rw [integral_add hsub (integrable_const _),
            integral_sub hf2 (hf1.const_mul (2 * s)), integral_const_mul, ← hs, integral_const,
            Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        have hiso : ∫ ω, ‖In m t.toNNReal ω‖ ^ 2 ∂P ≤ CB := by
          rw [(hIn m).integral_norm_sq_eq htT]
          refine (integral_mono_ae
            (((hIn m).integrable_integral_hilbertSchmidtNorm_sq).mono'
              ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e (hIn m).isStronglyProgressiveOn
                (fun s hs ω ↦ (hIn m).isHilbertSchmidt hs ω)).stronglyMeasurable_setIntegral_Icc
                  htT |>.mono (ℱ.le t.toNNReal) |>.aestronglyMeasurable)
              ((hIn m).ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ by
                rw [Real.norm_of_nonneg
                  (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
                exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
                  (Eventually.of_forall (Icc_subset_Icc_right (by
                    rw [Real.coe_toNNReal _ ht.2.1]; exact ht.2.2)))))
            (hIn m).integrable_integral_hilbertSchmidtNorm_sq
            ((hIn m).ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦
              setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall (Icc_subset_Icc_right (by
                  rw [Real.coe_toNNReal _ ht.2.1]; exact ht.2.2))))).trans (hZn_bd m)
        have hI_int : Integrable (fun ω ↦ ‖In m t.toNNReal ω‖) P :=
          ((hIn m).hasContinuousSupMoment.memLp_eval htT).norm.integrable one_le_two
        calc ‖∫ ω, ⟪In m t.toNNReal ω, YB ω⟫_ℝ ∂P‖
            ≤ ∫ ω, ‖⟪In m t.toNNReal ω, YB ω⟫_ℝ‖ ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ ω, ‖ι (d k)‖ * ‖In m t.toNNReal ω‖ ∂P := by
              refine integral_mono
                (integrable_inner_of_memLp_two ((hIn m).hasContinuousSupMoment.memLp_eval htT)
                  hYB_lp).norm
                (hI_int.const_mul ‖ι (d k)‖) fun ω ↦ ?_
              rw [Real.norm_eq_abs, mul_comm]
              refine (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h, norm_nonneg]
          _ = ‖ι (d k)‖ * ∫ ω, ‖In m t.toNNReal ω‖ ∂P := integral_const_mul _ _
          _ ≤ ‖ι (d k)‖ * Real.sqrt CB :=
              mul_le_mul_of_nonneg_left (hcs.trans (Real.sqrt_le_sqrt hiso)) (norm_nonneg _)
      · exact hweak_I t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2.2) YB hYB_lp
    -- Combine for `m ≥ k + 1` (since `k < k + 1 ≤ φ m`)
    have heq_m : ∀ᶠ m in atTop,
        (∫ q in A ×ˢ B, ⟪ι (un m q.1.toNNReal q.2), ι (d k)⟫_ℝ ∂μprod) =
          (∫ q in A ×ˢ B, ⟪X₀ q.2, ι (d k)⟫_ℝ ∂μprod) +
          (∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, ηn m r.toNNReal q.2 (d k)) ∂μprod) +
          (∫ q in A ×ˢ B, ⟪In m q.1.toNNReal q.2, ι (d k)⟫_ℝ ∂μprod) := by
      refine eventually_atTop.mpr ⟨k + 1, fun m hm ↦ ?_⟩
      have hkm : k < φ m := lt_of_lt_of_le (Nat.lt_of_succ_le hm) (hφ.id_le m)
      have hae_m : ∀ᵐ q : ℝ × Ω ∂μprod,
          ⟪ι (un m q.1.toNNReal q.2), ι (d k)⟫_ℝ = ⟪X₀ q.2, ι (d k)⟫_ℝ +
            (∫ r in Icc (0 : ℝ) q.1, ηn m r.toNNReal q.2 (d k)) +
            ⟪In m q.1.toNNReal q.2, ι (d k)⟫_ℝ := by
        filter_upwards [hmem_Icc_ae, Measure.quasiMeasurePreserving_snd.ae (hgal m k hkm)]
          with q hq hω
        have hqT : q.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hq.2
        simpa only [Real.coe_toNNReal _ hq.1] using hω q.1.toNNReal hqT
      rw [setIntegral_congr_ae (hA.prod hB) (hae_m.mono fun q hq _ ↦ hq),
        integral_add ((hX0_prod.fun_add (hdrift_prod_int (ηn m) (hηn_prog m) (hηn_ae m)
          (hηn_int m) (d k))).integrableOn)
          ((hI_prod_int (In m) (hIn m).hasContinuousSupMoment (d k)).integrableOn),
        integral_add hX0_prod.integrableOn
          (hdrift_prod_int (ηn m) (hηn_prog m) (hηn_ae m) (hηn_int m) (d k)).integrableOn]
    have hlim_eq := tendsto_nhds_unique (hlim_LHS.congr' heq_m)
      ((tendsto_const_nhds.add hlim_Drift).add hlim_I)
    have hF_split : ∫ q in A ×ˢ B, F q ∂μprod =
        (∫ q in A ×ˢ B, ⟪ι (u q.1.toNNReal q.2), ι (d k)⟫_ℝ ∂μprod) -
        ((∫ q in A ×ˢ B, ⟪X₀ q.2, ι (d k)⟫_ℝ ∂μprod) +
          (∫ q in A ×ˢ B, (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 (d k)) ∂μprod) +
          (∫ q in A ×ˢ B, ⟪I_Z q.1.toNNReal q.2, ι (d k)⟫_ℝ ∂μprod)) := by
      dsimp only [F]
      rw [integral_sub (hu_prod_int u hu_prog hu_ae hu_int (d k)).integrableOn
        ((hX0_prod.fun_add (hdrift_prod_int η hη_prog hη_ae hη_int (d k))).fun_add
          (hI_prod_int I_Z hIZ.hasContinuousSupMoment (d k))).integrableOn,
        integral_add
          ((hX0_prod.fun_add (hdrift_prod_int η hη_prog hη_ae hη_int (d k))).integrableOn)
          (hI_prod_int I_Z hIZ.hasContinuousSupMoment (d k)).integrableOn,
        integral_add hX0_prod.integrableOn
          (hdrift_prod_int η hη_prog hη_ae hη_int (d k)).integrableOn]
    linarith
  -- Step 2: extend from `d k` (`k : ℕ`) to every `v : V` by density
  intro v
  have hex : ∀ j : ℕ, ∃ m : ℕ, dist v (d m) < 1 / ((j : ℝ) + 1) := fun j ↦
    Metric.denseRange_iff.mp hd v (1 / ((j : ℝ) + 1)) (by positivity)
  choose seq hseq_dist using hex
  have hseq : Tendsto (fun j ↦ d (seq j)) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_comm]
    have hnj : ((N : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    exact lt_trans ((hseq_dist j).trans_le
      ((one_div_le_one_div (by positivity) (by positivity)).mpr hnj)) hN
  filter_upwards [ae_all_iff.mpr hdk, hmem_Icc_ae,
    Measure.quasiMeasurePreserving_snd.ae hη_ae] with q hq_all hq_mem hη_q
  have hη_int1 : IntegrableOn (fun r : ℝ ↦ η r.toNNReal q.2) (Icc (0 : ℝ) q.1) :=
    (integrableOn_of_integrableOn_rpow hq_gt
      (stronglyMeasurable_eval_of_progressive hη_prog q.2) hη_q).mono_set
      (Icc_subset_Icc_right hq_mem.2)
  have hL : Tendsto (fun j ↦ ⟪ι (u q.1.toNNReal q.2), ι (d (seq j))⟫_ℝ) atTop
      (𝓝 ⟪ι (u q.1.toNNReal q.2), ι v⟫_ℝ) :=
    (((innerSL ℝ (ι (u q.1.toNNReal q.2))).comp ι).continuous.tendsto v).comp hseq
  have hR1 : Tendsto (fun j ↦ ⟪X₀ q.2, ι (d (seq j))⟫_ℝ) atTop (𝓝 ⟪X₀ q.2, ι v⟫_ℝ) :=
    (((innerSL ℝ (X₀ q.2)).comp ι).continuous.tendsto v).comp hseq
  have hR3 : Tendsto (fun j ↦ ⟪I_Z q.1.toNNReal q.2, ι (d (seq j))⟫_ℝ) atTop
      (𝓝 ⟪I_Z q.1.toNNReal q.2, ι v⟫_ℝ) :=
    (((innerSL ℝ (I_Z q.1.toNNReal q.2)).comp ι).continuous.tendsto v).comp hseq
  have hR2 : Tendsto (fun j ↦ ∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 (d (seq j))) atTop
      (𝓝 (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 v)) := by
    have hcomp : ∀ w : V, (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 w) =
        (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2) w := fun w ↦
      (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hη_int1
    simp_rw [hcomp]
    exact ((∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2).continuous.tendsto v).comp hseq
  exact tendsto_nhds_unique (hL.congr fun j ↦ hq_all (seq j)) ((hR1.add hR2).add hR3)

/-- Identifies the `L^2(P; H)` weak limit `ξ_T` of `ι (u_n(T))` with `X(T)`. -/
theorem galerkin_identify_terminal_limit {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {p : ℝ} (hp : 1 < p)
    {d : ℕ → V} (hd : DenseRange d) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P)
    {un : ℕ → ℝ≥0 → Ω → V} {ηn : ℕ → ℝ≥0 → Ω → StrongDual ℝ V}
    {Zn : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H)} {In : ℕ → ℝ≥0 → Ω → H}
    {η : ℝ≥0 → Ω → StrongDual ℝ V} {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I_Z X : ℝ≥0 → Ω → H}
    {ξT : Lp H 2 P}
    (hηn_prog : ∀ m, IsStronglyProgressiveOn ℱ T (ηn m))
    (hηn_ae : ∀ m, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖ηn m s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hηn_int : ∀ m, Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, ‖ηn m s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIn : ∀ m, IsCylindricalHSWienerIntegral ℱ P β e T (Zn m) (In m))
    (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIZ : IsCylindricalHSWienerIntegral ℱ P β e T Z I_Z)
    (hX_sup : HasContinuousSupMoment ℱ P T 2 X)
    (hgal : ∀ m k, k < φ m → ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪ι (un m t ω), ι (d k)⟫_ℝ = ⟪X₀ ω, ι (d k)⟫_ℝ +
        (∫ r in Icc (0 : ℝ) t, ηn m r.toNNReal ω (d k)) + ⟪In m t ω, ι (d k)⟫_ℝ)
    (hweak_X : ∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I_Z t ω, ι v⟫_ℝ)
    (hweak_η : ∀ v : Set.Iic T × Ω → V,
      MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun m ↦ ∫ q, ηn m q.1.1 q.2 (v q) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, η q.1.1 q.2 (v q) ∂(prodAmbMeasure P T))))
    (hweak_I : ∀ t ≤ T, ∀ Y : Ω → H, MemLp Y 2 P →
      Tendsto (fun m ↦ ∫ ω, ⟪In m t ω, Y ω⟫_ℝ ∂P) atTop (𝓝 (∫ ω, ⟪I_Z t ω, Y ω⟫_ℝ ∂P)))
    (hweak_ξ : ∀ Y : Ω → H, MemLp Y 2 P →
      Tendsto (fun m ↦ ∫ ω, ⟪ι (un m T ω), Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪ξT ω, Y ω⟫_ℝ ∂P))) :
    Tendsto (fun m ↦ ∫ ω, ⟪ι (un m T ω), X T ω⟫_ℝ ∂P) atTop
      (𝓝 (∫ ω, ‖X T ω‖ ^ 2 ∂P)) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let _ : IsFiniteMeasure μa := isFiniteMeasure_prodAmbMeasure P T
  let q_exp : ℝ := p / (p - 1)
  have hq_gt : 1 < q_exp := by dsimp only [q_exp]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q_exp := by linarith
  have hXT_lp : MemLp (X T) 2 P := hX_sup.memLp_eval le_rfl
  have hcoord : ∀ k : ℕ, ∀ᵐ ω ∂P, ⟪ξT ω, ι (d k)⟫_ℝ = ⟪X T ω, ι (d k)⟫_ℝ := by
    intro k
    have hξk : Integrable (fun ω ↦ ⟪ξT ω, ι (d k)⟫_ℝ) P :=
      integrable_inner_of_memLp_two (Lp.memLp ξT) (memLp_const _)
    have hXk : Integrable (fun ω ↦ ⟪X T ω, ι (d k)⟫_ℝ) P :=
      integrable_inner_of_memLp_two hXT_lp (memLp_const _)
    refine ae_eq_of_forall_setIntegral_eq_real hξk hXk fun B hB ↦ ?_
    let YB : Ω → H := B.indicator (fun _ ↦ ι (d k))
    have hYB_lp : MemLp YB 2 P :=
      MemLp.of_bound (stronglyMeasurable_const.indicator hB).aestronglyMeasurable ‖ι (d k)‖
        (Eventually.of_forall fun ω ↦ by
          dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h, norm_nonneg])
    let vB : Set.Iic T × Ω → V := fun q ↦ if q.2 ∈ B then d k else 0
    have hvB_lp : MemLp vB (ENNReal.ofReal p) μa :=
      MemLp.of_bound (stronglyMeasurable_const.ite (measurable_snd hB)
        stronglyMeasurable_const).aestronglyMeasurable ‖d k‖
        (Eventually.of_forall fun q ↦ by dsimp only [vB]; split_ifs <;> simp [norm_nonneg])
    have hdrift_B : ∀ (g : ℝ≥0 → Ω → StrongDual ℝ V), IsStronglyProgressiveOn ℱ T g →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ q_exp) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ q_exp) P →
        (∫ ω in B, (∫ r in Icc (0 : ℝ) T, g r.toNNReal ω (d k)) ∂P) =
          ∫ q, g q.1.1 q.2 (vB q) ∂μa := by
      intro g hg_p hg_ae hg_i
      have hgv_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ g s ω (d k)) :=
        hg_p.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (d k)).continuous
      have hsm : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2 (vB q)) := by
        have h1 : StronglyMeasurable
            (Set.indicator {q : Set.Iic T × Ω | q.2 ∈ B} (fun q ↦ g q.1.1 q.2 (d k))) :=
          (hgv_p.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).indicator
            (measurable_snd hB)
        have heq : Set.indicator {q : Set.Iic T × Ω | q.2 ∈ B} (fun q ↦ g q.1.1 q.2 (d k)) =
            fun q ↦ g q.1.1 q.2 (vB q) := by
          ext q; dsimp only [vB]; by_cases hq : q.2 ∈ B <;> simp [hq]
        rwa [heq] at h1
      have hglp := (memLp_prog_and_amb_of_iterated_rpow hq_pos hg_p hg_ae hg_i).2
      have hint_a : Integrable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2 (vB q)) μa := by
        have h1 : Integrable (fun q : Set.Iic T × Ω ↦ ‖g q.1.1 q.2‖) μa :=
          (hglp.integrable (by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal hq_gt.le)).norm
        refine (h1.const_mul ‖d k‖).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
        dsimp only [vB]
        split_ifs
        · rw [mul_comm]; exact (g q.1.1 q.2).le_opNorm (d k)
        · simp [mul_nonneg (norm_nonneg (d k)) (norm_nonneg _)]
      rw [integral_prodAmbMeasure hsm.aestronglyMeasurable]
      have hint_pr : Integrable (fun q : ℝ × Ω ↦ g (toIic T q.1).1 q.2 (vB (toIic T q.1, q.2)))
          ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
        dsimp only [μa] at hint_a; rw [prodAmbMeasure_eq_map P T] at hint_a
        exact (integrable_map_measure hsm.aestronglyMeasurable
          ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hint_a
      rw [integral_prod_symm _ hint_pr, ← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
        dsimp only [vB]; simp only [hωB, ↓reduceIte, toIic_val_of_mem hr]
      · rw [Set.indicator_of_notMem hωB]
        have h0 : ∀ r ∈ Icc (0 : ℝ) T, g (toIic T r).1 ω (vB (toIic T r, ω)) = 0 := fun r _ ↦ by
          dsimp only [vB]; simp only [hωB, ↓reduceIte, map_zero]
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Icc h0, integral_zero]
    have hdrift_int : ∀ (g : ℝ≥0 → Ω → StrongDual ℝ V), IsStronglyProgressiveOn ℱ T g →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ q_exp) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ q_exp) P →
        Integrable (fun ω ↦ ∫ r in Icc (0 : ℝ) T, g r.toNNReal ω (d k)) P := by
      intro g hg_p hg_ae hg_i
      have hglp := (memLp_prog_and_amb_of_iterated_rpow hq_pos hg_p hg_ae hg_i).2
      have h1 : Integrable (fun q : Set.Iic T × Ω ↦ g q.1.1 q.2 (d k)) μa :=
        (ContinuousLinearMap.apply ℝ ℝ (d k)).integrable_comp
          (hglp.integrable (by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal hq_gt.le))
      dsimp only [μa] at h1; rw [prodAmbMeasure_eq_map P T] at h1
      have hpr := (integrable_map_measure h1.aestronglyMeasurable
        ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp h1
      exact hpr.integral_prod_right.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
          dsimp only [Function.comp_apply, Prod.map_apply, id_eq]; rw [toIic_val_of_mem hr])
    have hX0k : Integrable (fun ω ↦ ⟪X₀ ω, ι (d k)⟫_ℝ) P :=
      integrable_inner_of_memLp_two hX₀_lp (memLp_const _)
    have hlimL : Tendsto (fun m ↦ ∫ ω in B, ⟪ι (un m T ω), ι (d k)⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω in B, ⟪ξT ω, ι (d k)⟫_ℝ ∂P)) := by
      have hrew : ∀ (f : Ω → H), (∫ ω in B, ⟪f ω, ι (d k)⟫_ℝ ∂P) = ∫ ω, ⟪f ω, YB ω⟫_ℝ ∂P :=
        fun f ↦ by
          rw [← integral_indicator hB]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h]
      simp_rw [hrew]
      exact hweak_ξ YB hYB_lp
    have hlimD : Tendsto (fun m ↦ ∫ ω in B, (∫ r in Icc (0 : ℝ) T, ηn m r.toNNReal ω (d k)) ∂P)
        atTop (𝓝 (∫ ω in B, (∫ r in Icc (0 : ℝ) T, η r.toNNReal ω (d k)) ∂P)) := by
      simp_rw [hdrift_B (ηn _) (hηn_prog _) (hηn_ae _) (hηn_int _),
        hdrift_B η hη_prog hη_ae hη_int]
      exact hweak_η vB hvB_lp
    have hlimI : Tendsto (fun m ↦ ∫ ω in B, ⟪In m T ω, ι (d k)⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω in B, ⟪I_Z T ω, ι (d k)⟫_ℝ ∂P)) := by
      have hrew : ∀ (f : Ω → H), (∫ ω in B, ⟪f ω, ι (d k)⟫_ℝ ∂P) = ∫ ω, ⟪f ω, YB ω⟫_ℝ ∂P :=
        fun f ↦ by
          rw [← integral_indicator hB]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [YB]; by_cases h : ω ∈ B <;> simp [h]
      simp_rw [hrew]
      exact hweak_I T le_rfl YB hYB_lp
    have heq_m : ∀ᶠ m in atTop,
        (∫ ω in B, ⟪ι (un m T ω), ι (d k)⟫_ℝ ∂P) =
          (∫ ω in B, ⟪X₀ ω, ι (d k)⟫_ℝ ∂P) +
          (∫ ω in B, (∫ r in Icc (0 : ℝ) T, ηn m r.toNNReal ω (d k)) ∂P) +
          (∫ ω in B, ⟪In m T ω, ι (d k)⟫_ℝ ∂P) := by
      refine eventually_atTop.mpr ⟨k + 1, fun m hm ↦ ?_⟩
      have hkm : k < φ m := lt_of_lt_of_le (Nat.lt_of_succ_le hm) (hφ.id_le m)
      have hIm_i : Integrable (fun ω ↦ ⟪In m T ω, ι (d k)⟫_ℝ) P :=
        integrable_inner_of_memLp_two ((hIn m).hasContinuousSupMoment.memLp_eval le_rfl)
          (memLp_const _)
      have hDm_i := hdrift_int (ηn m) (hηn_prog m) (hηn_ae m) (hηn_int m)
      rw [setIntegral_congr_ae hB ((hgal m k hkm).mono fun ω hω _ ↦ hω T le_rfl),
        integral_add (hX0k.fun_add hDm_i).integrableOn hIm_i.integrableOn,
        integral_add hX0k.integrableOn hDm_i.integrableOn]
    have hX_rhs : (∫ ω in B, ⟪X T ω, ι (d k)⟫_ℝ ∂P) =
        (∫ ω in B, ⟪X₀ ω, ι (d k)⟫_ℝ ∂P) +
        (∫ ω in B, (∫ r in Icc (0 : ℝ) T, η r.toNNReal ω (d k)) ∂P) +
        (∫ ω in B, ⟪I_Z T ω, ι (d k)⟫_ℝ ∂P) := by
      have hIZ_i : Integrable (fun ω ↦ ⟪I_Z T ω, ι (d k)⟫_ℝ) P :=
        integrable_inner_of_memLp_two (hIZ.hasContinuousSupMoment.memLp_eval le_rfl) (memLp_const _)
      have hD_i := hdrift_int η hη_prog hη_ae hη_int
      rw [setIntegral_congr_ae hB ((hweak_X (d k)).mono fun ω hω _ ↦ hω T le_rfl),
        integral_add (hX0k.fun_add hD_i).integrableOn hIZ_i.integrableOn,
        integral_add hX0k.integrableOn hD_i.integrableOn]
    rw [hX_rhs]
    exact tendsto_nhds_unique (hlimL.congr' heq_m) ((tendsto_const_nhds.add hlimD).add hlimI)
  have hξ_eq_X : ∀ᵐ ω ∂P, ξT ω = X T ω := by
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    have hsub0 : ∀ z : H, ⟪ξT ω - X T ω, z⟫_ℝ = 0 := by
      intro z
      have hcl : IsClosed {y : H | ⟪ξT ω - X T ω, y⟫_ℝ = 0} :=
        isClosed_eq (innerSL ℝ (ξT ω - X T ω)).continuous continuous_const
      have hdense : DenseRange (ι ∘ d) := hι_dense.comp hd ι.continuous
      have hsub : range (ι ∘ d) ⊆ {y : H | ⟪ξT ω - X T ω, y⟫_ℝ = 0} := by
        rintro _ ⟨k, rfl⟩
        change ⟪ξT ω - X T ω, ι (d k)⟫_ℝ = 0
        rw [inner_sub_left, hω k, sub_self]
      have huniv : {y : H | ⟪ξT ω - X T ω, y⟫_ℝ = 0} = univ := by
        rw [← hcl.closure_eq]
        exact subset_antisymm (subset_univ _) (hdense.closure_eq ▸ closure_mono hsub)
      have hz : z ∈ {y : H | ⟪ξT ω - X T ω, y⟫_ℝ = 0} := huniv.symm ▸ mem_univ z
      exact hz
    have hnorm := hsub0 (ξT ω - X T ω)
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  have heq_lim : ∫ ω, ⟪ξT ω, X T ω⟫_ℝ ∂P = ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
    integral_congr_ae (hξ_eq_X.mono fun ω hω ↦ by dsimp only; rw [hω, real_inner_self_eq_norm_sq])
  rw [← heq_lim]
  exact hweak_ξ (X T) hXT_lp

/-- Rewrites the exponentially weighted expected energy identity of
`exists_variational_ito_solution`
as a `prodAmbMeasure P T` Bochner integral with `‖ι (u q.1.1 q.2)‖ ^ 2`. -/
theorem galerkin_exp_energy_prodAmb_of_ito {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {e : HilbertBasis κ ℝ U} {ι : V →L[ℝ] H} {p : ℝ} (hp : 1 < p) (K : ℝ)
    {X₀ : Ω → H} {u : ℝ≥0 → Ω → V} {η : ℝ≥0 → Ω → StrongDual ℝ V}
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hZ_prog : IsStronglyProgressiveOn ℱ T Z)
    (hZ_hs : ∀ t ≤ T, ∀ ω, (Z t ω).IsHilbertSchmidt)
    (hZ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T))
    (hZ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    (hX_sup : HasContinuousSupMoment ℱ P T 2 X)
    (hX_ae : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
      X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2))
    (hexp : Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
      ∫ r in Icc (0 : ℝ) T, Real.exp (-K * r) *
        ((∫ ω, (2 * η r.toNNReal ω (u r.toNNReal ω) +
          (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
          K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P))) :
    Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
          K * ‖ι (u q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T) ∧
      Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (u q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T) := by
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let μprod : Measure (ℝ × Ω) := (volume.restrict (Icc (0 : ℝ) T)).prod P
  obtain ⟨hp_pos, hq_gt, hq_pos, hconj⟩ := holderConj_div_sub_one hp
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hexp_le : ∀ r : ℝ≥0, r ≤ T → Real.exp (-K * (r : ℝ)) ≤ C_e := fun r hr ↦ by
    by_cases hK : 0 ≤ K
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r])).trans (le_max_left _ _)
    · push Not at hK
      exact (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hr])).trans (le_max_right _ _)
  have hexp_prog : IsStronglyProgressiveOn ℱ T (fun r _ ↦ Real.exp (-K * (r : ℝ))) := fun t _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
      continuous_subtype_val).measurable.comp
        (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  let g_X : ℝ≥0 → Ω → ℝ := fun r ω ↦ Real.exp (-K * (r : ℝ)) *
    (2 * η r ω (u r ω) + (Z r ω).hilbertSchmidtNorm ^ 2 - K * ‖X r ω‖ ^ 2)
  have hηu_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ η r ω (u r ω)) := fun t ht ↦
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.comp_stronglyMeasurable
      ((hη_prog t ht).prodMk (hu_prog t ht))
  have hgX_prog : IsStronglyProgressiveOn ℱ T g_X := fun t ht ↦
    (hexp_prog t ht).mul
      (((hηu_prog t ht).const_mul 2 |>.add
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hZ_prog hZ_hs t ht)).sub
        (((continuous_norm.pow 2).comp_stronglyMeasurable
          (hX_sup.isStronglyProgressiveOn t ht)).const_mul K))
  have hηu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |η s.toNNReal ω (u s.toNNReal ω)|)
      (Icc (0 : ℝ) T) := by
    filter_upwards [hu_ae, hη_ae] with ω huω hηω
    have hsm := (stronglyMeasurable_eval_of_progressive hηu_prog ω).norm
    refine (huω.fun_add hηω).mono' hsm (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg (η s.toNNReal ω)) hconj
    have h1 : ‖u s.toNNReal ω‖ ^ p / p ≤ ‖u s.toNNReal ω‖ ^ p :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp.le
    have h2 : ‖η s.toNNReal ω‖ ^ (p / (p - 1)) / (p / (p - 1)) ≤ ‖η s.toNNReal ω‖ ^ (p / (p - 1)) :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq_gt.le
    have h3 : |η s.toNNReal ω (u s.toNNReal ω)| ≤ ‖u s.toNNReal ω‖ * ‖η s.toNNReal ω‖ := by
      rw [mul_comm]; exact (η s.toNNReal ω).le_opNorm _
    linarith
  have hηu_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |η s.toNNReal ω (u s.toNNReal ω)|) P := by
    have hsm := (hηu_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hu_int.fun_add hη_int).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hu_ae, hη_ae, hηu_ae] with ω huω hηω hηuω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_add huω hηω]
    refine setIntegral_mono_on hηuω (huω.fun_add hηω) measurableSet_Icc fun s _ ↦ ?_
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg (η s.toNNReal ω)) hconj
    have h1 : ‖u s.toNNReal ω‖ ^ p / p ≤ ‖u s.toNNReal ω‖ ^ p :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp.le
    have h2 : ‖η s.toNNReal ω‖ ^ (p / (p - 1)) / (p / (p - 1)) ≤ ‖η s.toNNReal ω‖ ^ (p / (p - 1)) :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq_gt.le
    have h3 : |η s.toNNReal ω (u s.toNNReal ω)| ≤ ‖u s.toNNReal ω‖ * ‖η s.toNNReal ω‖ := by
      rw [mul_comm]; exact (η s.toNNReal ω).le_opNorm _
    linarith
  have hX2_ae : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := fun ω ↦
    ((continuous_norm.pow 2).comp_continuousOn ((hX_sup.continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hX2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) P := by
    have hX2_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖X r ω‖ ^ 2) := fun t ht ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable (hX_sup.isStronglyProgressiveOn t ht)
    have hsm := (hX2_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hX_sup.memLp_sSup_norm.integrable_sq.const_mul (T : ℝ)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    calc ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2
        ≤ ∫ _ in Icc (0 : ℝ) T, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 :=
          setIntegral_mono_on (hX2_ae ω) (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                (hX_sup.continuousOn_path ω)) 2
      _ = (T : ℝ) * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have hgX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g_X s.toNNReal ω|) (Icc (0 : ℝ) T) := by
    filter_upwards [hηu_ae, hZ_ae] with ω hηuω hZω
    have hdom := (((hηuω.const_mul 2).fun_add hZω).fun_add ((hX2_ae ω).const_mul |K|)).const_mul C_e
    refine hdom.mono' (stronglyMeasurable_eval_of_progressive hgX_prog ω).norm
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    dsimp only [g_X]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul (hexp_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) ?_
      (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    calc |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 -
            K * ‖X s.toNNReal ω‖ ^ 2|
        ≤ |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2| +
            |K * ‖X s.toNNReal ω‖ ^ 2| := abs_sub _ _
      _ ≤ (|2 * η s.toNNReal ω (u s.toNNReal ω)| + |(Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|) +
            |K * ‖X s.toNNReal ω‖ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = 2 * |η s.toNNReal ω (u s.toNNReal ω)| + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            |K| * ‖X s.toNNReal ω‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (Z s.toNNReal ω).hilbertSchmidtNorm),
            abs_mul, abs_of_nonneg (sq_nonneg ‖X s.toNNReal ω‖)]
  have hgX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g_X s.toNNReal ω|) P := by
    have hsm := (hgX_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((((hηu_int.const_mul 2).fun_add hZ_int).fun_add
      (hX2_int.const_mul |K|)).const_mul C_e).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hηu_ae, hZ_ae, hgX_ae] with ω hηuω hZω hgω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hηuω.const_mul 2) hZω,
      ← integral_add ((hηuω.const_mul 2).fun_add hZω) ((hX2_ae ω).const_mul |K|),
      ← integral_const_mul]
    refine setIntegral_mono_on hgω
      ((((hηuω.const_mul 2).fun_add hZω).fun_add ((hX2_ae ω).const_mul |K|)).const_mul C_e)
      measurableSet_Icc fun s hs ↦ ?_
    dsimp only [g_X]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul (hexp_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) ?_
      (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    calc |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 -
            K * ‖X s.toNNReal ω‖ ^ 2|
        ≤ |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2| +
            |K * ‖X s.toNNReal ω‖ ^ 2| := abs_sub _ _
      _ ≤ (|2 * η s.toNNReal ω (u s.toNNReal ω)| + |(Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|) +
            |K * ‖X s.toNNReal ω‖ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = 2 * |η s.toNNReal ω (u s.toNNReal ω)| + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            |K| * ‖X s.toNNReal ω‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (Z s.toNNReal ω).hilbertSchmidtNorm),
            abs_mul, abs_of_nonneg (sq_nonneg ‖X s.toNNReal ω‖)]
  obtain ⟨hgX_amb, hgX_eq⟩ := integrable_prodAmb_of_iterated_abs hgX_prog hgX_ae hgX_int
  have hX_ae_amb : ∀ᵐ q : Set.Iic T × Ω ∂μa, X q.1.1 q.2 = ι (u q.1.1 q.2) := by
    have h1 : ∀ᵐ q : ℝ × Ω ∂μprod, X (toIic T q.1).1 q.2 = ι (u (toIic T q.1).1 q.2) := by
      filter_upwards [hX_ae, Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Icc)] with q hq hqI
      rwa [toIic_val_of_mem hqI]
    have hsm_X : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ X q.1.1 q.2) :=
      hX_sup.isStronglyProgressiveOn.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hsm_u : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ ι (u q.1.1 q.2)) :=
      ι.continuous.comp_stronglyMeasurable
        (hu_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
    have hset : MeasurableSet {q : Set.Iic T × Ω | X q.1.1 q.2 = ι (u q.1.1 q.2)} := by
      have heq : {q : Set.Iic T × Ω | X q.1.1 q.2 = ι (u q.1.1 q.2)} =
          (fun q : Set.Iic T × Ω ↦ ‖X q.1.1 q.2 - ι (u q.1.1 q.2)‖) ⁻¹' {0} := by
        ext q; simp [sub_eq_zero]
      rw [heq]; exact (hsm_X.sub hsm_u).norm.measurable (measurableSet_singleton 0)
    rw [show μa = μprod.map (Prod.map (toIic T) id) from prodAmbMeasure_eq_map P T]
    exact (ae_map_iff ((measurable_toIic T).prodMap measurable_id).aemeasurable hset).mpr h1
  have hgu_amb : Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
      (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
        K * ‖ι (u q.1.1 q.2)‖ ^ 2)) μa :=
    hgX_amb.congr (hX_ae_amb.mono fun q hq ↦ by dsimp only [g_X]; rw [hq])
  have hg_iter_eq : ∫ q, g_X q.1.1 q.2 ∂μa =
      ∫ r in Icc (0 : ℝ) T, Real.exp (-K * r) *
        ((∫ ω, (2 * η r.toNNReal ω (u r.toNNReal ω) +
          (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
          K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P)) := by
    have hsm_gX := hgX_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    rw [integral_prodAmbMeasure hsm_gX.aestronglyMeasurable]
    have hpr : Integrable (fun q : ℝ × Ω ↦ g_X (toIic T q.1).1 q.2) μprod := by
      rw [prodAmbMeasure_eq_map P T] at hgX_amb
      exact (integrable_map_measure hsm_gX.aestronglyMeasurable
        ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hgX_amb
    rw [integral_prod _ hpr]
    -- Show a.e. in r ∈ Icc 0 T, the ω-integral splits
    have h1_prog : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ 2 * η r ω (u r ω) + (Z r ω).hilbertSchmidtNorm ^ 2) := fun t ht ↦
      ((hηu_prog t ht).const_mul 2).add
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hZ_prog hZ_hs t ht)
    have h1_ae : ∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ |2 * η s.toNNReal ω (u s.toNNReal ω) +
          (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|) (Icc (0 : ℝ) T) := by
      filter_upwards [hηu_ae, hZ_ae] with ω hηuω hZω
      refine ((hηuω.const_mul 2).fun_add hZω).mono'
        (stronglyMeasurable_eval_of_progressive h1_prog ω).norm
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|
          ≤ |2 * η s.toNNReal ω (u s.toNNReal ω)| + |(Z s.toNNReal ω).hilbertSchmidtNorm ^ 2| :=
            abs_add_le _ _
        _ = 2 * |η s.toNNReal ω (u s.toNNReal ω)| + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg (Z s.toNNReal ω).hilbertSchmidtNorm)]
    have h1_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|) P := by
      have hsm := (h1_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine ((hηu_int.const_mul 2).fun_add hZ_int).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hηu_ae, hZ_ae, h1_ae] with ω hηuω hZω h1ω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
        ← integral_const_mul, ← integral_add (hηuω.const_mul 2) hZω]
      refine setIntegral_mono_on h1ω ((hηuω.const_mul 2).fun_add hZω) measurableSet_Icc fun s _ ↦ ?_
      calc |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|
          ≤ |2 * η s.toNNReal ω (u s.toNNReal ω)| + |(Z s.toNNReal ω).hilbertSchmidtNorm ^ 2| :=
            abs_add_le _ _
        _ = 2 * |η s.toNNReal ω (u s.toNNReal ω)| + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg (Z s.toNNReal ω).hilbertSchmidtNorm)]
    have h1_ae_r := (integral_setIntegral_swap_abs h1_prog h1_ae h1_int).1
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h1_ae_r] with r hr hrI
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hrI.2
    have hXr_i : Integrable (fun ω ↦ ‖X r.toNNReal ω‖ ^ 2) P :=
      (hX_sup.memLp_eval hrT).norm.integrable_sq
    have hcon : (fun ω ↦ g_X (toIic T r).1 ω) = fun ω ↦ Real.exp (-K * r) *
        ((2 * η r.toNNReal ω (u r.toNNReal ω) + (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) -
          K * ‖X r.toNNReal ω‖ ^ 2) := by
      ext ω; dsimp only [g_X]; rw [toIic_val_of_mem hrI, Real.coe_toNNReal _ hrI.1]
    rw [hcon, integral_const_mul, integral_sub (hr hrI) (hXr_i.const_mul K), integral_const_mul]
  refine ⟨hgu_amb, ?_⟩
  rw [hexp, ← hg_iter_eq]
  exact integral_congr_ae (hX_ae_amb.mono fun q hq ↦ by dsimp only [g_X]; rw [hq])


end GalerkinWeakLimit

end ProbabilityTheory
