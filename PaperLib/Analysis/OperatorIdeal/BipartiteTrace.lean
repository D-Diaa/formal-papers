module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import TauCeti.Analysis.Semigroups.Group.Unitary

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Partial Trace, Tensor Products, and Unitary Conjugation Continuity

This module develops the Banach-space calculus of bipartite trace-class operators on the completed
Hilbert tensor product `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)` of arbitrary complete complex Hilbert
spaces `H₁` and `H₂` without finite-dimensionality or separability assumptions, together with
strong continuity of unitary conjugation on `TraceClassEnd H`.

## Main declarations

- `PaperLib.ContinuousLinearMap.norm_toContinuousLinearMap_le_traceClassEnd`,
  `PaperLib.ContinuousLinearMap.norm_toContinuousLinearMap_le_one_of_isDensityState`,
  `PaperLib.ContinuousLinearMap.exists_orthonormal_hasSum_traceClassRankOne`: operator-norm
  domination by the trace norm and trace-norm convergent Schmidt rank-one expansion in
  `PaperLib.OperatorIdeal.TraceClassEnd H`.
- `PaperLib.ContinuousLinearMap.unitaryConjCLM_traceClassRankOne`,
  `PaperLib.ContinuousLinearMap.continuous_unitaryConjCLM_apply`,
  `PaperLib.ContinuousLinearMap.unitaryGroupCLM`,
  `PaperLib.ContinuousLinearMap.continuous_unitaryConjCLM_stronglyContinuousGroup`,
  `PaperLib.ContinuousLinearMap.continuous_unitaryConjCLM_stronglyContinuousGroup_neg`: strong
  trace-norm continuity of unitary conjugation along strongly continuous unitary families and
  unitary `C₀`-groups.
- `PaperLib.ContinuousLinearMap.traceClassPartialTraceSnd`,
  `PaperLib.ContinuousLinearMap.traceClassCompletionComm`,
  `PaperLib.ContinuousLinearMap.traceClassPartialTraceFst`: basis-independent bounded linear
  partial traces on `PaperLib.OperatorIdeal.TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))`,
  characterized uniquely by expectation duality, contracting the trace norm, and preserving
  canonical trace, positivity, and density states.
- `PaperLib.ContinuousLinearMap.traceClassTensorProduct`,
  `PaperLib.ContinuousLinearMap.traceClassPartialTraceSnd_traceClassTensorProduct`,
  `PaperLib.ContinuousLinearMap.traceClassPartialTraceFst_traceClassTensorProduct`,
  `PaperLib.ContinuousLinearMap.isDensityState_traceClassTensorProduct`: trace-class tensor
  product bilinear map and partial-trace reduction on factorized operators.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2010), doi:10.1090/surv/120.
- R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer London (2002),
  doi:10.1007/978-1-4471-3903-4.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), doi:10.1090/memo/0016.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2003),
  doi:10.1017/cbo9780511546631.
-/

public section

open Filter Topology InnerProductSpace PaperLib.OperatorIdeal UniformSpace
open _root_.ContinuousLinearMap
open scoped ComplexOrder ENNReal NNReal InnerProductSpace TensorProduct

namespace PaperLib.ContinuousLinearMap

/-! ### Operator-norm domination and trace-norm Schmidt expansion -/

section UnitaryGroupBasic

universe w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem isPositive_of_tendsto_clm {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hF : ∀ᶠ a in l, (F a).IsPositive) (hlim : Tendsto F l (𝓝 A)) : A.IsPositive := by
  rw [isPositive_iff_complex]; intro x
  let psi : H →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpsi : ∀ y : H, psi y = ⟪y, x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
  have h_in : Tendsto (fun a ↦ ⟪F a x, x⟫_ℂ) l (𝓝 ⟪A x, x⟫_ℂ) := by
    have h1 := ((apply ℂ H x).continuous.tendsto A).comp hlim
    simpa only [Function.comp_def, apply_apply, hpsi] using (psi.continuous.tendsto (A x)).comp h1
  have h_re : Tendsto (fun a ↦ RCLike.re ⟪F a x, x⟫_ℂ) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
    (RCLike.reCLM.continuous.tendsto _).comp h_in
  have h_coe : Tendsto (fun a ↦ (RCLike.re ⟪F a x, x⟫_ℂ : ℂ)) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ : ℂ)) :=
    (Complex.ofRealCLM.continuous.tendsto _).comp h_re
  have h_eq : ∀ᶠ a in l, ⟪F a x, x⟫_ℂ = (RCLike.re ⟪F a x, x⟫_ℂ : ℂ) :=
    hF.mono fun a ha ↦ ((isPositive_iff_complex (F a)).1 ha x).1.symm
  exact ⟨tendsto_nhds_unique h_coe (h_in.congr' h_eq),
    ge_of_tendsto h_re (hF.mono fun a ha ↦ ((isPositive_iff_complex (F a)).1 ha x).2)⟩

private theorem isPositive_of_hasSum_clm {ι : Type*} {f : ι → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hf : ∀ i, (f i).IsPositive) (hsum : HasSum f A) : A.IsPositive :=
  isPositive_of_tendsto_clm (Eventually.of_forall fun F ↦ isPositive_sum F fun i _ ↦ hf i) hsum

/-- Complex-linear bounded operator extracted at time `t : ℝ` from a unitary strongly continuous
group `G : TauCeti.Semigroups.StronglyContinuousGroup H`. -/
noncomputable def unitaryGroupCLM (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (t : ℝ) : H →L[ℂ] H where
  toLinearMap :=
    { toFun := G t
      map_add' := (G t).map_add
      map_smul' := hG.map_smul t }
  cont := (G t).continuous

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.unitaryGroupCLM`. -/
theorem unitaryGroupCLM_def (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (t : ℝ) :
    unitaryGroupCLM G hG t =
      { toLinearMap :=
          { toFun := G t
            map_add' := (G t).map_add
            map_smul' := hG.map_smul t }
        cont := (G t).continuous } := (rfl)

@[simp, grind =]
theorem unitaryGroupCLM_apply (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (t : ℝ) (x : H) :
    unitaryGroupCLM G hG t x = G t x := (rfl)

/-- At `t = 0`, `unitaryGroupCLM G hG 0` is the complex identity operator. -/
@[simp]
theorem unitaryGroupCLM_zero (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) :
    unitaryGroupCLM G hG 0 = _root_.ContinuousLinearMap.id ℂ H := by
  ext x; simp

/-- Group homomorphism law for `unitaryGroupCLM`:
`unitaryGroupCLM G hG (s + t) = unitaryGroupCLM G hG s ∘L unitaryGroupCLM G hG t`. -/
theorem unitaryGroupCLM_add (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (s t : ℝ) :
    unitaryGroupCLM G hG (s + t) =
      (unitaryGroupCLM G hG s).comp (unitaryGroupCLM G hG t) := by
  ext x; simp

/-- Strong continuity of `t ↦ unitaryGroupCLM G hG t x` on `ℝ`. -/
theorem continuous_unitaryGroupCLM_apply (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (x : H) :
    Continuous fun t : ℝ ↦ unitaryGroupCLM G hG t x :=
  G.continuous_orbit x

end UnitaryGroupBasic

section SingleSpace

universe w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded-operator norm of a trace-class endomorphism is dominated by its trace norm. -/
theorem norm_toContinuousLinearMap_le_traceClassEnd (ρ : TraceClassEnd H) :
    ‖ρ.toContinuousLinearMap‖ ≤ ‖ρ‖ :=
  ρ.norm_toContinuousLinearMap_le

/-- Every density state `ρ` on `H` is a bounded contraction (`‖ρ.toContinuousLinearMap‖ ≤ 1`). -/
theorem norm_toContinuousLinearMap_le_one_of_isDensityState {ρ : TraceClassEnd H}
    (hρ : IsDensityState ρ) : ‖ρ.toContinuousLinearMap‖ ≤ 1 :=
  (norm_toContinuousLinearMap_le_traceClassEnd ρ).trans_eq hρ.norm_eq_one

private theorem nuclearENorm_toCLM_ne_top (ρ : TraceClassEnd H) :
    ρ.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ρ.mem_finiteSubmodule

/-- **Trace-norm Schmidt expansion of trace-class endomorphisms.**
Every `ρ : PaperLib.OperatorIdeal.TraceClassEnd H` admits orthonormal families `e, f : ι → H` and
positive summable singular weights `σ : ι → ℝ` with `∑' i, σ i = ‖ρ‖` such that the rank-one
series `∑' i, (σ i : ℂ) • PaperLib.OperatorIdeal.traceClassRankOne (f i) (e i)` converges to `ρ`
in trace norm. -/
theorem exists_orthonormal_hasSum_traceClassRankOne (ρ : TraceClassEnd H) :
    ∃ (ι : Type w) (e f : ι → H) (σ : ι → ℝ),
      Countable ι ∧ Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ (∀ i, 0 < σ i) ∧
      Summable σ ∧ (∑' i, σ i) = ‖ρ‖ ∧
      HasSum (fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)) ρ := by
  have hfin := nuclearENorm_toCLM_ne_top ρ
  obtain ⟨ι, e, f, σ, hcnt, he, hf, hσ_pos, hσ_null, hsum_op, hsing⟩ :=
    (ρ.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using
        NNReal.summable_coe.2 (ρ.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable.1 hfin)
  have htsum_σ : (∑' i, σ i) = ‖ρ‖ := by
    rw [← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
    simp_rw [← hsing]
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, nuclearENorm_def,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  let g : ι → TraceClassEnd H :=
    fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)
  have hg_norm (i : ι) : ‖g i‖ = σ i := by
    simp [g, norm_smul, abs_of_nonneg (hσ₀ i), hf.1 i, he.1 i]
  have hg_sum : Summable g := .of_norm (by simpa only [hg_norm] using hσ_sum)
  have h_eq : (∑' i, g i) = ρ := by
    apply TauCeti.OperatorGauge.Carrier.ext
    have hclm : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i))
        (∑' i, g i).toContinuousLinearMap := by
      simpa [g] using (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hg_sum.hasSum
    exact hclm.unique hsum_op
  exact ⟨ι, e, f, σ, hcnt, he, hf, hσ_pos, hσ_sum, htsum_σ, h_eq ▸ hg_sum.hasSum⟩

private theorem exists_hasSum_traceClassRankOne_self_of_isTraceClassPositive
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    ∃ (ι : Type w) (b : ι → H) (μ : ι → ℝ),
      (∀ i, 0 ≤ μ i) ∧ Summable μ ∧
      HasSum (fun i ↦ (μ i : ℂ) • traceClassRankOne (b i) (b i)) ρ := by
  have hpos : ρ.toContinuousLinearMap.IsPositive := isTraceClassPositive_iff.1 hρ
  set T : H →L[ℂ] H := ρ.toContinuousLinearMap
  have hfin := nuclearENorm_toCLM_ne_top ρ
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, ν, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hpos.isSymmetric
  have hTb (i : s) : T (b i) = ν i • b i := by simpa [hb] using (hev i).apply_eq_smul
  have hdiag (i : s) : ⟪b i, T (b i)⟫_ℂ = ν i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hν_nonneg (i : s) : 0 ≤ RCLike.re (ν i) := by
    rw [← hdiag i]; exact hpos.re_inner_nonneg_right (b i)
  have hν_eq (i : s) : ((RCLike.re (ν i) : ℝ) : ℂ) = ν i :=
    RCLike.conj_eq_iff_re.mp <|
      hpos.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
  have hnorm_b (i : s) : ‖T (b i)‖ = RCLike.re (ν i) := by
    have h1 : T (b i) = ((RCLike.re (ν i) : ℝ) : ℂ) • b i :=
      (hTb i).trans (congrArg (· • b i) (hν_eq i).symm)
    rw [h1, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hν_nonneg i)]
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hμ_sum : Summable fun i : s ↦ RCLike.re (ν i) := by
    have hnorm_sum : Summable fun i : s ↦ ‖T (b i)‖ :=
      (TauCeti.summable_decreasingRearrangement_iff (fun _ ↦ norm_nonneg _)
        (b.orthonormal.tendsto_norm_apply_cofinite hTc)).1 <|
        (NNReal.summable_coe.2 (T.nuclearENorm_ne_top_iff_summable.1 hfin)).congr
          fun n ↦ b.singularValue_eq_decreasingRearrangement hpair n
    exact hnorm_sum.congr fun i ↦ hnorm_b i
  let g : s → TraceClassEnd H :=
    fun i ↦ (RCLike.re (ν i) : ℂ) • traceClassRankOne (b i) (b i)
  have hg_norm (i : s) : ‖g i‖ ≤ RCLike.re (ν i) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hν_nonneg i),
      norm_traceClassRankOne, b.orthonormal.1 i, mul_one, mul_one]
  have hg_sum : Summable g := .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm hμ_sum)
  refine ⟨s, fun i ↦ b i, fun i ↦ RCLike.re (ν i), hν_nonneg, hμ_sum, ?_⟩
  have h_eq : (∑' i, g i) = ρ := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    let evx : TraceClassEnd H →L[ℂ] H :=
      (apply ℂ H x).comp (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
    have hgx : HasSum (fun i : s ↦ evx (g i)) ((∑' i, g i).toContinuousLinearMap x) := by
      simpa only [evx, comp_apply, apply_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using evx.hasSum hg_sum.hasSum
    refine (hgx.congr_fun fun i ↦ ?_).unique (T.hasSum_smul_repr_of_apply_eq_smul b ν hTb x)
    dsimp only [evx, g]
    rw [comp_apply, apply_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne, hν_eq i, smul_apply, rankOne_apply,
      b.repr_apply_apply, smul_comm]
  exact h_eq ▸ hg_sum.hasSum

/-! ### Strong trace-norm continuity of unitary conjugation -/

/-- Kraus conjugation of a rank-one trace-class operator satisfies
`U |v⟩⟨u| U† = |U v⟩⟨U u|`. -/
theorem unitaryConjCLM_traceClassRankOne (U : H →L[ℂ] H) (v u : H) :
    unitaryConjCLM U (traceClassRankOne v u) = traceClassRankOne (U v) (U u) := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext x
  simp [rankOne_apply, adjoint_inner_right]

private theorem norm_traceClassRankOne_sub_le (v₁ v₂ u₁ u₂ : H) :
    ‖traceClassRankOne v₁ u₁ - traceClassRankOne v₂ u₂‖ ≤
      ‖v₁ - v₂‖ * ‖u₁‖ + ‖v₂‖ * ‖u₁ - u₂‖ := by
  have hsplit : traceClassRankOne v₁ u₁ - traceClassRankOne v₂ u₂ =
      traceClassRankOne (v₁ - v₂) u₁ + traceClassRankOne v₂ (u₁ - u₂) := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      toContinuousLinearMap_traceClassRankOne, sub_apply, add_apply, rankOne_apply,
      inner_sub_left, sub_smul, smul_sub, sub_add_sub_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq (by simp [norm_traceClassRankOne])

private theorem continuous_traceClassRankOne :
    Continuous fun p : H × H ↦ traceClassRankOne p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro ⟨v₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖v₀‖ + ‖u₀‖ + 2
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun ⟨v, u⟩ hdist ↦ ?_⟩
  have hv_lt : ‖v - v₀‖ < min 1 (ε / M) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hdist
  have hu_lt : ‖u - u₀‖ < min 1 (ε / M) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hdist
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
    have h1 : ‖u‖ - ‖u₀‖ ≤ ‖u - u₀‖ := norm_sub_norm_le u u₀
    have h2 : ‖u - u₀‖ < 1 := hu_lt.trans_le (min_le_left _ _)
    linarith
  have hv_eps : ‖v - v₀‖ ≤ ε / M := (hv_lt.trans_le (min_le_right _ _)).le
  have hu_eps : ‖u - u₀‖ ≤ ε / M := (hu_lt.trans_le (min_le_right _ _)).le
  rw [dist_eq_norm]
  calc
    ‖traceClassRankOne v u - traceClassRankOne v₀ u₀‖
        ≤ ‖v - v₀‖ * ‖u‖ + ‖v₀‖ * ‖u - u₀‖ := norm_traceClassRankOne_sub_le v v₀ u u₀
    _ ≤ (ε / M) * (‖u₀‖ + 1) + ‖v₀‖ * (ε / M) := by gcongr
    _ = ε * ((‖v₀‖ + ‖u₀‖ + 1) / M) := by ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one hM]
        dsimp [M]; linarith
    _ = ε := mul_one ε

/-- **Strong trace-norm continuity of unitary conjugation.**
If `U : β → H →L[ℂ] H` is a family of unitary operators on `H` that is strongly continuous
(`∀ x : H, Continuous fun t ↦ U t x`), then for every trace-class operator
`ρ : PaperLib.OperatorIdeal.TraceClassEnd H`, the orbit
`t ↦ PaperLib.OperatorIdeal.unitaryConjCLM (U t) ρ` is continuous in the trace norm. -/
theorem continuous_unitaryConjCLM_apply {β : Type*} [TopologicalSpace β]
    {U : β → H →L[ℂ] H} (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H))
    (hstrong : ∀ x : H, Continuous fun t ↦ U t x) (ρ : TraceClassEnd H) :
    Continuous fun t ↦ unitaryConjCLM (U t) ρ := by
  obtain ⟨ι, e, f, σ, -, he, hf, hσ_pos, hσ_sum, -, hsum_ρ⟩ :=
    exists_orthonormal_hasSum_traceClassRankOne ρ
  let F : ι → β → TraceClassEnd H := fun i t ↦
    unitaryConjCLM (U t) ((σ i : ℂ) • traceClassRankOne (f i) (e i))
  have hF_cont (i : ι) : Continuous (F i) := by
    have h_eq : F i = fun t ↦ (σ i : ℂ) • traceClassRankOne (U t (f i)) (U t (e i)) := by
      ext t; simp [F, unitaryConjCLM_traceClassRankOne]
    rw [h_eq]
    exact (continuous_const (y := (σ i : ℂ))).smul (continuous_traceClassRankOne.comp
      ((hstrong (f i)).prodMk (hstrong (e i))))
  have hF_bound (i : ι) (t : β) : ‖F i t‖ ≤ σ i := by
    rw [norm_unitaryConjCLM_apply_of_mem_unitary (hU t), norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le, norm_traceClassRankOne,
      hf.1 i, he.1 i, mul_one, mul_one]
  have htsum_eq (t : β) : (∑' i, F i t) = unitaryConjCLM (U t) ρ :=
    ((unitaryConjCLM (U t)).hasSum hsum_ρ).tsum_eq
  simpa only [htsum_eq] using continuous_tsum hF_cont hσ_sum hF_bound

/-- The Hilbert-space adjoint of `unitaryGroupCLM G hG t` is `unitaryGroupCLM G hG (-t)`. -/
@[simp]
theorem adjoint_unitaryGroupCLM (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (t : ℝ) :
    adjoint (unitaryGroupCLM G hG t) = unitaryGroupCLM G hG (-t) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  calc
    ⟪unitaryGroupCLM G hG (-t) x, y⟫_ℂ
        = ⟪G t (G (-t) x), G t y⟫_ℂ := (hG.inner_map_map t (G (-t) x) y).symm
    _ = ⟪x, unitaryGroupCLM G hG t y⟫_ℂ := by simp

/-- Every operator `unitaryGroupCLM G hG t` belongs to `unitary (H →L[ℂ] H)`. -/
theorem unitaryGroupCLM_mem_unitary (G : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hG : G.IsUnitary) (t : ℝ) :
    unitaryGroupCLM G hG t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  constructor
  · change adjoint (unitaryGroupCLM G hG t) ∘L unitaryGroupCLM G hG t =
      _root_.ContinuousLinearMap.id ℂ H
    rw [adjoint_unitaryGroupCLM, ← unitaryGroupCLM_add, neg_add_cancel, unitaryGroupCLM_zero]
  · change unitaryGroupCLM G hG t ∘L adjoint (unitaryGroupCLM G hG t) =
      _root_.ContinuousLinearMap.id ℂ H
    rw [adjoint_unitaryGroupCLM, ← unitaryGroupCLM_add, add_neg_cancel, unitaryGroupCLM_zero]

/-- **Trace-norm continuity of unitary `C₀`-group conjugation (forward time).**
For any unitary strongly continuous group `G` on `H` and
`ρ : PaperLib.OperatorIdeal.TraceClassEnd H`,
`t ↦ PaperLib.OperatorIdeal.unitaryConjCLM (unitaryGroupCLM G hG t) ρ` is continuous in trace norm
on `ℝ`. -/
theorem continuous_unitaryConjCLM_stronglyContinuousGroup
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) (hG : G.IsUnitary)
    (ρ : TraceClassEnd H) :
    Continuous fun t : ℝ ↦ unitaryConjCLM (unitaryGroupCLM G hG t) ρ :=
  continuous_unitaryConjCLM_apply (unitaryGroupCLM_mem_unitary G hG)
    (continuous_unitaryGroupCLM_apply G hG) ρ

/-- **Trace-norm continuity of unitary `C₀`-group conjugation (reversed time).**
For any unitary strongly continuous group `G` on `H` and
`ρ : PaperLib.OperatorIdeal.TraceClassEnd H`,
`t ↦ PaperLib.OperatorIdeal.unitaryConjCLM (unitaryGroupCLM G hG (-t)) ρ` is continuous in trace
norm on `ℝ`. -/
theorem continuous_unitaryConjCLM_stronglyContinuousGroup_neg
    (G : TauCeti.Semigroups.StronglyContinuousGroup H) (hG : G.IsUnitary)
    (ρ : TraceClassEnd H) :
    Continuous fun t : ℝ ↦ unitaryConjCLM (unitaryGroupCLM G hG (-t)) ρ :=
  (continuous_unitaryConjCLM_stronglyContinuousGroup G hG ρ).comp continuous_neg

end SingleSpace

/-! ### Tensor-swap isometry on trace-class operators -/

section CompletionCommTraceClass

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem swap_conj_nuclearENorm_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) :
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm ≤ T.nuclearENorm := by
  have h1 : ‖e.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 e.toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 : ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  calc
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm
        ≤ ‖e.toLinearIsometry.toContinuousLinearMap‖ₑ * T.nuclearENorm *
            ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ₑ := nuclearENorm_comp_comp_le _ _ _
    _ ≤ 1 * T.nuclearENorm * 1 := by gcongr
    _ = T.nuclearENorm := by simp

private theorem swap_conj_nuclearENorm_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) :
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm = T.nuclearENorm := by
  refine le_antisymm (swap_conj_nuclearENorm_le e T) ?_
  have hback := swap_conj_nuclearENorm_le e.symm
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.symm.toLinearIsometry.toContinuousLinearMap)
  have hid : e.symm.toLinearIsometry.toContinuousLinearMap ∘L
      (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap) ∘L
      e.symm.symm.toLinearIsometry.toContinuousLinearMap = T := by
    ext x; simp
  rwa [hid] at hback

private theorem swap_conj_mem_traceClass {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {T : E₁ →L[ℂ] E₁}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E₁ E₁).finiteSubmodule) :
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E₂ E₂).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hT ⊢
  rwa [swap_conj_nuclearENorm_eq e T]

private noncomputable def traceClassConjEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) :
    TraceClassEnd E₁ ≃ₗᵢ[ℂ] TraceClassEnd E₂ where
  toFun ρ :=
    ⟨e.toLinearIsometry.toContinuousLinearMap ∘L ρ.toContinuousLinearMap ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap,
      swap_conj_mem_traceClass e ρ.mem_finiteSubmodule⟩
  invFun ρ :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap ∘L ρ.toContinuousLinearMap ∘L
        e.toLinearIsometry.toContinuousLinearMap,
      swap_conj_mem_traceClass e.symm ρ.mem_finiteSubmodule⟩
  map_add' ρ₁ ρ₂ := TauCeti.OperatorGauge.Carrier.ext <| by ext x; simp
  map_smul' c ρ := TauCeti.OperatorGauge.Carrier.ext <| by ext x; simp
  left_inv ρ := TauCeti.OperatorGauge.Carrier.ext <| by ext x; simp
  right_inv ρ := TauCeti.OperatorGauge.Carrier.ext <| by ext x; simp
  norm_map' ρ := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorGauge.Carrier.norm_def,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact congrArg ENNReal.toReal (swap_conj_nuclearENorm_eq e ρ.toContinuousLinearMap)

/-- Linear isometric equivalence on trace-class operators induced by swapping tensor factors via
`ContinuousLinearMap.completionCommIsometry`. -/
noncomputable def traceClassCompletionComm :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) ≃ₗᵢ[ℂ]
      TraceClassEnd (UniformSpace.Completion (H₂ ⊗[ℂ] H₁)) :=
  traceClassConjEquiv (completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂))

/-- Definitional formula for `PaperLib.ContinuousLinearMap.traceClassCompletionComm`. -/
theorem traceClassCompletionComm_def
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    (traceClassCompletionComm ρ).toContinuousLinearMap =
      (completionCommIsometry (𝕜 := ℂ)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionCommIsometry (𝕜 := ℂ)).symm.toLinearIsometry.toContinuousLinearMap := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_traceClassCompletionComm
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    (traceClassCompletionComm ρ).toContinuousLinearMap =
      (completionCommIsometry (𝕜 := ℂ)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionCommIsometry (𝕜 := ℂ)).symm.toLinearIsometry.toContinuousLinearMap := (rfl)

private theorem completionCommIsometry_symm_eq :
    (completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂)).symm =
      completionCommIsometry (𝕜 := ℂ) (H₁ := H₂) (H₂ := H₁) := by
  let e₁ := completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂)
  let e₂ := completionCommIsometry (𝕜 := ℂ) (H₁ := H₂) (H₂ := H₁)
  refine LinearIsometryEquiv.ext fun z ↦ e₁.injective ?_
  rw [e₁.apply_symm_apply]
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq continuous_id (e₁.continuous.comp e₂.continuous)
  | ih x =>
    induction x with
    | tmul u v =>
      dsimp only [e₁, e₂]
      rw [completionCommIsometry_coe_tmul, completionCommIsometry_coe_tmul]
    | add x₁ x₂ hx₁ hx₂ => rw [Completion.coe_add, map_add, map_add, ← hx₁, ← hx₂]

@[simp]
theorem traceClassCompletionComm_symm :
    (traceClassCompletionComm (H₁ := H₁) (H₂ := H₂)).symm =
      traceClassCompletionComm (H₁ := H₂) (H₂ := H₁) :=
  LinearIsometryEquiv.ext fun ρ ↦ TauCeti.OperatorGauge.Carrier.ext <| by
    have hsymm := completionCommIsometry_symm_eq (H₁ := H₂) (H₂ := H₁)
    have hsymm' := completionCommIsometry_symm_eq (H₁ := H₁) (H₂ := H₂)
    change (completionCommIsometry (𝕜 := ℂ) (H₁ := H₁)
          (H₂ := H₂)).symm.toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionCommIsometry (𝕜 := ℂ) (H₁ := H₁)
          (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap =
      (completionCommIsometry (𝕜 := ℂ) (H₁ := H₂)
          (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionCommIsometry (𝕜 := ℂ) (H₁ := H₂)
          (H₂ := H₁)).symm.toLinearIsometry.toContinuousLinearMap
    rw [hsymm, hsymm']

end CompletionCommTraceClass

/-! ### Basis-independent trace-class partial traces `Tr₂` and `Tr₁` -/

section BipartitePartialTrace

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private theorem completion_clm_ext {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : UniformSpace.Completion E →L[ℂ] UniformSpace.Completion F}
    (h : ∀ x : E, f x = g x) : f = g := by
  ext z
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih x => exact h x

private theorem traceClassTraceCLM_mulLeft_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (σ : TraceClassEnd E) (x y : E) :
    TauCeti.traceClassTraceCLM ℂ E (mulLeftCLM (rankOne ℂ x y) σ) =
      ⟪y, σ.toContinuousLinearMap x⟫_ℂ := by
  have hcomp : rankOne ℂ x y ∘L σ.toContinuousLinearMap =
      rankOne ℂ x (adjoint σ.toContinuousLinearMap y) := by
    ext z; simp [rankOne_apply, adjoint_inner_left]
  rw [TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM, hcomp,
    operatorTrace_rankOne, adjoint_inner_left]

private theorem ext_of_forall_traceClassTraceCLM_mulLeft {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {σ₁ σ₂ : TraceClassEnd E}
    (h : ∀ A : E →L[ℂ] E, TauCeti.traceClassTraceCLM ℂ E (mulLeftCLM A σ₁) =
      TauCeti.traceClassTraceCLM ℂ E (mulLeftCLM A σ₂)) : σ₁ = σ₂ := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [← traceClassTraceCLM_mulLeft_rankOne, ← traceClassTraceCLM_mulLeft_rankOne]
  exact h (rankOne ℂ x y)

private noncomputable def partialTraceSndCarrier
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) : TraceClassEnd H₁ :=
  ⟨partialTraceSnd Ψ Φ, partialTraceSnd_mem_traceClass Ψ Φ⟩

private theorem norm_partialTraceSndCarrier_le
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    ‖partialTraceSndCarrier Ψ Φ‖ ≤ ‖Ψ‖ * ‖Φ‖ := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (nuclearENorm_partialTraceSnd_le Ψ Φ)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem partialTraceSndCarrier_duality (A : H₁ →L[ℂ] H₁)
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A (partialTraceSndCarrier Ψ Φ)) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM (A.rTensor H₂).completion (traceClassRankOne Ψ Φ)) := by
  have hcomp : (A.rTensor H₂).completion ∘L rankOne ℂ Ψ Φ =
      rankOne ℂ ((A.rTensor H₂).completion Ψ) Φ := by
    ext ξ; simp [rankOne_apply]
  rw [TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM,
    partialTraceSndCarrier, operatorTrace_comp_partialTraceSnd,
    TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_traceClassRankOne, hcomp, operatorTrace_rankOne]

private theorem exists_partialTraceSnd_with_bound
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ∃ σ : TraceClassEnd H₁, ‖σ‖ ≤ ‖ρ‖ ∧ ∀ A : H₁ →L[ℂ] H₁,
      TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A σ) =
        TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
          (mulLeftCLM (A.rTensor H₂).completion ρ) := by
  obtain ⟨ι, e, f, α, -, he, hf, hα_pos, hα_sum, htsum_α, hsum_ρ⟩ :=
    exists_orthonormal_hasSum_traceClassRankOne ρ
  let g : ι → TraceClassEnd H₁ :=
    fun i ↦ (α i : ℂ) • partialTraceSndCarrier (f i) (e i)
  have hg_le (i : ι) : ‖g i‖ ≤ α i := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hα_pos i).le]
    exact (mul_le_mul_of_nonneg_left (norm_partialTraceSndCarrier_le (f i) (e i))
      (hα_pos i).le).trans_eq (by rw [hf.1 i, he.1 i, mul_one, mul_one])
  have hg_norm_sum : Summable fun i ↦ ‖g i‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_le hα_sum
  have hg_sum : Summable g := .of_norm hg_norm_sum
  refine ⟨∑' i, g i, ?_, fun A ↦ ?_⟩
  · exact (norm_tsum_le_tsum_norm hg_norm_sum).trans
      ((hg_norm_sum.tsum_le_tsum hg_le hα_sum).trans_eq htsum_α)
  · let L₁ : TraceClassEnd H₁ →L[ℂ] ℂ :=
      (TauCeti.traceClassTraceCLM ℂ H₁).comp (mulLeftCLM A)
    let L₂ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] ℂ :=
      (TauCeti.traceClassTraceCLM ℂ _).comp (mulLeftCLM (A.rTensor H₂).completion)
    have h₁ : HasSum (fun i ↦ L₁ (g i)) (L₁ (∑' i, g i)) := L₁.hasSum hg_sum.hasSum
    have h₂ : HasSum (fun i ↦ L₂ ((α i : ℂ) • traceClassRankOne (f i) (e i))) (L₂ ρ) :=
      L₂.hasSum hsum_ρ
    refine (h₁.congr_fun fun i ↦ ?_).unique h₂
    simp only [g, L₁, L₂, map_smul, comp_apply, partialTraceSndCarrier_duality]

/-- **Existence and uniqueness of the trace-class second-factor partial trace.**
For every bipartite trace-class operator `ρ` on `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`, there
exists a unique `σ : PaperLib.OperatorIdeal.TraceClassEnd H₁` satisfying `Tr(A σ) = Tr((A ⊗ 1) ρ)`
for all bounded operators `A : H₁ →L[ℂ] H₁`. -/
theorem existsUnique_traceClassPartialTraceSnd
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ∃! σ : TraceClassEnd H₁, ∀ A : H₁ →L[ℂ] H₁,
      TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A σ) =
        TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
          (mulLeftCLM (A.rTensor H₂).completion ρ) := by
  obtain ⟨σ, -, hσ⟩ := exists_partialTraceSnd_with_bound ρ
  exact ⟨σ, hσ, fun τ hτ ↦
    ext_of_forall_traceClassTraceCLM_mulLeft fun A ↦ (hτ A).trans (hσ A).symm⟩

private noncomputable def traceClassPartialTraceSndLM :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ]
      TraceClassEnd H₁ where
  toFun ρ := (existsUnique_traceClassPartialTraceSnd ρ).choose
  map_add' ρ₁ ρ₂ := by
    refine (existsUnique_traceClassPartialTraceSnd (ρ₁ + ρ₂)).unique
      (existsUnique_traceClassPartialTraceSnd (ρ₁ + ρ₂)).choose_spec.1 fun A ↦ ?_
    rw [map_add, map_add, map_add, map_add,
      (existsUnique_traceClassPartialTraceSnd ρ₁).choose_spec.1 A,
      (existsUnique_traceClassPartialTraceSnd ρ₂).choose_spec.1 A]
  map_smul' c ρ := by
    refine (existsUnique_traceClassPartialTraceSnd (c • ρ)).unique
      (existsUnique_traceClassPartialTraceSnd (c • ρ)).choose_spec.1 fun A ↦ ?_
    rw [RingHom.id_apply, map_smul, map_smul, map_smul, map_smul,
      (existsUnique_traceClassPartialTraceSnd ρ).choose_spec.1 A]

/-- **Basis-independent trace-class partial trace over the second factor `H₂`.**
The unique bounded linear contraction mapping `ρ` to `Tr_{H₂}(ρ) : TraceClassEnd H₁`
characterized by `Tr(A Tr_{H₂}(ρ)) = Tr((A ⊗ 1) ρ)` for all `A : H₁ →L[ℂ] H₁`. -/
noncomputable def traceClassPartialTraceSnd :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ]
      TraceClassEnd H₁ :=
  traceClassPartialTraceSndLM.mkContinuous 1 fun ρ ↦ by
    rw [one_mul]
    obtain ⟨σ, hnorm, hσ⟩ := exists_partialTraceSnd_with_bound ρ
    have heq : traceClassPartialTraceSndLM ρ = σ :=
      (existsUnique_traceClassPartialTraceSnd ρ).unique
        (existsUnique_traceClassPartialTraceSnd ρ).choose_spec.1 hσ
    exact (congrArg norm heq).trans_le hnorm

/-- Definitional evaluation of `PaperLib.ContinuousLinearMap.traceClassPartialTraceSnd`. -/
theorem traceClassPartialTraceSnd_def
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    traceClassPartialTraceSnd ρ = (existsUnique_traceClassPartialTraceSnd ρ).choose := (rfl)

/-- **Expectation duality for `traceClassPartialTraceSnd`.**
For every `A : H₁ →L[ℂ] H₁` and `ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))`,
`Tr_{H₁}(A Tr_{H₂}(ρ)) = Tr_{H₁ ⊗ H₂}((A ⊗ 1) ρ)`. -/
theorem traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A (traceClassPartialTraceSnd ρ)) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM (A.rTensor H₂).completion ρ) :=
  (existsUnique_traceClassPartialTraceSnd ρ).choose_spec.1 A

/-- Matrix-element identity for `traceClassPartialTraceSnd`:
`⟪y, Tr_{H₂}(ρ) x⟫_ℂ = Tr(((|x⟩⟨y|) ⊗ 1) ρ)`. -/
theorem inner_toContinuousLinearMap_traceClassPartialTraceSnd
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) (x y : H₁) :
    ⟪y, (traceClassPartialTraceSnd ρ).toContinuousLinearMap x⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM ((rankOne ℂ x y).rTensor H₂).completion ρ) := by
  rw [← traceClassTraceCLM_mulLeft_rankOne, traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd]

/-- Uniqueness characterization of `traceClassPartialTraceSnd` by expectation duality. -/
theorem eq_traceClassPartialTraceSnd_iff
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    {σ : TraceClassEnd H₁} :
    σ = traceClassPartialTraceSnd ρ ↔ ∀ A : H₁ →L[ℂ] H₁,
      TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A σ) =
        TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
          (mulLeftCLM (A.rTensor H₂).completion ρ) :=
  ⟨fun h A ↦ h ▸ traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd A ρ,
    fun h ↦ ext_of_forall_traceClassTraceCLM_mulLeft fun A ↦
      (h A).trans (traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd A ρ).symm⟩

/-- On rank-one trace-class operators `|Ψ⟩⟨Φ|`, `traceClassPartialTraceSnd` agrees with
`ContinuousLinearMap.partialTraceSnd Ψ Φ`. -/
@[simp, grind =]
theorem traceClassPartialTraceSnd_traceClassRankOne
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    (traceClassPartialTraceSnd (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      partialTraceSnd Ψ Φ := by
  have heq : partialTraceSndCarrier Ψ Φ =
      traceClassPartialTraceSnd (traceClassRankOne Ψ Φ) :=
    eq_traceClassPartialTraceSnd_iff.2 fun A ↦ partialTraceSndCarrier_duality A Ψ Φ
  exact congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap heq.symm

/-- Operator-norm bound `‖traceClassPartialTraceSnd‖ ≤ 1`. -/
theorem norm_traceClassPartialTraceSnd_le :
    ‖traceClassPartialTraceSnd (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Trace-norm contraction `‖Tr_{H₂}(ρ)‖₁ ≤ ‖ρ‖₁`. -/
theorem norm_traceClassPartialTraceSnd_apply_le
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ‖traceClassPartialTraceSnd ρ‖ ≤ ‖ρ‖ := by
  simpa only [one_mul] using
    (traceClassPartialTraceSnd (H₁ := H₁) (H₂ := H₂)).le_of_opNorm_le
      norm_traceClassPartialTraceSnd_le ρ

/-- **Total trace preservation:** `Tr_{H₁}(Tr_{H₂}(ρ)) = Tr_{H₁ ⊗ H₂}(ρ)`. -/
theorem traceClassTraceCLM_traceClassPartialTraceSnd
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (traceClassPartialTraceSnd ρ) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) ρ := by
  have hid : ((_root_.ContinuousLinearMap.id ℂ H₁).rTensor H₂).completion =
      (1 : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    completion_clm_ext fun x ↦ by rw [completion_apply_coe, rTensor_id]; rfl
  have h := traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd
    (_root_.ContinuousLinearMap.id ℂ H₁) ρ
  rw [hid, show _root_.ContinuousLinearMap.id ℂ H₁ = 1 from rfl, mulLeftCLM_one,
    mulLeftCLM_one, id_apply, id_apply] at h
  exact h

private theorem hasSum_toContinuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} {f : ι → TraceClassEnd E}
    {ρ : TraceClassEnd E} (h : HasSum f ρ) :
    HasSum (fun i ↦ (f i).toContinuousLinearMap) ρ.toContinuousLinearMap := by
  simpa using (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum h

/-- `traceClassPartialTraceSnd` preserves positivity of trace-class operators. -/
theorem isTraceClassPositive_traceClassPartialTraceSnd
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (traceClassPartialTraceSnd ρ) := by
  rw [isTraceClassPositive_iff]
  obtain ⟨ι, b, μ, hμ0, -, hsum⟩ := exists_hasSum_traceClassRankOne_self_of_isTraceClassPositive hρ
  have hhas : HasSum (fun i ↦ (μ i : ℂ) • partialTraceSnd (b i) (b i))
      (traceClassPartialTraceSnd ρ).toContinuousLinearMap := by
    refine (hasSum_toContinuousLinearMap (traceClassPartialTraceSnd.hasSum hsum)).congr_fun
      fun i ↦ ?_
    simp
  exact isPositive_of_hasSum_clm
    (fun i ↦ (isPositive_partialTraceSnd_self (b i)).smul_of_nonneg
      (RCLike.ofReal_nonneg.2 (hμ0 i)))
    hhas

/-- `traceClassPartialTraceSnd` maps bipartite density states to reduced density states on `H₁`. -/
theorem isDensityState_traceClassPartialTraceSnd
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    (hρ : IsDensityState ρ) :
    IsDensityState (traceClassPartialTraceSnd ρ) := by
  rw [isDensityState_iff] at hρ ⊢
  exact ⟨isTraceClassPositive_traceClassPartialTraceSnd hρ.1,
    (traceClassTraceCLM_traceClassPartialTraceSnd ρ).trans hρ.2⟩

/-- **Basis-independent trace-class partial trace over the first factor `H₁`.**
Defined by conjugating `ρ` with `traceClassCompletionComm` and applying
`traceClassPartialTraceSnd`. -/
noncomputable def traceClassPartialTraceFst :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ]
      TraceClassEnd H₂ :=
  traceClassPartialTraceSnd.comp
    (traceClassCompletionComm (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `PaperLib.ContinuousLinearMap.traceClassPartialTraceFst`. -/
theorem traceClassPartialTraceFst_def
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    traceClassPartialTraceFst ρ = traceClassPartialTraceSnd (traceClassCompletionComm ρ) := (rfl)

/-- **Expectation duality for `traceClassPartialTraceFst`.**
For every `B : H₂ →L[ℂ] H₂` and `ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))`,
`Tr_{H₂}(B Tr_{H₁}(ρ)) = Tr_{H₁ ⊗ H₂}((1 ⊗ B) ρ)`. -/
theorem traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceFst (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₂ (mulLeftCLM B (traceClassPartialTraceFst ρ)) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM (B.lTensor H₁).completion ρ) := by
  rw [traceClassPartialTraceFst_def, traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceSnd]
  let e := completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂)
  let S := e.toLinearIsometry.toContinuousLinearMap
  let S' := e.symm.toLinearIsometry.toContinuousLinearMap
  have hinter : (B.rTensor H₁).completion ∘L S = S ∘L (B.lTensor H₁).completion :=
    completion_clm_ext fun x ↦ by
      simp only [S, e, comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometry.coe_toContinuousLinearMap, completionCommIsometry_def, completion_apply_coe]
      exact congrArg ((↑) : (H₂ ⊗[ℂ] H₁) → UniformSpace.Completion (H₂ ⊗[ℂ] H₁))
        (DFunLike.congr_fun (rTensor_comp_commIsometry (G := H₁) B) x)
  have hS_id : S' ∘L S = _root_.ContinuousLinearMap.id ℂ _ := by ext x; simp [S, S']
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_traceClassCompletionComm]
  change ((B.rTensor H₁).completion ∘L (S ∘L ρ.toContinuousLinearMap ∘L S')).operatorTrace =
    ((B.lTensor H₁).completion ∘L ρ.toContinuousLinearMap).operatorTrace
  have hρ_lt : ρ.toContinuousLinearMap.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using ρ.mem_finiteSubmodule
  have hT : (((B.rTensor H₁).completion ∘L S) ∘L ρ.toContinuousLinearMap).nuclearENorm < ∞ := by
    simpa using (nuclearENorm_comp_comp_le ((B.rTensor H₁).completion ∘L S)
      ρ.toContinuousLinearMap (_root_.ContinuousLinearMap.id ℂ _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hρ_lt) eNorm_lt_top)
  calc
    ((B.rTensor H₁).completion ∘L (S ∘L ρ.toContinuousLinearMap ∘L S')).operatorTrace
        = ((((B.rTensor H₁).completion ∘L S) ∘L ρ.toContinuousLinearMap) ∘L S').operatorTrace := by
            simp only [comp_assoc]
    _ = (S' ∘L (((B.rTensor H₁).completion ∘L S) ∘L ρ.toContinuousLinearMap)).operatorTrace :=
          (operatorTrace_comp_comm hT S').symm
    _ = (((S' ∘L S) ∘L (B.lTensor H₁).completion) ∘L ρ.toContinuousLinearMap).operatorTrace := by
          rw [hinter]; simp only [comp_assoc]
    _ = ((B.lTensor H₁).completion ∘L ρ.toContinuousLinearMap).operatorTrace := by
          rw [hS_id, id_comp]

/-- Uniqueness characterization of `traceClassPartialTraceFst` by expectation duality. -/
theorem eq_traceClassPartialTraceFst_iff
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    {ω : TraceClassEnd H₂} :
    ω = traceClassPartialTraceFst ρ ↔ ∀ B : H₂ →L[ℂ] H₂,
      TauCeti.traceClassTraceCLM ℂ H₂ (mulLeftCLM B ω) =
        TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
          (mulLeftCLM (B.lTensor H₁).completion ρ) :=
  ⟨fun h B ↦ h ▸ traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceFst B ρ,
    fun h ↦ ext_of_forall_traceClassTraceCLM_mulLeft fun B ↦
      (h B).trans (traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceFst B ρ).symm⟩

/-- On rank-one trace-class operators `|Ψ⟩⟨Φ|`, `traceClassPartialTraceFst` agrees with
`ContinuousLinearMap.partialTraceFst Ψ Φ`. -/
@[simp, grind =]
theorem traceClassPartialTraceFst_traceClassRankOne
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    (traceClassPartialTraceFst (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      partialTraceFst Ψ Φ := by
  have hcomm_rk : traceClassCompletionComm (traceClassRankOne Ψ Φ) =
      traceClassRankOne (completionCommIsometry (𝕜 := ℂ) Ψ)
        (completionCommIsometry (𝕜 := ℂ) Φ) := by
    let e := completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂)
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp only [toContinuousLinearMap_traceClassCompletionComm,
      toContinuousLinearMap_traceClassRankOne, comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
      rankOne_apply, map_smul]
    rw [← e.inner_map_map Φ (e.symm x), e.apply_symm_apply]
  rw [traceClassPartialTraceFst_def, hcomm_rk, traceClassPartialTraceSnd_traceClassRankOne,
    partialTraceFst_def]

/-- Trace-norm contraction `‖Tr_{H₁}(ρ)‖₁ ≤ ‖ρ‖₁`. -/
theorem norm_traceClassPartialTraceFst_apply_le
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ‖traceClassPartialTraceFst ρ‖ ≤ ‖ρ‖ := by
  rw [traceClassPartialTraceFst_def]
  exact (norm_traceClassPartialTraceSnd_apply_le _).trans_eq (traceClassCompletionComm.norm_map ρ)

/-- Operator-norm bound `‖traceClassPartialTraceFst‖ ≤ 1`. -/
theorem norm_traceClassPartialTraceFst_le :
    ‖traceClassPartialTraceFst (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun ρ ↦ by
    simpa only [one_mul] using norm_traceClassPartialTraceFst_apply_le ρ

/-- **Total trace preservation:** `Tr_{H₂}(Tr_{H₁}(ρ)) = Tr_{H₁ ⊗ H₂}(ρ)`. -/
theorem traceClassTraceCLM_traceClassPartialTraceFst
    (ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₂ (traceClassPartialTraceFst ρ) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) ρ := by
  have hid : ((_root_.ContinuousLinearMap.id ℂ H₂).lTensor H₁).completion =
      (1 : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    completion_clm_ext fun x ↦ by rw [completion_apply_coe, lTensor_id]; rfl
  have h := traceClassTraceCLM_mulLeftCLM_traceClassPartialTraceFst
    (_root_.ContinuousLinearMap.id ℂ H₂) ρ
  rw [hid, show _root_.ContinuousLinearMap.id ℂ H₂ = 1 from rfl, mulLeftCLM_one,
    mulLeftCLM_one, id_apply, id_apply] at h
  exact h

/-- `traceClassPartialTraceFst` preserves positivity of trace-class operators. -/
theorem isTraceClassPositive_traceClassPartialTraceFst
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (traceClassPartialTraceFst ρ) := by
  rw [traceClassPartialTraceFst_def]
  refine isTraceClassPositive_traceClassPartialTraceSnd ?_
  rw [isTraceClassPositive_iff] at hρ ⊢
  rw [isPositive_iff_complex]
  intro x
  let e := completionCommIsometry (𝕜 := ℂ) (H₁ := H₁) (H₂ := H₂)
  have hinner : ⟪(traceClassCompletionComm ρ).toContinuousLinearMap x, x⟫_ℂ =
      ⟪ρ.toContinuousLinearMap (e.symm x), e.symm x⟫_ℂ :=
    calc ⟪(traceClassCompletionComm ρ).toContinuousLinearMap x, x⟫_ℂ
        = ⟪e (ρ.toContinuousLinearMap (e.symm x)), e (e.symm x)⟫_ℂ := by
            rw [toContinuousLinearMap_traceClassCompletionComm, e.apply_symm_apply]
            rfl
      _ = ⟪ρ.toContinuousLinearMap (e.symm x), e.symm x⟫_ℂ :=
            e.inner_map_map (ρ.toContinuousLinearMap (e.symm x)) (e.symm x)
  rw [hinner]
  exact (isPositive_iff_complex ρ.toContinuousLinearMap).1 hρ (e.symm x)

/-- `traceClassPartialTraceFst` maps bipartite density states to reduced density states on `H₂`. -/
theorem isDensityState_traceClassPartialTraceFst
    {ρ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))}
    (hρ : IsDensityState ρ) :
    IsDensityState (traceClassPartialTraceFst ρ) := by
  rw [isDensityState_iff] at hρ ⊢
  exact ⟨isTraceClassPositive_traceClassPartialTraceFst hρ.1,
    (traceClassTraceCLM_traceClassPartialTraceFst ρ).trans hρ.2⟩

/-! ### Trace-class tensor product and non-vacuity witnesses -/

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private noncomputable def mapLCompletionRightCLM (A : H₁ →L[ℂ] H₁) :
    (H₂ →L[ℂ] H₂) →L[ℂ]
      (UniformSpace.Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.mkContinuous
    { toFun B := (TensorProduct.mapL A B).completion
      map_add' B₁ B₂ := completion_clm_ext fun x ↦ by
        rw [add_apply, completion_apply_coe, completion_apply_coe, completion_apply_coe,
          TensorProduct.mapL_add_right, add_apply, Completion.coe_add]
      map_smul' c B := completion_clm_ext fun x ↦ by
        rw [RingHom.id_apply, smul_apply, completion_apply_coe, completion_apply_coe,
          TensorProduct.mapL_smul_right, smul_apply, Completion.coe_smul] }
    ‖A‖ fun B ↦ (norm_completion _).trans_le (TensorProduct.norm_mapL_le A B)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
@[simp]
private theorem mapLCompletionRightCLM_apply (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    mapLCompletionRightCLM A B = (TensorProduct.mapL A B).completion := (rfl)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private noncomputable def mapLCompletionLeftCLM (B : H₂ →L[ℂ] H₂) :
    (H₁ →L[ℂ] H₁) →L[ℂ]
      (UniformSpace.Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.mkContinuous
    { toFun A := (TensorProduct.mapL A B).completion
      map_add' A₁ A₂ := completion_clm_ext fun x ↦ by
        rw [add_apply, completion_apply_coe, completion_apply_coe, completion_apply_coe,
          TensorProduct.mapL_add_left, add_apply, Completion.coe_add]
      map_smul' c A := completion_clm_ext fun x ↦ by
        rw [RingHom.id_apply, smul_apply, completion_apply_coe, completion_apply_coe,
          TensorProduct.mapL_smul_left, smul_apply, Completion.coe_smul] }
    ‖B‖ fun A ↦
      (norm_completion _).trans_le ((TensorProduct.norm_mapL_le A B).trans_eq (mul_comm _ _))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
@[simp]
private theorem mapLCompletionLeftCLM_apply (B : H₂ →L[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    mapLCompletionLeftCLM B A = (TensorProduct.mapL A B).completion := (rfl)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem mapL_rankOne_completion (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    (TensorProduct.mapL (rankOne ℂ u₁ u₂) (rankOne ℂ v₁ v₂)).completion =
      rankOne ℂ ((u₁ ⊗ₜ[ℂ] v₁ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        ((u₂ ⊗ₜ[ℂ] v₂ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := by
  refine completion_clm_ext fun x ↦ ?_
  rw [completion_apply_coe]
  induction x with
  | tmul a b =>
    rw [TensorProduct.mapL_tmul, rankOne_apply, rankOne_apply, rankOne_apply,
      Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.smul_tmul,
      smul_smul, TensorProduct.tmul_smul, Completion.coe_smul]
  | add x₁ x₂ hx₁ hx₂ => simp only [Completion.coe_add, map_add, hx₁, hx₂]

private theorem exists_traceClass_mapL_completion (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    ∃ Ξ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)),
      Ξ.toContinuousLinearMap =
        (TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion ∧
      ‖Ξ‖ ≤ ‖σ‖ * ‖ω‖ := by
  have hstep1 (u₁ u₂ : H₁) :
      ∃ Ξ₁ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)),
        Ξ₁.toContinuousLinearMap =
          (TensorProduct.mapL (rankOne ℂ u₁ u₂) ω.toContinuousLinearMap).completion ∧
        ‖Ξ₁‖ ≤ ‖u₁‖ * ‖u₂‖ * ‖ω‖ := by
    obtain ⟨ι₂, e₂, f₂, β, -, he₂, hf₂, hβ_pos, hβ_sum, htsum_β, hsum_ω⟩ :=
      exists_orthonormal_hasSum_traceClassRankOne ω
    let g₂ : ι₂ → TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := fun j ↦
      (β j : ℂ) • traceClassRankOne
        ((u₁ ⊗ₜ[ℂ] f₂ j : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        ((u₂ ⊗ₜ[ℂ] e₂ j : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
    have hg₂_le (j : ι₂) : ‖g₂ j‖ ≤ ‖u₁‖ * ‖u₂‖ * β j := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hβ_pos j).le,
        norm_traceClassRankOne, Completion.norm_coe, Completion.norm_coe,
        TensorProduct.norm_tmul, TensorProduct.norm_tmul, hf₂.1 j, he₂.1 j]
      linarith
    have hg₂_norm_sum : Summable fun j ↦ ‖g₂ j‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₂_le (hβ_sum.mul_left _)
    have hg₂_sum : Summable g₂ := .of_norm hg₂_norm_sum
    refine ⟨∑' j, g₂ j, ?_, ?_⟩
    · have hclm := hasSum_toContinuousLinearMap hg₂_sum.hasSum
      have hω_clm := hasSum_toContinuousLinearMap hsum_ω
      have hmap := (mapLCompletionRightCLM (rankOne ℂ u₁ u₂)).hasSum hω_clm
      have heq := (hclm.congr_fun fun j ↦ by
        dsimp only [g₂]
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smul,
          toContinuousLinearMap_traceClassRankOne,
          toContinuousLinearMap_traceClassRankOne,
          mapLCompletionRightCLM_apply, mapL_rankOne_completion]).unique hmap
      rwa [mapLCompletionRightCLM_apply] at heq
    · calc
        ‖∑' j, g₂ j‖ ≤ ∑' j, ‖g₂ j‖ := norm_tsum_le_tsum_norm hg₂_norm_sum
        _ ≤ ∑' j, (‖u₁‖ * ‖u₂‖ * β j) := hg₂_norm_sum.tsum_le_tsum hg₂_le (hβ_sum.mul_left _)
        _ = ‖u₁‖ * ‖u₂‖ * ‖ω‖ := by rw [tsum_mul_left, htsum_β]
  obtain ⟨ι₁, e₁, f₁, α, -, he₁, hf₁, hα_pos, hα_sum, htsum_α, hsum_σ⟩ :=
    exists_orthonormal_hasSum_traceClassRankOne σ
  choose Ξ₁ hΞ₁_clm hΞ₁_norm using fun i : ι₁ ↦ hstep1 (f₁ i) (e₁ i)
  let g₁ : ι₁ → TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    fun i ↦ (α i : ℂ) • Ξ₁ i
  have hg₁_le (i : ι₁) : ‖g₁ i‖ ≤ α i * ‖ω‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hα_pos i).le]
    exact (mul_le_mul_of_nonneg_left (hΞ₁_norm i) (hα_pos i).le).trans_eq
      (by rw [hf₁.1 i, he₁.1 i, mul_one, one_mul])
  have hg₁_norm_sum : Summable fun i ↦ ‖g₁ i‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₁_le (hα_sum.mul_right _)
  have hg₁_sum : Summable g₁ := .of_norm hg₁_norm_sum
  refine ⟨∑' i, g₁ i, ?_, ?_⟩
  · have hclm := hasSum_toContinuousLinearMap hg₁_sum.hasSum
    have hσ_clm := hasSum_toContinuousLinearMap hsum_σ
    have hmap := (mapLCompletionLeftCLM ω.toContinuousLinearMap).hasSum hσ_clm
    have heq := (hclm.congr_fun fun i ↦ by
      dsimp only [g₁]
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smul,
        toContinuousLinearMap_traceClassRankOne, mapLCompletionLeftCLM_apply,
        hΞ₁_clm i]).unique hmap
    rwa [mapLCompletionLeftCLM_apply] at heq
  · calc
      ‖∑' i, g₁ i‖ ≤ ∑' i, ‖g₁ i‖ := norm_tsum_le_tsum_norm hg₁_norm_sum
      _ ≤ ∑' i, (α i * ‖ω‖) := hg₁_norm_sum.tsum_le_tsum hg₁_le (hα_sum.mul_right _)
      _ = ‖σ‖ * ‖ω‖ := by rw [tsum_mul_right, htsum_α]

private theorem mapL_completion_mem_traceClass (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    (TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))).finiteSubmodule := by
  obtain ⟨Ξ, hΞ, -⟩ := exists_traceClass_mapL_completion σ ω
  exact hΞ ▸ Ξ.mem_finiteSubmodule

private noncomputable def traceClassTensorProductRaw (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  ⟨(TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion,
    mapL_completion_mem_traceClass σ ω⟩

private theorem norm_traceClassTensorProductRaw_le (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    ‖traceClassTensorProductRaw σ ω‖ ≤ ‖σ‖ * ‖ω‖ := by
  obtain ⟨Ξ, hΞ_clm, hΞ_norm⟩ := exists_traceClass_mapL_completion σ ω
  exact (congrArg norm (TauCeti.OperatorGauge.Carrier.ext hΞ_clm.symm)).trans_le hΞ_norm

private noncomputable def traceClassTensorProductRightCLM (σ : TraceClassEnd H₁) :
    TraceClassEnd H₂ →L[ℂ]
      TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.mkContinuous
    { toFun ω := traceClassTensorProductRaw σ ω
      map_add' ω₁ ω₂ := TauCeti.OperatorGauge.Carrier.ext <|
        completion_clm_ext fun x ↦ by
          change ((TensorProduct.mapL σ.toContinuousLinearMap
              (ω₁ + ω₂).toContinuousLinearMap).completion) x =
            ((TensorProduct.mapL σ.toContinuousLinearMap
                ω₁.toContinuousLinearMap).completion +
              (TensorProduct.mapL σ.toContinuousLinearMap
                ω₂.toContinuousLinearMap).completion) x
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
            completion_apply_coe, completion_apply_coe, completion_apply_coe,
            TensorProduct.mapL_add_right, add_apply, Completion.coe_add]
      map_smul' c ω := TauCeti.OperatorGauge.Carrier.ext <|
        completion_clm_ext fun x ↦ by
          change ((TensorProduct.mapL σ.toContinuousLinearMap
              (c • ω).toContinuousLinearMap).completion) x =
            (c • (TensorProduct.mapL σ.toContinuousLinearMap
                ω.toContinuousLinearMap).completion) x
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
            smul_apply, completion_apply_coe, completion_apply_coe,
            TensorProduct.mapL_smul_right, smul_apply, Completion.coe_smul] }
    ‖σ‖ (norm_traceClassTensorProductRaw_le σ)

/-- **Trace-class tensor product bilinear map.**
Maps `σ : PaperLib.OperatorIdeal.TraceClassEnd H₁` and
`ω : PaperLib.OperatorIdeal.TraceClassEnd H₂` to the bipartite trace-class operator `σ ⊗ ω` on
`UniformSpace.Completion (H₁ ⊗[ℂ] H₂)` with underlying operator
`(TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion`. -/
noncomputable def traceClassTensorProduct :
    TraceClassEnd H₁ →L[ℂ] TraceClassEnd H₂ →L[ℂ]
      TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.mkContinuous
    { toFun σ := traceClassTensorProductRightCLM σ
      map_add' σ₁ σ₂ := _root_.ContinuousLinearMap.ext fun ω ↦ TauCeti.OperatorGauge.Carrier.ext <|
        completion_clm_ext fun x ↦ by
          change ((TensorProduct.mapL (σ₁ + σ₂).toContinuousLinearMap
              ω.toContinuousLinearMap).completion) x =
            ((TensorProduct.mapL σ₁.toContinuousLinearMap
                ω.toContinuousLinearMap).completion +
              (TensorProduct.mapL σ₂.toContinuousLinearMap
                ω.toContinuousLinearMap).completion) x
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
            completion_apply_coe, completion_apply_coe, completion_apply_coe,
            TensorProduct.mapL_add_left, add_apply, Completion.coe_add]
      map_smul' c σ := _root_.ContinuousLinearMap.ext fun ω ↦ TauCeti.OperatorGauge.Carrier.ext <|
        completion_clm_ext fun x ↦ by
          change ((TensorProduct.mapL (c • σ).toContinuousLinearMap
              ω.toContinuousLinearMap).completion) x =
            (c • (TensorProduct.mapL σ.toContinuousLinearMap
                ω.toContinuousLinearMap).completion) x
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
            smul_apply, completion_apply_coe, completion_apply_coe,
            TensorProduct.mapL_smul_left, smul_apply, Completion.coe_smul] }
    1 fun σ ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg σ) (norm_traceClassTensorProductRaw_le σ)

/-- Definitional formula for `PaperLib.ContinuousLinearMap.traceClassTensorProduct`. -/
theorem traceClassTensorProduct_def (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    (traceClassTensorProduct σ ω).toContinuousLinearMap =
      (TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_traceClassTensorProduct (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    (traceClassTensorProduct σ ω).toContinuousLinearMap =
      (TensorProduct.mapL σ.toContinuousLinearMap ω.toContinuousLinearMap).completion := (rfl)

/-- Submultiplicative trace-norm bound `‖σ ⊗ ω‖₁ ≤ ‖σ‖₁ * ‖ω‖₁`. -/
theorem norm_traceClassTensorProduct_apply_le (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    ‖traceClassTensorProduct σ ω‖ ≤ ‖σ‖ * ‖ω‖ :=
  norm_traceClassTensorProductRaw_le σ ω

/-- Bilinear operator-norm bound `‖traceClassTensorProduct‖ ≤ 1`. -/
theorem norm_traceClassTensorProduct_le :
    ‖traceClassTensorProduct (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun σ ↦
    opNorm_le_bound _ (by positivity) fun ω ↦ by
      simpa only [one_mul] using norm_traceClassTensorProduct_apply_le σ ω

/-- Rank-one evaluation: `|u₁⟩⟨u₂| ⊗ |v₁⟩⟨v₂| = |u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|`. -/
@[simp]
theorem traceClassTensorProduct_traceClassRankOne (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    traceClassTensorProduct (traceClassRankOne u₁ u₂)
        (traceClassRankOne v₁ v₂) =
      traceClassRankOne
        ((u₁ ⊗ₜ[ℂ] v₁ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        ((u₂ ⊗ₜ[ℂ] v₂ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_traceClassTensorProduct,
    toContinuousLinearMap_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne]
  exact mapL_rankOne_completion u₁ u₂ v₁ v₂

/-- Left multiplication by `(A ⊗ B).completion` factors across `traceClassTensorProduct`. -/
theorem mulLeftCLM_mapL_traceClassTensorProduct (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂)
    (σ : TraceClassEnd H₁) (ω : TraceClassEnd H₂) :
    mulLeftCLM (TensorProduct.mapL A B).completion (traceClassTensorProduct σ ω) =
      traceClassTensorProduct (mulLeftCLM A σ) (mulLeftCLM B ω) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  refine completion_clm_ext fun x ↦ ?_
  rw [toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_traceClassTensorProduct,
    toContinuousLinearMap_traceClassTensorProduct, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_mulLeftCLM, comp_apply, completion_apply_coe,
    completion_apply_coe, completion_apply_coe, ← comp_apply (TensorProduct.mapL A B),
    ← TensorProduct.mapL_comp]

/-- **Multiplicativity of the canonical trace on tensor products:**
`Tr(σ ⊗ ω) = Tr(σ) * Tr(ω)`. -/
theorem traceClassTraceCLM_traceClassTensorProduct (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (traceClassTensorProduct σ ω) =
      TauCeti.traceClassTraceCLM ℂ H₁ σ * TauCeti.traceClassTraceCLM ℂ H₂ ω := by
  have hrk (u₁ u₂ : H₁) :
      TauCeti.traceClassTraceCLM ℂ _ (traceClassTensorProduct (traceClassRankOne u₁ u₂) ω) =
        ⟪u₂, u₁⟫_ℂ * TauCeti.traceClassTraceCLM ℂ H₂ ω := by
    obtain ⟨ι₂, e₂, f₂, β, -, -, -, -, -, -, hsum_ω⟩ :=
      exists_orthonormal_hasSum_traceClassRankOne ω
    let L : TraceClassEnd H₂ →L[ℂ] ℂ :=
      (TauCeti.traceClassTraceCLM ℂ _).comp (traceClassTensorProduct
        (traceClassRankOne u₁ u₂))
    let R : TraceClassEnd H₂ →L[ℂ] ℂ :=
      ⟪u₂, u₁⟫_ℂ • TauCeti.traceClassTraceCLM ℂ H₂
    refine ((L.hasSum hsum_ω).congr_fun fun j ↦ ?_).unique (R.hasSum hsum_ω)
    simp only [L, R, map_smul, comp_apply, smul_apply, traceClassTensorProduct_traceClassRankOne,
      TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_traceClassRankOne,
      operatorTrace_rankOne, Completion.inner_coe, TensorProduct.inner_tmul, smul_eq_mul]
  obtain ⟨ι₁, e₁, f₁, α, -, -, -, -, -, -, hsum_σ⟩ :=
    exists_orthonormal_hasSum_traceClassRankOne σ
  let L' : TraceClassEnd H₁ →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ _).comp (traceClassTensorProduct.flip ω)
  let R' : TraceClassEnd H₁ →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ H₂ ω) • TauCeti.traceClassTraceCLM ℂ H₁
  have heq : L' σ = R' σ := by
    refine ((L'.hasSum hsum_σ).congr_fun fun i ↦ ?_).unique (R'.hasSum hsum_σ)
    simp only [L', R', map_smul, comp_apply, flip_apply, smul_apply, smul_eq_mul, hrk,
      TauCeti.traceClassTraceCLM_apply, toContinuousLinearMap_traceClassRankOne,
      operatorTrace_rankOne]
    ring
  simpa only [L', R', comp_apply, flip_apply, smul_apply, smul_eq_mul, mul_comm] using heq

/-- Expectation factorization `Tr(((A ⊗ B).completion) (σ ⊗ ω)) = Tr(A σ) * Tr(B ω)`. -/
theorem traceClassTraceCLM_mulLeftCLM_mapL_traceClassTensorProduct
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂)
    (σ : TraceClassEnd H₁) (ω : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM (TensorProduct.mapL A B).completion (traceClassTensorProduct σ ω)) =
      TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A σ) *
        TauCeti.traceClassTraceCLM ℂ H₂ (mulLeftCLM B ω) := by
  rw [mulLeftCLM_mapL_traceClassTensorProduct, traceClassTraceCLM_traceClassTensorProduct]

/-- **Partial trace of a factorized trace-class operator (second factor):**
`Tr_{H₂}(σ ⊗ ω) = Tr(ω) • σ`. -/
@[simp]
theorem traceClassPartialTraceSnd_traceClassTensorProduct (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    traceClassPartialTraceSnd (traceClassTensorProduct σ ω) =
      (TauCeti.traceClassTraceCLM ℂ H₂ ω) • σ := by
  symm
  refine eq_traceClassPartialTraceSnd_iff.2 fun A ↦ ?_
  rw [rTensor_eq_mapL, traceClassTraceCLM_mulLeftCLM_mapL_traceClassTensorProduct,
    show _root_.ContinuousLinearMap.id ℂ H₂ = 1 from rfl, mulLeftCLM_one, id_apply,
    map_smul, map_smul, smul_eq_mul, mul_comm]

/-- **Partial trace of a factorized trace-class operator (first factor):**
`Tr_{H₁}(σ ⊗ ω) = Tr(σ) • ω`. -/
@[simp]
theorem traceClassPartialTraceFst_traceClassTensorProduct (σ : TraceClassEnd H₁)
    (ω : TraceClassEnd H₂) :
    traceClassPartialTraceFst (traceClassTensorProduct σ ω) =
      (TauCeti.traceClassTraceCLM ℂ H₁ σ) • ω := by
  symm
  refine eq_traceClassPartialTraceFst_iff.2 fun B ↦ ?_
  rw [lTensor_eq_mapL, traceClassTraceCLM_mulLeftCLM_mapL_traceClassTensorProduct,
    show _root_.ContinuousLinearMap.id ℂ H₁ = 1 from rfl, mulLeftCLM_one, id_apply,
    map_smul, map_smul, smul_eq_mul]

/-- The tensor product of positive trace-class operators is positive. -/
theorem isTraceClassPositive_traceClassTensorProduct
    {σ : TraceClassEnd H₁} {ω : TraceClassEnd H₂}
    (hσ : IsTraceClassPositive σ) (hω : IsTraceClassPositive ω) :
    IsTraceClassPositive (traceClassTensorProduct σ ω) := by
  obtain ⟨ι₁, b₁, μ₁, hμ₁, -, hsum₁⟩ :=
    exists_hasSum_traceClassRankOne_self_of_isTraceClassPositive hσ
  obtain ⟨ι₂, b₂, μ₂, hμ₂, -, hsum₂⟩ :=
    exists_hasSum_traceClassRankOne_self_of_isTraceClassPositive hω
  have hstep1 (v : H₂) :
      (traceClassTensorProduct σ
        (traceClassRankOne v v)).toContinuousLinearMap.IsPositive := by
    have hhas₁ := hasSum_toContinuousLinearMap
      ((traceClassTensorProduct.flip (traceClassRankOne v v)).hasSum hsum₁)
    refine isPositive_of_hasSum_clm (fun i ↦ ?_) hhas₁
    simp only [flip_apply, map_smul, traceClassTensorProduct_traceClassRankOne,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne]
    exact (isPositive_rankOne_self _).smul_of_nonneg (RCLike.ofReal_nonneg.2 (hμ₁ i))
  rw [isTraceClassPositive_iff]
  have hhas₂ := hasSum_toContinuousLinearMap ((traceClassTensorProduct σ).hasSum hsum₂)
  refine isPositive_of_hasSum_clm (fun j ↦ ?_) hhas₂
  simp only [map_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
  exact (hstep1 (b₂ j)).smul_of_nonneg (RCLike.ofReal_nonneg.2 (hμ₂ j))

/-- The tensor product of density states on `H₁` and `H₂` is a bipartite density state. -/
theorem isDensityState_traceClassTensorProduct
    {σ : TraceClassEnd H₁} {ω : TraceClassEnd H₂}
    (hσ : IsDensityState σ) (hω : IsDensityState ω) :
    IsDensityState (traceClassTensorProduct σ ω) := by
  rw [isDensityState_iff] at hσ hω ⊢
  exact ⟨isTraceClassPositive_traceClassTensorProduct hσ.1 hω.1, by
    rw [traceClassTraceCLM_traceClassTensorProduct, hσ.2, hω.2, one_mul]⟩

/-- **Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` separating product and Bell states.**
Exhibits two bipartite density states `ρ_prod` and `ρ_bell` on
`UniformSpace.Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))`:
1. `ρ_prod = |e₀⟩⟨e₀| ⊗ |e₀⟩⟨e₀|`, whose reduced state `Tr₂(ρ_prod)` is the pure state `|e₀⟩⟨e₀|`;
2. the maximally entangled Bell density state `ρ_bell = |Ψ_bell⟩⟨Ψ_bell|`, which is not a simple
   tensor `σ ⊗ ω` for any `σ, ω` and whose reduced state `Tr₂(ρ_bell)` is the maximally mixed
   density state `(1/2) • id` (not of rank at most one). -/
private theorem exists_product_and_bell_traceClassPartialTraceSnd_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ ρ_prod ρ_bell : TraceClassEnd (UniformSpace.Completion (H ⊗[ℂ] H)),
      IsDensityState ρ_prod ∧
      traceClassPartialTraceSnd ρ_prod = traceClassRankOne (e 0) (e 0) ∧
      IsDensityState ρ_bell ∧
      IsDensityState (traceClassPartialTraceSnd ρ_bell) ∧
      (traceClassPartialTraceSnd ρ_bell).toContinuousLinearMap =
        ((2 : ℂ)⁻¹) • _root_.ContinuousLinearMap.id ℂ H ∧
      (∀ u v : H, traceClassPartialTraceSnd ρ_bell ≠ traceClassRankOne u v) ∧
      (∀ σ ω : TraceClassEnd H, ρ_bell ≠ traceClassTensorProduct σ ω) := by
  intro H e
  let e0 : H := e 0
  let e1 : H := e 1
  have he0 : ‖e0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let P0 : TraceClassEnd H := traceClassRankOne e0 e0
  have hP0_dens : IsDensityState P0 := isDensityState_traceClassRankOne he0
  let ρ_prod := traceClassTensorProduct P0 P0
  let t00 : UniformSpace.Completion (H ⊗[ℂ] H) := ((e0 ⊗ₜ[ℂ] e0 : H ⊗[ℂ] H) : _)
  let t01 : UniformSpace.Completion (H ⊗[ℂ] H) := ((e0 ⊗ₜ[ℂ] e1 : H ⊗[ℂ] H) : _)
  let t11 : UniformSpace.Completion (H ⊗[ℂ] H) := ((e1 ⊗ₜ[ℂ] e1 : H ⊗[ℂ] H) : _)
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let Ψ_bell : UniformSpace.Completion (H ⊗[ℂ] H) := c • (t00 + t11)
  have hc_mul : starRingEnd ℂ c * c = (2 : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [c, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq]
  have h00 : ⟪t00, t00⟫_ℂ = 1 := by simp [t00, inner_self_eq_norm_sq_to_K, he0]
  have h11 : ⟪t11, t11⟫_ℂ = 1 := by simp [t11, inner_self_eq_norm_sq_to_K, he1]
  have h01 : ⟪t00, t11⟫_ℂ = 0 := by
    simp [t00, t11, Completion.inner_coe, TensorProduct.inner_tmul, he01]
  have h10 : ⟪t11, t00⟫_ℂ = 0 := by
    simp [t00, t11, Completion.inner_coe, TensorProduct.inner_tmul, he10]
  have hbell_inner : ⟪Ψ_bell, Ψ_bell⟫_ℂ = 1 := by
    simp only [Ψ_bell, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      h00, h11, h01, h10, add_zero, zero_add]
    have hrew : c * (starRingEnd ℂ c * 1 + starRingEnd ℂ c * 1) =
        2 * (starRingEnd ℂ c * c) := by ring
    rw [hrew, hc_mul]; norm_num
  have hbell_norm : ‖Ψ_bell‖ = 1 := by
    have hsq : ‖Ψ_bell‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re hbell_inner
      rwa [inner_self_eq_norm_sq, RCLike.one_re] at hre
    nlinarith [norm_nonneg Ψ_bell]
  let ρ_bell := traceClassRankOne Ψ_bell Ψ_bell
  have hbell_dens : IsDensityState ρ_bell :=
    isDensityState_traceClassRankOne hbell_norm
  have hbell_pt : partialTraceSnd Ψ_bell Ψ_bell =
      ((2 : ℂ)⁻¹) • _root_.ContinuousLinearMap.id ℂ H := by
    have h1 : partialTraceSnd Ψ_bell Ψ_bell =
        ((2 : ℂ)⁻¹) • (rankOne ℂ e0 e0 + rankOne ℂ e1 e1) := by
      simp only [Ψ_bell, partialTraceSnd_smul_left, partialTraceSnd_smul_right,
        partialTraceSnd_add_left, partialTraceSnd_add_right]
      rw [← smul_add, smul_smul, hc_mul]
      simp [t00, t11, he01, he10, inner_self_eq_norm_sq_to_K, he0, he1]
    rw [h1]; congr 1
    refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
    have hx := e.sum_repr' x; rw [Fin.sum_univ_two] at hx
    simpa [e0, e1, rankOne_apply] using hx
  refine ⟨ρ_prod, ρ_bell, isDensityState_traceClassTensorProduct hP0_dens hP0_dens, ?_,
    hbell_dens, isDensityState_traceClassPartialTraceSnd hbell_dens, ?_, ?_, ?_⟩
  · rw [show ρ_prod = traceClassTensorProduct P0 P0 from rfl,
      traceClassPartialTraceSnd_traceClassTensorProduct,
      (isDensityState_iff.1 hP0_dens).2, one_smul]
  · rw [traceClassPartialTraceSnd_traceClassRankOne, hbell_pt]
  · intro u v hEq
    have hclm := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hEq
    rw [traceClassPartialTraceSnd_traceClassRankOne,
      toContinuousLinearMap_traceClassRankOne, hbell_pt] at hclm
    let α : ℂ := ⟪v, e0⟫_ℂ
    let β : ℂ := ⟪v, e1⟫_ℂ
    have hv0 : ((2 : ℂ)⁻¹) • e0 = α • u := by
      simpa [α, rankOne_apply] using DFunLike.congr_fun hclm e0
    have hv1 : ((2 : ℂ)⁻¹) • e1 = β • u := by
      simpa [β, rankOne_apply] using DFunLike.congr_fun hclm e1
    have hne : α ≠ 0 := fun hz ↦ by
      rw [hz, zero_smul] at hv0
      exact smul_ne_zero (by norm_num) (e.orthonormal.ne_zero 0) hv0
    have hu_eq : u = (α⁻¹ * (2 : ℂ)⁻¹) • e0 := by
      calc u = α⁻¹ • (α • u) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (α⁻¹ * (2 : ℂ)⁻¹) • e0 := by rw [← hv0, smul_smul]
    have he1_eq : e1 = (2 * β * (α⁻¹ * (2 : ℂ)⁻¹)) • e0 := by
      calc e1 = (2 : ℂ) • (((2 : ℂ)⁻¹) • e1) := by rw [smul_smul]; norm_num
        _ = (2 * β * (α⁻¹ * (2 : ℂ)⁻¹)) • e0 := by rw [hv1, hu_eq, smul_smul, smul_smul]
    have hcontr : ⟪e1, e1⟫_ℂ = 0 := by
      conv_rhs => rw [← mul_zero (2 * β * (α⁻¹ * (2 : ℂ)⁻¹))]
      rw [← he10, ← inner_smul_right, ← he1_eq]
    exact one_ne_zero
      ((by simp [inner_self_eq_norm_sq_to_K, he1] : ⟪e1, e1⟫_ℂ = 1).symm.trans hcontr)
  · intro σ ω hEq
    have happ := DFunLike.congr_fun
      (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hEq) t00
    have hlhs : ρ_bell.toContinuousLinearMap t00 = ((2 : ℂ)⁻¹) • (t00 + t11) := by
      rw [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
      simp only [Ψ_bell, inner_add_left, inner_smul_left, h00, h10, mul_one, add_zero,
        smul_smul, hc_mul]
    have hrhs : (traceClassTensorProduct σ ω).toContinuousLinearMap t00 =
        ((σ.toContinuousLinearMap e0 ⊗ₜ[ℂ] ω.toContinuousLinearMap e0 : H ⊗[ℂ] H) :
          UniformSpace.Completion (H ⊗[ℂ] H)) := by
      rw [toContinuousLinearMap_traceClassTensorProduct]
      simp [t00]
    rw [hlhs, hrhs] at happ
    have hi00 : ⟪t00, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ =
        ⟪e0, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e0, ω.toContinuousLinearMap e0⟫_ℂ := by
      rw [happ]; simp [t00, Completion.inner_coe, TensorProduct.inner_tmul]
    have hi11 : ⟪t11, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ =
        ⟪e1, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e1, ω.toContinuousLinearMap e0⟫_ℂ := by
      rw [happ]; simp [t11, Completion.inner_coe, TensorProduct.inner_tmul]
    have hi01 : ⟪t01, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ =
        ⟪e0, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e1, ω.toContinuousLinearMap e0⟫_ℂ := by
      rw [happ]; simp [t01, Completion.inner_coe, TensorProduct.inner_tmul]
    have hval00 : ⟪t00, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ = (2 : ℂ)⁻¹ := by
      rw [inner_smul_right, inner_add_right, h00, h01, add_zero, mul_one]
    have hval11 : ⟪t11, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ = (2 : ℂ)⁻¹ := by
      rw [inner_smul_right, inner_add_right, h10, h11, zero_add, mul_one]
    have hval01 : ⟪t01, ((2 : ℂ)⁻¹) • (t00 + t11)⟫_ℂ = 0 := by
      have ht01_00 : ⟪t01, t00⟫_ℂ = 0 := by
        simp [t01, t00, Completion.inner_coe, TensorProduct.inner_tmul, he10]
      have ht01_11 : ⟪t01, t11⟫_ℂ = 0 := by
        simp [t01, t11, Completion.inner_coe, TensorProduct.inner_tmul, he01]
      rw [inner_smul_right, inner_add_right, ht01_00, ht01_11, add_zero, mul_zero]
    rw [hval00] at hi00
    rw [hval11] at hi11
    rw [hval01] at hi01
    have hquarter : ((4 : ℂ)⁻¹) = 0 := by
      calc ((4 : ℂ)⁻¹) = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by norm_num
        _ = (⟪e0, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e0, ω.toContinuousLinearMap e0⟫_ℂ) *
              (⟪e1, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e1, ω.toContinuousLinearMap e0⟫_ℂ) :=
              congrArg₂ (· * ·) hi00 hi11
        _ = (⟪e0, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e1, ω.toContinuousLinearMap e0⟫_ℂ) *
              (⟪e1, σ.toContinuousLinearMap e0⟫_ℂ * ⟪e0, ω.toContinuousLinearMap e0⟫_ℂ) := by ring
        _ = 0 * _ := by rw [← hi01]
        _ = 0 := zero_mul _
    norm_num at hquarter

end BipartitePartialTrace

end PaperLib.ContinuousLinearMap
