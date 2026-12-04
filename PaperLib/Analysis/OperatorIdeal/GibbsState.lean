module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtAlgebra
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralSeparation
import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Faithful Density States, KMS Inner Product, and Gibbs States

This module develops operator-ideal foundations for faithful density states, fractional powers
of positive trace-class operators, the symmetric Kubo–Martin–Schwinger (KMS) inner product and
contractive KMS embedding `ι₂ : 𝒯₂(H) →L[ℂ] 𝒯₁(H)`, Boltzmann operators `e^{-β T}` for
lower-bounded self-adjoint operators `T` via Borel functional calculus, Gibbs density states,
Bohr frequencies, singleton spectral projections, and trace-class order intervals.

## Main declarations

* `PaperLib.OperatorIdeal.IsFaithfulDensityState`: density state with trivial kernel.
* `PaperLib.OperatorIdeal.stateRpow`, `PaperLib.OperatorIdeal.stateSqrtHS`: fractional powers
  `ω ^ s` and the Hilbert–Schmidt square root `ω^{1/2}`.
* `PaperLib.OperatorIdeal.kmsInner`: the symmetric KMS sesquilinear form
  `Tr(ω^{1/2} X† ω^{1/2} Y)`.
* `PaperLib.OperatorIdeal.kmsEmbedding`: the bounded linear map `x ↦ ω^{1/4} x ω^{1/4}` from
  `HilbertSchmidtOp ℂ H H` into `PaperLib.OperatorIdeal.TraceClassEnd H`.
* `PaperLib.OperatorIdeal.boltzmannSymbol`, `PaperLib.OperatorIdeal.boltzmannOperator`: bounded
  Borel symbol and functional-calculus operator `e^{-β T}` for a lower-bounded self-adjoint
  operator `T`.
* `PaperLib.OperatorIdeal.IsGibbsTraceClass`, `PaperLib.OperatorIdeal.boltzmannTraceClass`,
  `PaperLib.OperatorIdeal.partitionFunction`, `PaperLib.OperatorIdeal.gibbsDensityState`:
  trace-class Gibbs states, with general finite-dimensional and summable-eigenbasis sufficient
  criteria.
* `PaperLib.OperatorIdeal.bohrFrequencies`, `PaperLib.OperatorIdeal.spectralProjAt`,
  `PaperLib.OperatorIdeal.orderInterval`: spectral transition frequencies, point spectral
  projections, and order intervals.

## References

* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*, Vol. 2,
  2nd ed., Springer, 1997.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2005.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I: *Functional Analysis*,
  Academic Press, 1980.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace ENNReal NNReal
open PaperLib.OperatorIdeal (HilbertSchmidtOp)
open TauCeti (traceClassTraceCLM BoundedBorelFunction ProjValMeasure OperatorGauge)
open TauCeti.OperatorIdealFamily (schatten traceClass hilbertSchmidt operatorGauge_apply
  comp_left_mem_finiteSubmodule comp_right_mem_finiteSubmodule comp_mem_finiteSubmodule_schatten
  gauge_schatten_comp_le schatten_one schatten_two)

namespace PaperLib.OperatorIdeal

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private Helpers -/

private theorem denseRange_of_isSelfAdjoint_injective {A : H →L[ℂ] H}
    (hsa : IsSelfAdjoint A) (hinj : Function.Injective A) : DenseRange A := by
  have horth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hAy : A y = 0 := by
      refine ext_inner_left ℂ fun x ↦ ?_
      rw [inner_zero_right]
      rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hsa
      calc ⟪x, A y⟫_ℂ = ⟪x, ContinuousLinearMap.adjoint A y⟫_ℂ := by rw [hsa]
        _ = ⟪A x, y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A x y
        _ = 0 := hy (A x) ⟨x, rfl⟩
    exact hinj (hAy.trans (map_zero A).symm)
  have horth_cl : (LinearMap.range A.toLinearMap).topologicalClosureᗮ = ⊥ :=
    le_bot_iff.mp ((Submodule.orthogonal_le (Submodule.le_topologicalClosure _)).trans horth.le)
  have hcl : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal (LinearMap.range A.toLinearMap).topologicalClosure
    rw [horth_cl, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  intro x
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, hcl]
  exact Submodule.mem_top

private theorem isCompactOperator_of_traceClass (ω : TraceClassEnd H) :
    IsCompactOperator ω.toContinuousLinearMap := by
  refine ω.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top ?_
  simpa [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ω.mem_finiteSubmodule

private theorem exists_eigenbasis_rpow {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (μ : s → ℝ), (∀ i, 0 ≤ μ i) ∧
      (∀ (r : ℝ), 0 ≤ r → ∀ i,
        (ω.toContinuousLinearMap ^ r) (b i) = ((μ i ^ r : ℝ) : ℂ) • b i) := by
  set T : H →L[ℂ] H := ω.toContinuousLinearMap
  have hT_nonneg : 0 ≤ T := isTraceClassPositive_iff_nonneg.1 hω
  have hTc : IsCompactOperator T := isCompactOperator_of_traceClass ω
  have hTpos : T.IsPositive := isTraceClassPositive_iff.1 hω
  obtain ⟨s, b, ν, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hTpos.isSymmetric
  have hTb (i : s) : T (b i) = ν i • b i := by simpa [hb] using (hev i).apply_eq_smul
  have hν_real (i : s) : ((RCLike.re (ν i) : ℝ) : ℂ) = ν i ∧ 0 ≤ RCLike.re (ν i) := by
    have hpos := (ContinuousLinearMap.isPositive_iff_complex T).1 hTpos (b i)
    have hinner' : ⟪b i, T (b i)⟫_ℂ = ν i := by
      rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have hinner : ⟪T (b i), b i⟫_ℂ = star (ν i) := by
      rw [hTb i, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have hsym : star (ν i) = ν i :=
      hinner.symm.trans ((hTpos.isSymmetric (b i) (b i)).trans hinner')
    rwa [hinner, hsym] at hpos
  refine ⟨s, b, fun i ↦ RCLike.re (ν i), fun i ↦ (hν_real i).2, fun r hr i ↦ ?_⟩
  rw [CFC.rpow_eq_cfc_real (ha := hT_nonneg)]
  have hbi_ne : b i ≠ 0 := fun h0 ↦ by have h1 := b.orthonormal.1 i; simp [h0] at h1
  have hTbi : T (b i) = ((RCLike.re (ν i) : ℝ) : ℂ) • b i := by rw [(hν_real i).1]; exact hTb i
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ T) := by
    rcases hr.eq_or_lt with rfl | hrpos
    · simpa using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).continuousOn
    · exact (Real.continuous_rpow_const hrpos.le).continuousOn
  exact ContinuousLinearMap.cfc_apply_of_eigenvector hT_nonneg.isSelfAdjoint hbi_ne hTbi hcont

private theorem schatten_congr {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (h : p₁ = p₂) :
    schatten.{0, u, u} ℂ p₁ hp₁ = schatten.{0, u, u} ℂ p₂ hp₂ := by
  subst h; rfl

/-! ### 1. Faithful Density States -/

/-- A **faithful density state** on `H` is a density state whose underlying bounded operator has
trivial kernel. -/
def IsFaithfulDensityState (ω : TraceClassEnd H) : Prop :=
  IsDensityState ω ∧ ∀ x : H, ω.toContinuousLinearMap x = 0 → x = 0

/-- Unfolding identity for `IsFaithfulDensityState`. -/
theorem isFaithfulDensityState_def (ω : TraceClassEnd H) :
    IsFaithfulDensityState ω ↔
      IsDensityState ω ∧ ∀ x : H, ω.toContinuousLinearMap x = 0 → x = 0 := (Iff.rfl)

/-- Characterization of `IsFaithfulDensityState`. -/
@[grind =]
theorem isFaithfulDensityState_iff {ω : TraceClassEnd H} :
    IsFaithfulDensityState ω ↔
      IsDensityState ω ∧ ∀ x : H, ω.toContinuousLinearMap x = 0 → x = 0 := (Iff.rfl)

/-- A faithful density state is a density state. -/
theorem IsFaithfulDensityState.isDensityState {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) : IsDensityState ω := hω.1

/-- A faithful density state is a positive trace-class operator. -/
theorem IsFaithfulDensityState.isTraceClassPositive {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) : IsTraceClassPositive ω :=
  (isDensityState_iff.1 hω.1).1

/-- The underlying operator of a faithful density state is injective. -/
theorem IsFaithfulDensityState.injective {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) : Function.Injective ω.toContinuousLinearMap := fun x y hxy ↦
  sub_eq_zero.mp (hω.2 (x - y) (by rw [map_sub, hxy, sub_self]))

/-- The underlying operator of a faithful density state has dense range. -/
theorem IsFaithfulDensityState.denseRange {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) : DenseRange ω.toContinuousLinearMap :=
  denseRange_of_isSelfAdjoint_injective
    (isTraceClassPositive_iff_nonneg.1 hω.isTraceClassPositive).isSelfAdjoint hω.injective

/-- For a faithful density state `ω` and any nonzero vector `x`, `Re ⟪x, ω x⟫ > 0`. -/
theorem IsFaithfulDensityState.re_inner_pos_of_ne_zero {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) {x : H} (hx : x ≠ 0) :
    0 < (⟪x, ω.toContinuousLinearMap x⟫_ℂ).re := by
  have hnonneg : 0 ≤ ω.toContinuousLinearMap :=
    isTraceClassPositive_iff_nonneg.1 hω.isTraceClassPositive
  set S : H →L[ℂ] H := CFC.sqrt ω.toContinuousLinearMap
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hSS : S ∘L S = ω.toContinuousLinearMap := by
    simpa [ContinuousLinearMap.mul_def] using CFC.sqrt_mul_sqrt_self _ hnonneg
  have hinner : ⟪x, ω.toContinuousLinearMap x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hSS, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hS_sa
    calc ⟪x, S (S x)⟫_ℂ = ⟪x, ContinuousLinearMap.adjoint S (S x)⟫_ℂ := by rw [hS_sa]
      _ = ⟪S x, S x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right S x (S x)
      _ = ((‖S x‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (S x)
      _ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
  rw [hinner, Complex.ofReal_re]
  have hSx_ne : S x ≠ 0 := fun h0 ↦
    hx (hω.2 x (by rw [← hSS, ContinuousLinearMap.comp_apply, h0, map_zero]))
  exact sq_pos_of_pos (norm_pos_iff.mpr hSx_ne)

/-! ### 2. Fractional Powers of Positive Trace-Class Operators -/

/-- The `s`-th fractional power `ω ^ s` of a trace-class operator `ω` via continuous functional
calculus on `H →L[ℂ] H`. -/
noncomputable def stateRpow (ω : TraceClassEnd H) (s : ℝ) : H →L[ℂ] H :=
  ω.toContinuousLinearMap ^ s

/-- Unfolding identity for `stateRpow`. -/
theorem stateRpow_def (ω : TraceClassEnd H) (s : ℝ) :
    stateRpow ω s = ω.toContinuousLinearMap ^ s := (rfl)

/-- Pointwise evaluation of `stateRpow`. -/
theorem stateRpow_apply (ω : TraceClassEnd H) (s : ℝ) (x : H) :
    stateRpow ω s x = (ω.toContinuousLinearMap ^ s) x := (rfl)

/-- Fractional powers of a positive trace-class operator are nonnegative. -/
theorem stateRpow_nonneg {ω : TraceClassEnd H} (_hω : IsTraceClassPositive ω)
    {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ stateRpow ω s := CFC.rpow_nonneg

/-- Fractional powers of a positive trace-class operator are self-adjoint. -/
theorem isSelfAdjoint_stateRpow {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω)
    {s : ℝ} (hs : 0 ≤ s) : IsSelfAdjoint (stateRpow ω s) := (stateRpow_nonneg hω hs).isSelfAdjoint

/-- Semigroup law `ω^{s + t} = ω^s ∘ ω^t` for strictly positive exponents `s, t > 0`. -/
theorem stateRpow_add {ω : TraceClassEnd H} (_hω : IsTraceClassPositive ω)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    stateRpow ω (s + t) = stateRpow ω s ∘L stateRpow ω t := by
  let sn : ℝ≥0 := ⟨s, hs.le⟩; let tn : ℝ≥0 := ⟨t, ht.le⟩
  have hstn : 0 < sn + tn := add_pos hs ht
  have hcast : ((sn + tn : ℝ≥0) : ℝ) = s + t := rfl
  rw [stateRpow_def, stateRpow_def, stateRpow_def, ← hcast, ← CFC.nnrpow_eq_rpow hstn,
    CFC.nnrpow_add (a := ω.toContinuousLinearMap) hs ht, CFC.nnrpow_eq_rpow hs,
    CFC.nnrpow_eq_rpow ht]
  rfl

/-- Squaring `ω^{1/2}` recovers `ω`. -/
theorem stateRpow_half_mul_self {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    stateRpow ω (1 / 2) ∘L stateRpow ω (1 / 2) = ω.toContinuousLinearMap := by
  rw [← stateRpow_add hω (by norm_num) (by norm_num)]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1, stateRpow_def, CFC.rpow_one _ (isTraceClassPositive_iff_nonneg.1 hω)]

/-- Squaring `ω^{1/4}` recovers `ω^{1/2}`. -/
theorem stateRpow_quarter_mul_self {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    stateRpow ω (1 / 4) ∘L stateRpow ω (1 / 4) = stateRpow ω (1 / 2) := by
  rw [← stateRpow_add hω (by norm_num) (by norm_num)]; congr 1; norm_num

/-- For a faithful density state `ω`, `ω^{1/2}` is injective. -/
theorem stateRpow_half_injective {ω : TraceClassEnd H} (hω : IsFaithfulDensityState ω) :
    Function.Injective (stateRpow ω (1 / 2)) := fun x y hxy ↦ hω.injective <| by
  rw [← stateRpow_half_mul_self hω.isTraceClassPositive, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hxy]

/-- For a faithful density state `ω`, `ω^{1/4}` is injective. -/
theorem stateRpow_quarter_injective {ω : TraceClassEnd H} (hω : IsFaithfulDensityState ω) :
    Function.Injective (stateRpow ω (1 / 4)) := fun x y hxy ↦ stateRpow_half_injective hω <| by
  rw [← stateRpow_quarter_mul_self hω.isTraceClassPositive, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hxy]

/-- For a faithful density state `ω`, `ω^{1/4}` has dense range. -/
theorem stateRpow_quarter_denseRange {ω : TraceClassEnd H} (hω : IsFaithfulDensityState ω) :
    DenseRange (stateRpow ω (1 / 4)) :=
  denseRange_of_isSelfAdjoint_injective
    (isSelfAdjoint_stateRpow hω.isTraceClassPositive (by norm_num))
    (stateRpow_quarter_injective hω)

/-- The Hilbert–Schmidt gauge of `ω^{1/2}` equals `‖ω‖ₑ ^ (1 / 2)`. -/
theorem gauge_hilbertSchmidt_stateRpow_half {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    (hilbertSchmidt ℂ).gauge (stateRpow ω (1 / 2)) = ‖ω‖ₑ ^ (1 / 2 : ℝ) := by
  have hA : 0 ≤ ω.toContinuousLinearMap := isTraceClassPositive_iff_nonneg.1 hω
  rw [← schatten_two, stateRpow_def, ContinuousLinearMap.gauge_schatten_rpow_of_isCompact_nonneg
    hA (isCompactOperator_of_traceClass ω) (r := 1 / 2) (s := 2) (by norm_num) one_le_two
    (by norm_num)]
  have h1 : schatten.{0, u, u} ℂ ((1 / 2 : ℝ) * 2) (by norm_num) = traceClass.{0, u, u} ℂ := by
    rw [schatten_congr (by norm_num) le_rfl (by norm_num), schatten_one]
  rw [h1, ← operatorGauge_apply, OperatorGauge.Carrier.enorm_eq_gauge]

/-- For a positive trace-class operator `ω`, `ω^{1/2}` belongs to the Hilbert–Schmidt ideal. -/
theorem stateRpow_half_mem_hilbertSchmidt {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    stateRpow ω (1 / 2) ∈ ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply,
    gauge_hilbertSchmidt_stateRpow_half hω]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top

/-- The Schatten `4`-gauge of `ω^{1/4}` equals `‖ω‖ₑ ^ (1 / 4)`. -/
theorem gauge_schatten_four_stateRpow_quarter {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    (schatten ℂ 4 (by norm_num)).gauge (stateRpow ω (1 / 4)) = ‖ω‖ₑ ^ (1 / 4 : ℝ) := by
  have hA : 0 ≤ ω.toContinuousLinearMap := isTraceClassPositive_iff_nonneg.1 hω
  rw [stateRpow_def, ContinuousLinearMap.gauge_schatten_rpow_of_isCompact_nonneg hA
    (isCompactOperator_of_traceClass ω) (r := 1 / 4) (s := 4) (by norm_num) (by norm_num)
    (by norm_num)]
  have h1 : schatten.{0, u, u} ℂ ((1 / 4 : ℝ) * 4) (by norm_num) = traceClass.{0, u, u} ℂ := by
    rw [schatten_congr (by norm_num) le_rfl (by norm_num), schatten_one]
  rw [h1, ← operatorGauge_apply, OperatorGauge.Carrier.enorm_eq_gauge]

/-- For a positive trace-class operator `ω`, `ω^{1/4}` belongs to the Schatten `4`-ideal. -/
theorem stateRpow_quarter_mem_schatten_four {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω) :
    stateRpow ω (1 / 4) ∈ ((schatten ℂ 4 (by norm_num)).operatorGauge H H).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply,
    gauge_schatten_four_stateRpow_quarter hω]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top

/-! ### 3. Hilbert–Schmidt Square Root of a Positive Trace-Class Operator -/

/-- The square root `ω^{1/2}` of a positive trace-class operator `ω`, packaged as an element of
`HilbertSchmidtOp ℂ H H`. -/
noncomputable def stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    HilbertSchmidtOp ℂ H H :=
  ⟨stateRpow ω (1 / 2), stateRpow_half_mem_hilbertSchmidt hω⟩

/-- Unfolding identity for `stateSqrtHS`. -/
theorem stateSqrtHS_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    stateSqrtHS ω hω = ⟨stateRpow ω (1 / 2), stateRpow_half_mem_hilbertSchmidt hω⟩ := (rfl)

/-- The underlying bounded operator of `stateSqrtHS ω hω` is `stateRpow ω (1 / 2)`. -/
@[simp, grind =]
theorem toContinuousLinearMap_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    (stateSqrtHS ω hω).toContinuousLinearMap = stateRpow ω (1 / 2) := (rfl)

/-- `stateSqrtHS ω hω` is self-adjoint in the Hilbert–Schmidt star algebra. -/
theorem isSelfAdjoint_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    IsSelfAdjoint (stateSqrtHS ω hω) := by
  rw [IsSelfAdjoint]
  apply OperatorGauge.Carrier.ext
  rw [HilbertSchmidtOp.toContinuousLinearMap_star, toContinuousLinearMap_stateSqrtHS]
  exact (isSelfAdjoint_stateRpow hω (by norm_num)).adjoint_eq

/-- The squared Hilbert–Schmidt norm of `ω^{1/2}` equals the trace norm `‖ω‖`. -/
theorem norm_sq_stateSqrtHS_eq_norm (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    ‖stateSqrtHS ω hω‖ ^ 2 = ‖ω‖ := by
  have hnorm : ‖stateSqrtHS ω hω‖ = ‖ω‖ ^ (1 / 2 : ℝ) := by
    rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply, toContinuousLinearMap_stateSqrtHS,
      gauge_hilbertSchmidt_stateRpow_half hω, ← ENNReal.toReal_rpow, toReal_eNorm]
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ω)]; norm_num

/-- The squared Hilbert–Schmidt norm of `ω^{1/2}` equals `Re Tr(ω)`. -/
theorem norm_sq_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    ‖stateSqrtHS ω hω‖ ^ 2 = (traceClassTraceCLM ℂ H ω).re := by
  rw [norm_sq_stateSqrtHS_eq_norm, hω.norm_eq_re_traceClassTraceCLM]

/-- For a density state `ω`, `‖ω^{1/2}‖₂ = 1`. -/
theorem norm_stateSqrtHS_of_isDensityState {ω : TraceClassEnd H} (hω : IsDensityState ω) :
    ‖stateSqrtHS ω (isDensityState_iff.1 hω).1‖ = 1 := by
  have hsq : ‖stateSqrtHS ω (isDensityState_iff.1 hω).1‖ ^ 2 = 1 := by
    rw [norm_sq_stateSqrtHS_eq_norm, hω.norm_eq_one]
  nlinarith [norm_nonneg (stateSqrtHS ω (isDensityState_iff.1 hω).1)]

/-! ### 4. Symmetric KMS Inner Product -/

private theorem quarter_comp_quarter_mem_hs {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω)
    (X : H →L[ℂ] H) :
    stateRpow ω (1 / 4) ∘L X ∘L stateRpow ω (1 / 4) ∈
      ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
  have h4 := stateRpow_quarter_mem_schatten_four hω
  have hcomp := comp_mem_finiteSubmodule_schatten (p := 4) (q := 4) (r := 2)
    (by norm_num) (by norm_num) one_le_two (by norm_num) (comp_right_mem_finiteSubmodule h4 X) h4
  rw [schatten_two] at hcomp
  simpa [ContinuousLinearMap.comp_assoc] using hcomp

/-- The symmetric KMS inner product `⟨X, Y⟩_ω = Tr(ω^{1/2} X† ω^{1/2} Y)` on bounded operators,
defined as the Hilbert–Schmidt inner product of `X ω^{1/2}` and `ω^{1/2} Y`. -/
noncomputable def kmsInner (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (X Y : H →L[ℂ] H) : ℂ :=
  ⟪(⟨X ∘L stateRpow ω (1 / 2),
      comp_left_mem_finiteSubmodule X (stateRpow_half_mem_hilbertSchmidt hω)⟩ :
      HilbertSchmidtOp ℂ H H),
    (⟨stateRpow ω (1 / 2) ∘L Y,
      comp_right_mem_finiteSubmodule (stateRpow_half_mem_hilbertSchmidt hω) Y⟩ :
      HilbertSchmidtOp ℂ H H)⟫_ℂ

/-- Unfolding identity for `kmsInner`. -/
theorem kmsInner_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) (X Y : H →L[ℂ] H) :
    kmsInner ω hω X Y =
      ⟪(⟨X ∘L stateRpow ω (1 / 2),
          comp_left_mem_finiteSubmodule X (stateRpow_half_mem_hilbertSchmidt hω)⟩ :
          HilbertSchmidtOp ℂ H H),
        (⟨stateRpow ω (1 / 2) ∘L Y,
          comp_right_mem_finiteSubmodule (stateRpow_half_mem_hilbertSchmidt hω) Y⟩ :
          HilbertSchmidtOp ℂ H H)⟫_ℂ := (rfl)

/-- Trace representation `kmsInner ω hω X Y = Tr(ω^{1/2} X† ω^{1/2} Y)`. -/
theorem kmsInner_eq_trace (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) (X Y : H →L[ℂ] H) :
    kmsInner ω hω X Y =
      (stateRpow ω (1 / 2) ∘L ContinuousLinearMap.adjoint X ∘L
        stateRpow ω (1 / 2) ∘L Y).operatorTrace := by
  rw [kmsInner_def, HilbertSchmidtOp.inner_def, ← ContinuousLinearMap.operatorTrace_adjoint_comp]
  have hsa := (isSelfAdjoint_stateRpow hω (s := 1 / 2) (by norm_num)).adjoint_eq
  dsimp only
  rw [ContinuousLinearMap.adjoint_comp, hsa, ContinuousLinearMap.comp_assoc]

private theorem kmsInner_eq_inner_quarter (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (X Y : H →L[ℂ] H) :
    kmsInner ω hω X Y =
      ⟪(⟨stateRpow ω (1 / 4) ∘L X ∘L stateRpow ω (1 / 4),
          quarter_comp_quarter_mem_hs hω X⟩ : HilbertSchmidtOp ℂ H H),
        (⟨stateRpow ω (1 / 4) ∘L Y ∘L stateRpow ω (1 / 4),
          quarter_comp_quarter_mem_hs hω Y⟩ : HilbertSchmidtOp ℂ H H)⟫_ℂ := by
  obtain ⟨s, b, μ, hμ_nonneg, hb_rpow⟩ := exists_eigenbasis_rpow hω
  rw [kmsInner_def, HilbertSchmidtOp.inner_eq_tsum _ _ b, HilbertSchmidtOp.inner_eq_tsum _ _ b]
  refine tsum_congr fun i ↦ ?_
  have h12 := hb_rpow (1 / 2) (by norm_num) i
  have h14 := hb_rpow (1 / 4) (by norm_num) i
  have hpow : μ i ^ (1 / 4 : ℝ) * μ i ^ (1 / 4 : ℝ) = μ i ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' (hμ_nonneg i) (by norm_num)]; norm_num
  have hq_sa := (isSelfAdjoint_stateRpow hω (s := 1 / 4) (by norm_num)).adjoint_eq
  have hsplit : stateRpow ω (1 / 2) (Y (b i)) =
      stateRpow ω (1 / 4) (stateRpow ω (1 / 4) (Y (b i))) := by
    rw [← stateRpow_quarter_mul_self hω, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.comp_apply, stateRpow_apply, h12, h14, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  simp only [← stateRpow_apply]
  rw [hsplit, ← ContinuousLinearMap.adjoint_inner_left (stateRpow ω (1 / 4)),
    hq_sa, ← mul_assoc, ← Complex.ofReal_mul, hpow]

/-- Conjugate symmetry of the KMS inner product. -/
theorem kmsInner_conj_symm (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) (X Y : H →L[ℂ] H) :
    star (kmsInner ω hω X Y) = kmsInner ω hω Y X := by
  rw [kmsInner_eq_inner_quarter ω hω X Y, kmsInner_eq_inner_quarter ω hω Y X,
    RCLike.star_def, inner_conj_symm]

/-- Positive semidefiniteness of the KMS inner product. -/
theorem kmsInner_self_nonneg (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) (X : H →L[ℂ] H) :
    0 ≤ (kmsInner ω hω X X).re := by
  rw [kmsInner_eq_inner_quarter ω hω X X]
  exact RCLike.re_to_complex ▸ inner_self_nonneg (𝕜 := ℂ)

/-- Right additivity of the KMS inner product. -/
theorem kmsInner_add_right (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (X Y₁ Y₂ : H →L[ℂ] H) :
    kmsInner ω hω X (Y₁ + Y₂) = kmsInner ω hω X Y₁ + kmsInner ω hω X Y₂ := by
  rw [kmsInner_def, kmsInner_def, kmsInner_def, ← inner_add_right]
  congr 1; exact OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ _ _)

/-- Right scalar homogeneity of the KMS inner product. -/
theorem kmsInner_smul_right (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (X Y : H →L[ℂ] H) (c : ℂ) : kmsInner ω hω X (c • Y) = c * kmsInner ω hω X Y := by
  rw [kmsInner_def, kmsInner_def, ← inner_smul_right]
  congr 1; apply OperatorGauge.Carrier.ext; simp

/-- Linearity of the KMS inner product in its second argument. -/
theorem kmsInner_linear_right (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (X Y₁ Y₂ : H →L[ℂ] H) (c : ℂ) :
    kmsInner ω hω X (c • Y₁ + Y₂) = c * kmsInner ω hω X Y₁ + kmsInner ω hω X Y₂ := by
  rw [kmsInner_add_right, kmsInner_smul_right]

/-- Normalization of the KMS inner product at the identity operator: `⟨1, 1⟩_ω = Tr(ω)`. -/
theorem kmsInner_one_one (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    kmsInner ω hω 1 1 = traceClassTraceCLM ℂ H ω := by
  have h1 : (⟨(1 : H →L[ℂ] H) ∘L stateRpow ω (1 / 2),
      comp_left_mem_finiteSubmodule 1 (stateRpow_half_mem_hilbertSchmidt hω)⟩ :
      HilbertSchmidtOp ℂ H H) = stateSqrtHS ω hω := by
    apply OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.one_def]
  have h2 : (⟨stateRpow ω (1 / 2) ∘L (1 : H →L[ℂ] H),
      comp_right_mem_finiteSubmodule (stateRpow_half_mem_hilbertSchmidt hω) 1⟩ :
      HilbertSchmidtOp ℂ H H) = stateSqrtHS ω hω := by
    apply OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.one_def]
  rw [kmsInner_def, h1, h2, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.ofReal_eq_complex_ofReal, norm_sq_stateSqrtHS_eq_norm,
    hω.traceClassTraceCLM_eq_ofReal_norm]

/-- For a density state `ω`, `⟨1, 1⟩_ω = 1`. -/
theorem kmsInner_one_one_of_isDensityState {ω : TraceClassEnd H} (hω : IsDensityState ω) :
    kmsInner ω (isDensityState_iff.1 hω).1 1 1 = 1 := by
  rw [kmsInner_one_one, (isDensityState_iff.1 hω).2]

/-! ### 5. Contractive KMS Embedding `𝒯₂(H) →L[ℂ] 𝒯₁(H)` -/

/-- For a positive trace-class operator `ω` and any Hilbert–Schmidt operator `x`, the sandwich
`ω^{1/4} x ω^{1/4}` belongs to the trace-class ideal. -/
theorem kmsEmbedding_mem_traceClass {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4) ∈
      ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have h4 := stateRpow_quarter_mem_schatten_four hω
  have h2 : x.toContinuousLinearMap ∈
      ((schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule := by
    rw [schatten_two]; exact x.mem_finiteSubmodule
  have hstep1 := comp_mem_finiteSubmodule_schatten (p := 4) (q := 2) (r := 4 / 3)
    (by norm_num) one_le_two (by norm_num) (by norm_num) h4 h2
  have hstep2 := comp_mem_finiteSubmodule_schatten (p := 4 / 3) (q := 4) (r := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) hstep1 h4
  rw [schatten_one] at hstep2
  simpa [ContinuousLinearMap.comp_assoc] using hstep2

private theorem kmsEmbedding_gauge_le {ω : TraceClassEnd H} (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    (traceClass ℂ).gauge (stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4)) ≤
      ‖ω‖ₑ ^ (1 / 2 : ℝ) * ‖x‖ₑ := by
  have h1 := gauge_schatten_comp_le (𝕜 := ℂ) (p := 4 / 3) (q := 4) (r := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap) (stateRpow ω (1 / 4))
  have h2 := gauge_schatten_comp_le (𝕜 := ℂ) (p := 4) (q := 2) (r := 4 / 3)
    (by norm_num) one_le_two (by norm_num) (by norm_num)
    (stateRpow ω (1 / 4)) x.toContinuousLinearMap
  rw [schatten_one] at h1; rw [schatten_two] at h2
  have h4 := gauge_schatten_four_stateRpow_quarter hω
  have hx : (hilbertSchmidt ℂ).gauge x.toContinuousLinearMap = ‖x‖ₑ := by
    rw [← operatorGauge_apply, OperatorGauge.Carrier.enorm_eq_gauge]
  have hpow : ‖ω‖ₑ ^ (1 / 4 : ℝ) * ‖ω‖ₑ ^ (1 / 4 : ℝ) = ‖ω‖ₑ ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖ω‖ₑ) (1 / 4) (1 / 4) (by norm_num) (by norm_num)]
    congr 1; norm_num
  calc (traceClass ℂ).gauge
          (stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4))
      = (traceClass ℂ).gauge
          ((stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap) ∘L stateRpow ω (1 / 4)) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ ≤ (schatten ℂ (4 / 3) (by norm_num)).gauge
          (stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap) * ‖ω‖ₑ ^ (1 / 4 : ℝ) := by
        rwa [h4] at h1
    _ ≤ (‖ω‖ₑ ^ (1 / 4 : ℝ) * ‖x‖ₑ) * ‖ω‖ₑ ^ (1 / 4 : ℝ) := by gcongr; rwa [h4, hx] at h2
    _ = (‖ω‖ₑ ^ (1 / 4 : ℝ) * ‖ω‖ₑ ^ (1 / 4 : ℝ)) * ‖x‖ₑ := by ring
    _ = ‖ω‖ₑ ^ (1 / 2 : ℝ) * ‖x‖ₑ := by rw [hpow]

/-- The symmetric KMS embedding `ι₂(x) = ω^{1/4} x ω^{1/4}` mapping Hilbert–Schmidt operators
continuously into trace-class operators. -/
noncomputable def kmsEmbedding (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    HilbertSchmidtOp ℂ H H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4),
          kmsEmbedding_mem_traceClass hω x⟩
      map_add' := fun x y ↦ OperatorGauge.Carrier.ext <| by
        simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c x ↦ OperatorGauge.Carrier.ext <| by
        simp [ContinuousLinearMap.smul_comp] }
    (Real.sqrt ‖ω‖) fun x ↦ by
      rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply]
      have hfin : ‖ω‖ₑ ^ (1 / 2 : ℝ) * ‖x‖ₑ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top).ne
          eNorm_ne_top
      have hle := ENNReal.toReal_mono hfin (kmsEmbedding_gauge_le hω x)
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, toReal_eNorm,
        ← Real.sqrt_eq_rpow] at hle

/-- Unfolding identity for `kmsEmbedding`. -/
theorem kmsEmbedding_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    kmsEmbedding ω hω x =
      ⟨stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4),
        kmsEmbedding_mem_traceClass hω x⟩ := (rfl)

/-- The underlying bounded operator of `kmsEmbedding ω hω x` is `ω^{1/4} x ω^{1/4}`. -/
@[simp, grind =]
theorem toContinuousLinearMap_kmsEmbedding (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    (kmsEmbedding ω hω x).toContinuousLinearMap =
      stateRpow ω (1 / 4) ∘L x.toContinuousLinearMap ∘L stateRpow ω (1 / 4) := (rfl)

/-- Operator-norm bound `‖ι₂‖ ≤ √‖ω‖₁`. -/
theorem norm_kmsEmbedding_le (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    ‖kmsEmbedding ω hω‖ ≤ Real.sqrt ‖ω‖ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Pointwise trace-norm bound `‖ι₂(x)‖₁ ≤ √‖ω‖₁ · ‖x‖₂`. -/
theorem norm_kmsEmbedding_apply_le (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) : ‖kmsEmbedding ω hω x‖ ≤ Real.sqrt ‖ω‖ * ‖x‖ :=
  ((kmsEmbedding ω hω).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_kmsEmbedding_le ω hω) (norm_nonneg x))

/-- For a density state `ω`, the KMS embedding is a contraction: `‖ι₂‖ ≤ 1`. -/
theorem norm_kmsEmbedding_le_one {ω : TraceClassEnd H} (hω : IsDensityState ω) :
    ‖kmsEmbedding ω (isDensityState_iff.1 hω).1‖ ≤ 1 := by
  simpa [hω.norm_eq_one] using norm_kmsEmbedding_le ω (isDensityState_iff.1 hω).1

/-- For a density state `ω`, `‖ι₂(x)‖₁ ≤ ‖x‖₂` for all `x ∈ 𝒯₂(H)`. -/
theorem norm_kmsEmbedding_apply_le_of_isDensityState {ω : TraceClassEnd H} (hω : IsDensityState ω)
    (x : HilbertSchmidtOp ℂ H H) :
    ‖kmsEmbedding ω (isDensityState_iff.1 hω).1 x‖ ≤ ‖x‖ := by
  simpa [hω.norm_eq_one] using
    norm_kmsEmbedding_apply_le ω (isDensityState_iff.1 hω).1 x

/-- The KMS embedding maps `ω^{1/2}` to `ω`. -/
@[simp]
theorem kmsEmbedding_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    kmsEmbedding ω hω (stateSqrtHS ω hω) = ω := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_kmsEmbedding, toContinuousLinearMap_stateSqrtHS,
    ← stateRpow_add hω (by norm_num) (by norm_num),
    ← stateRpow_add hω (by norm_num) (by norm_num)]
  have h1 : (1 / 4 : ℝ) + (1 / 2 + 1 / 4) = 1 := by norm_num
  rw [h1, stateRpow_def, CFC.rpow_one _ (isTraceClassPositive_iff_nonneg.1 hω)]

/-- For a faithful density state `ω`, the KMS embedding `ι₂` is injective. -/
theorem kmsEmbedding_injective {ω : TraceClassEnd H} (hω : IsFaithfulDensityState ω) :
    Function.Injective (kmsEmbedding ω hω.isTraceClassPositive) := by
  intro x y hxy
  have hclm := congrArg OperatorGauge.Carrier.toContinuousLinearMap hxy
  simp only [toContinuousLinearMap_kmsEmbedding] at hclm
  apply OperatorGauge.Carrier.ext
  have heq : x.toContinuousLinearMap.comp (stateRpow ω (1 / 4)) =
      y.toContinuousLinearMap.comp (stateRpow ω (1 / 4)) := by
    ext v
    apply stateRpow_quarter_injective hω
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f : H →L[ℂ] H ↦ f v) hclm
  exact DFunLike.coe_injective <| (stateRpow_quarter_denseRange hω).equalizer
    x.toContinuousLinearMap.continuous y.toContinuousLinearMap.continuous
    (funext fun v ↦ congrArg (fun f : H →L[ℂ] H ↦ f v) heq)

/-- Trace identity `Tr(ι₂(x)) = ⟪ω^{1/2}, x⟫₂` for every Hilbert–Schmidt operator `x`. -/
theorem traceClassTraceCLM_kmsEmbedding (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    traceClassTraceCLM ℂ H (kmsEmbedding ω hω x) = ⟪stateSqrtHS ω hω, x⟫_ℂ := by
  obtain ⟨s, b, μ, hμ_nonneg, hb_rpow⟩ := exists_eigenbasis_rpow hω
  rw [TauCeti.traceClassTraceCLM_apply,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (kmsEmbedding ω hω x).mem_finiteSubmodule b, HilbertSchmidtOp.inner_eq_tsum _ _ b]
  refine tsum_congr fun i ↦ ?_
  have h12 := hb_rpow (1 / 2) (by norm_num) i
  have h14 := hb_rpow (1 / 4) (by norm_num) i
  have hpow : μ i ^ (1 / 4 : ℝ) * μ i ^ (1 / 4 : ℝ) = μ i ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' (hμ_nonneg i) (by norm_num)]; norm_num
  have hq_sa := (isSelfAdjoint_stateRpow hω (s := 1 / 4) (by norm_num)).adjoint_eq
  rw [toContinuousLinearMap_kmsEmbedding, toContinuousLinearMap_stateSqrtHS]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left (stateRpow ω (1 / 4)), hq_sa, stateRpow_apply,
    stateRpow_apply, h14, h12, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, hpow, inner_smul_left, Complex.conj_ofReal]

/-! ### 6. Boltzmann Symbol and Boltzmann Operator -/

/-- The bounded Borel symbol `r ↦ exp(-β · max(r, -h₀))` on `ℝ` for `β ≥ 0`. -/
noncomputable def boltzmannSymbol (β h₀ : ℝ) (hβ : 0 ≤ β) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (Real.exp (-β * max r (-h₀)) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.max measurable_const))))
    ⟨Real.exp (β * h₀), (Real.exp_pos _).le, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [le_max_right r (-h₀)])⟩

/-- Unfolding identity for `boltzmannSymbol`. -/
theorem boltzmannSymbol_def (β h₀ : ℝ) (hβ : 0 ≤ β) :
    boltzmannSymbol β h₀ hβ =
      BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (Real.exp (-β * max r (-h₀)) : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_id.max measurable_const))))
        ⟨Real.exp (β * h₀), (Real.exp_pos _).le, fun r ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by nlinarith [le_max_right r (-h₀)])⟩ := (rfl)

/-- Pointwise evaluation of `boltzmannSymbol`. -/
@[simp, grind =]
theorem boltzmannSymbol_apply (β h₀ : ℝ) (hβ : 0 ≤ β) (r : ℝ) :
    boltzmannSymbol β h₀ hβ r = (Real.exp (-β * max r (-h₀)) : ℂ) := by
  rw [boltzmannSymbol_def, BoundedBorelFunction.ofFunction_apply]

/-- At `β = 0`, `boltzmannSymbol` is the constant function `1`. -/
@[simp]
theorem boltzmannSymbol_zero (h₀ : ℝ) : boltzmannSymbol 0 h₀ le_rfl = 1 := by ext r; simp

/-- Multiplicative semigroup law for `boltzmannSymbol`. -/
theorem boltzmannSymbol_add (h₀ : ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    boltzmannSymbol (β₁ + β₂) h₀ (add_nonneg hβ₁ hβ₂) =
      boltzmannSymbol β₁ h₀ hβ₁ * boltzmannSymbol β₂ h₀ hβ₂ := by
  ext r
  simp only [boltzmannSymbol_apply, BoundedBorelFunction.mul_apply, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring

/-- `boltzmannSymbol` is self-adjoint (real-valued). -/
@[simp]
theorem star_boltzmannSymbol (β h₀ : ℝ) (hβ : 0 ≤ β) :
    star (boltzmannSymbol β h₀ hβ) = boltzmannSymbol β h₀ hβ := by
  ext r
  rw [BoundedBorelFunction.star_apply, boltzmannSymbol_apply, Complex.star_def, Complex.conj_ofReal]

section Boltzmann

variable (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ) (h_lb : T.HasLowerBound (-h₀))

/-- The Boltzmann operator `e^{-β T}` of a lower-bounded self-adjoint operator `T` with
`T ≥ -h₀`, defined via the Borel functional calculus of `T.realSpectralPVM hT`. -/
noncomputable def boltzmannOperator (β : ℝ) (hβ : 0 ≤ β) : H →L[ℂ] H :=
  let _ := h_lb; (T.realSpectralPVM hT).integral (boltzmannSymbol β h₀ hβ)

/-- Unfolding identity for `boltzmannOperator`. -/
theorem boltzmannOperator_def (β : ℝ) (hβ : 0 ≤ β) :
    boltzmannOperator T hT h₀ h_lb β hβ =
      (T.realSpectralPVM hT).integral (boltzmannSymbol β h₀ hβ) := (rfl)

/-- The Boltzmann operator `e^{-β T}` is self-adjoint. -/
theorem isSelfAdjoint_boltzmannOperator (β : ℝ) (hβ : 0 ≤ β) :
    IsSelfAdjoint (boltzmannOperator T hT h₀ h_lb β hβ) := by
  rw [IsSelfAdjoint, boltzmannOperator_def, ← map_star, star_boltzmannSymbol]

/-- The Boltzmann operator `e^{-β T}` is nonnegative (`0 ≤ e^{-β T}`). -/
theorem boltzmannOperator_nonneg (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ boltzmannOperator T hT h₀ h_lb β hβ := by
  have hhalf : 0 ≤ β / 2 := div_nonneg hβ (by norm_num)
  have hmul : boltzmannSymbol β h₀ hβ =
      star (boltzmannSymbol (β / 2) h₀ hhalf) * boltzmannSymbol (β / 2) h₀ hhalf := by
    rw [star_boltzmannSymbol, ← boltzmannSymbol_add h₀ hhalf hhalf]; congr 1; ring
  rw [boltzmannOperator_def, hmul, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- Operator-norm bound `‖e^{-β T}‖ ≤ e^{β h₀}`. -/
theorem norm_boltzmannOperator_le (β : ℝ) (hβ : 0 ≤ β) :
    ‖boltzmannOperator T hT h₀ h_lb β hβ‖ ≤ Real.exp (β * h₀) := by
  rw [boltzmannOperator_def]
  refine (T.realSpectralPVM hT).norm_integral_le (Real.exp_pos _).le fun r ↦ ?_
  rw [boltzmannSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith [le_max_right r (-h₀)])

/-- At `β = 0`, the Boltzmann operator is the identity `1`. -/
@[simp]
theorem boltzmannOperator_zero : boltzmannOperator T hT h₀ h_lb 0 le_rfl = 1 := by
  rw [boltzmannOperator_def, boltzmannSymbol_zero, map_one]

/-- Semigroup law `e^{-(β₁ + β₂) T} = e^{-β₁ T} ∘ e^{-β₂ T}`. -/
theorem boltzmannOperator_add {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    boltzmannOperator T hT h₀ h_lb (β₁ + β₂) (add_nonneg hβ₁ hβ₂) =
      boltzmannOperator T hT h₀ h_lb β₁ hβ₁ ∘L boltzmannOperator T hT h₀ h_lb β₂ hβ₂ := by
  rw [boltzmannOperator_def, boltzmannSymbol_add h₀ hβ₁ hβ₂, map_mul]; rfl

/-- The Boltzmann operator `e^{-β T}` is injective. -/
theorem boltzmannOperator_injective (β : ℝ) (hβ : 0 ≤ β) :
    Function.Injective (boltzmannOperator T hT h₀ h_lb β hβ) := by
  intro x y hxy
  have h0 : boltzmannOperator T hT h₀ h_lb β hβ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [boltzmannOperator_def, ProjValMeasure.integral_apply_eq_zero_iff] at h0
  have hae : (T.realSpectralPVM hT).diag (x - y) Set.univ = 0 := by
    have hsub : Set.univ ⊆ {r : ℝ | boltzmannSymbol β h₀ hβ r ≠ 0} := fun r _ ↦ by
      rw [Set.mem_ofPred_eq, boltzmannSymbol_apply]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hzero :
        (T.realSpectralPVM hT).diag (x - y) {r : ℝ | boltzmannSymbol β h₀ hβ r ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, MeasureTheory.ae_iff] using h0
    exact MeasureTheory.measure_mono_null hsub hzero
  rw [ProjValMeasure.diag_univ] at hae
  exact sub_eq_zero.mp (eNorm_eq_zero.mp
    (by simpa [pow_eq_zero_iff (by norm_num : 2 ≠ 0)] using hae))

/-- Action of the Boltzmann operator on an orthonormal eigenbasis of `T`. -/
theorem boltzmannOperator_apply_eigenbasis {ι : Type*} (β : ℝ) (hβ : 0 ≤ β)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ T.domain, T ⟨e i, h⟩ = (Λ i : ℂ) • e i) (i : ι) :
    boltzmannOperator T hT h₀ h_lb β hβ (e i) = (Real.exp (-β * Λ i) : ℂ) • e i := by
  rw [boltzmannOperator_def, LinearPMap.integral_realSpectralPVM_eigenbasis hT e he,
    boltzmannSymbol_apply]
  obtain ⟨hi, hTe⟩ := he i
  have hge : -h₀ ≤ Λ i := by
    have h1 := h_lb.le_re_inner ⟨e i, hi⟩
    rw [hTe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i] at h1
    simpa using h1
  rw [max_eq_left hge]

/-! ### 7. Gibbs Trace-Class Operators, Partition Function, and Gibbs Density State -/

/-- A lower-bounded self-adjoint operator `T` is **Gibbs trace-class** (satisfies the Gibbs
hypothesis) if `e^{-β T}` is trace-class for every inverse temperature `β > 0`. -/
def IsGibbsTraceClass : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β),
    boltzmannOperator T hT h₀ h_lb β hβ.le ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule

/-- Unfolding identity for `IsGibbsTraceClass`. -/
theorem isGibbsTraceClass_def :
    IsGibbsTraceClass T hT h₀ h_lb ↔
      ∀ (β : ℝ) (hβ : 0 < β),
        boltzmannOperator T hT h₀ h_lb β hβ.le ∈
          ((traceClass ℂ).operatorGauge H H).finiteSubmodule := (Iff.rfl)

/-- Characterization of `IsGibbsTraceClass`. -/
@[grind =]
theorem isGibbsTraceClass_iff {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T} {h₀ : ℝ}
    {h_lb : T.HasLowerBound (-h₀)} :
    IsGibbsTraceClass T hT h₀ h_lb ↔
      ∀ (β : ℝ) (hβ : 0 < β),
        boltzmannOperator T hT h₀ h_lb β hβ.le ∈
          ((traceClass ℂ).operatorGauge H H).finiteSubmodule := (Iff.rfl)

/-- Every lower-bounded self-adjoint operator on a finite-dimensional Hilbert space is Gibbs
trace-class. -/
theorem isGibbsTraceClass_of_finiteDimensional [FiniteDimensional ℂ H] :
    IsGibbsTraceClass T hT h₀ h_lb := by
  intro β hβ
  have h1 := (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional
    (boltzmannOperator T hT h₀ h_lb β hβ.le)).comp_mem_traceClass
    (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (1 : H →L[ℂ] H))
  simpa [ContinuousLinearMap.one_def] using h1

/-- A lower-bounded self-adjoint operator admitting an orthonormal eigenbasis `{e i}` with
eigenvalues `Λ i` such that `∑ i, exp (-β * Λ i) < ∞` for every `β > 0` is Gibbs
trace-class. -/
theorem isGibbsTraceClass_of_eigenbasis_summable {ι : Type*} (e : HilbertBasis ι ℂ H)
    {Λ : ι → ℝ} (he : ∀ i, ∃ h : e i ∈ T.domain, T ⟨e i, h⟩ = (Λ i : ℂ) • e i)
    (hsum : ∀ β : ℝ, 0 < β → Summable fun i ↦ Real.exp (-β * Λ i)) :
    IsGibbsTraceClass T hT h₀ h_lb := by
  intro β hβ
  have hβ2 : 0 < β / 2 := half_pos hβ
  have hsplit : boltzmannOperator T hT h₀ h_lb β hβ.le =
      boltzmannOperator T hT h₀ h_lb (β / 2) hβ2.le ∘L
        boltzmannOperator T hT h₀ h_lb (β / 2) hβ2.le := by
    have h := boltzmannOperator_add T hT h₀ h_lb hβ2.le hβ2.le
    simpa [add_halves] using h
  have hHS : (boltzmannOperator T hT h₀ h_lb (β / 2) hβ2.le).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    have hnorm : (fun i ↦ ‖boltzmannOperator T hT h₀ h_lb (β / 2) hβ2.le (e i)‖ ^ 2) =
        fun i ↦ Real.exp (-β * Λ i) := by
      ext i
      rw [boltzmannOperator_apply_eigenbasis T hT h₀ h_lb (β / 2) hβ2.le e he i,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        e.orthonormal.norm_eq_one, mul_one, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hnorm]
    exact hsum β hβ
  rw [hsplit]
  exact hHS.comp_mem_traceClass hHS

/-- The Boltzmann operator `e^{-β T}` packaged as an element of
`PaperLib.OperatorIdeal.TraceClassEnd H`. -/
noncomputable def boltzmannTraceClass (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) : TraceClassEnd H :=
  ⟨boltzmannOperator T hT h₀ h_lb β hβ.le, (isGibbsTraceClass_iff.1 hG) β hβ⟩

/-- Unfolding identity for `boltzmannTraceClass`. -/
theorem boltzmannTraceClass_def (hG : IsGibbsTraceClass T hT h₀ h_lb) (β : ℝ) (hβ : 0 < β) :
    boltzmannTraceClass T hT h₀ h_lb hG β hβ =
      ⟨boltzmannOperator T hT h₀ h_lb β hβ.le, (isGibbsTraceClass_iff.1 hG) β hβ⟩ := (rfl)

/-- The underlying bounded operator of `boltzmannTraceClass` is `boltzmannOperator`. -/
@[simp, grind =]
theorem toContinuousLinearMap_boltzmannTraceClass (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) :
    (boltzmannTraceClass T hT h₀ h_lb hG β hβ).toContinuousLinearMap =
      boltzmannOperator T hT h₀ h_lb β hβ.le := (rfl)

/-- `boltzmannTraceClass` is a positive trace-class operator. -/
theorem isTraceClassPositive_boltzmannTraceClass (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) :
    IsTraceClassPositive (boltzmannTraceClass T hT h₀ h_lb hG β hβ) :=
  isTraceClassPositive_iff_nonneg.2 (boltzmannOperator_nonneg T hT h₀ h_lb β hβ.le)

/-- The partition function `Z(β) = Re Tr(e^{-β T})`. -/
noncomputable def partitionFunction (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) : ℝ :=
  (traceClassTraceCLM ℂ H (boltzmannTraceClass T hT h₀ h_lb hG β hβ)).re

/-- Unfolding identity for `partitionFunction`. -/
theorem partitionFunction_def (hG : IsGibbsTraceClass T hT h₀ h_lb) (β : ℝ) (hβ : 0 < β) :
    partitionFunction T hT h₀ h_lb hG β hβ =
      (traceClassTraceCLM ℂ H (boltzmannTraceClass T hT h₀ h_lb hG β hβ)).re := (rfl)

/-- On any nontrivial Hilbert space, the partition function `Z(β)` is strictly positive. -/
theorem partitionFunction_pos [Nontrivial H] (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) : 0 < partitionFunction T hT h₀ h_lb hG β hβ := by
  have hpos := isTraceClassPositive_boltzmannTraceClass T hT h₀ h_lb hG β hβ
  rw [partitionFunction_def, ← hpos.norm_eq_re_traceClassTraceCLM]
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hne : boltzmannTraceClass T hT h₀ h_lb hG β hβ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun ρ : TraceClassEnd H ↦ ρ.toContinuousLinearMap x) h0
    simp only [toContinuousLinearMap_boltzmannTraceClass,
      OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply] at h1
    exact hx (boltzmannOperator_injective T hT h₀ h_lb β hβ.le (h1.trans (map_zero _).symm))
  exact norm_pos_iff.mpr hne

/-- The Gibbs density state `σ_β = Z(β)⁻¹ e^{-β T}` in
`PaperLib.OperatorIdeal.TraceClassEnd H`. -/
noncomputable def gibbsDensityState (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) : TraceClassEnd H :=
  ((partitionFunction T hT h₀ h_lb hG β hβ : ℂ)⁻¹) • boltzmannTraceClass T hT h₀ h_lb hG β hβ

/-- Unfolding identity for `gibbsDensityState`. -/
theorem gibbsDensityState_def (hG : IsGibbsTraceClass T hT h₀ h_lb) (β : ℝ) (hβ : 0 < β) :
    gibbsDensityState T hT h₀ h_lb hG β hβ =
      ((partitionFunction T hT h₀ h_lb hG β hβ : ℂ)⁻¹) •
        boltzmannTraceClass T hT h₀ h_lb hG β hβ := (rfl)

/-- The underlying bounded operator of `gibbsDensityState`. -/
@[simp, grind =]
theorem toContinuousLinearMap_gibbsDensityState (hG : IsGibbsTraceClass T hT h₀ h_lb)
    (β : ℝ) (hβ : 0 < β) :
    (gibbsDensityState T hT h₀ h_lb hG β hβ).toContinuousLinearMap =
      ((partitionFunction T hT h₀ h_lb hG β hβ : ℂ)⁻¹) •
        boltzmannOperator T hT h₀ h_lb β hβ.le := (rfl)

/-- On any nontrivial Hilbert space, the Gibbs density state is a faithful density state. -/
theorem isFaithfulDensityState_gibbsDensityState [Nontrivial H]
    (hG : IsGibbsTraceClass T hT h₀ h_lb) (β : ℝ) (hβ : 0 < β) :
    IsFaithfulDensityState (gibbsDensityState T hT h₀ h_lb hG β hβ) := by
  set Z := partitionFunction T hT h₀ h_lb hG β hβ
  have hZ : 0 < Z := partitionFunction_pos T hT h₀ h_lb hG β hβ
  have hBpos := isTraceClassPositive_boltzmannTraceClass T hT h₀ h_lb hG β hβ
  have hsmul_real : ((Z : ℂ)⁻¹) • boltzmannTraceClass T hT h₀ h_lb hG β hβ =
      Z⁻¹ • boltzmannTraceClass T hT h₀ h_lb hG β hβ := by
    rw [← algebraMap_smul ℂ Z⁻¹, Complex.coe_algebraMap, Complex.ofReal_inv]
  rw [isFaithfulDensityState_iff, isDensityState_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [gibbsDensityState_def, hsmul_real]
    exact hBpos.smul_of_nonneg (inv_nonneg.mpr hZ.le)
  · rw [gibbsDensityState_def, map_smul, smul_eq_mul, hBpos.traceClassTraceCLM_eq_ofReal_norm,
      hBpos.norm_eq_re_traceClassTraceCLM]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne')
  · intro x hx
    rw [toContinuousLinearMap_gibbsDensityState, smul_apply] at hx
    have hBx := (smul_eq_zero.mp hx).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne'))
    exact boltzmannOperator_injective T hT h₀ h_lb β hβ.le (hBx.trans (map_zero _).symm)

end Boltzmann

/-! ### 8. Bohr Frequencies, Point Spectral Projections, and Order Intervals -/

/-- The set of **Bohr frequencies** of `T`: all pairwise differences `E₁ - E₂` of real spectral
values of `T`. -/
def bohrFrequencies (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {ν | ∃ E₁ ∈ T.realSpectrum, ∃ E₂ ∈ T.realSpectrum, ν = E₁ - E₂}

omit [CompleteSpace H] in
/-- Unfolding identity for `bohrFrequencies`. -/
theorem bohrFrequencies_def (T : H →ₗ.[ℂ] H) :
    bohrFrequencies T = {ν | ∃ E₁ ∈ T.realSpectrum, ∃ E₂ ∈ T.realSpectrum, ν = E₁ - E₂} := (rfl)

omit [CompleteSpace H] in
/-- Membership characterization for `bohrFrequencies`. -/
@[grind =]
theorem mem_bohrFrequencies_iff (T : H →ₗ.[ℂ] H) (ν : ℝ) :
    ν ∈ bohrFrequencies T ↔ ∃ E₁ ∈ T.realSpectrum, ∃ E₂ ∈ T.realSpectrum, ν = E₁ - E₂ := (Iff.rfl)

omit [CompleteSpace H] in
/-- The set of Bohr frequencies is symmetric under negation. -/
theorem neg_mem_bohrFrequencies {T : H →ₗ.[ℂ] H} {ν : ℝ} (hν : ν ∈ bohrFrequencies T) :
    -ν ∈ bohrFrequencies T := by
  rcases hν with ⟨E₁, hE₁, E₂, hE₂, rfl⟩; exact ⟨E₂, hE₂, E₁, hE₁, by ring⟩

omit [CompleteSpace H] in
/-- Whenever `T.realSpectrum` is nonempty, `0` is a Bohr frequency of `T`. -/
theorem zero_mem_bohrFrequencies_of_nonempty {T : H →ₗ.[ℂ] H} (hne : T.realSpectrum.Nonempty) :
    (0 : ℝ) ∈ bohrFrequencies T := by
  rcases hne with ⟨E, hE⟩; exact ⟨E, hE, E, hE, (sub_self E).symm⟩

/-- The spectral projection of a self-adjoint operator `T` onto the singleton `{E}`. -/
noncomputable def spectralProjAt (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (E : ℝ) : H →L[ℂ] H :=
  (T.realSpectralPVM hT).proj {E} (measurableSet_singleton E)

/-- Unfolding identity for `spectralProjAt`. -/
theorem spectralProjAt_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (E : ℝ) :
    spectralProjAt T hT E = (T.realSpectralPVM hT).proj {E} (measurableSet_singleton E) := (rfl)

/-- Every point spectral projection is a self-adjoint idempotent (`IsStarProjection`). -/
theorem isStarProjection_spectralProjAt (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (E : ℝ) :
    IsStarProjection (spectralProjAt T hT E) :=
  (T.realSpectralPVM hT).isStarProjection_proj {E} (measurableSet_singleton E)

/-- Spectral projections at distinct energies are mutually orthogonal. -/
theorem spectralProjAt_mul_of_ne (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) {E₁ E₂ : ℝ}
    (hne : E₁ ≠ E₂) : spectralProjAt T hT E₁ ∘L spectralProjAt T hT E₂ = 0 := by
  rw [spectralProjAt_def, spectralProjAt_def]
  exact (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint
    (measurableSet_singleton E₁) (measurableSet_singleton E₂) (Set.disjoint_singleton.mpr hne)

/-- The trace-class **order interval** `[a ω, b ω]` consisting of self-adjoint trace-class
operators bounded below by `a • ω` and above by `b • ω`. -/
def orderInterval (ω : TraceClassEnd H) (a b : ℝ) : Set (TraceClassEnd H) :=
  {x | IsSelfAdjoint x.toContinuousLinearMap ∧
    a • ω.toContinuousLinearMap ≤ x.toContinuousLinearMap ∧
    x.toContinuousLinearMap ≤ b • ω.toContinuousLinearMap}

/-- Unfolding identity for `orderInterval`. -/
theorem orderInterval_def (ω : TraceClassEnd H) (a b : ℝ) :
    orderInterval ω a b =
      {x | IsSelfAdjoint x.toContinuousLinearMap ∧
        a • ω.toContinuousLinearMap ≤ x.toContinuousLinearMap ∧
        x.toContinuousLinearMap ≤ b • ω.toContinuousLinearMap} := (rfl)

/-- Membership characterization for `orderInterval`. -/
@[grind =]
theorem mem_orderInterval_iff (ω : TraceClassEnd H) (a b : ℝ) (x : TraceClassEnd H) :
    x ∈ orderInterval ω a b ↔
      IsSelfAdjoint x.toContinuousLinearMap ∧
        a • ω.toContinuousLinearMap ≤ x.toContinuousLinearMap ∧
        x.toContinuousLinearMap ≤ b • ω.toContinuousLinearMap := (Iff.rfl)

/-- If `ω` is a density state and `0 ≤ x ≤ lam • ω`, then `‖x‖₁ ≤ lam`. -/
theorem norm_le_of_mem_orderInterval_zero {ω : TraceClassEnd H} (hω : IsDensityState ω)
    {lam : ℝ} (_hlam : 0 ≤ lam) {x : TraceClassEnd H} (hx : x ∈ orderInterval ω 0 lam) :
    ‖x‖ ≤ lam := by
  rcases hx with ⟨_, hx0, hxlam⟩
  rw [zero_smul] at hx0
  have hxpos : IsTraceClassPositive x := isTraceClassPositive_iff_nonneg.2 hx0
  have hdiff_pos : IsTraceClassPositive (lam • ω - x) :=
    isTraceClassPositive_iff_nonneg.2 <| by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_sub,
        OperatorGauge.Carrier.toContinuousLinearMap_smul]
      exact sub_nonneg.mpr hxlam
  have hnorm_nonneg : 0 ≤ ‖lam • ω - x‖ := norm_nonneg _
  rw [hdiff_pos.norm_eq_re_traceClassTraceCLM, map_sub] at hnorm_nonneg
  have hsmul : lam • ω = (lam : ℂ) • ω := by
    rw [← algebraMap_smul ℂ lam ω, Complex.coe_algebraMap]
  rw [hsmul, map_smul, smul_eq_mul, (isDensityState_iff.1 hω).2, mul_one, Complex.sub_re,
    Complex.ofReal_re, ← hxpos.norm_eq_re_traceClassTraceCLM] at hnorm_nonneg
  linarith

/-! ### 9. Non-Degenerate Witness on `EuclideanSpace ℂ (Fin 2)` -/

private noncomputable def spinZCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma isSelfAdjoint_spinZCLM : IsSelfAdjoint spinZCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, spinZCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
  rw [_root_.map_neg]; ring

/-- Non-degenerate witness: on `EuclideanSpace ℂ (Fin 2)`, the Pauli-`Z` Hamiltonian is Gibbs
trace-class with lower bound `-1`, and its Gibbs state at `β = 1` is a faithful density state. -/
theorem exists_isGibbsTraceClass_and_isFaithfulDensityState :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
        (hT : IsSelfAdjoint T) (h_lb : T.HasLowerBound (-1)),
        IsGibbsTraceClass T hT 1 h_lb ∧
          ∃ ω : TraceClassEnd (EuclideanSpace ℂ (Fin 2)),
            IsFaithfulDensityState ω ∧
              ∀ hG : IsGibbsTraceClass T hT 1 h_lb,
                ω = gibbsDensityState T hT 1 h_lb hG 1 one_pos := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    spinZCLM.toLinearMap.toPMap ⊤
  have hT : IsSelfAdjoint T := LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_spinZCLM
  have h_lb : T.HasLowerBound (-1) := by
    rw [LinearPMap.hasLowerBound_def]
    intro ⟨v, _⟩
    have hnorm : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hre : RCLike.re ⟪v, spinZCLM v⟫_ℂ = ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, spinZCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
    change -1 * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, spinZCLM v⟫_ℂ
    rw [hnorm, hre]; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have hG : IsGibbsTraceClass T hT 1 h_lb := isGibbsTraceClass_of_finiteDimensional T hT 1 h_lb
  refine ⟨inferInstance, T, hT, h_lb, hG, gibbsDensityState T hT 1 h_lb hG 1 one_pos,
    isFaithfulDensityState_gibbsDensityState T hT 1 h_lb hG 1 one_pos, fun _ ↦ rfl⟩

end PaperLib.OperatorIdeal

end
