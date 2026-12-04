module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Hilbert–Schmidt Operator Traces and Integrated Unitary Convolution Operators

This file develops the Hilbert–Schmidt inner product, canonical trace-class operator trace, and
Bochner-integrated unitary group convolution operators on Hilbert spaces, built on
`TauCeti.OperatorIdealFamily.hilbertSchmidt`, `TauCeti.OperatorIdealFamily.traceClass`,
`ContinuousLinearMap.hilbertSchmidtEnergy`, `ContinuousLinearMap.nuclearENorm`, and
`InnerProductSpace.rankOne`.

## Main declarations

- `IsHilbertSchmidtOp`, `hilbertSchmidtInnerOp`, `four_mul_hilbertSchmidtInnerOp`,
  `hilbertSchmidtInnerOp_eq_tsum`.
- `HasSummableDiagonalTraceOp`, `hilbertOperatorTrace`,
  `hilbertOperatorTrace_add_of_mem_traceClass`,
  `hilbertOperatorTrace_finset_sum_of_mem_traceClass`, `hilbertOperatorTrace_adjoint_comp`,
  `hilbertOperatorTrace_rankOne`, `nuclearENorm_rankOne`, `rankOne_mem_traceClass`,
  `exists_isHilbertSchmidtOp_adjoint_comp_of_mem_traceClass`,
  `IsHilbertSchmidtOp.comp_mem_traceClass`,
  `tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass`,
  `hilbertOperatorTrace_comp_comm`.
- `involutiveTestFun`, `groupTestConvolution`, `rightHeckeConvolution`,
  `IsIntegrableUnitaryTest`, `IsIntegrableUnitaryTest.toCLM`, `integratedUnitaryCLM`,
  `integratedUnitaryCLM_involutive_eq_adjoint`, `integratedUnitaryCLM_conv_eq_comp`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press, 1980.
-/

public section

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Hilbert–Schmidt Operators and Canonical Operator Trace -/

section HilbertSchmidtOp

universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Predicate that a bounded operator $T : E \to_L F$ belongs to the canonical Hilbert–Schmidt
operator ideal `TauCeti.OperatorIdealFamily.hilbertSchmidt`. -/
def IsHilbertSchmidtOp (T : E →L[𝕜] F) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule

/-- Definitional equality for `IsHilbertSchmidtOp`. -/
lemma isHilbertSchmidtOp_def (T : E →L[𝕜] F) :
    IsHilbertSchmidtOp T =
      (T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule) := by
  rfl

/-- Characterization of `IsHilbertSchmidtOp` by finiteness of `hilbertSchmidtEnergy` in any
Hilbert basis `b`. -/
theorem isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    IsHilbertSchmidtOp T ↔ T.hilbertSchmidtEnergy b ≠ ∞ :=
  TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b

/-- Every Hilbert–Schmidt operator has finite Hilbert–Schmidt energy in every Hilbert basis. -/
theorem IsHilbertSchmidtOp.hilbertSchmidtEnergy_ne_top {ι : Type*} {T : E →L[𝕜] F}
    (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) : T.hilbertSchmidtEnergy b ≠ ∞ :=
  (isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top T b).1 hT

/-- Every Hilbert–Schmidt operator maps any Hilbert basis into $\ell^2$. -/
theorem IsHilbertSchmidtOp.memℓp_apply {ι : Type*} {T : E →L[𝕜] F} (hT : IsHilbertSchmidtOp T)
    (b : HilbertBasis ι 𝕜 E) : Memℓp (fun i ↦ T (b i)) 2 :=
  (T.hilbertSchmidtEnergy_ne_top_iff_memℓp b).1 (hT.hilbertSchmidtEnergy_ne_top b)

/-- The zero operator is Hilbert–Schmidt. -/
@[simp] theorem isHilbertSchmidtOp_zero : IsHilbertSchmidtOp (0 : E →L[𝕜] F) :=
  Submodule.zero_mem _

/-- Every bounded operator out of a finite-dimensional Hilbert space is Hilbert–Schmidt. -/
theorem isHilbertSchmidtOp_of_finiteDimensional [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    IsHilbertSchmidtOp T := by
  let b := (stdOrthonormalBasis 𝕜 E).toHilbertBasis
  rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top T b,
    T.hilbertSchmidtEnergy_ne_top_iff_summable b]
  exact .of_finite

/-- Hilbert–Schmidt operators are closed under addition. -/
theorem IsHilbertSchmidtOp.add {S T : E →L[𝕜] F} (hS : IsHilbertSchmidtOp S)
    (hT : IsHilbertSchmidtOp T) : IsHilbertSchmidtOp (S + T) :=
  Submodule.add_mem _ hS hT

/-- Hilbert–Schmidt operators are closed under negation. -/
theorem IsHilbertSchmidtOp.neg {T : E →L[𝕜] F} (hT : IsHilbertSchmidtOp T) :
    IsHilbertSchmidtOp (-T) :=
  Submodule.neg_mem _ hT

/-- Hilbert–Schmidt operators are closed under subtraction. -/
theorem IsHilbertSchmidtOp.sub {S T : E →L[𝕜] F} (hS : IsHilbertSchmidtOp S)
    (hT : IsHilbertSchmidtOp T) : IsHilbertSchmidtOp (S - T) :=
  Submodule.sub_mem _ hS hT

/-- Hilbert–Schmidt operators are closed under scalar multiplication. -/
theorem IsHilbertSchmidtOp.smul {T : E →L[𝕜] F} (c : 𝕜) (hT : IsHilbertSchmidtOp T) :
    IsHilbertSchmidtOp (c • T) :=
  Submodule.smul_mem _ c hT

/-- The adjoint of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem IsHilbertSchmidtOp.adjoint {T : E →L[𝕜] F} (hT : IsHilbertSchmidtOp T) :
    IsHilbertSchmidtOp (ContinuousLinearMap.adjoint T) := by
  let bE := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  let bF := (exists_hilbertBasis 𝕜 F).choose_spec.choose
  rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top _ bF,
    hilbertSchmidtEnergy_adjoint T bE bF]
  exact hT.hilbertSchmidtEnergy_ne_top bE

/-- Left ideal closure of Hilbert–Schmidt operators. -/
theorem IsHilbertSchmidtOp.comp_left {T : E →L[𝕜] F} (hT : IsHilbertSchmidtOp T)
    (A : F →L[𝕜] G) : IsHilbertSchmidtOp (A ∘L T) := by
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top _ b]
  have hle := hilbertSchmidtEnergy_comp_le_left A T b
  exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top)
    (lt_top_iff_ne_top.2 (hT.hilbertSchmidtEnergy_ne_top b))))

/-- Right ideal closure of Hilbert–Schmidt operators. -/
theorem IsHilbertSchmidtOp.comp_right {T : F →L[𝕜] G} (hT : IsHilbertSchmidtOp T)
    (B : E →L[𝕜] F) : IsHilbertSchmidtOp (T ∘L B) := by
  let bE := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  let bF := (exists_hilbertBasis 𝕜 F).choose_spec.choose
  rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top _ bE]
  have hle := hilbertSchmidtEnergy_comp_le_right T B bE bF
  exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top
    (lt_top_iff_ne_top.2 (hT.hilbertSchmidtEnergy_ne_top bF))
    (ENNReal.pow_lt_top eNorm_lt_top)))

/-- For a Hilbert–Schmidt operator, `∑' i, ‖T (b i)‖ ^ 2 = T.hilbertSchmidtNorm ^ 2`. -/
theorem IsHilbertSchmidtOp.tsum_norm_sq_apply {ι : Type*} {T : E →L[𝕜] F}
    (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) :
    (∑' i, ‖T (b i)‖ ^ 2) = T.hilbertSchmidtNorm ^ 2 := by
  have hne := hT.hilbertSchmidtEnergy_ne_top b
  have hs : Summable fun i ↦ ‖T (b i)‖ ^ 2 :=
    (T.hilbertSchmidtEnergy_ne_top_iff_summable b).1 hne
  have henergy : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs, hilbertSchmidtEnergy_def]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [T.sq_hilbertSchmidtNorm b, henergy, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

private lemma hasSum_ofReal_norm_sq_apply {ι : Type*} {U : E →L[𝕜] F}
    (hU : IsHilbertSchmidtOp U) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i ↦ (‖U (b i)‖ : 𝕜) ^ 2) ((U.hilbertSchmidtNorm : 𝕜) ^ 2) := by
  have hs : Summable fun i ↦ ‖U (b i)‖ ^ 2 :=
    (U.hilbertSchmidtEnergy_ne_top_iff_summable b).1 (hU.hilbertSchmidtEnergy_ne_top b)
  have hr : HasSum (fun i ↦ ‖U (b i)‖ ^ 2) (U.hilbertSchmidtNorm ^ 2) :=
    (hU.tsum_norm_sq_apply b) ▸ hs.hasSum
  simpa only [RCLike.ofRealCLM_apply, RCLike.ofReal_pow] using
    (RCLike.ofRealCLM (K := 𝕜)).hasSum hr

/-- Absolute summability of column inner products for Hilbert–Schmidt operators. -/
theorem IsHilbertSchmidtOp.summable_norm_inner_apply {ι : Type*} {S T : E →L[𝕜] F}
    (hS : IsHilbertSchmidtOp S) (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ‖⟪S (b i), T (b i)⟫_𝕜‖ := by
  let fS : lp (fun _ : ι ↦ F) 2 := ⟨fun i ↦ S (b i), hS.memℓp_apply b⟩
  let fT : lp (fun _ : ι ↦ F) 2 := ⟨fun i ↦ T (b i), hT.memℓp_apply b⟩
  have hmul : Summable fun i ↦ ‖S (b i)‖ * ‖T (b i)‖ := by
    simpa [fS, fT] using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fS) (lp.toNorm fT)
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_inner_le_norm (S (b i)) (T (b i))) hmul

/-- Unconditional summability of column inner products for Hilbert–Schmidt operators. -/
theorem IsHilbertSchmidtOp.summable_inner_apply {ι : Type*} {S T : E →L[𝕜] F}
    (hS : IsHilbertSchmidtOp S) (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ⟪S (b i), T (b i)⟫_𝕜 :=
  .of_norm (hS.summable_norm_inner_apply hT b)

/-- The Hilbert–Schmidt inner product $\langle S, T \rangle_{\mathrm{HS}}$ evaluated in the
canonical Hilbert basis of $E$. -/
noncomputable def hilbertSchmidtInnerOp (S T : E →L[𝕜] F) : 𝕜 :=
  ∑' i, ⟪S ((exists_hilbertBasis 𝕜 E).choose_spec.choose i),
    T ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜

omit [CompleteSpace F] in
/-- Definitional formula for `hilbertSchmidtInnerOp`. -/
lemma hilbertSchmidtInnerOp_def (S T : E →L[𝕜] F) :
    hilbertSchmidtInnerOp S T =
      ∑' i, ⟪S ((exists_hilbertBasis 𝕜 E).choose_spec.choose i),
        T ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜 := by
  rfl

private lemma tsum_inner_apply_eq_polarized {ι : Type*} {S T : E →L[𝕜] F}
    (hS : IsHilbertSchmidtOp S) (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) :
    (∑' i, ⟪S (b i), T (b i)⟫_𝕜) =
      (((S + T).hilbertSchmidtNorm : 𝕜) ^ 2 - ((S - T).hilbertSchmidtNorm : 𝕜) ^ 2 +
        (((S - (RCLike.I : 𝕜) • T).hilbertSchmidtNorm : 𝕜) ^ 2 -
          ((S + (RCLike.I : 𝕜) • T).hilbertSchmidtNorm : 𝕜) ^ 2) * RCLike.I) / 4 := by
  have ha := hasSum_ofReal_norm_sq_apply (hS.add hT) b
  have hb := hasSum_ofReal_norm_sq_apply (hS.sub hT) b
  have hc := hasSum_ofReal_norm_sq_apply (hS.sub (hT.smul (RCLike.I : 𝕜))) b
  have hd := hasSum_ofReal_norm_sq_apply (hS.add (hT.smul (RCLike.I : 𝕜))) b
  have hcomb := ((ha.sub hb).add ((hc.sub hd).mul_right RCLike.I)).div_const 4
  refine (hcomb.congr_fun fun i ↦ ?_).tsum_eq
  simpa only [add_apply, sub_apply, smul_apply] using
    inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜) (S (b i)) (T (b i))

/-- Basis independence of `hilbertSchmidtInnerOp` for Hilbert–Schmidt operators. -/
theorem hilbertSchmidtInnerOp_eq_tsum {ι : Type*} {S T : E →L[𝕜] F}
    (hS : IsHilbertSchmidtOp S) (hT : IsHilbertSchmidtOp T) (b : HilbertBasis ι 𝕜 E) :
    hilbertSchmidtInnerOp S T = ∑' i, ⟪S (b i), T (b i)⟫_𝕜 := by
  rw [hilbertSchmidtInnerOp_def,
    tsum_inner_apply_eq_polarized hS hT (exists_hilbertBasis 𝕜 E).choose_spec.choose,
    tsum_inner_apply_eq_polarized hS hT b]

/-- Complex polarization identity for `hilbertSchmidtInnerOp` over $\mathbb{C}$. -/
theorem four_mul_hilbertSchmidtInnerOp
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    {S T : E' →L[ℂ] F'} (hS : IsHilbertSchmidtOp S) (hT : IsHilbertSchmidtOp T) :
    4 * hilbertSchmidtInnerOp S T =
      ((T + S).hilbertSchmidtNorm : ℂ) ^ 2 - ((T - S).hilbertSchmidtNorm : ℂ) ^ 2 -
        Complex.I * ((T - Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 +
        Complex.I * ((T + Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 := by
  let b := (exists_hilbertBasis ℂ E').choose_spec.choose
  rw [hilbertSchmidtInnerOp_def, tsum_inner_apply_eq_polarized hS hT b]
  have h1 : (S + T).hilbertSchmidtNorm = (T + S).hilbertSchmidtNorm := by rw [add_comm]
  have h2 : (S - T).hilbertSchmidtNorm = (T - S).hilbertSchmidtNorm := by
    have : S - T = (-1 : ℂ) • (T - S) := by ext x; simp
    rw [this, hilbertSchmidtNorm_smul]; simp
  have h3 : (S - Complex.I • T).hilbertSchmidtNorm = (T + Complex.I • S).hilbertSchmidtNorm := by
    have : S - Complex.I • T = (-Complex.I) • (T + Complex.I • S) := by
      ext x
      simp only [sub_apply, add_apply, smul_apply, smul_add, neg_smul, smul_smul, neg_mul,
        Complex.I_mul_I, neg_neg, one_smul]
      rw [neg_apply, smul_apply]
      abel
    rw [this, hilbertSchmidtNorm_smul]; simp
  have h4 : (S + Complex.I • T).hilbertSchmidtNorm = (T - Complex.I • S).hilbertSchmidtNorm := by
    have : S + Complex.I • T = Complex.I • (T - Complex.I • S) := by
      ext x
      simp only [add_apply, smul_apply, smul_sub, smul_smul, Complex.I_mul_I,
        neg_one_smul, sub_neg_eq_add]
      abel
    rw [this, hilbertSchmidtNorm_smul]; simp
  simp only [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal, h1, h2, h3, h4]
  ring

private lemma summable_of_summable_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr_null : Filter.Tendsto r Filter.cofinite (nhds 0))
    (hsum : Summable (TauCeti.decreasingRearrangement r)) : Summable r := by
  classical
  have hbdd : BddAbove (Set.range r) := by
    have hfin : {i : ι | (1 : ℝ) ≤ r i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr_null.eventually_lt_const zero_lt_one
    refine ⟨1 + ∑ i ∈ hfin.toFinset, r i, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ hfin.toFinset
    · linarith [Finset.single_le_sum (f := r) (fun j _ ↦ hr₀ j) hi]
    · have hlt : r i < 1 := not_le.1 fun h ↦ hi (hfin.mem_toFinset.2 h)
      linarith [Finset.sum_nonneg (s := hfin.toFinset) (fun j _ ↦ hr₀ j)]
  refine summable_of_sum_le (c := ∑' n, TauCeti.decreasingRearrangement r n) hr₀ fun s ↦ ?_
  let e₀ : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p := Tuple.sort (fun k : Fin s.card ↦ OrderDual.toDual (r (e₀ k)))
  let f : Fin s.card ↪ ι :=
    ⟨fun k ↦ (e₀ (p k)).1, fun a b hab ↦ p.injective (e₀.injective (Subtype.ext hab))⟩
  have hf_anti : Antitone (fun k : Fin s.card ↦ r (f k)) :=
    Tuple.monotone_sort (fun k : Fin s.card ↦ OrderDual.toDual (r (e₀ k)))
  have hle (k : Fin s.card) : r (f k) ≤ TauCeti.decreasingRearrangement r k.1 := by
    let t : Finset ι := (Finset.Iic k).map f
    have ht_card : t.card = k.1 + 1 := by simp [t]
    refine TauCeti.le_decreasingRearrangement hbdd ht_card fun i hi ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact hf_anti (Finset.mem_Iic.1 hj)
  calc
    ∑ i ∈ s, r i = ∑ k : Fin s.card, r (f k) := by
      rw [← Finset.sum_coe_sort s r]
      exact (Fintype.sum_equiv (p.trans e₀) (fun k ↦ r (f k)) (fun x : s ↦ r x.1)
        (fun k ↦ rfl)).symm
    _ ≤ ∑ k : Fin s.card, TauCeti.decreasingRearrangement r k.1 :=
      Finset.sum_le_sum fun k _ ↦ hle k
    _ = ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement r k := by
      rw [Finset.sum_range]
    _ ≤ ∑' n, TauCeti.decreasingRearrangement r n :=
      hsum.sum_le_tsum _ fun _ _ ↦ TauCeti.decreasingRearrangement_nonneg _

private theorem exists_hs_of_orthonormal_sqrt {ι : Type*}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {w : ι → K} (hw : Orthonormal 𝕜 w) {v : ι → E} (hv : Orthonormal 𝕜 v)
    {σ : ι → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_sum : Summable σ) :
    ∃ S : K →L[𝕜] E, IsHilbertSchmidtOp S ∧
      S.hilbertSchmidtNorm ^ 2 = ∑' i, σ i ∧
      ∀ x : K, HasSum (fun i ↦ ((√(σ i) : 𝕜) * ⟪w i, x⟫_𝕜) • v i) (S x) := by
  classical
  have hw_inj : Function.Injective w := hw.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range w → K) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact hw.1 i,
      by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
         exact hw.2 fun hij ↦ hne (Subtype.ext (congrArg w hij))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨w i, hB_sub ⟨i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hw_inj (congrArg Subtype.val h)
  have hb_emb (i : ι) : b (emb i) = w i := by rw [hb_coe]
  let col : B → E := fun β ↦
    if hβ : ∃ i, emb i = β then (√(σ hβ.choose) : 𝕜) • v hβ.choose else 0
  have hcol_emb (i : ι) : col (emb i) = (√(σ i) : 𝕜) • v i := by
    have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
    simp only [col, dite_eq_left hex, hemb_inj hex.choose_spec]
  have hcol_norm_sq (β : B) :
      ‖col β‖ ^ 2 = if hβ : ∃ i, emb i = β then σ hβ.choose else 0 := by
    by_cases hβ : ∃ i, emb i = β
    · simp only [col, dite_eq_left hβ, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.sqrt_nonneg _), hv.1 hβ.choose, mul_one, Real.sq_sqrt (hσ₀ hβ.choose)]
    · simp [col, dite_eq_right hβ]
  have hsupp : Function.support (fun β : B ↦ ‖col β‖ ^ 2) ⊆ Set.range emb := fun β hβ ↦ by
    rw [Function.mem_support, hcol_norm_sq] at hβ
    by_contra hnot; exact hβ (dite_eq_right hnot)
  let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hhasSum_sq : HasSum (fun β : B ↦ ‖col β‖ ^ 2) (∑' i, σ i) := by
    rw [← hasSum_subtype_iff_of_support_subset hsupp, ← e_range.hasSum_iff]
    refine hσ_sum.hasSum.congr_fun fun i ↦ ?_
    change ‖col (emb i)‖ ^ 2 = σ i
    rw [hcol_emb, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      hv.1 i, mul_one, Real.sq_sqrt (hσ₀ i)]
  let fcol : lp (fun _ : B ↦ E) 2 :=
    ⟨col, (memℓp_gen_iff (by norm_num)).2 (by simpa using hhasSum_sq.summable)⟩
  let S : K →L[𝕜] E := b.columnOperator fcol
  have hS_hs : IsHilbertSchmidtOp S := by
    rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top S b]; simp [S]
  have hS_sq : S.hilbertSchmidtNorm ^ 2 = ∑' i, σ i := by
    rw [← hS_hs.tsum_norm_sq_apply b]; simpa [S, fcol] using hhasSum_sq.tsum_eq
  refine ⟨S, hS_hs, hS_sq, fun x ↦ ?_⟩
  have hcol_sum : HasSum (fun β : B ↦ ⟪b β, x⟫_𝕜 • col β) (S x) :=
    b.hasSum_columnOperator_apply fcol x
  have hsupp_x : Function.support (fun β : B ↦ ⟪b β, x⟫_𝕜 • col β) ⊆ Set.range emb := fun β hβ ↦ by
    rw [Function.mem_support] at hβ
    by_contra hnot
    have hcol0 : col β = 0 := dite_eq_right hnot
    exact hβ (by simp [hcol0])
  rw [← hasSum_subtype_iff_of_support_subset hsupp_x, ← e_range.hasSum_iff] at hcol_sum
  refine hcol_sum.congr_fun fun i ↦ ?_
  change ((√(σ i) : 𝕜) * ⟪w i, x⟫_𝕜) • v i = ⟪b (emb i), x⟫_𝕜 • col (emb i)
  rw [hb_emb, hcol_emb, smul_smul, mul_comm]

/-- **Hilbert–Schmidt factorization of trace-class operators**: every trace-class operator
$T : E \to_L F$ factors as $T = S_2^\dagger \circ S_1$ with $S_1, S_2$ Hilbert–Schmidt. -/
theorem exists_isHilbertSchmidtOp_adjoint_comp_of_mem_traceClass {T : E →L[𝕜] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule) :
    ∃ (S₁ : E →L[𝕜] E) (S₂ : F →L[𝕜] E),
      IsHilbertSchmidtOp S₁ ∧ IsHilbertSchmidtOp S₂ ∧
      T = ContinuousLinearMap.adjoint S₂ ∘L S₁ := by
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hT
  obtain ⟨ι, e, u, σ, _, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (T.isCompactOperator_of_nuclearENorm_ne_top hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    summable_of_summable_decreasingRearrangement hσ₀ hσ_null <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)
  obtain ⟨S₁, hS₁_hs, -, hS₁_sum⟩ := exists_hs_of_orthonormal_sqrt he he hσ₀ hσ_sum
  obtain ⟨S₂, hS₂_hs, -, hS₂_sum⟩ := exists_hs_of_orthonormal_sqrt hu he hσ₀ hσ_sum
  refine ⟨S₁, S₂, hS₁_hs, hS₂_hs, ?_⟩
  ext x; refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_right]
  have h_ei_S1 (i : ι) : ⟪e i, S₁ x⟫_𝕜 = (√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜 := by
    refine ((hS₁_sum x).mapL (innerSL 𝕜 (e i))).unique ?_
    classical
    convert hasSum_ite_eq i ((√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜) with j
    by_cases hij : j = i
    · subst hij; simp [inner_self_eq_norm_sq_to_K, he.1 j]
    · simp [hij, he.2 (Ne.symm hij)]
  have hS_inner : HasSum (fun i ↦ ⟪((√(σ i) : 𝕜) * ⟪u i, y⟫_𝕜) • e i, S₁ x⟫_𝕜) ⟪S₂ y, S₁ x⟫_𝕜 := by
    simpa only [innerSL_apply_apply, RCLike.star_def, inner_conj_symm] using
      ((hS₂_sum y).mapL (innerSL 𝕜 (S₁ x))).star
  have hT_inner : HasSum (fun i ↦ ⟪y, ((σ i : 𝕜) • rankOne 𝕜 (u i) (e i)) x⟫_𝕜) ⟪y, T x⟫_𝕜 :=
    (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).mapL (innerSL 𝕜 y)
  refine (hT_inner.congr_fun fun i ↦ ?_).unique hS_inner
  rw [inner_smul_left, h_ei_S1 i, map_mul, RCLike.conj_ofReal, inner_conj_symm y (u i),
    smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
  have hsq : (√(σ i) : 𝕜) * (√(σ i) : 𝕜) = (σ i : 𝕜) := by
    norm_cast; exact Real.mul_self_sqrt (hσ₀ i)
  calc
    (√(σ i) : 𝕜) * ⟪y, u i⟫_𝕜 * ((√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜)
        = ((√(σ i) : 𝕜) * (√(σ i) : 𝕜)) * (⟪e i, x⟫_𝕜 * ⟪y, u i⟫_𝕜) := by ring
    _ = (σ i : 𝕜) * (⟪e i, x⟫_𝕜 * ⟪y, u i⟫_𝕜) := by rw [hsq]

/-- The composition of two Hilbert–Schmidt operators belongs to the trace-class ideal. -/
theorem IsHilbertSchmidtOp.comp_mem_traceClass {A : G →L[𝕜] F} {B : E →L[𝕜] G}
    (hA : IsHilbertSchmidtOp A) (hB : IsHilbertSchmidtOp B) :
    A ∘L B ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  let c := (exists_hilbertBasis 𝕜 G).choose_spec.choose
  have hBc : (ContinuousLinearMap.adjoint B).hilbertSchmidtEnergy c ≠ ∞ :=
    hB.adjoint.hilbertSchmidtEnergy_ne_top c
  let fA : lp (fun _ : (exists_hilbertBasis 𝕜 G).choose ↦ F) 2 :=
    ⟨fun j ↦ A (c j), hA.memℓp_apply c⟩
  let fB : lp (fun _ : (exists_hilbertBasis 𝕜 G).choose ↦ E) 2 :=
    ⟨fun j ↦ ContinuousLinearMap.adjoint B (c j),
      ((ContinuousLinearMap.adjoint B).hilbertSchmidtEnergy_ne_top_iff_memℓp c).1 hBc⟩
  let R : (exists_hilbertBasis 𝕜 G).choose → E →L[𝕜] F :=
    fun j ↦ (innerSL 𝕜 (fB j)).smulRight (fA j)
  have hmul_sum : Summable fun j ↦ ‖fB j‖ * ‖fA j‖ := by
    simpa using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fB) (lp.toNorm fA)
  have hR_norm (j : (exists_hilbertBasis 𝕜 G).choose) : ‖R j‖ = ‖fB j‖ * ‖fA j‖ := by
    simp [R, norm_smulRight_apply, innerSL_apply_norm]
  have hR_summable : Summable R := .of_norm (by simpa only [hR_norm] using hmul_sum)
  have hR_hasSum : HasSum R (A ∘L B) := by
    suffices h_eq : (∑' j, R j) = A ∘L B from h_eq ▸ hR_summable.hasSum
    ext v
    exact (hR_summable.hasSum.mapL (ContinuousLinearMap.apply 𝕜 F v)).unique <|
      ((c.hasSum_repr (B v)).mapL A).congr_fun fun j ↦ by
        simp [R, fA, fB, c.repr_apply_apply, adjoint_inner_left]
  have hR_nuclear (j : (exists_hilbertBasis 𝕜 G).choose) :
      (R j).nuclearENorm = ENNReal.ofReal (‖fB j‖ * ‖fA j‖) := by
    rw [nuclearENorm_smulRight, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp [← ofReal_norm, innerSL_apply_norm]
  have hlt : (A ∘L B).nuclearENorm < ∞ := by
    calc (A ∘L B).nuclearENorm
        ≤ ∑' j, (R j).nuclearENorm := nuclearENorm_le_tsum_of_hasSum hR_hasSum
      _ = ∑' j, ENNReal.ofReal (‖fB j‖ * ‖fA j‖) := by simp_rw [hR_nuclear]
      _ = ENNReal.ofReal (∑' j, ‖fB j‖ * ‖fA j‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmul_sum).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using hlt

omit [CompleteSpace E] [CompleteSpace F] in
/-- The singular-value nuclear gauge of `rankOne 𝕜 v u` equals `‖v‖ₑ * ‖u‖ₑ`. -/
theorem nuclearENorm_rankOne (v : F) (u : E) :
    (rankOne 𝕜 v u).nuclearENorm = ‖v‖ₑ * ‖u‖ₑ := by
  rw [rankOne_def, nuclearENorm_smulRight, mul_comm, ← ofReal_norm (innerSL 𝕜 u),
    innerSL_apply_norm, ofReal_norm]

/-- Every rank-one operator between complete Hilbert spaces is trace-class. -/
theorem rankOne_mem_traceClass (v : F) (u : E) :
    rankOne 𝕜 v u ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  simp [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, nuclearENorm_rankOne,
    ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top]

/-- Predicate that a bounded endomorphism $A : H \to_L H$ has summable diagonal trace in a
Hilbert basis $b$. -/
def HasSummableDiagonalTraceOp {ι : Type*} (A : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) : Prop :=
  Summable fun i ↦ ⟪b i, A (b i)⟫_𝕜

omit [CompleteSpace E] in
/-- Definitional equality for `HasSummableDiagonalTraceOp`. -/
lemma hasSummableDiagonalTraceOp_def {ι : Type*} (A : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) :
    HasSummableDiagonalTraceOp A b = Summable (fun i ↦ ⟪b i, A (b i)⟫_𝕜) := by rfl

omit [CompleteSpace E] in
/-- Characterization of `HasSummableDiagonalTraceOp`. -/
@[grind =] lemma hasSummableDiagonalTraceOp_iff {ι : Type*} (A : E →L[𝕜] E)
    (b : HilbertBasis ι 𝕜 E) :
    HasSummableDiagonalTraceOp A b ↔ Summable fun i ↦ ⟪b i, A (b i)⟫_𝕜 := by rfl

/-- Every trace-class endomorphism has summable diagonal trace in every Hilbert basis. -/
theorem hasSummableDiagonalTraceOp_of_mem_traceClass {ι : Type*} {T : E →L[𝕜] E}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) : HasSummableDiagonalTraceOp T b := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_isHilbertSchmidtOp_adjoint_comp_of_mem_traceClass hT
  rw [hasSummableDiagonalTraceOp_iff]
  simp_rw [comp_apply, adjoint_inner_right]
  exact hS₂.summable_inner_apply hS₁ b

/-- The canonical Hilbert-space operator trace $\mathrm{Tr}(A) = \sum_i \langle b_i, A b_i \rangle$
evaluated in the canonical Hilbert basis of $E$. -/
noncomputable def hilbertOperatorTrace (A : E →L[𝕜] E) : 𝕜 :=
  ∑' i, ⟪(exists_hilbertBasis 𝕜 E).choose_spec.choose i,
    A ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜

/-- Definitional formula for `hilbertOperatorTrace`. -/
lemma hilbertOperatorTrace_def (A : E →L[𝕜] E) :
    hilbertOperatorTrace A =
      ∑' i, ⟪(exists_hilbertBasis 𝕜 E).choose_spec.choose i,
        A ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜 := by rfl

/-- Trace of the zero operator vanishes. -/
@[simp] theorem hilbertOperatorTrace_zero : hilbertOperatorTrace (0 : E →L[𝕜] E) = 0 := by
  simp [hilbertOperatorTrace_def]

/-- Scalar homogeneity of `hilbertOperatorTrace`. -/
@[simp] theorem hilbertOperatorTrace_smul (c : 𝕜) (A : E →L[𝕜] E) :
    hilbertOperatorTrace (c • A) = c * hilbertOperatorTrace A := by
  simp_rw [hilbertOperatorTrace_def, smul_apply, inner_smul_right, tsum_mul_left]

/-- Negation law for `hilbertOperatorTrace`. -/
@[simp] theorem hilbertOperatorTrace_neg (A : E →L[𝕜] E) :
    hilbertOperatorTrace (-A) = -hilbertOperatorTrace A := by
  simpa using hilbertOperatorTrace_smul (-1 : 𝕜) A

/-- Additivity of `hilbertOperatorTrace` under summable diagonal traces. -/
theorem hilbertOperatorTrace_add {A B : E →L[𝕜] E}
    (hA : HasSummableDiagonalTraceOp A (exists_hilbertBasis 𝕜 E).choose_spec.choose)
    (hB : HasSummableDiagonalTraceOp B (exists_hilbertBasis 𝕜 E).choose_spec.choose) :
    hilbertOperatorTrace (A + B) = hilbertOperatorTrace A + hilbertOperatorTrace B := by
  rw [hilbertOperatorTrace_def, hilbertOperatorTrace_def, hilbertOperatorTrace_def]
  simp_rw [add_apply, inner_add_right]
  exact hA.tsum_add hB

/-- Finite-sum linearity of `hilbertOperatorTrace`. -/
theorem hilbertOperatorTrace_finset_sum {α : Type*} {s : Finset α} {f : α → E →L[𝕜] E}
    (hf : ∀ a ∈ s,
      HasSummableDiagonalTraceOp (f a) (exists_hilbertBasis 𝕜 E).choose_spec.choose) :
    hilbertOperatorTrace (∑ a ∈ s, f a) = ∑ a ∈ s, hilbertOperatorTrace (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hilbertOperatorTrace_add (hf a (Finset.mem_insert_self a s))]
    · rw [ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
    · rw [hasSummableDiagonalTraceOp_iff]
      simp_rw [sum_apply, inner_sum]
      exact summable_sum fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)

/-- Additivity of `hilbertOperatorTrace` on trace-class endomorphisms. -/
theorem hilbertOperatorTrace_add_of_mem_traceClass {A B : E →L[𝕜] E}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule)
    (hB : B ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule) :
    hilbertOperatorTrace (A + B) = hilbertOperatorTrace A + hilbertOperatorTrace B :=
  hilbertOperatorTrace_add
    (hasSummableDiagonalTraceOp_of_mem_traceClass hA (exists_hilbertBasis 𝕜 E).choose_spec.choose)
    (hasSummableDiagonalTraceOp_of_mem_traceClass hB (exists_hilbertBasis 𝕜 E).choose_spec.choose)

/-- Finite-sum linearity of `hilbertOperatorTrace` on trace-class endomorphisms. -/
theorem hilbertOperatorTrace_finset_sum_of_mem_traceClass {α : Type*} {s : Finset α}
    {f : α → E →L[𝕜] E}
    (hf : ∀ a ∈ s,
      f a ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule) :
    hilbertOperatorTrace (∑ a ∈ s, f a) = ∑ a ∈ s, hilbertOperatorTrace (f a) :=
  hilbertOperatorTrace_finset_sum fun a ha ↦
    hasSummableDiagonalTraceOp_of_mem_traceClass (hf a ha)
      (exists_hilbertBasis 𝕜 E).choose_spec.choose

/-- Trace of an adjoint composition $S^\dagger \circ T$ equals the Hilbert–Schmidt inner product. -/
theorem hilbertOperatorTrace_adjoint_comp (S T : E →L[𝕜] F) :
    hilbertOperatorTrace (ContinuousLinearMap.adjoint S ∘L T) = hilbertSchmidtInnerOp S T := by
  rw [hilbertOperatorTrace_def, hilbertSchmidtInnerOp_def]
  exact tsum_congr fun i ↦ by rw [comp_apply, adjoint_inner_right]

/-- Basis independence of `hilbertOperatorTrace` for trace-class endomorphisms. -/
theorem tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass {ι : Type*} {T : E →L[𝕜] E}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    (∑' i, ⟪b i, T (b i)⟫_𝕜) = hilbertOperatorTrace T := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_isHilbertSchmidtOp_adjoint_comp_of_mem_traceClass hT
  rw [hilbertOperatorTrace_adjoint_comp, hilbertSchmidtInnerOp_eq_tsum hS₂ hS₁ b]
  exact tsum_congr fun i ↦ by rw [comp_apply, adjoint_inner_right]

/-- Rank-one trace formula: $\mathrm{Tr}(|v\rangle\langle u|) = \langle u, v \rangle$. -/
@[simp] theorem hilbertOperatorTrace_rankOne (v u : E) :
    hilbertOperatorTrace (rankOne 𝕜 v u) = ⟪u, v⟫_𝕜 := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [hilbertOperatorTrace_def, show (fun i ↦ ⟪b₀ i, rankOne 𝕜 v u (b₀ i)⟫_𝕜) =
    fun i ↦ ⟪u, b₀ i⟫_𝕜 * ⟪b₀ i, v⟫_𝕜 by ext i; simp [rankOne_apply, inner_smul_right]]
  exact b₀.tsum_inner_mul_inner u v

/-- Hilbert–Schmidt bimodule traciality: $\mathrm{Tr}(X \circ Y) = \mathrm{Tr}(Y \circ X)$. -/
theorem IsHilbertSchmidtOp.hilbertOperatorTrace_comp_comm {X : F →L[𝕜] E} {Y : E →L[𝕜] F}
    (hX : IsHilbertSchmidtOp X) (hY : IsHilbertSchmidtOp Y) :
    hilbertOperatorTrace (X ∘L Y) = hilbertOperatorTrace (Y ∘L X) := by
  let bE := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  let bF := (exists_hilbertBasis 𝕜 F).choose_spec.choose
  rw [hilbertOperatorTrace_def, hilbertOperatorTrace_def]
  let M : (exists_hilbertBasis 𝕜 E).choose → (exists_hilbertBasis 𝕜 F).choose → 𝕜 :=
    fun i j ↦ ⟪ContinuousLinearMap.adjoint X (bE i), bF j⟫_𝕜 * ⟪bF j, Y (bE i)⟫_𝕜
  have hM_row_abs (i : (exists_hilbertBasis 𝕜 E).choose) : Summable fun j ↦ ‖M i j‖ := by
    simpa [M, norm_mul, bF.repr_apply_apply,
      norm_inner_symm (ContinuousLinearMap.adjoint X (bE i))] using
      bF.summable_norm_inner_mul_norm (bF.repr (Y (bE i))) (ContinuousLinearMap.adjoint X (bE i))
  have hM_row_bound (i : (exists_hilbertBasis 𝕜 E).choose) :
      (∑' j, ‖M i j‖) ≤ ‖ContinuousLinearMap.adjoint X (bE i)‖ * ‖Y (bE i)‖ := by
    simpa [M, norm_mul, bF.repr_apply_apply,
      norm_inner_symm (ContinuousLinearMap.adjoint X (bE i))] using
      bF.tsum_norm_inner_mul_norm_le (bF.repr (Y (bE i))) (ContinuousLinearMap.adjoint X (bE i))
  have hmul_sum : Summable fun i ↦ ‖ContinuousLinearMap.adjoint X (bE i)‖ * ‖Y (bE i)‖ := by
    let fX : lp (fun _ : (exists_hilbertBasis 𝕜 E).choose ↦ F) 2 :=
      ⟨fun i ↦ ContinuousLinearMap.adjoint X (bE i), hX.adjoint.memℓp_apply bE⟩
    let fY : lp (fun _ : (exists_hilbertBasis 𝕜 E).choose ↦ F) 2 :=
      ⟨fun i ↦ Y (bE i), hY.memℓp_apply bE⟩
    simpa [fX, fY] using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fX) (lp.toNorm fY)
  have hM_prod : Summable (Function.uncurry M) := .of_norm <|
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨hM_row_abs,
        .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hM_row_bound hmul_sum⟩
  have h_lhs : (∑' i, ⟪bE i, (X ∘L Y) (bE i)⟫_𝕜) = ∑' i, ∑' j, M i j := by
    refine tsum_congr fun i ↦ ?_
    rw [comp_apply, ← adjoint_inner_left X (Y (bE i)) (bE i)]
    exact (bF.tsum_inner_mul_inner (ContinuousLinearMap.adjoint X (bE i)) (Y (bE i))).symm
  have h_rhs : (∑' j, ⟪bF j, (Y ∘L X) (bF j)⟫_𝕜) = ∑' j, ∑' i, M i j := by
    refine tsum_congr fun j ↦ ?_
    rw [comp_apply, ← adjoint_inner_left Y (X (bF j)) (bF j),
      ← bE.tsum_inner_mul_inner (ContinuousLinearMap.adjoint Y (bF j)) (X (bF j))]
    refine tsum_congr fun i ↦ ?_
    dsimp only [M]; rw [adjoint_inner_left, adjoint_inner_left, mul_comm]
  rw [h_lhs, h_rhs, hM_prod.tsum_comm]

/-- Rectangular bimodule traciality: for trace-class $T : E \to_L F$ and bounded $A : F \to_L E$,
$\mathrm{Tr}(A \circ T) = \mathrm{Tr}(T \circ A)$. -/
theorem hilbertOperatorTrace_comp_comm {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞)
    (A : F →L[𝕜] E) :
    hilbertOperatorTrace (A ∘L T) = hilbertOperatorTrace (T ∘L A) := by
  have hT_mem :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_isHilbertSchmidtOp_adjoint_comp_of_mem_traceClass hT_mem
  calc
    hilbertOperatorTrace (A ∘L (ContinuousLinearMap.adjoint S₂ ∘L S₁))
        = hilbertOperatorTrace ((A ∘L ContinuousLinearMap.adjoint S₂) ∘L S₁) := by rw [comp_assoc]
    _ = hilbertOperatorTrace (S₁ ∘L (A ∘L ContinuousLinearMap.adjoint S₂)) :=
      (hS₂.adjoint.comp_left A).hilbertOperatorTrace_comp_comm hS₁
    _ = hilbertOperatorTrace ((S₁ ∘L A) ∘L ContinuousLinearMap.adjoint S₂) := by rw [comp_assoc]
    _ = hilbertOperatorTrace (ContinuousLinearMap.adjoint S₂ ∘L (S₁ ∘L A)) :=
      (hS₁.comp_right A).hilbertOperatorTrace_comp_comm hS₂.adjoint

/-- Membership in `traceClass` is equivalent to `nuclearENorm < ∞`. -/
theorem mem_traceClass_iff_nuclearENorm_lt_top (T : E →L[𝕜] F) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule ↔
      T.nuclearENorm < ∞ := by
  simp [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

end HilbertSchmidtOp

/-! ### 2. Group Convolution and Integrated Unitary Operators -/

section GroupTestConvolution

variable {G : Type*} [Group G]

/-- The involutive test adjoint $\phi^*(g) = \overline{\phi(g^{-1})}$ on a group $G$. -/
noncomputable def involutiveTestFun (φ : G → ℂ) (g : G) : ℂ := conj (φ g⁻¹)

/-- Definitional equality for `involutiveTestFun`. -/
lemma involutiveTestFun_def (φ : G → ℂ) : involutiveTestFun φ = fun g ↦ conj (φ g⁻¹) := by rfl

/-- Pointwise evaluation of `involutiveTestFun`. -/
@[simp, grind =] lemma involutiveTestFun_apply (φ : G → ℂ) (g : G) :
    involutiveTestFun φ g = conj (φ g⁻¹) := by rfl

/-- Group convolution $(\phi_1 * \phi_2)(g) = \int_G \phi_1(g y^{-1})\phi_2(y)\,\mathrm{d}\mu_G$. -/
noncomputable def groupTestConvolution [MeasurableSpace G] (μG : Measure G)
    (φ₁ φ₂ : G → ℂ) (g : G) : ℂ :=
  ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG

/-- Definitional equality for `groupTestConvolution`. -/
lemma groupTestConvolution_def [MeasurableSpace G] (μG : Measure G) (φ₁ φ₂ : G → ℂ) :
    groupTestConvolution μG φ₁ φ₂ = fun g ↦ ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG := by rfl

/-- Pointwise evaluation of `groupTestConvolution`. -/
@[simp, grind =] lemma groupTestConvolution_apply [MeasurableSpace G] (μG : Measure G)
    (φ₁ φ₂ : G → ℂ) (g : G) :
    groupTestConvolution μG φ₁ φ₂ g = ∫ y, φ₁ (g * y⁻¹) * φ₂ y ∂μG := by rfl

/-- Right Hecke convolution $(R(f)\varphi)(x) = \int_G \varphi(x y)\,f(y)\,\mathrm{d}\mu_G(y)$. -/
noncomputable def rightHeckeConvolution [MeasurableSpace G] (μG : Measure G)
    (f φ : G → ℂ) (x : G) : ℂ :=
  ∫ y, φ (x * y) * f y ∂μG

/-- Definitional equality for `rightHeckeConvolution`. -/
lemma rightHeckeConvolution_def [MeasurableSpace G] (μG : Measure G) (f φ : G → ℂ) :
    rightHeckeConvolution μG f φ = fun x ↦ ∫ y, φ (x * y) * f y ∂μG := by rfl

/-- Pointwise evaluation of `rightHeckeConvolution`. -/
@[simp, grind =] lemma rightHeckeConvolution_apply [MeasurableSpace G] (μG : Measure G)
    (f φ : G → ℂ) (x : G) :
    rightHeckeConvolution μG f φ x = ∫ y, φ (x * y) * f y ∂μG := by rfl

end GroupTestConvolution

section IntegratedUnitary

variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Predicate that $\phi : G \to \mathbb{C}$ is $\mu_G$-integrable with Bochner $\mu_G$-integrable
orbit maps $g \mapsto \phi(g)\,\rho(g) v$ for every $v \in H$. -/
def IsIntegrableUnitaryTest (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) : Prop :=
  Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG

/-- Definitional equality for `IsIntegrableUnitaryTest`. -/
lemma isIntegrableUnitaryTest_def (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    IsIntegrableUnitaryTest μG ρ φ =
      (Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG) := by rfl

/-- Characterization of `IsIntegrableUnitaryTest`. -/
lemma isIntegrableUnitaryTest_iff (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (φ : G → ℂ) :
    IsIntegrableUnitaryTest μG ρ φ ↔
      Integrable φ μG ∧ ∀ v : H, Integrable (fun g ↦ φ g • (ρ g v)) μG := by rfl

/-- The zero test function satisfies `IsIntegrableUnitaryTest`. -/
@[simp] lemma isIntegrableUnitaryTest_zero (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsIntegrableUnitaryTest μG ρ 0 := by simp [isIntegrableUnitaryTest_iff]

/-- Bounded linear operator $\int_G \phi(g)\,\rho(g)\,\mathrm{d}\mu_G(g)$ from an
`IsIntegrableUnitaryTest` witness. -/
noncomputable def IsIntegrableUnitaryTest.toCLM {μG : Measure G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)}
    {φ : G → ℂ} (h : IsIntegrableUnitaryTest μG ρ φ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ g, φ g • (ρ g v) ∂μG
      map_add' := fun u v ↦ by simp only [map_add, smul_add]; exact integral_add (h.2 u) (h.2 v)
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        have hpt : (fun g ↦ φ g • c • (ρ g v)) = fun g ↦ c • (φ g • (ρ g v)) := by
          ext g; exact smul_comm (φ g) c (ρ g v)
        rw [hpt, integral_smul] }
    (∫ g, ‖φ g‖ ∂μG) fun v ↦ by
      calc ‖∫ g, φ g • (ρ g v) ∂μG‖
          ≤ ∫ g, ‖φ g • (ρ g v)‖ ∂μG := norm_integral_le_integral_norm _
        _ = ∫ g, ‖φ g‖ * ‖v‖ ∂μG :=
            integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
              dsimp only; rw [norm_smul, LinearIsometryEquiv.norm_map])
        _ = (∫ g, ‖φ g‖ ∂μG) * ‖v‖ := integral_mul_const _ _

/-- Pointwise Bochner-integral evaluation of `IsIntegrableUnitaryTest.toCLM`. -/
@[simp, grind =] lemma IsIntegrableUnitaryTest.toCLM_apply
    {μG : Measure G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {φ : G → ℂ}
    (h : IsIntegrableUnitaryTest μG ρ φ) (v : H) :
    h.toCLM v = ∫ g, φ g • (ρ g v) ∂μG := by rfl

/-- The Bochner-integrated unitary operator $\pi_{\mu_G, \rho}(\phi) \in \mathcal{B}(H)$. -/
noncomputable def integratedUnitaryCLM
    (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) : H →L[ℂ] H :=
  by classical exact if h : IsIntegrableUnitaryTest μG ρ φ then h.toCLM else 0

/-- Definitional branch expansion of `integratedUnitaryCLM`. -/
lemma integratedUnitaryCLM_def (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ)
    [Decidable (IsIntegrableUnitaryTest μG ρ φ)] :
    integratedUnitaryCLM μG ρ φ =
      if h : IsIntegrableUnitaryTest μG ρ φ then h.toCLM else 0 := by
  classical exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Integrating the zero test function yields the zero operator. -/
@[simp] lemma integratedUnitaryCLM_zero (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    integratedUnitaryCLM μG ρ 0 = 0 := by
  classical rw [integratedUnitaryCLM_def]; split_ifs with h
  · ext v; simp
  · rfl

/-- Integrating any test function against the zero measure yields the zero operator. -/
@[simp] lemma integratedUnitaryCLM_zero_measure (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    integratedUnitaryCLM (0 : Measure G) ρ φ = 0 := by
  classical rw [integratedUnitaryCLM_def]; split_ifs with h
  · ext v; simp
  · rfl

/-- Pointwise Bochner-integral formula for `integratedUnitaryCLM`. -/
theorem integratedUnitaryCLM_apply_of_isIntegrable (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    {φ : G → ℂ} (h : IsIntegrableUnitaryTest μG ρ φ) (v : H) :
    integratedUnitaryCLM μG ρ φ v = ∫ g, φ g • (ρ g v) ∂μG := by
  classical
  have heq : integratedUnitaryCLM μG ρ φ = h.toCLM := by
    rw [integratedUnitaryCLM_def]; exact dite_eq_left h
  rw [heq, IsIntegrableUnitaryTest.toCLM_apply]

/-- Operator-norm bound $\|\pi_{\mu_G, \rho}(\phi)\| \le \int_G \|\phi(g)\|\,\mathrm{d}\mu_G$. -/
theorem norm_integratedUnitaryCLM_le (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : G → ℂ) :
    ‖integratedUnitaryCLM μG ρ φ‖ ≤ ∫ g, ‖φ g‖ ∂μG := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun v ↦ ?_
  by_cases h : IsIntegrableUnitaryTest μG ρ φ
  · rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ h v]
    calc ‖∫ g, φ g • (ρ g v) ∂μG‖
        ≤ ∫ g, ‖φ g • (ρ g v)‖ ∂μG := norm_integral_le_integral_norm _
      _ = ∫ g, ‖φ g‖ * ‖v‖ ∂μG :=
          integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
            dsimp only; rw [norm_smul, LinearIsometryEquiv.norm_map])
      _ = (∫ g, ‖φ g‖ ∂μG) * ‖v‖ := integral_mul_const _ _
  · have h0 : integratedUnitaryCLM μG ρ φ = 0 := by
      rw [integratedUnitaryCLM_def]; exact dite_eq_right h
    rw [h0, zero_apply, norm_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg v)

/-- Adjoint intertwining: $\pi_{\mu_G, \rho}(\phi^*) = \pi_{\mu_G, \rho}(\phi)^\dagger$. -/
theorem integratedUnitaryCLM_involutive_eq_adjoint [CompleteSpace H] [MeasurableInv G]
    (μG : Measure G) [μG.IsInvInvariant] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {φ : G → ℂ}
    (h : IsIntegrableUnitaryTest μG ρ φ)
    (hStar : IsIntegrableUnitaryTest μG ρ (involutiveTestFun φ)) :
    integratedUnitaryCLM μG ρ (involutiveTestFun φ) =
      ContinuousLinearMap.adjoint (integratedUnitaryCLM μG ρ φ) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro u w
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hStar u,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h w]
  have hright : ⟪u, ∫ g, φ g • (ρ g w) ∂μG⟫_ℂ = ∫ g, ⟪u, φ g • (ρ g w)⟫_ℂ ∂μG := by
    exact ((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm (h.2 w) |>.symm
  have hleft : ⟪∫ g, involutiveTestFun φ g • (ρ g u) ∂μG, w⟫_ℂ =
      ∫ g, ⟪involutiveTestFun φ g • (ρ g u), w⟫_ℂ ∂μG := by
    have h1 : ⟪w, ∫ g, involutiveTestFun φ g • (ρ g u) ∂μG⟫_ℂ =
        ∫ g, ⟪w, involutiveTestFun φ g • (ρ g u)⟫_ℂ ∂μG :=
      (((innerSL ℂ w).restrictScalars ℝ).integral_comp_comm (hStar.2 u)).symm
    rw [← inner_conj_symm, h1, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ inner_conj_symm _ _)
  rw [hleft, hright]
  have hpt : (fun g ↦ ⟪involutiveTestFun φ g • (ρ g u), w⟫_ℂ) =
      fun g ↦ ⟪u, φ g⁻¹ • (ρ g⁻¹ w)⟫_ℂ := by
    ext g
    rw [inner_smul_left, inner_smul_right, involutiveTestFun_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply, show ρ g⁻¹ w = (ρ g).symm w from
        congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e w) (map_inv ρ g),
      LinearIsometryEquiv.inner_map_eq_flip]
  rw [hpt]; exact integral_inv_eq_self (fun x ↦ ⟪u, φ x • (ρ x w)⟫_ℂ) μG

/-- Convolution-to-composition homomorphism:
$\pi_{\mu_G, \rho}(\phi_1 * \phi_2) = \pi_{\mu_G, \rho}(\phi_1) \circ \pi_{\mu_G, \rho}(\phi_2)$. -/
theorem integratedUnitaryCLM_conv_eq_comp [CompleteSpace H] [MeasurableMul G]
    (μG : Measure G) [SFinite μG] [μG.IsMulRightInvariant] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    {φ₁ φ₂ : G → ℂ}
    (h₁ : IsIntegrableUnitaryTest μG ρ φ₁) (h₂ : IsIntegrableUnitaryTest μG ρ φ₂)
    (hconv : IsIntegrableUnitaryTest μG ρ (groupTestConvolution μG φ₁ φ₂))
    (hprod₁ : ∀ u : H,
      Integrable (Function.uncurry fun g y ↦ (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u)) (μG.prod μG))
    (hprod₂ : ∀ u : H,
      Integrable (Function.uncurry fun x y ↦ (φ₁ x * φ₂ y) • (ρ (x * y) u)) (μG.prod μG)) :
    integratedUnitaryCLM μG ρ (groupTestConvolution μG φ₁ φ₂) =
      (integratedUnitaryCLM μG ρ φ₁).comp (integratedUnitaryCLM μG ρ φ₂) := by
  ext u
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hconv u, ContinuousLinearMap.comp_apply,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₁ _,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₂ u]
  have hlhs : (∫ g, groupTestConvolution μG φ₁ φ₂ g • (ρ g u) ∂μG) =
      ∫ g, ∫ y, (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u) ∂μG ∂μG :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only; rw [groupTestConvolution_apply, ← integral_smul_const])
  rw [hlhs, integral_integral_swap (hprod₁ u)]
  have htrans : (∫ y, ∫ g, (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u) ∂μG ∂μG) =
      ∫ y, ∫ x, (φ₁ x * φ₂ y) • (ρ (x * y) u) ∂μG ∂μG :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; simpa only [mul_inv_cancel_right] using
        (integral_mul_right_eq_self
          (fun g : G ↦ (φ₁ (g * y⁻¹) * φ₂ y) • (ρ g u)) (μ := μG) y).symm)
  rw [htrans, ← integral_integral_swap (hprod₂ u)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let L : H →L[ℝ] H := (ρ x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hLx : ρ x (∫ y, φ₂ y • (ρ y u) ∂μG) = ∫ y, ρ x (φ₂ y • (ρ y u)) ∂μG :=
    (L.integral_comp_comm (h₂.2 u)).symm
  rw [hLx, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [map_smul, smul_smul]; congr 1
  exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e u) (map_mul ρ x y)

end IntegratedUnitary

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsHilbertSchmidtOp` and `HasSummableDiagonalTraceOp`:
the identity on $\mathbb{C}$ is Hilbert–Schmidt with trace $1$, while the identity on
$\ell^2(\mathbb{N}, \mathbb{C})$ is neither Hilbert–Schmidt nor diagonally trace-summable. -/
private theorem exists_hilbertTrace_pos_neg_witness :
    (IsHilbertSchmidtOp (ContinuousLinearMap.id ℂ ℂ) ∧
      hilbertOperatorTrace (ContinuousLinearMap.id ℂ ℂ) = 1) ∧
    (¬ IsHilbertSchmidtOp (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ HasSummableDiagonalTraceOp (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))) := by
  have hidC : ContinuousLinearMap.id ℂ ℂ = rankOne ℂ (1 : ℂ) (1 : ℂ) := by
    ext; simp
  have hhsC : IsHilbertSchmidtOp (ContinuousLinearMap.id ℂ ℂ) := by
    let b := (stdOrthonormalBasis ℂ ℂ).toHilbertBasis
    rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top _ b, hilbertSchmidtEnergy_def]
    simp
  have htrC : hilbertOperatorTrace (ContinuousLinearMap.id ℂ ℂ) = 1 := by
    rw [hidC, hilbertOperatorTrace_rankOne]; simp
  let bN : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  have hnotDiag : ¬ HasSummableDiagonalTraceOp
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) bN := by
    rw [hasSummableDiagonalTraceOp_iff]
    have hdiag : (fun i : ℕ ↦ ⟪bN i,
        (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (bN i)⟫_ℂ) =
        fun _ ↦ (1 : ℂ) := by
      ext i
      simpa using orthonormal_iff_ite.mp bN.orthonormal i i
    rw [hdiag]
    intro hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero)
  have hnotHS : ¬ IsHilbertSchmidtOp (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    intro hhs
    have hs : Summable fun i : ℕ ↦ ‖(ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (bN i)‖ ^ 2 :=
      ((ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).hilbertSchmidtEnergy_ne_top_iff_summable
        bN).1 (hhs.hilbertSchmidtEnergy_ne_top bN)
    have hnorm : (fun i : ℕ ↦ ‖(ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (bN i)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext i; simp [bN.orthonormal.1 i]
    rw [hnorm] at hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero)
  exact ⟨⟨hhsC, htrC⟩, ⟨hnotHS, hnotDiag⟩⟩

/-- Positive and negative witnesses for `IsIntegrableUnitaryTest` on `Multiplicative ℤ`. -/
private theorem exists_isIntegrableUnitaryTest_pos_neg_witness :
    let mG : MeasurableSpace (Multiplicative ℤ) := ⊤
    (∃ φ : Multiplicative ℤ → ℂ, φ ≠ 0 ∧ @IsIntegrableUnitaryTest (Multiplicative ℤ) ℂ _ mG _ _
      (@Measure.dirac (Multiplicative ℤ) mG 1) (1 : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) φ) ∧
    (∃ φ : Multiplicative ℤ → ℂ, ¬ @IsIntegrableUnitaryTest (Multiplicative ℤ) ℂ _ mG _ _
      (@Measure.count (Multiplicative ℤ) mG) (1 : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) φ) := by
  let _ : MeasurableSpace (Multiplicative ℤ) := ⊤
  refine ⟨⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 1),
    integrable_dirac (by simp), fun _ ↦ integrable_dirac (by simp)⟩,
    ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have h0 : Filter.Tendsto (fun _ : Multiplicative ℤ ↦ (1 : ℝ)) Filter.cofinite (nhds 0) := by
    simpa using (integrable_count_iff.mp h.1).tendsto_cofinite_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end Witnesses

end PaperLib.RepresentationTheory.TwistedTrace
