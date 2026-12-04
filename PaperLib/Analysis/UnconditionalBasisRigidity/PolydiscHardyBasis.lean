module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyUpper
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import Mathlib.Data.Nat.Pairing

/-!
# Multi-Dimensional Wavelet Unconditional Basis of `PolydiscHardy p d`

This module lifts the 1D analytic Malvar–Coifman–Meyer wavelet theory (`PolydiscHardyWavelet`,
`PolydiscHardyLower`, `PolydiscHardyUpper`) to the $d$-dimensional polydisc Hardy space
`PolydiscHardy p d` ($0 < p \le 1$, $1 \le d$) over any scalar field `𝕜 ∈ {ℝ, ℂ}` acting via
`NormedAlgebra 𝕜 ℂ`:

1. **Multi-dimensional wavelet basis & biorthogonal functionals**: `PolyWavIdx d`,
   `polyWavIdxEquivNat`, `polyWavPoly`, `polyWavVec`, `polyWavDual`, exact biorthogonality, and
   exact finite monomial expansion.
2. **$d$-dimensional Hilbert-space-valued square-function equivalence**: uniform two-sided $L^p$
   equivalence between `polyWavSum` on `polydiscTorusMeasure d` and `polyWavSqFun` on
   `cubeMeasure d` by induction on `d` using `PiLp 2`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyLower PolydiscHardyUpper

namespace PolydiscHardyBasis

/-! ### Section 1: Multi-dimensional Wavelet Index, Polynomials, Vectors, and Duals -/

section PolyWavDefs

/-- Multi-dimensional wavelet index `Fin d → WavIdx`. -/
abbrev PolyWavIdx (d : ℕ) : Type := Fin d → WavIdx

/-- Explicit bijection `PolyWavIdx d ≃ ℕ` for every `1 ≤ d`. -/
def polyWavIdxEquivNat : (d : ℕ) → 1 ≤ d → PolyWavIdx d ≃ ℕ
  | 0, hd => absurd hd (by omega)
  | 1, _ => (Equiv.funUnique (Fin 1) WavIdx).trans wavIdxEquivNat
  | d + 2, _ =>
    ((Fin.consEquiv (fun _ : Fin (d + 2) ↦ WavIdx)).symm).trans
      ((Equiv.prodCongr wavIdxEquivNat (polyWavIdxEquivNat (d + 1) (by omega))).trans
        Nat.pairEquiv)

/-- Product of 1D wavelet polynomials `∏ i, wavPoly (e i) (z i)`. -/
noncomputable def polyWavPoly {d : ℕ} (e : PolyWavIdx d) (z : Fin d → ℂ) : ℂ :=
  ∏ i : Fin d, wavPoly (e i) (z i)

/-- Product of 1D scale lengths `∏ i, scaleLen (e i).1.1`. -/
def polyWavScaleLen {d : ℕ} (e : PolyWavIdx d) : ℕ :=
  ∏ i : Fin d, scaleLen (e i).1.1

theorem polyWavScaleLen_pos {d : ℕ} (e : PolyWavIdx d) : 0 < polyWavScaleLen e :=
  Finset.prod_pos fun i _ ↦ scaleLen_pos (e i).1.1

theorem polyWavScaleLen_cast_pos {d : ℕ} (e : PolyWavIdx d) : (0 : ℝ) < (polyWavScaleLen e : ℝ) :=
  Nat.cast_pos.mpr (polyWavScaleLen_pos e)

/-- Frequency support box `∏ i, wavSupp (e i).1.1` of `polyWavPoly e`. -/
def polyWavSupp {d : ℕ} (e : PolyWavIdx d) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ wavSupp (e i).1.1

/-- Product of 1D real wavelet coefficients `∏ i, wavCoeff (e i) (α i)`. -/
noncomputable def polyWavCoeff {d : ℕ} (e : PolyWavIdx d) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, wavCoeff (e i) (α i)

/-- Finite set of multi-dimensional wavelets whose frequency support can contain `α`. -/
def polyWavIdxOfMode {d : ℕ} (α : Fin d → ℕ) : Finset (PolyWavIdx d) :=
  Fintype.piFinset fun i ↦ wavIdxOfMode (α i)

theorem polyWavCoeff_eq_zero_of_notMem {d : ℕ} {e : PolyWavIdx d} {α : Fin d → ℕ}
    (hα : α ∉ polyWavSupp e) : polyWavCoeff e α = 0 := by
  have hnot : ¬ ∀ i : Fin d, α i ∈ wavSupp (e i).1.1 := by
    simpa [polyWavSupp, Fintype.mem_piFinset] using hα
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ i) (wavCoeff_eq_zero_of_notMem hi)

theorem polyWavCoeff_eq_zero_of_notMem_mode {d : ℕ} {e : PolyWavIdx d} {α : Fin d → ℕ}
    (he : e ∉ polyWavIdxOfMode α) : polyWavCoeff e α = 0 := by
  have hnot : ¬ ∀ i : Fin d, e i ∈ wavIdxOfMode (α i) := by
    simpa [polyWavIdxOfMode, Fintype.mem_piFinset] using he
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ i) (wavCoeff_eq_zero_of_notMem_mode hi)

theorem polyWavPoly_eq_sum {d : ℕ} (e : PolyWavIdx d) (z : Fin d → ℂ) :
    polyWavPoly e z =
      ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) * ∏ i : Fin d, z i ^ α i := by
  unfold polyWavPoly polyWavSupp polyWavCoeff
  simp_rw [wavPoly_def]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem continuous_polyWavPoly {d : ℕ} (e : PolyWavIdx d) : Continuous (polyWavPoly e) :=
  continuous_finsetProd _ fun i _ ↦ (continuous_wavPoly (e i)).comp (continuous_apply i)

/-- The `e`-th analytic wavelet polynomial viewed as an element of `PolydiscHardy p d`. -/
noncomputable def polyWavVec (p : ℝ) (d : ℕ) [Fact (0 < p)] (e : PolyWavIdx d) :
    PolydiscHardy p d :=
  ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) • PolydiscHardy.monomial p d α

theorem polyWavVec_apply_of_mem {p : ℝ} {d : ℕ} [Fact (0 < p)] (e : PolyWavIdx d)
    {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    polyWavVec p d e z = polyWavPoly e z := by
  unfold polyWavVec
  rw [polyWavPoly_eq_sum]
  induction (polyWavSupp e) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, PolydiscHardy.add_apply, PolydiscHardy.smul_apply,
      PolydiscHardy.monomial_apply_of_mem a hz, ih]

theorem taylorCoeffCLM_polyWavVec {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (α : Fin d → ℕ) (e : PolyWavIdx d) :
    PolydiscHardy.taylorCoeffCLM p d α (polyWavVec p d e) = (polyWavCoeff e α : ℂ) := by
  unfold polyWavVec
  rw [map_sum]
  simp_rw [map_smul, PolydiscHardy.taylorCoeffCLM_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hα : α ∈ polyWavSupp e
  · rw [Finset.sum_ite_eq, ite_eq_left hα]
  · rw [Finset.sum_ite_eq, ite_eq_right hα, polyWavCoeff_eq_zero_of_notMem hα, Complex.ofReal_zero]

/-- Continuous complex-linear coordinate functional dual to `polyWavVec p d e`. -/
noncomputable def polyWavDual (p : ℝ) (d : ℕ) [Fact (0 < p)] (e : PolyWavIdx d) :
    PolydiscHardy p d →L[ℂ] ℂ :=
  ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) • PolydiscHardy.taylorCoeffCLM p d α

theorem polyWavDual_apply {p : ℝ} {d : ℕ} [Fact (0 < p)] (e : PolyWavIdx d)
    (f : PolydiscHardy p d) :
    polyWavDual p d e f =
      ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) * PolydiscHardy.taylorCoeffCLM p d α f := by
  unfold polyWavDual
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

/-- Exact biorthogonality of `polyWavDual` and `polyWavVec`. -/
theorem polyWavDual_polyWavVec {p : ℝ} {d : ℕ} [Fact (0 < p)] (e e' : PolyWavIdx d) :
    polyWavDual p d e (polyWavVec p d e') = if e = e' then 1 else 0 := by
  rw [polyWavDual_apply]
  simp_rw [taylorCoeffCLM_polyWavVec]
  have hreal :
      (∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) * (polyWavCoeff e' α : ℂ)) =
        ((∑ α ∈ polyWavSupp e, polyWavCoeff e α * polyWavCoeff e' α : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  have hprod :
      (∑ α ∈ polyWavSupp e, polyWavCoeff e α * polyWavCoeff e' α) =
        ∏ i : Fin d, ∑ n ∈ wavSupp (e i).1.1, wavCoeff (e i) n * wavCoeff (e' i) n := by
    unfold polyWavSupp polyWavCoeff
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  have hterm : ∀ i : Fin d,
      (∑ n ∈ wavSupp (e i).1.1, wavCoeff (e i) n * wavCoeff (e' i) n) =
        if e i = e' i then 1 else 0 := fun i ↦ by
    have hsup : ∑ n ∈ wavSupp (e i).1.1 ∪ wavSupp (e' i).1.1,
        wavCoeff (e i) n * wavCoeff (e' i) n = if e i = e' i then 1 else 0 :=
      sum_wavCoeff_mul_wavCoeff (e i) (e' i)
    rw [← hsup]
    refine Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ ?_
    rw [wavCoeff_eq_zero_of_notMem hn, zero_mul]
  simp_rw [hterm]
  by_cases h : e = e'
  · subst h; simp
  · have hex : ∃ i : Fin d, e i ≠ e' i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),
      Complex.ofReal_zero]

/-- Exact finite expansion of every monomial into `polyWavVec`. -/
theorem monomial_eq_sum_polyWavVec (p : ℝ) (d : ℕ) [Fact (0 < p)] (α : Fin d → ℕ) :
    PolydiscHardy.monomial p d α =
      ∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e α : ℂ) • polyWavVec p d e := by
  apply PolydiscHardy.ext
  intro z hz
  rw [PolydiscHardy.monomial_apply_of_mem α hz]
  have hsum_apply :
      (∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e α : ℂ) • polyWavVec p d e) z =
        ∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e α : ℂ) * polyWavPoly e z := by
    induction (polyWavIdxOfMode α) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, PolydiscHardy.add_apply, PolydiscHardy.smul_apply,
        polyWavVec_apply_of_mem a hz, ih]
  rw [hsum_apply]
  unfold polyWavIdxOfMode polyWavCoeff polyWavPoly
  have hprod :
      (∏ i : Fin d, z i ^ α i) =
        ∏ i : Fin d, ∑ e ∈ wavIdxOfMode (α i), (wavCoeff e (α i) : ℂ) * wavPoly e (z i) :=
    Finset.prod_congr rfl fun i _ ↦ monomial_eq_sum_wavPoly (α i) (z i)
  rw [hprod, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- Exact finite coefficient reconstruction for Taylor coefficients from wavelet duals. -/
theorem sum_polyWavDual_mul_polyWavCoeff {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (α : Fin d → ℕ) (f : PolydiscHardy p d) :
    ∑ e ∈ polyWavIdxOfMode α, polyWavDual p d e f * (polyWavCoeff e α : ℂ) =
      PolydiscHardy.taylorCoeffCLM p d α f := by
  let B : Finset (Fin d → ℕ) := (polyWavIdxOfMode α).biUnion polyWavSupp
  have hsub : ∀ e ∈ polyWavIdxOfMode α, polyWavSupp e ⊆ B :=
    fun e he ↦ Finset.subset_biUnion_of_mem polyWavSupp he
  have h1 : ∀ e ∈ polyWavIdxOfMode α,
      polyWavDual p d e f * (polyWavCoeff e α : ℂ) =
        ∑ β ∈ B, (polyWavCoeff e β : ℂ) * (polyWavCoeff e α : ℂ) *
          PolydiscHardy.taylorCoeffCLM p d β f := fun e he ↦ by
    rw [polyWavDual_apply, Finset.sum_mul]
    rw [← Finset.sum_subset (hsub e he) fun β _ hβ ↦ by
      rw [polyWavCoeff_eq_zero_of_notMem hβ]; simp]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ β : Fin d → ℕ,
      (∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e β : ℂ) * (polyWavCoeff e α : ℂ)) =
        if α = β then 1 else 0 := fun β ↦ by
    have hreal :
        (∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e β : ℂ) * (polyWavCoeff e α : ℂ)) =
          ((∑ e ∈ polyWavIdxOfMode α, polyWavCoeff e β * polyWavCoeff e α : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal]
    have hprod :
        (∑ e ∈ polyWavIdxOfMode α, polyWavCoeff e β * polyWavCoeff e α) =
          ∏ i : Fin d, ∑ e ∈ wavIdxOfMode (α i), wavCoeff e (β i) * wavCoeff e (α i) := by
      unfold polyWavIdxOfMode polyWavCoeff
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod]
    have h1d : ∀ i : Fin d,
        (∑ e ∈ wavIdxOfMode (α i), wavCoeff e (β i) * wavCoeff e (α i)) =
          if α i = β i then 1 else 0 := fun i ↦ by
      have hcomm : (∑ e ∈ wavIdxOfMode (α i), wavCoeff e (β i) * wavCoeff e (α i)) =
          ∑ e ∈ wavIdxOfMode (α i), wavCoeff e (α i) * wavCoeff e (β i) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm, sum_wavCoeff_mode_mul (α i) (β i)]
    simp_rw [h1d]
    by_cases h : α = β
    · subst h; simp
    · have hex : ∃ i : Fin d, α i ≠ β i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),
        Complex.ofReal_zero]
  have hsum2 :
      (∑ β ∈ B, ∑ e ∈ polyWavIdxOfMode α,
        (polyWavCoeff e β : ℂ) * (polyWavCoeff e α : ℂ) *
          PolydiscHardy.taylorCoeffCLM p d β f) =
        ∑ β ∈ B, (if α = β then 1 else 0) * PolydiscHardy.taylorCoeffCLM p d β f := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_mul, hinner β]
  rw [hsum2]
  simp_rw [ite_mul, one_mul, zero_mul]
  have hαB : α ∈ B := by
    by_contra hnot
    have h0 : (∑ e ∈ polyWavIdxOfMode α, (polyWavCoeff e α : ℂ) * (polyWavCoeff e α : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hnot' : α ∉ polyWavSupp e := fun hmem ↦ hnot (hsub e he hmem)
      rw [polyWavCoeff_eq_zero_of_notMem hnot']; simp
    have h1' := hinner α
    rw [ite_eq_left rfl] at h1'
    exact one_ne_zero (h1'.symm.trans h0)
  rw [Finset.sum_ite_eq, ite_eq_left hαB]

end PolyWavDefs

/-! ### Section 2: $d$-Dimensional Cube Measure and Hilbert-Valued Square-Function Equivalence -/

section SquareFunctionEquiv

/-- Normalized Lebesgue probability measure on `[0, 1) ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

/-- Defining formula for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) :=
  rfl

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

/-- Normalized Lebesgue probability measure on `[0, 1)^d ⊆ Fin d → ℝ`. -/
noncomputable def cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ unitIntervalMeasure)

instance instIsProbabilityMeasureCubeMeasure (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure; infer_instance

private lemma integrable_cons_of_integrable_cubeMeasure {E : Type*} [NormedAddCommGroup E]
    {d : ℕ} {g : (Fin (d + 1) → ℝ) → E} (hg : Integrable g (cubeMeasure (d + 1))) :
    Integrable (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
      (unitIntervalMeasure.prod (cubeMeasure d)) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ unitIntervalMeasure) 0).symm
  have hcast : ∀ p : ℝ × (Fin d → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm p =
        Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := fun p ↦ by
    ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hcomp := (hmp.integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr hg
  unfold cubeMeasure
  simpa only [Function.comp_def, hcast] using hcomp

/-- Fubini splitting of `cubeMeasure (d + 1)` into `[0, 1)` and `cubeMeasure d`. -/
theorem integral_cubeMeasure_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {g : (Fin (d + 1) → ℝ) → E} (hg : Integrable g (cubeMeasure (d + 1))) :
    ∫ t, g t ∂(cubeMeasure (d + 1)) =
      ∫ t₀ in Set.Ico (0 : ℝ) 1, (∫ t', g (Fin.cons (α := fun _ ↦ ℝ) t₀ t') ∂(cubeMeasure d)) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ unitIntervalMeasure) 0).symm
  have hcast : ∀ p : ℝ × (Fin d → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm p =
        Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := fun p ↦ by
    ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hprod : ∫ t, g t ∂(cubeMeasure (d + 1)) =
      ∫ p : ℝ × (Fin d → ℝ), g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
        ∂(unitIntervalMeasure.prod (cubeMeasure d)) := by
    have hcomp := hmp.integral_comp' g
    unfold cubeMeasure
    simpa only [hcast] using hcomp.symm
  rw [hprod]
  exact integral_prod _ (integrable_cons_of_integrable_cubeMeasure hg)

/-- Finite Hilbert-space-valued multi-dimensional wavelet sum. -/
noncomputable def polyWavSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (z : Fin d → ℂ) : H :=
  ∑ e ∈ S, polyWavPoly e z • c e

/-- Dyadic box `∏ i, wavInterval (e i) ⊆ [0, 1)^d`. -/
noncomputable def polyWavBox {d : ℕ} (e : PolyWavIdx d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ wavInterval (e i)

theorem measurableSet_polyWavBox {d : ℕ} (e : PolyWavIdx d) : MeasurableSet (polyWavBox e) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_wavInterval (e i)

theorem polyWavBox_cons {d : ℕ} (e₀ : WavIdx) (e' : PolyWavIdx d) (t₀ : ℝ) (t' : Fin d → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) t₀ t' ∈ polyWavBox (Fin.cons (α := fun _ ↦ WavIdx) e₀ e') ↔
      t₀ ∈ wavInterval e₀ ∧ t' ∈ polyWavBox e' := by
  simp only [polyWavBox, Set.mem_univ_pi]
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩
  · rintro ⟨h0, h'⟩ i
    exact Fin.cases (by simpa using h0) (fun j ↦ by simpa using h' j) i

theorem cubeMeasure_polyWavBox {d : ℕ} (e : PolyWavIdx d) :
    cubeMeasure d (polyWavBox e) = ENNReal.ofReal (1 / (polyWavScaleLen e : ℝ)) := by
  unfold cubeMeasure polyWavBox
  rw [Measure.pi_pi]
  have h1d : ∀ i : Fin d,
      unitIntervalMeasure (wavInterval (e i)) =
        ENNReal.ofReal (1 / (scaleLen (e i).1.1 : ℝ)) := fun i ↦ by
    unfold unitIntervalMeasure
    rw [Measure.restrict_apply (measurableSet_wavInterval (e i)),
      Set.inter_eq_left.mpr (wavInterval_subset_Ico (e i)), volume_wavInterval]
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
  congr 1
  unfold polyWavScaleLen
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]

theorem cubeMeasure_polyWavBox_toReal {d : ℕ} (e : PolyWavIdx d) :
    (cubeMeasure d (polyWavBox e)).toReal = 1 / (polyWavScaleLen e : ℝ) := by
  rw [cubeMeasure_polyWavBox, ENNReal.toReal_ofReal (by positivity)]

/-- Squared $d$-dimensional dyadic wavelet square function on `Fin d → ℝ`. -/
noncomputable def polyWavSqFunSq {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) : ℝ :=
  ∑ e ∈ S, (polyWavBox e).indicator (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2) t

/-- $d$-dimensional dyadic wavelet square function `sqrt (polyWavSqFunSq S c t)`. -/
noncomputable def polyWavSqFun {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) : ℝ :=
  Real.sqrt (polyWavSqFunSq S c t)

theorem polyWavSqFunSq_nonneg {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    0 ≤ polyWavSqFunSq S c t :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t

theorem polyWavSqFun_nonneg {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    0 ≤ polyWavSqFun S c t :=
  Real.sqrt_nonneg _

@[simp]
theorem polyWavSqFun_sq {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    polyWavSqFun S c t ^ 2 = polyWavSqFunSq S c t :=
  Real.sq_sqrt (polyWavSqFunSq_nonneg S c t)

theorem measurable_polyWavSqFun {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) :
    Measurable (polyWavSqFun S c) :=
  (Finset.measurable_sum S fun e _ ↦
    measurable_const.indicator (measurableSet_polyWavBox e)).sqrt

theorem polyWavSqFunSq_le_sum {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    polyWavSqFunSq S c t ≤ ∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2 :=
  Finset.sum_le_sum fun e _ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) t

theorem integrable_polyWavSqFun_rpow {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) {p : ℝ} (hp0 : 0 < p) :
    Integrable (fun t ↦ polyWavSqFun S c t ^ p) (cubeMeasure d) := by
  set M : ℝ := (Real.sqrt (∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2)) ^ p
  refine Integrable.mono' (integrable_const M)
    ((measurable_polyWavSqFun S c).pow_const p).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg S c t) p)]
  exact Real.rpow_le_rpow (polyWavSqFun_nonneg S c t)
    (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S c t)) hp0.le

theorem continuous_polyWavSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) :
    Continuous (polyWavSum S c) :=
  continuous_finsetSum S fun e _ ↦ (continuous_polyWavPoly e).smul continuous_const

/-- Auxiliary induction step factorizing a `(d + 1)`-dimensional wavelet sum into a 1D wavelet sum
valued in `PiLp 2 (fun _ : S' ↦ H)`. -/
private lemma polyWav_factor_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Finset (PolyWavIdx (d + 1))) (c : PolyWavIdx (d + 1) → H) :
    let S₀ : Finset WavIdx := S.image (fun e ↦ e 0)
    let S' : Finset (PolyWavIdx d) := S.image Fin.tail
    let c' : PolyWavIdx (d + 1) → H := fun e ↦ if e ∈ S then c e else 0
    let a : AddCircle (1 : ℝ) → PolyWavIdx d → H := fun θ₀ e' ↦
      ∑ e₀ ∈ S₀, wavPoly e₀ (circleChar θ₀) • c' (Fin.cons e₀ e')
    let v : (Fin d → ℝ) → WavIdx → PiLp 2 (fun _ : S' ↦ H) := fun t' e₀ ↦
      WithLp.toLp 2 (fun e' : S' ↦
        (((polyWavBox e'.1).indicator
          (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
          c' (Fin.cons e₀ e'.1))
    (∀ (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)),
      polyWavSum S c (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i)) =
        polyWavSum S' (a θ₀) (fun j ↦ circleChar (θ' j))) ∧
    (∀ (t' : Fin d → ℝ) (θ₀ : AddCircle (1 : ℝ)),
      polyWavSqFun S' (a θ₀) t' = ‖wavSum S₀ (v t') (circleChar θ₀)‖) ∧
    (∀ (t₀ : ℝ) (t' : Fin d → ℝ),
      polyWavSqFun S c (Fin.cons (α := fun _ ↦ ℝ) t₀ t') = wavSqFun S₀ (v t') t₀) := by
  classical
  intro S₀ S' c' a v
  have hS_sub : S ⊆ (S₀ ×ˢ S').image (fun p ↦ Fin.cons (α := fun _ ↦ WavIdx) p.1 p.2) := by
    intro e he
    refine Finset.mem_image.mpr ⟨(e 0, Fin.tail e),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩, ?_⟩
    exact Fin.cons_self_tail e
  have hcons_inj : Function.Injective
      (fun p : WavIdx × PolyWavIdx d ↦ Fin.cons (α := fun _ ↦ WavIdx) p.1 p.2) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : a₁ = a₂ := by simpa using congrFun h 0
    have ht : b₁ = b₂ := funext fun j ↦ by simpa using congrFun h j.succ
    exact Prod.ext h0 ht
  refine ⟨fun θ₀ θ' ↦ ?_, fun t' θ₀ ↦ ?_, fun t₀ t' ↦ ?_⟩
  · unfold polyWavSum
    have h1 : (∑ e ∈ S, polyWavPoly e
          (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i)) • c e) =
        ∑ e ∈ (S₀ ×ˢ S').image (fun p ↦ Fin.cons (α := fun _ ↦ WavIdx) p.1 p.2),
          polyWavPoly e
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i)) • c' e := by
      rw [← Finset.sum_subset hS_sub]
      · refine Finset.sum_congr rfl fun e he ↦ by simp [c', he]
      · intro e _ he; simp [c', he]
    rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ hcons_inj h), Finset.sum_product_right]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    dsimp only [a]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    have hpoly : polyWavPoly (Fin.cons e₀ e')
          (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i)) =
        wavPoly e₀ (circleChar θ₀) * polyWavPoly e' (fun j ↦ circleChar (θ' j)) := by
      unfold polyWavPoly
      rw [Fin.prod_univ_succ]
      simp
    rw [hpoly, mul_comm, mul_smul]
  · have hsq : polyWavSqFunSq S' (a θ₀) t' = ‖wavSum S₀ (v t') (circleChar θ₀)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      unfold polyWavSqFunSq
      rw [← Finset.sum_attach S']
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have heval : (wavSum S₀ (v t') (circleChar θ₀)) e' =
          (((polyWavBox e'.1).indicator
            (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
            a θ₀ e'.1 := by
        change (∑ e₀ ∈ S₀, wavPoly e₀ (circleChar θ₀) • v t' e₀) e' = _
        have happ : ∀ (T : Finset WavIdx) (f : WavIdx → PiLp 2 (fun _ : S' ↦ H)),
            (∑ x ∈ T, f x) e' = ∑ x ∈ T, f x e' := fun T f ↦ by
          induction T using Finset.cons_induction with
          | empty => simp
          | cons x s hx ih =>
            rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        rw [happ]
        dsimp only [v, a]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
        change wavPoly e₀ (circleChar θ₀) •
          ((((polyWavBox e'.1).indicator
            (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
            c' (Fin.cons e₀ e'.1)) = _
        rw [smul_comm]
      rw [heval, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      by_cases ht' : t' ∈ polyWavBox e'.1
      · rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht', Real.sq_sqrt (by positivity)]
      · rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht', zero_pow two_ne_zero,
          zero_mul]
    unfold polyWavSqFun
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  · unfold polyWavSqFun
    change Real.sqrt (polyWavSqFunSq S c (Fin.cons t₀ t')) = Real.sqrt (wavSqFunSq S₀ (v t') t₀)
    congr 1
    unfold polyWavSqFunSq
    change _ = ∑ e₀ ∈ S₀,
      (wavInterval e₀).indicator (fun _ ↦ (scaleLen e₀.1.1 : ℝ) * ‖v t' e₀‖ ^ 2) t₀
    have h1 : (∑ e ∈ S, (polyWavBox e).indicator
          (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2) (Fin.cons t₀ t')) =
        ∑ e ∈ (S₀ ×ˢ S').image (fun p ↦ Fin.cons p.1 p.2),
          (polyWavBox e).indicator
            (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖c' e‖ ^ 2) (Fin.cons t₀ t') := by
      rw [← Finset.sum_subset hS_sub]
      · refine Finset.sum_congr rfl fun e he ↦ by simp [c', he]
      · intro e _ he; simp [c', he]
    rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ hcons_inj h), Finset.sum_product]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    have hnorm_v : ‖v t' e₀‖ ^ 2 =
        ∑ e' ∈ S', (polyWavBox e').indicator
          (fun _ ↦ (polyWavScaleLen e' : ℝ) * ‖c' (Fin.cons e₀ e')‖ ^ 2) t' := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach S']
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      change ‖((((polyWavBox e'.1).indicator
          (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
        c' (Fin.cons e₀ e'.1))‖ ^ 2 = _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      by_cases ht' : t' ∈ polyWavBox e'.1
      · rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht', Real.sq_sqrt (by positivity)]
      · rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht', zero_pow two_ne_zero,
          zero_mul]
    rw [hnorm_v]
    by_cases ht0 : t₀ ∈ wavInterval e₀
    · rw [Set.indicator_of_mem ht0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have hlen : (polyWavScaleLen (Fin.cons e₀ e') : ℝ) =
          (scaleLen e₀.1.1 : ℝ) * (polyWavScaleLen e' : ℝ) := by
        unfold polyWavScaleLen
        rw [Fin.prod_univ_succ]
        simp [Nat.cast_mul]
      by_cases ht' : t' ∈ polyWavBox e'
      · have hmem : Fin.cons t₀ t' ∈ polyWavBox (Fin.cons e₀ e') :=
          (polyWavBox_cons e₀ e' t₀ t').mpr ⟨ht0, ht'⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht', hlen]; ring
      · have hnot : Fin.cons t₀ t' ∉ polyWavBox (Fin.cons e₀ e') := fun h ↦
          ht' ((polyWavBox_cons e₀ e' t₀ t').mp h).2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht', mul_zero]
    · rw [Set.indicator_of_notMem ht0]
      refine Finset.sum_eq_zero fun e' _ ↦ ?_
      have hnot : Fin.cons t₀ t' ∉ polyWavBox (Fin.cons e₀ e') := fun h ↦
        ht0 ((polyWavBox_cons e₀ e' t₀ t').mp h).1
      rw [Set.indicator_of_notMem hnot]

/-- Uniform $d$-dimensional Hilbert-space-valued wavelet square-function lower bound for
`0 < p ≤ 1`. -/
theorem integral_norm_polyWavSum_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (d : ℕ) :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H),
      ∫ θ, ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p ∂(polydiscTorusMeasure d) ≤
        wavLowerConst p ^ d * ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d) := by
  induction d with
  | zero =>
    intro H _ _ _ S c
    have hconst_L : (fun θ : Fin 0 → AddCircle (1 : ℝ) ↦
        ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p) =
        fun _ ↦ ‖∑ e ∈ S, c e‖ ^ p := by
      funext θ; congr 1; unfold polyWavSum
      exact congrArg norm (Finset.sum_congr rfl fun e _ ↦ by simp [polyWavPoly])
    have hconst_R : (fun t : Fin 0 → ℝ ↦ polyWavSqFun S c t ^ p) =
        fun _ ↦ (Real.sqrt (∑ e ∈ S, ‖c e‖ ^ 2)) ^ p := by
      funext t; congr 1; unfold polyWavSqFun polyWavSqFunSq
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have ht : t ∈ polyWavBox e := fun i _ ↦ Fin.elim0 i
      rw [Set.indicator_of_mem ht]
      simp [polyWavScaleLen]
    rw [hconst_L, hconst_R, integral_const, integral_const, probReal_univ, probReal_univ,
      one_smul, one_smul, pow_zero, one_mul]
    by_cases hS : S = ∅
    · subst hS; simp [Real.zero_rpow hp0.ne']
    · have hcard : S.card = 1 := by
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hsub : S = {e₀} := Finset.ext fun e ↦
          ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim e e₀),
           fun h ↦ (Finset.mem_singleton.mp h) ▸ he₀⟩
        simp [hsub]
      obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard
      simp [Real.sqrt_sq (norm_nonneg _)]
  | succ d ih =>
    intro H _ _ _ S c
    classical
    set S₀ : Finset WavIdx := S.image (fun e ↦ e 0)
    set S' : Finset (PolyWavIdx d) := S.image Fin.tail
    set c' : PolyWavIdx (d + 1) → H := fun e ↦ if e ∈ S then c e else 0
    set a : AddCircle (1 : ℝ) → PolyWavIdx d → H := fun θ₀ e' ↦
      ∑ e₀ ∈ S₀, wavPoly e₀ (circleChar θ₀) • c' (Fin.cons e₀ e')
    set v : (Fin d → ℝ) → WavIdx → PiLp 2 (fun _ : S' ↦ H) := fun t' e₀ ↦
      WithLp.toLp 2 (fun e' : S' ↦
        (((polyWavBox e'.1).indicator (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
          c' (Fin.cons e₀ e'.1))
    obtain ⟨hsum_eq, hsq_mid, hsq_full⟩ := polyWav_factor_step S c
    have hcont_full : Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p) :=
      ((continuous_polyWavSum S c).comp
        (continuous_pi fun i ↦ continuous_circleChar.comp (continuous_apply i))).norm.rpow_const
        fun _ ↦ Or.inr hp0.le
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont_full]
    have hstep1 : ∀ θ₀ : AddCircle (1 : ℝ),
        ∫ θ', ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i))‖ ^ p
            ∂(polydiscTorusMeasure d) ≤
          wavLowerConst p ^ d * ∫ t', polyWavSqFun S' (a θ₀) t' ^ p ∂(cubeMeasure d) := by
      intro θ₀
      simp_rw [hsum_eq θ₀]
      exact ih S' (a θ₀)
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ (θ₀ : AddCircle (1 : ℝ)) (t' : Fin d → ℝ),
        polyWavSqFun S' (a θ₀) t' ^ p ≤ M := by
      have hcont_w : ∀ e₀ : WavIdx, Continuous (fun θ₀ : AddCircle (1 : ℝ) ↦
          ‖wavPoly e₀ (circleChar θ₀)‖) := fun e₀ ↦
        ((continuous_wavPoly e₀).comp continuous_circleChar).norm
      have hbd : ∀ e₀ : WavIdx, ∃ B : ℝ, 0 ≤ B ∧ ∀ θ₀, ‖wavPoly e₀ (circleChar θ₀)‖ ≤ B :=
        fun e₀ ↦ by
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont_w e₀).continuousOn
          exact ⟨max B 0, le_max_right _ _, fun θ₀ ↦
            ((le_abs_self _).trans
              (by simpa [Real.norm_eq_abs] using hB θ₀ (Set.mem_univ θ₀))).trans
              (le_max_left _ _)⟩
      choose B hB_nn hB using hbd
      set C0 : ℝ := ∑ e' ∈ S', (polyWavScaleLen e' : ℝ) *
        (∑ e₀ ∈ S₀, B e₀ * ‖c' (Fin.cons e₀ e')‖) ^ 2
      refine ⟨(Real.sqrt C0) ^ p, by positivity, fun θ₀ t' ↦ ?_⟩
      refine Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _) (Real.sqrt_le_sqrt ?_) hp0.le
      refine (polyWavSqFunSq_le_sum S' (a θ₀) t').trans (Finset.sum_le_sum fun e' _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc
        ‖a θ₀ e'‖ ≤ ∑ e₀ ∈ S₀, ‖wavPoly e₀ (circleChar θ₀) • c' (Fin.cons e₀ e')‖ :=
          norm_sum_le _ _
        _ = ∑ e₀ ∈ S₀, ‖wavPoly e₀ (circleChar θ₀)‖ * ‖c' (Fin.cons e₀ e')‖ := by
          simp_rw [norm_smul]
        _ ≤ ∑ e₀ ∈ S₀, B e₀ * ‖c' (Fin.cons e₀ e')‖ :=
          Finset.sum_le_sum fun e₀ _ ↦ mul_le_mul_of_nonneg_right (hB e₀ θ₀) (norm_nonneg _)
    obtain ⟨M, hM_nn, hM⟩ := hM_exists
    have hjoint_meas : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
        polyWavSqFun S' (a q.1) q.2 ^ p) := by
      have hm_sq : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
          polyWavSqFunSq S' (a q.1) q.2) := by
        unfold polyWavSqFunSq
        refine Finset.measurable_sum S' fun e' _ ↦ ?_
        have hcont_a : Continuous (fun θ₀ : AddCircle (1 : ℝ) ↦
            (polyWavScaleLen e' : ℝ) * ‖a θ₀ e'‖ ^ 2) := by
          refine continuous_const.mul ((?_: Continuous fun θ₀ ↦ a θ₀ e').norm.pow 2)
          exact continuous_finsetSum S₀ fun e₀ _ ↦
            ((continuous_wavPoly e₀).comp continuous_circleChar).smul continuous_const
        have hmeas_f : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
            (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) :=
          hcont_a.measurable.comp measurable_fst
        have hset : MeasurableSet ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ polyWavBox e') :=
          MeasurableSet.univ.prod (measurableSet_polyWavBox e')
        have heq : (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
            (polyWavBox e').indicator (fun _ ↦ (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) q.2) =
            ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ polyWavBox e').indicator
              (fun q ↦ (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) := by
          funext ⟨θ₀, t'⟩
          by_cases ht' : t' ∈ polyWavBox e'
          · simp [ht']
          · simp [ht']
        rw [heq]
        exact hmeas_f.indicator hset
      exact (hm_sq.sqrt).pow_const p
    have hint_joint : Integrable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
        polyWavSqFun S' (a q.1) q.2 ^ p)
        (unitCircleMeasure.prod (cubeMeasure d)) := by
      refine Integrable.mono' (integrable_const M) hjoint_meas.aestronglyMeasurable
        (Eventually.of_forall fun ⟨θ₀, t'⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
      exact hM θ₀ t'
    have hint_L : Integrable (fun θ₀ : AddCircle (1 : ℝ) ↦
        ∫ θ', ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i))‖ ^ p
          ∂(polydiscTorusMeasure d)) unitCircleMeasure := by
      have hcont_pair : Continuous (fun p' : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p'.1 p'.2 i))‖ ^ p) :=
        hcont_full.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      exact (hcont_pair.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hint_R : Integrable (fun θ₀ : AddCircle (1 : ℝ) ↦
        wavLowerConst p ^ d * ∫ t', polyWavSqFun S' (a θ₀) t' ^ p ∂(cubeMeasure d))
        unitCircleMeasure :=
      hint_joint.integral_prod_left.const_mul _
    calc
      ∫ θ₀, (∫ θ', ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i))‖ ^ p
          ∂(polydiscTorusMeasure d)) ∂unitCircleMeasure
          ≤ ∫ θ₀, wavLowerConst p ^ d * ∫ t', polyWavSqFun S' (a θ₀) t' ^ p ∂(cubeMeasure d)
              ∂unitCircleMeasure :=
            integral_mono hint_L hint_R hstep1
      _ = wavLowerConst p ^ d *
            ∫ θ₀, (∫ t', polyWavSqFun S' (a θ₀) t' ^ p ∂(cubeMeasure d)) ∂unitCircleMeasure :=
            integral_const_mul _ _
      _ = wavLowerConst p ^ d *
            ∫ t', (∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure) ∂(cubeMeasure d) := by
            rw [integral_integral_swap hint_joint]
      _ ≤ wavLowerConst p ^ d *
            ∫ t', (wavLowerConst p * ∫ t₀ in Set.Ico (0 : ℝ) 1,
              polyWavSqFun S c (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (wavLowerConst_pos hp0).le d)
            have hint_f1 : Integrable (fun t' : Fin d → ℝ ↦
                ∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure) (cubeMeasure d) :=
              hint_joint.integral_prod_right
            have hint_f2 : Integrable (fun t' : Fin d → ℝ ↦
                wavLowerConst p * ∫ t₀ in Set.Ico (0 : ℝ) 1,
                  polyWavSqFun S c (Fin.cons t₀ t') ^ p) (cubeMeasure d) :=
              (integrable_cons_of_integrable_cubeMeasure
                (integrable_polyWavSqFun_rpow S c hp0)).integral_prod_right.const_mul _
            refine integral_mono hint_f1 hint_f2 fun t' ↦ ?_
            have hL_eq : (∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure) =
                ∫ θ₀, ‖wavSum S₀ (v t') (circleChar θ₀)‖ ^ p ∂unitCircleMeasure :=
              integral_congr_ae (Eventually.of_forall fun θ₀ ↦ by
                dsimp only; congr 1; exact hsq_mid t' θ₀)
            have hR_eq : (∫ t₀ in Set.Ico (0 : ℝ) 1,
                  polyWavSqFun S c (Fin.cons (α := fun _ ↦ ℝ) t₀ t') ^ p) =
                ∫ t₀ in Set.Ico (0 : ℝ) 1, wavSqFun S₀ (v t') t₀ ^ p :=
              integral_congr_ae (Eventually.of_forall fun t₀ ↦ by
                dsimp only; congr 1; exact hsq_full t₀ t')
            rw [hL_eq, hR_eq]
            exact integral_norm_wavSum_rpow_le hp0 hp1 S₀ (v t')
      _ = wavLowerConst p ^ (d + 1) * ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure (d + 1)) := by
            have hpi : Integrable (fun q : ℝ × (Fin d → ℝ) ↦
                polyWavSqFun S c (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) ^ p)
                (unitIntervalMeasure.prod (cubeMeasure d)) :=
              integrable_cons_of_integrable_cubeMeasure (integrable_polyWavSqFun_rpow S c hp0)
            have hswap := integral_integral_swap
              (f := fun t₀ t' ↦ polyWavSqFun S c (Fin.cons (α := fun _ ↦ ℝ) t₀ t') ^ p) hpi
            dsimp only [unitIntervalMeasure] at hswap
            rw [integral_const_mul, ← hswap,
              ← integral_cubeMeasure_succ (integrable_polyWavSqFun_rpow S c hp0)]
            ring

/-- Uniform $d$-dimensional Hilbert-space-valued wavelet square-function upper bound for
`0 < p < 2`. -/
theorem exists_integral_polyWavSqFun_rpow_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H),
      ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d) ≤
        C * ∫ θ, ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p ∂(polydiscTorusMeasure d) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_integral_wavSqFun_rpow_le hp0 hp2
  refine ⟨C₁ ^ d, pow_pos hC₁_pos d, ?_⟩
  induction d with
  | zero =>
    intro H _ _ _ S c
    have hconst_L : (fun t : Fin 0 → ℝ ↦ polyWavSqFun S c t ^ p) =
        fun _ ↦ (Real.sqrt (∑ e ∈ S, ‖c e‖ ^ 2)) ^ p := by
      funext t; congr 1; unfold polyWavSqFun polyWavSqFunSq
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have ht : t ∈ polyWavBox e := fun i _ ↦ Fin.elim0 i
      rw [Set.indicator_of_mem ht]
      simp [polyWavScaleLen]
    have hconst_R : (fun θ : Fin 0 → AddCircle (1 : ℝ) ↦
        ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p) =
        fun _ ↦ ‖∑ e ∈ S, c e‖ ^ p := by
      funext θ; congr 1; unfold polyWavSum
      exact congrArg norm (Finset.sum_congr rfl fun e _ ↦ by simp [polyWavPoly])
    rw [hconst_L, hconst_R, integral_const, integral_const, probReal_univ, probReal_univ,
      one_smul, one_smul, pow_zero, one_mul]
    by_cases hS : S = ∅
    · subst hS; simp [Real.zero_rpow hp0.ne']
    · have hcard : S.card = 1 := by
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hsub : S = {e₀} := Finset.ext fun e ↦
          ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim e e₀),
           fun h ↦ (Finset.mem_singleton.mp h) ▸ he₀⟩
        simp [hsub]
      obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard
      simp [Real.sqrt_sq (norm_nonneg _)]
  | succ d ih =>
    intro H _ _ _ S c
    classical
    set S₀ : Finset WavIdx := S.image (fun e ↦ e 0)
    set S' : Finset (PolyWavIdx d) := S.image Fin.tail
    set c' : PolyWavIdx (d + 1) → H := fun e ↦ if e ∈ S then c e else 0
    set a : AddCircle (1 : ℝ) → PolyWavIdx d → H := fun θ₀ e' ↦
      ∑ e₀ ∈ S₀, wavPoly e₀ (circleChar θ₀) • c' (Fin.cons e₀ e')
    set v : (Fin d → ℝ) → WavIdx → PiLp 2 (fun _ : S' ↦ H) := fun t' e₀ ↦
      WithLp.toLp 2 (fun e' : S' ↦
        (((polyWavBox e'.1).indicator
          (fun _ ↦ Real.sqrt (polyWavScaleLen e'.1 : ℝ)) t' : ℝ) : ℂ) •
          c' (Fin.cons e₀ e'.1))
    obtain ⟨hsum_eq, hsq_mid, hsq_full⟩ := polyWav_factor_step S c
    have hfull_int := integrable_polyWavSqFun_rpow S c hp0
    have hpi : Integrable (fun q : ℝ × (Fin d → ℝ) ↦
        polyWavSqFun S c (Fin.cons q.1 q.2) ^ p) (unitIntervalMeasure.prod (cubeMeasure d)) :=
      integrable_cons_of_integrable_cubeMeasure hfull_int
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ (θ₀ : AddCircle (1 : ℝ)) (t' : Fin d → ℝ),
        polyWavSqFun S' (a θ₀) t' ^ p ≤ M := by
      have hbd : ∀ e₀ : WavIdx, ∃ B : ℝ, 0 ≤ B ∧ ∀ θ₀, ‖wavPoly e₀ (circleChar θ₀)‖ ≤ B :=
        fun e₀ ↦ by
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
            (((continuous_wavPoly e₀).comp continuous_circleChar).norm).continuousOn
          exact ⟨max B 0, le_max_right _ _, fun θ₀ ↦
            ((le_abs_self _).trans
              (by simpa [Real.norm_eq_abs] using hB θ₀ (Set.mem_univ θ₀))).trans
              (le_max_left _ _)⟩
      choose B hB_nn hB using hbd
      set C0 : ℝ := ∑ e' ∈ S', (polyWavScaleLen e' : ℝ) *
        (∑ e₀ ∈ S₀, B e₀ * ‖c' (Fin.cons e₀ e')‖) ^ 2
      refine ⟨(Real.sqrt C0) ^ p, by positivity, fun θ₀ t' ↦ ?_⟩
      refine Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _) (Real.sqrt_le_sqrt ?_) hp0.le
      refine (polyWavSqFunSq_le_sum S' (a θ₀) t').trans (Finset.sum_le_sum fun e' _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc
        ‖a θ₀ e'‖ ≤ ∑ e₀ ∈ S₀, ‖wavPoly e₀ (circleChar θ₀) • c' (Fin.cons e₀ e')‖ :=
          norm_sum_le _ _
        _ = ∑ e₀ ∈ S₀, ‖wavPoly e₀ (circleChar θ₀)‖ * ‖c' (Fin.cons e₀ e')‖ := by
          simp_rw [norm_smul]
        _ ≤ ∑ e₀ ∈ S₀, B e₀ * ‖c' (Fin.cons e₀ e')‖ :=
          Finset.sum_le_sum fun e₀ _ ↦ mul_le_mul_of_nonneg_right (hB e₀ θ₀) (norm_nonneg _)
    obtain ⟨M, _, hM⟩ := hM_exists
    have hjoint_meas : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
        polyWavSqFun S' (a q.1) q.2 ^ p) := by
      have hm_sq : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
          polyWavSqFunSq S' (a q.1) q.2) := by
        unfold polyWavSqFunSq
        refine Finset.measurable_sum S' fun e' _ ↦ ?_
        have hcont_a : Continuous (fun θ₀ : AddCircle (1 : ℝ) ↦
            (polyWavScaleLen e' : ℝ) * ‖a θ₀ e'‖ ^ 2) := by
          refine continuous_const.mul ((?_: Continuous fun θ₀ ↦ a θ₀ e').norm.pow 2)
          exact continuous_finsetSum S₀ fun e₀ _ ↦
            ((continuous_wavPoly e₀).comp continuous_circleChar).smul continuous_const
        have hmeas_f : Measurable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
            (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) :=
          hcont_a.measurable.comp measurable_fst
        have hset : MeasurableSet ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ polyWavBox e') :=
          MeasurableSet.univ.prod (measurableSet_polyWavBox e')
        have heq : (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
            (polyWavBox e').indicator (fun _ ↦ (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) q.2) =
            ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ polyWavBox e').indicator
              (fun q ↦ (polyWavScaleLen e' : ℝ) * ‖a q.1 e'‖ ^ 2) := by
          funext ⟨θ₀, t'⟩
          by_cases ht' : t' ∈ polyWavBox e'
          · simp [ht']
          · simp [ht']
        rw [heq]
        exact hmeas_f.indicator hset
      exact (hm_sq.sqrt).pow_const p
    have hint_joint : Integrable (fun q : AddCircle (1 : ℝ) × (Fin d → ℝ) ↦
        polyWavSqFun S' (a q.1) q.2 ^ p) (unitCircleMeasure.prod (cubeMeasure d)) := by
      refine Integrable.mono' (integrable_const M) hjoint_meas.aestronglyMeasurable
        (Eventually.of_forall fun ⟨θ₀, t'⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
      exact hM θ₀ t'
    have hcont_full : Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p) :=
      ((continuous_polyWavSum S c).comp
        (continuous_pi fun i ↦ continuous_circleChar.comp (continuous_apply i))).norm.rpow_const
        fun _ ↦ Or.inr hp0.le
    have hint_torus_L : Integrable (fun θ₀ : AddCircle (1 : ℝ) ↦
        C₁ ^ d * ∫ θ', ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i))‖ ^ p
          ∂(polydiscTorusMeasure d)) unitCircleMeasure := by
      have hcont_pair : Continuous (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖polyWavSum S c
            (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2 i))‖ ^ p) :=
        hcont_full.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      exact ((hcont_pair.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left).const_mul _
    calc
      ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure (d + 1))
          = ∫ t₀ in Set.Ico (0 : ℝ) 1,
              (∫ t', polyWavSqFun S c (Fin.cons t₀ t') ^ p ∂(cubeMeasure d)) :=
            integral_cubeMeasure_succ hfull_int
      _ = ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
              polyWavSqFun S c (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d) :=
            integral_integral_swap hpi
      _ ≤ ∫ t', (C₁ * ∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure)
              ∂(cubeMeasure d) := by
            refine integral_mono hpi.integral_prod_right
              (hint_joint.integral_prod_right.const_mul C₁) fun t' ↦ ?_
            have hL_eq : (∫ t₀ in Set.Ico (0 : ℝ) 1,
                  polyWavSqFun S c (Fin.cons (α := fun _ ↦ ℝ) t₀ t') ^ p) =
                ∫ t₀ in Set.Ico (0 : ℝ) 1, wavSqFun S₀ (v t') t₀ ^ p :=
              integral_congr_ae (Eventually.of_forall fun t₀ ↦ by
                dsimp only; congr 1; exact hsq_full t₀ t')
            have hR_eq : (∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure) =
                ∫ θ₀, ‖wavSum S₀ (v t') (circleChar θ₀)‖ ^ p ∂unitCircleMeasure :=
              integral_congr_ae (Eventually.of_forall fun θ₀ ↦ by
                dsimp only; congr 1; exact hsq_mid t' θ₀)
            rw [hL_eq, hR_eq]
            exact hC₁ S₀ (v t')
      _ = C₁ * ∫ t', (∫ θ₀, polyWavSqFun S' (a θ₀) t' ^ p ∂unitCircleMeasure)
              ∂(cubeMeasure d) :=
            integral_const_mul _ _
      _ = C₁ * ∫ θ₀, (∫ t', polyWavSqFun S' (a θ₀) t' ^ p ∂(cubeMeasure d))
              ∂unitCircleMeasure := by
            rw [← integral_integral_swap hint_joint]
      _ ≤ C₁ * ∫ θ₀, (C₁ ^ d * ∫ θ', ‖polyWavSum S c
              (fun i ↦ circleChar (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' i))‖ ^ p
              ∂(polydiscTorusMeasure d)) ∂unitCircleMeasure := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
            refine integral_mono hint_joint.integral_prod_left hint_torus_L fun θ₀ ↦ ?_
            simp_rw [hsum_eq θ₀]
            exact ih S' (a θ₀)
      _ = C₁ ^ (d + 1) *
            ∫ θ, ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p
              ∂(polydiscTorusMeasure (d + 1)) := by
            rw [integral_const_mul,
              ← PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont_full]
            ring


theorem polyWavSum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (z : Fin d → ℂ) :
    polyWavSum S c z = ∑ e ∈ S, polyWavPoly e z • c e := rfl

theorem polyWavBox_def {d : ℕ} (e : PolyWavIdx d) :
    polyWavBox e = Set.univ.pi fun i ↦ wavInterval (e i) := rfl

theorem polyWavScaleLen_def {d : ℕ} (e : PolyWavIdx d) :
    polyWavScaleLen e = ∏ i : Fin d, scaleLen (e i).1.1 := rfl

theorem polyWavSqFunSq_def {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    polyWavSqFunSq S c t =
      ∑ e ∈ S, (polyWavBox e).indicator (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2) t := rfl

theorem polyWavSqFun_def {H : Type*} [NormedAddCommGroup H]
    {d : ℕ} (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → H) (t : Fin d → ℝ) :
    polyWavSqFun S c t = Real.sqrt (polyWavSqFunSq S c t) := rfl

end SquareFunctionEquiv

end PolydiscHardyBasis
