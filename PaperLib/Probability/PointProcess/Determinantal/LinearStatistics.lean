module

public import PaperLib.Probability.PointProcess.Determinantal.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Hermitian and Vector-Valued Linear Statistics for Determinantal Point Processes

This module extends the scalar reproducing linear-statistic identity of
`PaperLib.Probability.PointProcess.Determinantal.Basic` to arbitrary (not necessarily
reproducing) Hermitian determinantal kernels and to `EuclideanSpace ℝ (Fin m)` vector-valued
observables:

- **Non-reproducing scalar variance identity**
  (`ProbabilityTheory.IsDeterminantalPointProcess.variance_pointConfigLinearStat_nonRepr`):
  for any jointly measurable Hermitian determinantal kernel `K` on `(E, μ)`,
  `variance (pointConfigLinearStat f) P` splits into the `(1 / 2)` symmetric-difference
  repulsion term plus the non-reproducing residual
  `∫ x, f x ^ 2 * ((K x x).re - ∫ y, ‖K x y‖ ^ 2 ∂μ) ∂μ`.
- **Vector-valued linear statistics** (`ProbabilityTheory.vectorLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.integral_vectorLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.sum_variance_coord_linearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.sum_variance_coord_linearStat_repr`):
  exact expectation `∫ x, (K x x).re • f x ∂μ` in `EuclideanSpace ℝ (Fin m)` and trace
  variance formula `∑ k, variance (fun ω ↦ vectorLinearStat f ω k) P` in terms of
  `‖f p.1 - f p.2‖ ^ 2`.
- **Two-point counterexample to omitting the `1 / 2` factor**
  (`ProbabilityTheory.exists_counterexample_varlinstat_no_half`): on `(ℝ, δ₀ + δ₁)` with rank-1
  projection `φ = (1 / √2) 1_{{0,1}}` and `f = 1_{{0}}`,
  `variance (pointConfigLinearStat f) P = 1 / 4 ≠ 1 / 2 = ∬ (f x - f y) ^ 2 ‖K x y‖ ^ 2`.

## Main declarations

- `ProbabilityTheory.IsDeterminantalPointProcess.variance_pointConfigLinearStat_nonRepr`.
- `ProbabilityTheory.vectorLinearStat`, `ProbabilityTheory.vectorLinearStat_def`,
  `ProbabilityTheory.vectorLinearStat_apply`.
- `ProbabilityTheory.IsDeterminantalPointProcess.integral_vectorLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.sum_variance_coord_linearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.sum_variance_coord_linearStat_repr`.
- `ProbabilityTheory.exists_counterexample_varlinstat_no_half`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section NonReproducingLinearStat

private lemma integrable_of_hasCompactSupport_lin {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (ω : PointConfig E) :
    Integrable f ω.toMeasure := by
  let S := tsupport f
  have hS_comp : IsCompact S := hf_supp
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hS_fin : ω.toMeasure S < ∞ := by
    rw [ω.toMeasure_apply hS_meas]
    exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hS_comp.isBounded))
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]; exact hf_bdd x
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [indicator_of_notMem hx, hfx, norm_zero]

private lemma hasCompactSupport_finTwo_mul_lin {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : E → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (fun z : Fin 2 → E ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)) := by
  let e : E × E → (Fin 2 → E) := fun p ↦ ![p.1, p.2]
  have he_cont : Continuous e :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hprod_comp : IsCompact (tsupport f ×ˢ tsupport f) := hf_supp.prod hf_supp
  have hsub : tsupport (fun z : Fin 2 → E ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)) ⊆
      e '' (tsupport f ×ˢ tsupport f) := by
    refine closure_minimal ?_ (hprod_comp.image he_cont).isClosed
    rintro z hz
    rw [mem_support] at hz
    have hz0 : z 0 ∈ support f := fun h0 ↦ hz (by simp [h0])
    have hz1 : z 1 ∈ support f := fun h1 ↦ hz (by simp [h1])
    refine ⟨(z 0, z 1), ⟨subset_tsupport f hz0, subset_tsupport f hz1⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  exact (hprod_comp.image he_cont).of_isClosed_subset (isClosed_tsupport _) hsub

private lemma pointConfigLinearStat_sq_eq_lin {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf_supp : HasCompactSupport f)
    (ω : PointConfig E) :
    (pointConfigLinearStat f ω) ^ 2 =
      pointConfigLinearStat (fun x ↦ f x ^ 2) ω +
        MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) := by
  classical
  let S := tsupport f
  have hS_fin : (ω.pts ∩ S).Finite := ω.finite_inter hf_supp.isBounded
  let t : Finset E := hS_fin.toFinset
  have ht_mem (x : E) : x ∈ t ↔ x ∈ ω.pts ∩ S := hS_fin.mem_toFinset
  have hrest : ω.toMeasure.restrict S = ∑ x ∈ t, Measure.dirac x := by
    ext A hA
    have hsum_dirac : (∑ x ∈ t, Measure.dirac x) A = ∑ x ∈ t, Measure.dirac x A := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [Measure.restrict_apply hA, ω.toMeasure_apply (hA.inter hf_supp.measurableSet), hsum_dirac]
    simp_rw [Measure.dirac_apply' _ hA]
    have hset : ω.pts ∩ (A ∩ S) = (t.filter (· ∈ A) : Set E) := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, ht_mem, mem_inter_iff]
      tauto
    rw [hset, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have h1 : pointConfigLinearStat f ω = ∑ x ∈ t, f x := by
    have hind : S.indicator f = f := indicator_eq_self.mpr fun x hx ↦ subset_tsupport f hx
    rw [pointConfigLinearStat_def, ← hind, integral_indicator hf_supp.measurableSet,
      hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_dirac f x, indicator_of_mem ((ht_mem x).mp hx).2]
  have h2 : pointConfigLinearStat (fun x ↦ f x ^ 2) ω = ∑ x ∈ t, f x ^ 2 := by
    have hind : S.indicator (fun x ↦ f x ^ 2) = fun x ↦ f x ^ 2 :=
      indicator_eq_self.mpr fun x hx ↦ by
        have hx0 : f x ≠ 0 := by simpa [Function.mem_support] using hx
        exact subset_tsupport f (Function.mem_support.mpr hx0)
    rw [pointConfigLinearStat_def, ← hind, integral_indicator hf_supp.measurableSet,
      hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_dirac (fun y ↦ f y ^ 2) x, indicator_of_mem ((ht_mem x).mp hx).2]
  have hfact :
      MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) =
        ∑ e : Fin 2 ↪ t, f (e 0).1 * f (e 1).1 := by
    have hrest_fact :
        MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) =
          MeasureTheory.factorialIntegral 2 (ω.toMeasure.restrict S)
            (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) := by
      simp only [MeasureTheory.factorialIntegral_def, MeasureTheory.factorialLIntegral_two]
      congr 2 <;>
      · rw [← lintegral_indicator hf_supp.measurableSet]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Measure.restrict_restrict (measurableSet_singleton x).compl,
            Set.inter_comm {x}ᶜ S,
            ← setLIntegral_indicator hf_supp.measurableSet]
          refine setLIntegral_congr_fun (measurableSet_singleton x).compl fun y _ ↦ ?_
          by_cases hy : y ∈ S <;> simp [S, hy, image_eq_zero_of_notMem_tsupport]
        · rw [indicator_of_notMem hx]
          exact setLIntegral_eq_zero (measurableSet_singleton x).compl fun y _ ↦ by
            simp [S, hx, image_eq_zero_of_notMem_tsupport]
    rw [hrest_fact, hrest]
    exact MeasureTheory.factorialIntegral_finsetSum_dirac 2 (fun _ _ _ _ h ↦ h)
      (fun z ↦ f (z 0) * f (z 1))
  rw [h1, h2, hfact, sq, Finset.sum_mul_sum]
  have hsplit : (∑ x ∈ t, ∑ y ∈ t, f x * f y) =
      (∑ x ∈ t, f x ^ 2) + ∑ p ∈ t.offDiag, f p.1 * f p.2 := by
    rw [← Finset.sum_product']
    have hpart : t ×ˢ t = (t.image fun x ↦ (x, x)) ∪ t.offDiag := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image,
        Finset.mem_offDiag, Prod.mk.injEq]
      grind
    have hdisj : Disjoint (t.image fun x ↦ (x, x)) t.offDiag := by
      rw [Finset.disjoint_left]; simp
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1)]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ (sq (f x)).symm
  rw [hsplit]
  congr 1
  symm
  refine Finset.sum_bij
    (fun (e : Fin 2 ↪ t) _ ↦ ((e 0).1, (e 1).1))
    (fun e _ ↦ Finset.mem_offDiag.mpr ⟨(e 0).2, (e 1).2, fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := e.injective (Subtype.ext h)
      exact absurd h01 (by decide)⟩)
    (fun e₁ _ e₂ _ heq ↦ by
      apply Function.Embedding.ext; intro i
      fin_cases i
      · exact Subtype.ext (congrArg Prod.fst heq)
      · exact Subtype.ext (congrArg Prod.snd heq))
    (fun p hp ↦ by
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      let e : Fin 2 ↪ t := ⟨![⟨p.1, hp1⟩, ⟨p.2, hp2⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
      exact ⟨e, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma IsHermitianKernel.ofReal_re_diag_lin {E : Type*} {K : E → E → ℂ}
    (hK : IsHermitianKernel K) (x : E) : ((K x x).re : ℂ) = K x x := by
  have hconj : starRingEnd ℂ (K x x) = K x x := (hK x x).symm
  have him : (K x x).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl him.symm

private lemma integrable_prod_diffSq_and_rem_of_nonRepr {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SigmaFinite μ] {K : E → E → ℂ}
    (hHerm : IsHermitianKernel K) (hK_meas : Measurable (Function.uncurry K))
    (hK_diag : ∀ B : Set E, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ)
    (hK_slice : ∀ x : E, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hK_slice_int : IntegrableOn (fun x ↦ ∫ y, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ) :
    Integrable (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun p : E × E ↦ f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun p : E × E ↦ f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun p : E × E ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun x : E ↦ f x ^ 2 * ((K x x).re - ∫ y, ‖K x y‖ ^ 2 ∂μ)) μ := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  let C := max C₀ 0
  have hC (x : E) : ‖f x‖ ≤ C := (hC₀ x).trans (le_max_left C₀ 0)
  have hf2_meas : Measurable (fun x ↦ f x ^ 2) := hf_meas.pow_const 2
  have hf2_supp : HasCompactSupport (fun x ↦ f x ^ 2) := by
    convert hf_supp.mul_left (f := f) using 1
    ext x; simp [sq]
  have hf2_bdd (x : E) : ‖f x ^ 2‖ ≤ C ^ 2 := by
    rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hdiag_fn : Integrable (fun x ↦ f x ^ 2 * (K x x).re) μ := by
    have hg1_S : IntegrableOn (fun x ↦ f x * (K x x).re) (tsupport f) μ :=
      (Complex.reCLM.integrable_comp (hK_diag (tsupport f) hf_supp)).bdd_mul
        hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
    have hge : (tsupport f).indicator (fun x ↦ f x * (K x x).re) = fun x ↦ f x * (K x x).re := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    have hg1_int : Integrable (fun x ↦ f x * (K x x).re) μ :=
      hge ▸ hg1_S.integrable_indicator hf_supp.measurableSet
    have heq : (fun x ↦ f x ^ 2 * (K x x).re) = fun x ↦ f x * (f x * (K x x).re) := by
      ext x; ring
    rw [heq]
    exact hg1_int.bdd_mul hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
  have hslice_fn : Integrable (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) μ := by
    have hS : IntegrableOn (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ :=
      hK_slice_int.bdd_mul hf2_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa using hf2_bdd x)
    have hge : (tsupport f).indicator (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) =
        fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    exact hge ▸ hS.integrable_indicator hf_supp.measurableSet
  have hK_norm_meas : Measurable (fun p : E × E ↦ ‖K p.1 p.2‖ ^ 2) :=
    (hK_meas.norm).pow_const 2
  have hf2K_int : Integrable (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine ⟨((hf2_meas.comp measurable_fst).mul hK_norm_meas).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hnn : (fun p : E × E ↦ ‖f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2‖ₑ) =
        fun p : E × E ↦ ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (‖K p.1 p.2‖ ^ 2) := by
      ext p
      have hnonneg : 0 ≤ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 := by positivity
      rw [Real.eNorm_of_nonneg hnonneg, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hnn, lintegral_prod]
    swap
    · exact ((hf2_meas.comp measurable_fst).ennreal_ofReal.mul
        (hK_norm_meas.ennreal_ofReal)).aemeasurable
    have hinner (x : E) :
        (∫⁻ y : E, ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ) =
          ENNReal.ofReal (f x ^ 2 * ∫ y : E, ‖K x y‖ ^ 2 ∂μ) := by
      have hk_meas : Measurable (fun y : E ↦ ENNReal.ofReal (‖K x y‖ ^ 2)) :=
        (hK_norm_meas.comp measurable_prodMk_left).ennreal_ofReal
      calc
        (∫⁻ y : E, ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ)
            = ENNReal.ofReal (f x ^ 2) * ∫⁻ y : E, ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ :=
              lintegral_const_mul _ hk_meas
        _ = ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (∫ y : E, ‖K x y‖ ^ 2 ∂μ) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hK_slice x)
                (ae_of_all _ fun _ ↦ sq_nonneg _)]
        _ = ENNReal.ofReal (f x ^ 2 * ∫ y : E, ‖K x y‖ ^ 2 ∂μ) :=
              (ENNReal.ofReal_mul (sq_nonneg _)).symm
    simp_rw [hinner]
    have hnn_slice : 0 ≤ᵐ[μ] fun x : E ↦ f x ^ 2 * ∫ y : E, ‖K x y‖ ^ 2 ∂μ :=
      ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hslice_fn hnn_slice]
    exact ENNReal.ofReal_lt_top
  have hKf2_int : Integrable (fun p : E × E ↦ f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable
      hf2K_int
    refine hswap.congr (ae_of_all _ fun p ↦ ?_)
    simp [hHerm.norm_symm p.1 p.2]
  have hffK_int : Integrable (fun p : E × E ↦ f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((hf2K_int.add hKf2_int).const_mul (1 / 2 : ℝ))
      (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).mul
        hK_norm_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖K p.1 p.2‖)]
    have hab : |f p.1| * |f p.2| ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + f p.2 ^ 2) := by
      nlinarith [sq_nonneg (|f p.1| - |f p.2|), sq_abs (f p.1), sq_abs (f p.2)]
    calc |f p.1| * |f p.2| * ‖K p.1 p.2‖ ^ 2
        ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + f p.2 ^ 2) * ‖K p.1 p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hab (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) := by ring
  have hdiff_int : Integrable (fun p : E × E ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
    have heq : (fun p : E × E ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) =
        fun p ↦ (f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) -
          2 * (f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) := by
      ext p; ring
    rw [heq]; exact (hf2K_int.add hKf2_int).sub (hffK_int.const_mul 2)
  have hrem_int : Integrable (fun x : E ↦ f x ^ 2 * ((K x x).re - ∫ y, ‖K x y‖ ^ 2 ∂μ)) μ := by
    have heq : (fun x : E ↦ f x ^ 2 * ((K x x).re - ∫ y, ‖K x y‖ ^ 2 ∂μ)) =
        fun x ↦ f x ^ 2 * (K x x).re - f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ := by
      ext x; ring
    rw [heq]; exact hdiag_fn.sub hslice_fn
  exact ⟨hf2K_int, hKf2_int, hffK_int, hdiff_int, hrem_int⟩

/-- **General Hermitian non-reproducing linear-statistic variance identity.** For any jointly
measurable Hermitian determinantal kernel `K` on `(E, μ)` (without assuming `IsReproducingKernel`),
`variance (pointConfigLinearStat f) P` equals the `(1 / 2)` symmetric-difference term plus the
non-reproducing discrepancy `∫ x, f x ^ 2 * ((K x x).re - ∫ y, ‖K x y‖ ^ 2 ∂μ) ∂μ`. -/
theorem IsDeterminantalPointProcess.variance_pointConfigLinearStat_nonRepr {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ] {K : E → E → ℂ}
    (hDPP : IsDeterminantalPointProcess P μ K) (hHerm : IsHermitianKernel K)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_diag : ∀ B : Set E, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ)
    (hK_slice : ∀ x : E, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hK_slice_int : IntegrableOn (fun x ↦ ∫ y, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ) :
    variance (pointConfigLinearStat f) P =
      (1 / 2 : ℝ) * ∫ p : E × E, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) +
        ∫ x : E, f x ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) ∂μ := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC (x : E) : ‖f x‖ ≤ C := (hC₀ x).trans (le_max_left C₀ 0)
  obtain ⟨hX_int, hX_mean⟩ := hDPP.integral_pointConfigLinearStat hf_meas hf_supp ⟨C, hC⟩
    (hK_diag (tsupport f) hf_supp)
  have hf2_meas : Measurable (fun x ↦ f x ^ 2) := hf_meas.pow_const 2
  have hf2_supp : HasCompactSupport (fun x ↦ f x ^ 2) := by
    convert hf_supp.mul_left (f := f) using 1
    ext x; simp [sq]
  have hf2_bdd : ∃ C', ∀ x, ‖f x ^ 2‖ ≤ C' := ⟨C ^ 2, fun x ↦ by
    rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  obtain ⟨hX2_int, hX2_mean⟩ := hDPP.integral_pointConfigLinearStat hf2_meas hf2_supp hf2_bdd
    (hK_diag (tsupport (fun x ↦ f x ^ 2)) hf2_supp)
  let φ₂ : (Fin 2 → E) → ℂ := fun z ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)
  have hφ₂_meas : Measurable φ₂ := Complex.measurable_ofReal.comp
    ((hf_meas.comp (measurable_pi_apply 0)).mul (hf_meas.comp (measurable_pi_apply 1)))
  have hφ₂_supp : HasCompactSupport φ₂ := hasCompactSupport_finTwo_mul_lin hf_supp
  have hφ₂_bdd : ∃ C', ∀ z, ‖φ₂ z‖ ≤ C' := ⟨C ^ 2, fun z ↦ by
    simp only [φ₂, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [sq]
    exact mul_le_mul (by simpa using hC (z 0)) (by simpa using hC (z 1))
      (abs_nonneg _) hC0⟩
  obtain ⟨hF2_c_int, hF2_c_mean⟩ := hDPP 2 (by decide) φ₂ hφ₂_meas hφ₂_supp hφ₂_bdd
  have hF2_val (ω : PointConfig E) :
      complexFactorialIntegral 2 ω.toMeasure φ₂ =
        (MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) : ℂ) :=
    complexFactorialIntegral_ofReal 2 ω.toMeasure (fun z ↦ f (z 0) * f (z 1))
  simp_rw [hF2_val] at hF2_c_int hF2_c_mean
  have hF2_int : Integrable
      (fun ω : PointConfig E ↦
        MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1))) P := by
    simpa using Complex.reCLM.integrable_comp hF2_c_int
  have hXsq_int : Integrable (fun ω ↦ pointConfigLinearStat f ω ^ 2) P := by
    have heq : (fun ω ↦ pointConfigLinearStat f ω ^ 2) =
        fun ω ↦ pointConfigLinearStat (fun x ↦ f x ^ 2) ω +
          MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) :=
      funext (pointConfigLinearStat_sq_eq_lin hf_supp)
    rw [heq]; exact hX2_int.add hF2_int
  have hX_memLp2 : MemLp (pointConfigLinearStat f) 2 P :=
    (memLp_two_iff_integrable_sq hX_int.aestronglyMeasurable).mpr hXsq_int
  rw [variance_eq_sub hX_memLp2]
  simp only [Pi.pow_apply]
  have hXsq_mean : ∫ ω, pointConfigLinearStat f ω ^ 2 ∂P =
      (∫ x, f x ^ 2 * (K x x).re ∂μ) +
        ∫ ω, MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) ∂P := by
    simp_rw [pointConfigLinearStat_sq_eq_lin hf_supp]
    rw [integral_add hX2_int hF2_int, hX2_mean]
  rw [integral_complex_ofReal] at hF2_c_mean
  have hF2_re := congrArg Complex.re hF2_c_mean
  dsimp only [Complex.ofReal_re] at hF2_re
  have hdet2 (p : E × E) :
      ((f p.1 * f p.2 : ℝ) : ℂ) *
          (Matrix.of fun i j : Fin 2 ↦ K (![p.1, p.2] i) (![p.1, p.2] j)).det =
        ((f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) : ℝ) : ℂ) := by
    conv_lhs =>
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hHerm p.2 p.1, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← hHerm.ofReal_re_diag_lin p.1, ← hHerm.ofReal_re_diag_lin p.2]
    push_cast; ring
  have hF2_prod : (∫ z : Fin 2 → E, φ₂ z * (Matrix.of fun i j : Fin 2 ↦ K (z i) (z j)).det
      ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
      ∫ p : E × E, ((f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) : ℝ) : ℂ)
        ∂(μ.prod μ) := by
    have hmp := measurePreserving_finTwoArrow μ
    rw [← hmp.integral_comp (MeasurableEquiv.finTwoArrow (α := E)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    simpa [φ₂, hz] using hdet2 (z 0, z 1)
  rw [hF2_prod, integral_complex_ofReal] at hF2_re
  dsimp only [Complex.ofReal_re] at hF2_re
  obtain ⟨hf2K_int, hKf2_int, hffK_int, _, _⟩ :=
    integrable_prod_diffSq_and_rem_of_nonRepr hHerm hK_meas hK_diag hK_slice hf_meas hf_supp
      ⟨C, hC⟩ hK_slice_int
  let g1 : E → ℝ := fun x ↦ f x * (K x x).re
  have hg1_int : Integrable g1 μ := by
    have hg1_S : IntegrableOn g1 (tsupport f) μ :=
      (Complex.reCLM.integrable_comp (hK_diag (tsupport f) hf_supp)).bdd_mul
        hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
    have hge : (tsupport f).indicator g1 = g1 := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, g1, image_eq_zero_of_notMem_tsupport hx]
    exact hge ▸ hg1_S.integrable_indicator hf_supp.measurableSet
  have hdiag_fn : Integrable (fun x ↦ f x ^ 2 * (K x x).re) μ := by
    have heq : (fun x ↦ f x ^ 2 * (K x x).re) = fun x ↦ f x * g1 x := by
      ext x; simp [g1, sq, mul_assoc]
    rw [heq]
    exact hg1_int.bdd_mul hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
  have hslice_fn : Integrable (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) μ := by
    have hS : IntegrableOn (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ :=
      hK_slice_int.bdd_mul hf2_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
    have hge : (tsupport f).indicator (fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ) =
        fun x ↦ f x ^ 2 * ∫ y, ‖K x y‖ ^ 2 ∂μ := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    exact hge ▸ hS.integrable_indicator hf_supp.measurableSet
  have hF2_split : (∫ p : E × E,
      f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) ∂(μ.prod μ)) =
      (∫ x, f x * (K x x).re ∂μ) ^ 2 -
        ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have heq_fn : (fun p : E × E ↦
        f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2)) =
        fun p : E × E ↦ g1 p.1 * g1 p.2 - f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 := by
      ext p; simp only [g1]; ring
    rw [heq_fn, integral_sub (hg1_int.mul_prod hg1_int) hffK_int, integral_prod_mul, sq]
  have hslice_prod : (∫ x : E, f x ^ 2 * ∫ y : E, ‖K x y‖ ^ 2 ∂μ ∂μ) =
      ∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    rw [integral_prod _ hf2K_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul]
  have hsymm_prod : (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) =
      ∫ p : E × E, f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have hsw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2)
    rw [← hsw]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp [hHerm.norm_symm p.1 p.2]
  have hdiag_sub : (∫ x : E, f x ^ 2 * (K x x).re ∂μ) =
      (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) +
        ∫ x : E, f x ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) ∂μ := by
    obtain ⟨_, _, _, _, hrem_int⟩ :=
      integrable_prod_diffSq_and_rem_of_nonRepr hHerm hK_meas hK_diag hK_slice hf_meas hf_supp
        ⟨C, hC⟩ hK_slice_int
    rw [← hslice_prod, ← integral_add hslice_fn hrem_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hXsq_mean, hF2_re, hF2_split, hX_mean, hdiag_sub]
  have hdiff_int_eq : (∫ p : E × E, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) =
      (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) +
        (∫ p : E × E, f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) -
        2 * ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have heq : (fun p : E × E ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) =
        fun p ↦ (f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) -
          2 * (f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) := by
      ext p; ring
    have hadd_fn : Integrable
        (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2)
        (μ.prod μ) :=
      hf2K_int.add hKf2_int
    rw [heq, integral_sub hadd_fn (hffK_int.const_mul 2), integral_add hf2K_int hKf2_int,
      integral_const_mul]
  linarith [hsymm_prod, hdiff_int_eq]

end NonReproducingLinearStat

section VectorLinearStatistics

/-- Vector-valued linear statistic `∑_{x ∈ ω} f(x) ∈ EuclideanSpace ℝ (Fin m)` for a compactly
supported observable `f : E → EuclideanSpace ℝ (Fin m)`. -/
@[expose] def vectorLinearStat {E : Type*} [Bornology E] [MeasurableSpace E] {m : ℕ}
    (f : E → EuclideanSpace ℝ (Fin m)) (ω : PointConfig E) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ pointConfigLinearStat (fun x ↦ f x k) ω

theorem vectorLinearStat_def {E : Type*} [Bornology E] [MeasurableSpace E] {m : ℕ}
    (f : E → EuclideanSpace ℝ (Fin m)) (ω : PointConfig E) :
    vectorLinearStat f ω = WithLp.toLp 2 fun k ↦ pointConfigLinearStat (fun x ↦ f x k) ω :=
  rfl

@[simp]
theorem vectorLinearStat_apply {E : Type*} [Bornology E] [MeasurableSpace E] {m : ℕ}
    (f : E → EuclideanSpace ℝ (Fin m)) (ω : PointConfig E) (k : Fin m) :
    vectorLinearStat f ω k = pointConfigLinearStat (fun x ↦ f x k) ω :=
  rfl

private lemma hasCompactSupport_coord {E : Type*} [TopologicalSpace E] [T2Space E] {m : ℕ}
    {f : E → EuclideanSpace ℝ (Fin m)} (hf_supp : HasCompactSupport f) (k : Fin m) :
    HasCompactSupport (fun x ↦ f x k) :=
  HasCompactSupport.of_support_subset_isCompact hf_supp fun x hx ↦
    subset_tsupport f fun h0 ↦ hx (by simp [h0])

private lemma measurable_coord {E : Type*} [MeasurableSpace E] {m : ℕ}
    {f : E → EuclideanSpace ℝ (Fin m)} (hf_meas : Measurable f) (k : Fin m) :
    Measurable (fun x ↦ f x k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable.comp hf_meas

private lemma norm_coord_le {E : Type*} {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)}
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (k : Fin m) (x : E) :
    ‖f x k‖ ≤ C :=
  (PiLp.norm_apply_le (f x) k).trans (hf_bdd x)

private noncomputable def euclideanCoordCLM (m : ℕ) (k : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun v ↦ v k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k

private lemma integrable_euclideanSpace_of_coord {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} {g : α → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ k : Fin m, Integrable (fun x ↦ g x k) μ) :
    Integrable g μ := by
  classical
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have hsum (s : Finset (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
      (∑ k ∈ s, v k) j = ∑ k ∈ s, v k j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih, PiLp.add_apply]
  have hrep : (fun x : α ↦ ∑ k : Fin m, g x k • e k) = g := by
    ext x j
    rw [hsum Finset.univ (fun k ↦ g x k • e k) j]
    simp only [PiLp.smul_apply, smul_eq_mul, e, Pi.single_apply]
    simp
  rw [← hrep]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hg k).smul_const (e k)

/-- **First moment of vector-valued linear statistics** in `EuclideanSpace ℝ (Fin m)`:
`∫ ω, vectorLinearStat f ω ∂P = ∫ x, (K x x).re • f x ∂μ`. -/
theorem IsDeterminantalPointProcess.integral_vectorLinearStat {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    {μ : Measure E} {K : E → E → ℂ} {m : ℕ}
    (hDPP : IsDeterminantalPointProcess P μ K) {f : E → EuclideanSpace ℝ (Fin m)}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hK_diag : IntegrableOn (fun x ↦ K x x) (tsupport f) μ) :
    Integrable (vectorLinearStat f) P ∧
      ∫ ω, vectorLinearStat f ω ∂P = ∫ x, (K x x).re • f x ∂μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hcoord (k : Fin m) :
      Integrable (fun ω ↦ vectorLinearStat f ω k) P ∧
        ∫ ω, vectorLinearStat f ω k ∂P = ∫ x, f x k * (K x x).re ∂μ := by
    refine hDPP.integral_pointConfigLinearStat (measurable_coord hf_meas k)
      (hasCompactSupport_coord hf_supp k) ⟨C, norm_coord_le hC k⟩ ?_
    exact hK_diag.mono_set (closure_mono fun x hx ↦ fun h0 ↦ hx (by simp [h0]))
  have hint : Integrable (vectorLinearStat f) P :=
    integrable_euclideanSpace_of_coord fun k ↦ (hcoord k).1
  have hrhs_int : Integrable (fun x : E ↦ (K x x).re • f x) μ := by
    refine integrable_euclideanSpace_of_coord fun k ↦ ?_
    have hre_S : IntegrableOn (fun x ↦ (K x x).re) (tsupport f) μ :=
      Complex.reCLM.integrable_comp hK_diag
    have hk_S : IntegrableOn (fun x ↦ (K x x).re * f x k) (tsupport f) μ := by
      change Integrable (fun x ↦ (K x x).re * f x k) (μ.restrict (tsupport f))
      simpa only [mul_comm] using hre_S.bdd_mul (measurable_coord hf_meas k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ norm_coord_le hC k x)
    have hind : (tsupport f).indicator (fun x ↦ (K x x).re * f x k) =
        fun x ↦ (K x x).re * f x k := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    simpa [PiLp.smul_apply, smul_eq_mul] using
      (hind ▸ hk_S.integrable_indicator hf_supp.measurableSet)
  refine ⟨hint, ?_⟩
  ext k
  have hlhs := (euclideanCoordCLM m k).integral_comp_comm hint
  have hrhs := (euclideanCoordCLM m k).integral_comp_comm hrhs_int
  change ∫ ω, vectorLinearStat f ω k ∂P = (euclideanCoordCLM m k) (∫ ω, vectorLinearStat f ω ∂P)
    at hlhs
  change ∫ x, ((K x x).re • f x) k ∂μ = (euclideanCoordCLM m k) (∫ x, (K x x).re • f x ∂μ) at hrhs
  change (euclideanCoordCLM m k) (∫ ω, vectorLinearStat f ω ∂P) =
    (euclideanCoordCLM m k) (∫ x, (K x x).re • f x ∂μ)
  rw [← hlhs, ← hrhs, (hcoord k).2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_comm])

/-- **Sum of coordinate variances for vector linear statistics (general Hermitian case)**:
`∑ k, variance (fun ω ↦ vectorLinearStat f ω k) P` equals
`(1 / 2) * ∫ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 + ∫ ‖f x‖ ^ 2 * ((K x x).re - ∫ ‖K x y‖ ^ 2)`. -/
theorem IsDeterminantalPointProcess.sum_variance_coord_linearStat {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ] {K : E → E → ℂ} {m : ℕ}
    (hDPP : IsDeterminantalPointProcess P μ K) (hHerm : IsHermitianKernel K)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_diag : ∀ B : Set E, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ)
    (hK_slice : ∀ x : E, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ)
    {f : E → EuclideanSpace ℝ (Fin m)} (hf_meas : Measurable f)
    (hf_supp : HasCompactSupport f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hK_slice_int : IntegrableOn (fun x ↦ ∫ y, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ) :
    ∑ k : Fin m, variance (fun ω ↦ vectorLinearStat f ω k) P =
      (1 / 2 : ℝ) * ∫ p : E × E, ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) +
        ∫ x : E, ‖f x‖ ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) ∂μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hvar (k : Fin m) :
      variance (fun ω ↦ vectorLinearStat f ω k) P =
        (1 / 2 : ℝ) * ∫ p : E × E, (f p.1 k - f p.2 k) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) +
          ∫ x : E, f x k ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) ∂μ := by
    refine hDPP.variance_pointConfigLinearStat_nonRepr hHerm hK_meas hK_diag hK_slice
      (measurable_coord hf_meas k) (hasCompactSupport_coord hf_supp k) ⟨C, norm_coord_le hC k⟩ ?_
    exact hK_slice_int.mono_set (closure_mono fun x hx ↦ fun h0 ↦ hx (by simp [h0]))
  have hint_pair (k : Fin m) :
      Integrable (fun p : E × E ↦ (f p.1 k - f p.2 k) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun x : E ↦ f x k ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ)) μ := by
    have hk_sub : tsupport (fun x ↦ f x k) ⊆ tsupport f :=
      closure_mono fun x hx ↦ fun h0 ↦ hx (by simp [h0])
    obtain ⟨_, _, _, hdiff, hrem⟩ := integrable_prod_diffSq_and_rem_of_nonRepr hHerm hK_meas
      hK_diag hK_slice (measurable_coord hf_meas k) (hasCompactSupport_coord hf_supp k)
      ⟨C, norm_coord_le hC k⟩ (hK_slice_int.mono_set hk_sub)
    exact ⟨hdiff, hrem⟩
  simp_rw [hvar, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ (fun k _ ↦ (hint_pair k).1),
    ← integral_finsetSum Finset.univ (fun k _ ↦ (hint_pair k).2)]
  congr 1
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PiLp.sub_apply, Real.norm_eq_abs]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs]

/-- **Sum of coordinate variances for reproducing Hermitian DPPs**: simplifies to
`(1 / 2) * ∫ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)`. -/
theorem IsDeterminantalPointProcess.sum_variance_coord_linearStat_repr {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ] {K : E → E → ℂ} {m : ℕ}
    (hDPP : IsDeterminantalPointProcess P μ K) (hHerm : IsHermitianKernel K)
    (hRepr : IsReproducingKernel μ K) (hK_meas : Measurable (Function.uncurry K))
    (hK_diag : ∀ B : Set E, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ)
    (hK_slice : ∀ x : E, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ)
    {f : E → EuclideanSpace ℝ (Fin m)} (hf_meas : Measurable f)
    (hf_supp : HasCompactSupport f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∑ k : Fin m, variance (fun ω ↦ vectorLinearStat f ω k) P =
      (1 / 2 : ℝ) * ∫ p : E × E, ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
  have hslice_int : IntegrableOn (fun x : E ↦ ∫ y : E, ‖K x y‖ ^ 2 ∂μ) (tsupport f) μ := by
    have hre : IntegrableOn (fun x : E ↦ (K x x).re) (tsupport f) μ :=
      Complex.reCLM.integrable_comp (hK_diag (tsupport f) hf_supp)
    exact hre.congr_fun (fun x _ ↦ (hRepr.integral_normSq_eq hHerm x).symm)
      hf_supp.measurableSet
  rw [hDPP.sum_variance_coord_linearStat hHerm hK_meas hK_diag hK_slice hf_meas hf_supp
    hf_bdd hslice_int]
  have hzero : ∫ x : E, ‖f x‖ ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) ∂μ = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    change ‖f x‖ ^ 2 * ((K x x).re - ∫ y : E, ‖K x y‖ ^ 2 ∂μ) = 0
    rw [hRepr.integral_normSq_eq hHerm x, sub_self, mul_zero]
  rw [hzero, add_zero]

end VectorLinearStatistics

section Counterexample

/-- **Counterexample to omitting the `1 / 2` factor in the DPP linear-statistic variance
formula.** On `(ℝ, δ₀ + δ₁)` with rank-1 projection `φ₀ = (1 / √2) 1_{{0, 1}}` and observable
`f = 1_{{0}}`, `dppConfigMeasure μ φ` is a reproducing Hermitian projection DPP satisfying all
hypotheses of `variance_pointConfigLinearStat`, yet `variance (pointConfigLinearStat f) P = 1 / 4`
while `∬ (f x - f y) ^ 2 * ‖K x y‖ ^ 2 d(μ ⊗ μ) = 1 / 2 ≠ 1 / 4`. -/
theorem exists_counterexample_varlinstat_no_half :
    ∃ (P : Measure (PointConfig ℝ)) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : SigmaFinite μ) (K : ℝ → ℝ → ℂ) (f : ℝ → ℝ),
      IsDeterminantalPointProcess P μ K ∧
      IsHermitianKernel K ∧
      IsReproducingKernel μ K ∧
      Measurable f ∧ HasCompactSupport f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
      variance (pointConfigLinearStat f) P = (1 / 4 : ℝ) ∧
      ∫ p : ℝ × ℝ, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) = (1 / 2 : ℝ) ∧
      variance (pointConfigLinearStat f) P ≠
        ∫ p : ℝ × ℝ, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let φ : Fin 1 → ℝ → ℝ := fun _ x ↦ if x = 0 ∨ x = 1 then (Real.sqrt 2)⁻¹ else 0
  let K : ℝ → ℝ → ℂ := dppTupleKernel φ
  let P : Measure (PointConfig ℝ) := dppConfigMeasure μ φ
  let f : ℝ → ℝ := ({(0 : ℝ)} : Set ℝ).indicator 1
  have hφm : ∀ j, Measurable (φ j) := fun _ ↦
    Measurable.ite ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1))
      measurable_const measurable_const
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp [μ]; infer_instance
  have hμ_add : ∀ g : ℝ → ℝ, ∫ t, g t ∂μ = g 0 + g 1 := fun g ↦ by
    dsimp [μ]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  have hφ_int : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ := fun _ _ ↦ by
    dsimp [μ]
    exact Integrable.add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)
  have hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    rw [hμ_add (fun t ↦ φ i t * φ j t)]
    fin_cases i; fin_cases j
    simp only [φ, ↓reduceIte, true_or, or_true, ← sq, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_dppConfigMeasure hφ_int hortho
  have hDPP : IsDeterminantalPointProcess P μ K :=
    isDeterminantalPointProcess_dppConfigMeasure hφm hφ_int hortho
  have hHerm : IsHermitianKernel K := isHermitianKernel_dppTupleKernel φ
  have hRepr : IsReproducingKernel μ K := isReproducingKernel_dppTupleKernel hφ_int hortho
  have hK_meas : Measurable (Function.uncurry K) := measurable_dppTupleKernel hφm
  have hK_diag : ∀ B : Set ℝ, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ := fun _ _ ↦
    (Integrable.add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))).integrableOn
  have hK_slice : ∀ x : ℝ, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ := fun _ ↦
    Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))
  have hf_meas : Measurable f := measurable_one.indicator (measurableSet_singleton 0)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := (0 : ℝ))) ?_
    intro x hx
    by_contra hx0
    exact hx (Set.indicator_of_notMem hx0 (1 : ℝ → ℝ))
  have hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C := ⟨1, fun x ↦ by
    by_cases hx : x = 0 <;> simp [f, hx]⟩
  have hvar := hDPP.variance_pointConfigLinearStat hHerm hRepr hK_meas hK_diag hK_slice
    hf_meas hf_supp hf_bdd
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
    have hbdd_meas : Measurable (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) :=
      ((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2 |>.mul
        ((hK_meas.norm).pow_const 2)
    refine (integrable_const (4 : ℝ)).mono' hbdd_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hfn : ∀ x, |f x| ≤ 1 := fun x ↦ by by_cases hx : x = 0 <;> simp [f, hx]
    have hKn : ‖K p.1 p.2‖ ≤ 1 := by
      simp only [K, dppTupleKernel_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs]
      have hφ1 : ∀ x, |φ 0 x| ≤ 1 := fun x ↦ by
        dsimp [φ]; split_ifs
        · rw [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_le_one_iff₀]
          right; exact (Real.le_sqrt_of_sq_le (by norm_num))
        · simp
      rw [abs_mul]
      nlinarith [abs_nonneg (φ 0 p.1), abs_nonneg (φ 0 p.2), hφ1 p.1, hφ1 p.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hd : (f p.1 - f p.2) ^ 2 ≤ 4 := by
      have ha := abs_le.mp (hfn p.1)
      have hb := abs_le.mp (hfn p.2)
      nlinarith
    have hk2 : ‖K p.1 p.2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (K p.1 p.2)]
    nlinarith [sq_nonneg (f p.1 - f p.2), sq_nonneg ‖K p.1 p.2‖]
  have hI : ∫ p : ℝ × ℝ, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) = (1 / 2 : ℝ) := by
    rw [MeasureTheory.integral_prod _ hprod_int]
    simp_rw [hμ_add]
    have hK01 : ‖K 0 1‖ ^ 2 = (1 / 4 : ℝ) := by
      simp only [K, dppTupleKernel_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp [φ, mul_pow, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num
    have hK10 : ‖K 1 0‖ ^ 2 = (1 / 4 : ℝ) := by
      simp only [K, dppTupleKernel_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp [φ, mul_pow, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = 0 := by simp [f]
    rw [hf0, hf1, hK01, hK10]
    norm_num
  have hvar_eq : variance (pointConfigLinearStat f) P = (1 / 4 : ℝ) := by
    rw [hvar, hI]; norm_num
  exact ⟨P, hP_prob, μ, inferInstance, K, f, hDPP, hHerm, hRepr, hf_meas, hf_supp, hf_bdd,
    hvar_eq, hI, by norm_num [hvar_eq, hI]⟩

end Counterexample

end ProbabilityTheory
