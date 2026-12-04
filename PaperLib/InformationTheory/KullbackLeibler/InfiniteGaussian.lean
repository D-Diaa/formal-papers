module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Infinite-Product Tensorization of Relative Entropy and Infinite Gaussian Products

This module develops Giry measurability and marginal superadditivity of Kullback–Leibler
divergence on arbitrary infinite product spaces `MeasureTheory.Measure.infinitePi`, together with
Hilbert-space, `ℓ²`, and second-moment Gaussian specializations under standard Lean axioms:

1. **Giry measurability of infinite product measures**:
   `PaperLib.InformationTheory.measurable_infinitePi_of_measurable` proves that
   `a ↦ Measure.infinitePi (μ a)` is measurable whenever each coordinate family `a ↦ μ a i` is
   measurable, via `MeasurableSpace.induction_on_inter` on `measurableCylinders`.
2. **General infinite-product marginal superadditivity**: proves
   `PaperLib.InformationTheory.sum_klDiv_eval_le_klDiv_infinitePi` for general joint laws on
   `Π i, X i` over arbitrary index types `ι : Type*` and measurable factor spaces `(X i)` via
   `Finset.restrict`, using exact product additivity
   `PaperLib.InformationTheory.klDiv_infinitePi_eq_tsum` from
   `PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.Basic`.
3. **Infinite Gaussian products, Kakutani dichotomy, and Parseval identities**:
   specializations of infinite-product tensorization to univariate Gaussian factors
   (`gaussianReal`), including `klDiv_infinitePi_gaussianReal_same_var`, `Summable` and
   `¬ Summable` (`= ⊤`) forms, the `HilbertBasis ι ℝ H` Parseval identity
   `ENNReal.ofReal (‖x - c‖ ^ 2 / (2 * v))`, and the `lp (fun _ ↦ ℝ) 2` specialization.
4. **Finite-KL `L²` integrability and mean-shift lower bounds**:
   `PaperLib.InformationTheory.memLp_two_of_klDiv_gaussianReal_ne_top`,
   `PaperLib.InformationTheory.klDiv_gaussianReal_ge_sq_sub_mean`, and
   `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_ge_tsum_sq_sub_mean`, together with
   nontrivial `ℕ → ℝ` examples (a summable `π² / 12` finite-KL shift and a coordinatewise
   vanishing shift `1 / √(n + 1)` with `klDiv = ⊤`).

## Main results

* `PaperLib.InformationTheory.measurable_infinitePi_of_measurable`: Giry measurability of
  `Measure.infinitePi`.
* `PaperLib.InformationTheory.sum_klDiv_eval_le_klDiv_infinitePi`: infinite-product marginal
  superadditivity of relative entropy.
* `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal`,
  `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_same_var`,
  `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_same_var_of_summable`,
  `PaperLib.InformationTheory.toReal_klDiv_infinitePi_gaussianReal_same_var_of_summable`,
  `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_same_var_eq_top_of_not_summable`,
  `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_same_var_ne_top_iff`: closed-form
  relative entropy and Kakutani dichotomy for infinite products of univariate Gaussians.
* `PaperLib.InformationTheory.klDiv_infinitePi_hilbertBasis_same_var`,
  `PaperLib.InformationTheory.klDiv_infinitePi_lp_two_same_var`: Parseval and `ℓ²` identities.
* `PaperLib.InformationTheory.memLp_two_of_klDiv_gaussianReal_ne_top`,
  `PaperLib.InformationTheory.klDiv_gaussianReal_ge_sq_sub_mean`,
  `PaperLib.InformationTheory.klDiv_infinitePi_gaussianReal_ge_tsum_sq_sub_mean`: finite-KL `L²`
  integrability and mean-shift lower bounds.
* `PaperLib.InformationTheory.exists_nat_infinitePi_gaussianReal_pos_lt_top`,
  `PaperLib.InformationTheory.exists_nat_infinitePi_gaussianReal_tendsto_zero_klDiv_eq_top`:
  concrete `ℕ → ℝ` finite-KL and Kakutani-singularity examples.

## References

* J. Feldman, "Equivalence and perpendicularity of Gaussian processes", *Pacific J. Math.* 8
  (1958), 699–708, doi:10.2140/pjm.1958.8.699.
* T. van Erven and P. Harremoës, "Rényi Divergence and Kullback-Leibler Divergence", *IEEE Trans.
  Inform. Theory* 60 (2014), 3797–3820, doi:10.1109/tit.2014.2320500.
* V. I. Bogachev, *Measure Theory*, Springer (2007), doi:10.1007/978-3-540-34514-5.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.InformationTheory

/-! ### Giry measurability of infinite product measures -/

section Measurability

private lemma measurable_pi_of_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : α → (i : ι) → Measure (X i)} [∀ a i, IsProbabilityMeasure (μ a i)]
    (hμ : ∀ i, Measurable fun a ↦ μ a i) :
    Measurable fun a ↦ Measure.pi (μ a) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ hs.inter ht) (fun _ ↦ MeasurableSet.univ))
    ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  have hpi_eq : (s : Set ι).pi t = Set.univ.pi fun i ↦ if i ∈ s then t i else Set.univ := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left]
    refine ⟨fun hx i ↦ ?_, fun hx i hi ↦ ?_⟩
    · split_ifs with hi
      · exact hx i hi
      · exact Set.mem_univ _
    · simpa [hi] using hx i
  have hm_fun : ∀ a : α, Measure.pi (μ a) ((s : Set ι).pi t) =
      ∏ i : ι, μ a i (if i ∈ s then t i else Set.univ) := fun a ↦ by
    rw [hpi_eq, Measure.pi_pi]
  simp_rw [hm_fun]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte]
    exact (Measure.measurable_coe (ht i)).comp (hμ i)
  · simp only [hi, ↓reduceIte, measure_univ]
    exact measurable_const

/-- If each coordinate probability kernel `a ↦ μ a i` is measurable for the Giry σ-algebra,
then so is the infinite product family `a ↦ Measure.infinitePi (μ a)`. -/
@[scoped fun_prop]
theorem measurable_infinitePi_of_measurable {α ι : Type*} [MeasurableSpace α]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : α → (i : ι) → Measure (X i)} [∀ a i, IsProbabilityMeasure (μ a i)]
    (hμ : ∀ i, Measurable fun a ↦ μ a i) :
    Measurable fun a ↦ Measure.infinitePi (μ a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
  | empty => simp
  | basic s hs =>
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    simp_rw [Measure.infinitePi_cylinder _ hS]
    exact (Measure.measurable_coe hS).comp
      (measurable_pi_of_measurable (μ := fun a (i : I) ↦ μ a i.1) fun i ↦ hμ i.1)
  | compl s hsm ihs =>
    simp_rw [measure_compl hsm (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub ihs
  | iUnion f hfd hfm ihf =>
    simp_rw [measure_iUnion hfd hfm]
    exact .tsum ihf

end Measurability

/-! ### General infinite-product marginal superadditivity -/

section InfiniteProductTensorization

/-- **Infinite-product marginal superadditivity**: for any probability measure `P` on `Π i, X i`
and product probability measure `Measure.infinitePi ν`, the sum of coordinate marginal relative
entropies is at most the joint relative entropy `klDiv P (Measure.infinitePi ν)`. -/
theorem sum_klDiv_eval_le_klDiv_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : Measure (Π i, X i)) [IsProbabilityMeasure P]
    (ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∑' i : ι, klDiv (P.map (Function.eval i)) (ν i) ≤ klDiv P (Measure.infinitePi ν) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hP_s : IsProbabilityMeasure (P.map s.restrict) :=
    ⟨by rw [Measure.map_apply (Finset.measurable_restrict s) .univ, preimage_univ, measure_univ]⟩
  have heval : ∀ i : s,
      (P.map s.restrict).map (Function.eval i) = P.map (Function.eval i.1) := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) (Finset.measurable_restrict s)]
    rfl
  calc ∑ i ∈ s, klDiv (P.map (Function.eval i)) (ν i)
      = ∑ i : s, klDiv ((P.map s.restrict).map (Function.eval i)) (ν i.1) := by
        rw [← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun i _ ↦ by rw [heval i]
    _ ≤ klDiv (P.map s.restrict) (Measure.pi fun i : s ↦ ν i.1) :=
        sum_klDiv_eval_le_klDiv_pi (P.map s.restrict) (fun i : s ↦ ν i.1)
    _ = klDiv (P.map s.restrict) ((Measure.infinitePi ν).map s.restrict) := by
        rw [Measure.infinitePi_map_restrict]
    _ ≤ klDiv P (Measure.infinitePi ν) := klDiv_map_le _ _ (Finset.measurable_restrict s)

end InfiniteProductTensorization

/-! ### Infinite Gaussian products, Kakutani dichotomy, and Hilbert/ℓ² Parseval formulas -/

section InfiniteGaussian

private lemma tsum_ofReal_eq_top_of_not_summable {ι : Type*} {f : ι → ℝ}
    (hnn : ∀ i, 0 ≤ f i) (hf : ¬ Summable f) :
    ∑' i : ι, ENNReal.ofReal (f i) = ⊤ := by
  by_contra hne
  let g : ι → ℝ≥0 := fun i ↦ (f i).toNNReal
  have hg_eq : (fun i ↦ ENNReal.ofReal (f i)) = fun i ↦ (g i : ℝ≥0∞) := rfl
  rw [hg_eq] at hne
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  have hf_sum : Summable f :=
    (NNReal.summable_coe.mpr hs).congr fun i ↦ Real.coe_toNNReal (f i) (hnn i)
  exact hf hf_sum

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two infinite
products of univariate nondegenerate Gaussian measures with arbitrary variances. -/
theorem klDiv_infinitePi_gaussianReal {ι : Type*} (m₁ m₂ : ι → ℝ) {v₁ v₂ : ι → ℝ≥0}
    (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) (v₁ i))
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) (v₂ i)) =
      ∑' i : ι, ENNReal.ofReal (2⁻¹ * (Real.log ((v₂ i : ℝ) / v₁ i) +
        ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1)) := by
  rw [klDiv_infinitePi_eq_tsum]
  exact tsum_congr fun i ↦ klDiv_gaussianReal (m₁ i) (m₂ i) (hv₁ i) (hv₂ i)

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two infinite
products of univariate Gaussian measures with common nonzero variance `v ≠ 0`. -/
theorem klDiv_infinitePi_gaussianReal_same_var {ι : Type*} (m₁ m₂ : ι → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) v) =
      ∑' i : ι, ENNReal.ofReal ((m₁ i - m₂ i) ^ 2 / (2 * v)) := by
  rw [klDiv_infinitePi_eq_tsum]
  exact tsum_congr fun i ↦ klDiv_gaussianReal_same_var (m₁ i) (m₂ i) hv

/-- Summable `ℓ²`-shift closed form for infinite equal-variance Gaussian products. -/
theorem klDiv_infinitePi_gaussianReal_same_var_of_summable {ι : Type*} (m₁ m₂ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hs : Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) v) =
      ENNReal.ofReal ((∑' i : ι, (m₁ i - m₂ i) ^ 2) / (2 * v)) := by
  have hs' : Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2 / (2 * (v : ℝ)) := by
    simpa [div_eq_mul_inv] using hs.mul_right (2 * (v : ℝ))⁻¹
  rw [klDiv_infinitePi_gaussianReal_same_var m₁ m₂ hv,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs',
    tsum_div_const]

/-- Real-valued summable `ℓ²`-shift closed form for infinite equal-variance Gaussian products. -/
theorem toReal_klDiv_infinitePi_gaussianReal_same_var_of_summable {ι : Type*} (m₁ m₂ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hs : Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2) :
    (klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) v)).toReal =
      (∑' i : ι, (m₁ i - m₂ i) ^ 2) / (2 * v) := by
  rw [klDiv_infinitePi_gaussianReal_same_var_of_summable m₁ m₂ hv hs,
    ENNReal.toReal_ofReal (div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity))]

/-- Non-summable shift divergence (`= ⊤`) for infinite equal-variance Gaussian products. -/
theorem klDiv_infinitePi_gaussianReal_same_var_eq_top_of_not_summable {ι : Type*} (m₁ m₂ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hns : ¬ Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) v) = ⊤ := by
  have hv_pos : (0 : ℝ) < 2 * v := mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hns' : ¬ Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2 / (2 * (v : ℝ)) := fun hs' ↦ by
    refine hns ((hs'.mul_left (2 * (v : ℝ))).congr fun i ↦ ?_)
    field_simp [hv_pos.ne']
  rw [klDiv_infinitePi_gaussianReal_same_var m₁ m₂ hv]
  exact tsum_ofReal_eq_top_of_not_summable (fun _ ↦ by positivity) hns'

/-- Kakutani finiteness characterization for infinite equal-variance Gaussian products: the
relative entropy is finite if and only if `∑' i, (m₁ i - m₂ i) ^ 2` is summable. -/
theorem klDiv_infinitePi_gaussianReal_same_var_ne_top_iff {ι : Type*} (m₁ m₂ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (m₁ i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (m₂ i) v) ≠ ⊤ ↔
      Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2 := by
  by_cases hs : Summable fun i : ι ↦ (m₁ i - m₂ i) ^ 2
  · simp [klDiv_infinitePi_gaussianReal_same_var_of_summable m₁ m₂ hv hs, hs]
  · simp [klDiv_infinitePi_gaussianReal_same_var_eq_top_of_not_summable m₁ m₂ hv hs, hs]

/-- **`ℓ²(ι, ℝ)` Gaussian product identity**: for `x c : lp (fun _ : ι ↦ ℝ) 2` and `v ≠ 0`,
`klDiv (Measure.infinitePi fun i ↦ gaussianReal (x i) v)`
`(Measure.infinitePi fun i ↦ gaussianReal (c i) v) =`
`ENNReal.ofReal (‖x - c‖ ^ 2 / (2 * v))`. -/
theorem klDiv_infinitePi_lp_two_same_var {ι : Type*} (x c : lp (fun _ : ι ↦ ℝ) 2)
    {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal (x i) v)
        (Measure.infinitePi fun i ↦ gaussianReal (c i) v) =
      ENNReal.ofReal (‖x - c‖ ^ 2 / (2 * v)) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable fun i : ι ↦ (x i - c i) ^ 2 := by
    have hs := (lp.memℓp (x - c)).summable h2
    refine hs.congr fun i ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      lp.coeFn_sub, Pi.sub_apply]
  have hnorm : ∑' i : ι, (x i - c i) ^ 2 = ‖x - c‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum h2 (x - c)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      lp.coeFn_sub, Pi.sub_apply] at hn
    exact hn.symm
  rw [klDiv_infinitePi_gaussianReal_same_var_of_summable _ _ hv hsum, hnorm]

/-- **Parseval Hilbert-space Gaussian product identity**: for any `HilbertBasis ι ℝ H`, vectors
`x c : H`, and nonzero common variance `v ≠ 0`,
`klDiv (Measure.infinitePi fun i ↦ gaussianReal ⟪b i, x⟫ v)`
`(Measure.infinitePi fun i ↦ gaussianReal ⟪b i, c⟫ v) =`
`ENNReal.ofReal (‖x - c‖ ^ 2 / (2 * v))`. -/
theorem klDiv_infinitePi_hilbertBasis_same_var {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (x c : H) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (Measure.infinitePi fun i ↦ gaussianReal ⟪b i, x⟫ v)
        (Measure.infinitePi fun i ↦ gaussianReal ⟪b i, c⟫ v) =
      ENNReal.ofReal (‖x - c‖ ^ 2 / (2 * v)) := by
  have h := klDiv_infinitePi_lp_two_same_var (b.repr x) (b.repr c) hv
  simpa only [b.repr_apply_apply, ← map_sub, b.repr.norm_map] using h

end InfiniteGaussian

/-! ### Finite-KL `L²` integrability and mean-shift lower bounds -/

section L2AndMeanBounds

private lemma lintegral_exp_sub_sq_div_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((x - m) ^ 2 / (4 * v))) ∂(gaussianReal m v) ≠ ⊤ := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let y : ℝ → ℝ := fun x ↦ (x - m) ^ 2 / (4 * v)
  have hy_meas : Measurable y := by fun_prop
  have h_exp_eq : ∀ x, gaussianPDFReal m v x * Real.exp (y x) =
      Real.sqrt 2 * gaussianPDFReal m (2 * v) x := fun x ↦ by
    have h_sqrt : Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * v) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat, y]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsqrt_v : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by positivity)
    rw [h_sqrt, mul_inv, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    have hexp : -(x - m) ^ 2 / (2 * (v : ℝ)) + (x - m) ^ 2 / (4 * (v : ℝ)) =
        -(x - m) ^ 2 / (2 * (2 * (v : ℝ))) := by
      field_simp [hv_pos.ne']; ring
    rw [hexp]
    have hcoef : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) := by
      field_simp [hsqrt2, hsqrt_v]
    conv_lhs => rw [hcoef]
    ring
  have h_wd : gaussianReal m v = volume.withDensity (gaussianPDF m v) :=
    gaussianReal_of_var_ne_zero m hv
  have h_eq_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (y x)) ∂(gaussianReal m v) =
      ∫⁻ x, ENNReal.ofReal (Real.sqrt 2 * gaussianPDFReal m (2 * v) x) ∂volume := by
    rw [h_wd, lintegral_withDensity_eq_lintegral_mul₀
      (g := fun x ↦ ENNReal.ofReal (Real.exp (y x)))
      (measurable_gaussianPDF m v).aemeasurable
      (ENNReal.measurable_ofReal.comp hy_meas.exp).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v x),
      h_exp_eq x]
  rw [h_eq_lint, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_gaussianPDFReal m (2 * v)).const_mul _)
    (ae_of_all _ fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (gaussianPDFReal_nonneg _ _ _))]
  exact ENNReal.ofReal_ne_top

/-- **Finite-KL `L²` regularity against a univariate Gaussian**: if `ν` is a probability measure
on `ℝ` with `klDiv ν (gaussianReal m v) ≠ ⊤`, then `MemLp id 2 ν`. -/
theorem memLp_two_of_klDiv_gaussianReal_ne_top {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℝ} {v : ℝ≥0} (hkl : klDiv ν (gaussianReal m v) ≠ ⊤) :
    MemLp id 2 ν := by
  rcases eq_or_ne v 0 with rfl | hv
  · -- Step 1: Degenerate variance `v = 0` forces `ν = Measure.dirac m`.
    have hac : ν ≪ gaussianReal m 0 := (klDiv_ne_top_iff.mp hkl).1
    have hνc : ν ({m}ᶜ) = 0 := hac (by simp)
    have hν_eq : ν = Measure.dirac m := by
      ext s hs
      by_cases hm : m ∈ s
      · have hsc : ν sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
          (Set.singleton_subset_iff.mpr hm)) hνc
        have huniv : ν s + ν sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
        rw [hsc, add_zero] at huniv
        rw [huniv, Measure.dirac_apply' _ hs, Set.indicator_of_mem hm, Pi.one_apply]
      · have hs0 : ν s = 0 := measure_mono_null (Set.subset_compl_singleton_iff.mpr hm) hνc
        rw [hs0, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hm]
    rw [hν_eq, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_dirac (by simp)
  · -- Step 2: Bound `∫⁻ y ∂ν` via Young's inequality against the Gaussian exponential moment.
    set γ : Measure ℝ := gaussianReal m v
    obtain ⟨hνγ, _⟩ := klDiv_ne_top_iff.mp hkl
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let y : ℝ → ℝ := fun x ↦ (x - m) ^ 2 / (4 * v)
    have hy_meas : Measurable y := by fun_prop
    have hy_nn : ∀ x, 0 ≤ y x := fun _ ↦ by positivity
    have hexp_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (y x)) ∂γ ≠ ⊤ :=
      lintegral_exp_sub_sq_div_gaussianReal m hv
    have hkl_lint : ∫⁻ x, ENNReal.ofReal (klFun (ν.rnDeriv γ x).toReal) ∂γ ≠ ⊤ := by
      rwa [← klDiv_eq_lintegral_klFun_of_ac hνγ]
    have h_young : ∀ x, ENNReal.ofReal ((ν.rnDeriv γ x).toReal * y x) ≤
        ENNReal.ofReal (klFun (ν.rnDeriv γ x).toReal) + ENNReal.ofReal (Real.exp (y x)) :=
      fun x ↦ by
        rw [← ENNReal.ofReal_add (klFun_nonneg ENNReal.toReal_nonneg) (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
          (ENNReal.toReal_nonneg (a := ν.rnDeriv γ x)) (y x)
        linarith
    have h_lint_y_ν : ∫⁻ x, ENNReal.ofReal (y x) ∂ν ≠ ⊤ := by
      have h_eq : ∫⁻ x, ENNReal.ofReal (y x) ∂ν =
          ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv γ x).toReal * y x) ∂γ := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν γ hνγ]
        rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun x ↦ ENNReal.ofReal (y x))
          (Measure.measurable_rnDeriv ν γ).aemeasurable
          (ENNReal.measurable_ofReal.comp hy_meas).aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top ν γ] with x hx
        conv_lhs => rw [Pi.mul_apply, ← ENNReal.ofReal_toReal hx.ne,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rw [h_eq]
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hkl_lint, hexp_lint⟩) ?_
      calc ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv γ x).toReal * y x) ∂γ
          ≤ ∫⁻ x, (ENNReal.ofReal (klFun (ν.rnDeriv γ x).toReal) +
              ENNReal.ofReal (Real.exp (y x))) ∂γ := lintegral_mono h_young
        _ = ∫⁻ x, ENNReal.ofReal (klFun (ν.rnDeriv γ x).toReal) ∂γ +
              ∫⁻ x, ENNReal.ofReal (Real.exp (y x)) ∂γ :=
            lintegral_add_left (ENNReal.measurable_ofReal.comp
              (measurable_klFun.comp (Measure.measurable_rnDeriv ν γ).ennreal_toReal)) _
    -- Step 3: Deduce `Integrable (fun x ↦ (x - m) ^ 2) ν` and hence `MemLp id 2 ν`.
    have hy_int_ν : Integrable y ν :=
      (integrable_toReal_of_lintegral_ne_top
        (ENNReal.measurable_ofReal.comp hy_meas).aemeasurable h_lint_y_ν).congr
        (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hy_nn x))
    have h_sub_sq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) ν := by
      have h_eq : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ (4 * (v : ℝ)) * y x := by
        ext x; dsimp [y]; field_simp [hv_pos.ne']
      rw [h_eq]
      exact hy_int_ν.const_mul _
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    have h_sq_le : Integrable (fun x : ℝ ↦ 2 * (x - m) ^ 2 + 2 * m ^ 2) ν :=
      (h_sub_sq.const_mul 2).add (integrable_const _)
    exact h_sq_le.mono' (measurable_id.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg x)]
      nlinarith [sq_nonneg (x - 2 * m)])

/-- **Mean-shift Gaussian relative entropy lower bound**: for any probability measure `ν` on `ℝ`,
mean `m : ℝ`, and nonzero variance `v ≠ 0`,
`ENNReal.ofReal ((∫ x, x ∂ν - m) ^ 2 / (2 * v)) ≤ klDiv ν (gaussianReal m v)`. -/
theorem klDiv_gaussianReal_ge_sq_sub_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ENNReal.ofReal ((∫ x, x ∂ν - m) ^ 2 / (2 * v)) ≤ klDiv ν (gaussianReal m v) := by
  by_cases hkl : klDiv ν (gaussianReal m v) = ⊤
  · simp [hkl]
  have hmem : MemLp id 2 ν := memLp_two_of_klDiv_gaussianReal_ne_top hkl
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := hmem.integrable one_le_two
  let t : ℝ := (∫ x, x ∂ν - m) / (v : ℝ)
  let f : ℝ → ℝ := fun x ↦ t * (x - m)
  have hf_int : Integrable f ν := (hint_id.sub (integrable_const m)).const_mul t
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) (gaussianReal m v) := by
    have h_eq : (fun x ↦ Real.exp (f x)) = fun x ↦ Real.exp (-(t * m)) * Real.exp (t * x) := by
      ext x; dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hexp_int
  have hf_mean : ∫ x, f x ∂ν = t * (∫ x, x ∂ν - m) := by
    dsimp [f]
    rw [integral_const_mul, integral_sub hint_id (integrable_const m),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hexp_mean : ∫ x, Real.exp (f x) ∂gaussianReal m v =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h_eq : (fun x ↦ Real.exp (f x)) = fun x ↦ Real.exp (-(t * m)) * Real.exp (t * x) := by
      ext x; dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    have hmgf : ∫ x, Real.exp (t * x) ∂gaussianReal m v =
        Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
    rw [h_eq, integral_const_mul, hmgf, ← Real.exp_add]
    congr 1; ring
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [hf_mean, hexp_mean, Real.log_exp] at hdv
  refine le_trans (le_of_eq ?_) hdv
  congr 1
  dsimp [t]
  field_simp [hv_ne]
  ring

/-- **Infinite-product Gaussian mean-shift lower bound**: for any probability measure `P` on
`ι → ℝ`, mean profile `m : ι → ℝ`, and nonzero common variance `v ≠ 0`,
`∑' i : ι, ENNReal.ofReal ((∫ x, x i ∂P - m i) ^ 2 / (2 * v)) ≤`
`klDiv P (Measure.infinitePi fun i ↦ gaussianReal (m i) v)`. -/
theorem klDiv_infinitePi_gaussianReal_ge_tsum_sq_sub_mean {ι : Type*}
    {P : Measure (ι → ℝ)} [IsProbabilityMeasure P] (m : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∑' i : ι, ENNReal.ofReal ((∫ x, x i ∂P - m i) ^ 2 / (2 * v)) ≤
      klDiv P (Measure.infinitePi fun i ↦ gaussianReal (m i) v) := by
  by_cases hkl : klDiv P (Measure.infinitePi fun i ↦ gaussianReal (m i) v) = ⊤
  · simp [hkl]
  have hsum_le := sum_klDiv_eval_le_klDiv_infinitePi P (fun i ↦ gaussianReal (m i) v)
  refine le_trans (tsum_le_tsum (fun i ↦ ?_)) hsum_le
  have heval_int : ∫ x, x i ∂P = ∫ y, y ∂(P.map (Function.eval i)) := by
    have h_aesm : AEStronglyMeasurable (fun y : ℝ ↦ y) (P.map (Function.eval i)) :=
      measurable_id.aestronglyMeasurable
    exact (integral_map (μ := P) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable h_aesm).symm
  rw [heval_int]
  exact klDiv_gaussianReal_ge_sq_sub_mean (m i) hv

end L2AndMeanBounds

/-! ### Nontrivial `ℕ → ℝ` examples and sharpness check -/

section Examples

/-- **Finite-KL `ℕ → ℝ` example**: shifting standard Gaussian product by `m₁ n = (n + 1)⁻¹`
gives finite strictly positive relative entropy `ENNReal.ofReal (π² / 12)`. -/
theorem exists_nat_infinitePi_gaussianReal_pos_lt_top :
    ∃ m₁ m₂ : ℕ → ℝ,
      0 < klDiv (Measure.infinitePi fun n ↦ gaussianReal (m₁ n) 1)
        (Measure.infinitePi fun n ↦ gaussianReal (m₂ n) 1) ∧
      klDiv (Measure.infinitePi fun n ↦ gaussianReal (m₁ n) 1)
        (Measure.infinitePi fun n ↦ gaussianReal (m₂ n) 1) =
        ENNReal.ofReal (Real.pi ^ 2 / 12) ∧
      ENNReal.ofReal (Real.pi ^ 2 / 12) < ⊤ := by
  let m₁ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let m₂ : ℕ → ℝ := fun _ ↦ 0
  have hzeta : HasSum (fun n : ℕ ↦ (m₁ n - m₂ n) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at hz
    simpa [m₁, m₂, one_div, add_comm, inv_pow] using hz
  have hkl := klDiv_infinitePi_gaussianReal_same_var_of_summable m₁ m₂ one_ne_zero hzeta.summable
  rw [hzeta.tsum_eq, NNReal.coe_one, mul_one] at hkl
  have hdiv : (Real.pi ^ 2 / 6) / 2 = Real.pi ^ 2 / 12 := by ring
  rw [hdiv] at hkl
  refine ⟨m₁, m₂, ?_, hkl, ENNReal.ofReal_lt_top⟩
  rw [hkl, ENNReal.ofReal_pos]
  positivity

/-- **Kakutani singularity example on `ℕ → ℝ`**: with `m₁ n = (Real.sqrt (n + 1))⁻¹` and `m₂ = 0`,
each coordinate marginal KL divergence `klDiv (gaussianReal (m₁ n) 1) (gaussianReal 0 1)` tends
to `0`, yet the infinite product divergence equals `⊤`. -/
theorem exists_nat_infinitePi_gaussianReal_tendsto_zero_klDiv_eq_top :
    ∃ m₁ m₂ : ℕ → ℝ,
      Tendsto (fun n ↦ (klDiv (gaussianReal (m₁ n) 1) (gaussianReal (m₂ n) 1)).toReal)
        atTop (𝓝 0) ∧
      klDiv (Measure.infinitePi fun n ↦ gaussianReal (m₁ n) 1)
        (Measure.infinitePi fun n ↦ gaussianReal (m₂ n) 1) = ⊤ := by
  let m₁ : ℕ → ℝ := fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹
  let m₂ : ℕ → ℝ := fun _ ↦ 0
  have hsq : ∀ n : ℕ, (m₁ n - m₂ n) ^ 2 = 1 / ((n : ℝ) + 1) := fun n ↦ by
    dsimp [m₁, m₂]
    rw [sub_zero, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hns : ¬ Summable fun n : ℕ ↦ (m₁ n - m₂ n) ^ 2 := by
    simp_rw [hsq]
    intro hs
    have hs' : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      exact hs.congr fun n ↦ by push_cast; ring_nf
    exact Real.not_summable_one_div_natCast hs'
  have htend : Tendsto (fun n ↦ (klDiv (gaussianReal (m₁ n) 1) (gaussianReal (m₂ n) 1)).toReal)
      atTop (𝓝 0) := by
    have heq : (fun n ↦ (klDiv (gaussianReal (m₁ n) 1) (gaussianReal (m₂ n) 1)).toReal) =
        fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / 2 := by
      ext n
      rw [toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, hsq n, NNReal.coe_one, mul_one]
    rw [heq]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  exact ⟨m₁, m₂, htend,
    klDiv_infinitePi_gaussianReal_same_var_eq_top_of_not_summable m₁ m₂ one_ne_zero hns⟩

/-- **Mean-shift lower bound sharpness check on `ℕ → ℝ`**: for `P = infinitePi μ` where
`μ 0 = gaussianReal 1 2` and `μ (n + 1) = gaussianReal ((n + 2 : ℝ)⁻¹) 1`, against the
standard Gaussian product `infinitePi (fun _ ↦ gaussianReal 0 1)`, the mean-shift sum
`π² / 12` strictly underestimates the true finite KL divergence. -/
private theorem exists_nat_infinitePi_gaussianReal_ge_tsum_witness :
    ∃ P : Measure (ℕ → ℝ),
      IsProbabilityMeasure P ∧
      klDiv P (Measure.infinitePi fun _ ↦ gaussianReal 0 1) ≠ ⊤ ∧
      ∑' n : ℕ, ENNReal.ofReal ((∫ x, x n ∂P) ^ 2 / 2) =
        ENNReal.ofReal (Real.pi ^ 2 / 12) ∧
      ENNReal.ofReal (Real.pi ^ 2 / 12) <
        klDiv P (Measure.infinitePi fun _ ↦ gaussianReal 0 1) := by
  let μ : ℕ → Measure ℝ := fun n ↦
    if n = 0 then gaussianReal 1 2 else gaussianReal (((n : ℝ) + 1)⁻¹) 1
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp [μ]; split_ifs <;> infer_instance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ
  have hP : IsProbabilityMeasure P := inferInstance
  have hm1 : ∀ n : ℕ, ∫ x, x n ∂P = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hmp : P.map (Function.eval n) = μ n := Measure.infinitePi_map_eval μ n
    have hid : ∫ y, y ∂μ n = ((n : ℝ) + 1)⁻¹ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [μ, integral_id_gaussianReal]
      · simp [μ, hn, integral_id_gaussianReal]
    have h_int : ∫ x, x n ∂P = ∫ y, y ∂(P.map (Function.eval n)) := by
      have h_aesm : AEStronglyMeasurable (fun y : ℝ ↦ y) (P.map (Function.eval n)) :=
        measurable_id.aestronglyMeasurable
      exact (integral_map (μ := P) (φ := Function.eval n)
        (measurable_pi_apply n).aemeasurable h_aesm).symm
    rw [h_int, hmp, hid]
  have hzeta : HasSum (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ - 0) ^ 2 / 2)) (Real.pi ^ 2 / 12) := by
    have hz := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at hz
    have hz1 := hz.div_const 2
    convert hz1 using 1
    · ext n; push_cast; field_simp; ring
    · ring
  have hsum_eq : ∑' n : ℕ, ENNReal.ofReal ((∫ x, x n ∂P) ^ 2 / 2) =
      ENNReal.ofReal (Real.pi ^ 2 / 12) := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((∫ x, x n ∂P) ^ 2 / 2)) =
        fun n : ℕ ↦ ENNReal.ofReal ((((n : ℝ) + 1)⁻¹ - 0) ^ 2 / 2) :=
      funext fun n ↦ by simp [hm1 n]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hzeta.summable,
      hzeta.tsum_eq]
  have hkl_eq : klDiv P (Measure.infinitePi fun _ ↦ gaussianReal 0 1) =
      ∑' n : ℕ, klDiv (μ n) (gaussianReal 0 1) :=
    klDiv_infinitePi_eq_tsum μ (fun _ ↦ gaussianReal 0 1)
  have hv2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hc_pos : 0 < 2⁻¹ * (Real.log (1 / 2) + 1) := by
    have hlog2 : Real.log 2 < 1 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    rw [one_div, Real.log_inv]
    linarith
  have h0_eq : klDiv (μ 0) (gaussianReal 0 1) =
      ENNReal.ofReal (2⁻¹ * (Real.log (1 / 2) + 1) + 1 / 2) := by
    simp only [μ, ↓reduceIte]
    rw [klDiv_gaussianReal 1 0 hv2 one_ne_zero]
    congr 1; norm_num; ring
  have hsucc_eq : ∀ n : ℕ, klDiv (μ (n + 1)) (gaussianReal 0 1) =
      ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1)⁻¹ - 0) ^ 2 / 2) := fun n ↦ by
    simp only [μ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one]
  have htail_sum : HasSum (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1)⁻¹ - 0) ^ 2 / 2)
      (Real.pi ^ 2 / 12 - 1 / 2) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hzeta
    simpa [Finset.sum_range_one] using h1
  have htail_tsum : ∑' n : ℕ, klDiv (μ (n + 1)) (gaussianReal 0 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 12 - 1 / 2) := by
    simp_rw [hsucc_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htail_sum.summable,
      htail_sum.tsum_eq]
  have hsplit : ∑' n : ℕ, klDiv (μ n) (gaussianReal 0 1) =
      klDiv (μ 0) (gaussianReal 0 1) + ∑' n : ℕ, klDiv (μ (n + 1)) (gaussianReal 0 1) :=
    tsum_eq_zero_add' CompleteLattice.summable
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.pi ^ 2 / 12 := by
    have h1 : ((((0 : ℕ) : ℝ) + 1)⁻¹ - 0) ^ 2 / 2 = 1 / 2 := by norm_num
    rw [← hzeta.tsum_eq, ← h1]
    exact Summable.le_tsum hzeta.summable 0 (fun _ _ ↦ by positivity)
  have h_kl_val : klDiv P (Measure.infinitePi fun _ ↦ gaussianReal 0 1) =
      ENNReal.ofReal (2⁻¹ * (Real.log (1 / 2) + 1) + Real.pi ^ 2 / 12) := by
    rw [hkl_eq, hsplit, h0_eq, htail_tsum,
      ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr hhalf_le)]
    congr 1; ring
  refine ⟨P, hP, ?_, hsum_eq, ?_⟩
  · rw [h_kl_val]; exact ENNReal.ofReal_ne_top
  · rw [h_kl_val, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith

end Examples

end PaperLib.InformationTheory
