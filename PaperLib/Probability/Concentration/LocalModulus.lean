module

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Statistics.Dependence.Correlation

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Maximal Sub-Gaussian Partial Sums, Local Sample-Mean Moduli, and Layer-Cake Transfers

Finite-horizon maximal inequalities for independent sub-Gaussian partial sums via Ville's
supermartingale inequality, non-asymptotic tail and $L^r$ moment bounds for local sample-mean
fluctuation moduli, and layer-cake tail-to-$L^p$ moment transfers for mixed sub-Gaussian and
constant or power-law tails, with symmetric Rademacher non-vacuity witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Maximal Sub-Gaussian Partial-Sum Inequalities -/

section MaximalSubgaussian

private lemma supermartingale_exp_partialSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P) (t : ℝ) :
    Supermartingale
      (fun k ω ↦ Real.exp (t * partialSumProcess Y k ω - t ^ 2 * (c : ℝ) * (k : ℝ) / 2))
      (prefixFiltration Y hY_meas) P := by
  let ℱ := prefixFiltration Y hY_meas
  let Z : ℕ → Ω → ℝ :=
    fun k ω ↦ Real.exp (t * partialSumProcess Y k ω - t ^ 2 * (c : ℝ) * (k : ℝ) / 2)
  have hY_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s) :=
    fun s ↦ (measurable_prefixFiltration_succ Y hY_meas s).stronglyMeasurable
  have hadp : StronglyAdapted ℱ Z := fun k ↦ Real.continuous_exp.comp_stronglyMeasurable
    (((stronglyAdapted_partialSumProcess hY_sm k).const_mul t).sub stronglyMeasurable_const)
  have hintZ : ∀ k, Integrable (Z k) P := fun k ↦ by
    rw [show Z k = fun ω ↦ Real.exp (-t ^ 2 * (c : ℝ) * (k : ℝ) / 2) *
        Real.exp (t * ∑ s ∈ Finset.range k, Y s ω) from
      funext fun ω ↦ by simp only [Z, partialSumProcess_def, ← Real.exp_add]; congr 1; ring]
    exact ((HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.range k)
      fun s _ ↦ hY_subG s).integrable_exp_mul t).const_mul _
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let G : Ω → ℝ := fun ω ↦ Real.exp (t * Y k ω - t ^ 2 * (c : ℝ) / 2)
  have hfact : Z (k + 1) = Z k * G := funext fun ω ↦ by
    simp only [Z, G, Pi.mul_apply, partialSumProcess_succ, Nat.cast_add, Nat.cast_one,
      ← Real.exp_add]; congr 1; ring
  have hG_eq : G = fun ω ↦ Real.exp (-t ^ 2 * (c : ℝ) / 2) * Real.exp (t * Y k ω) :=
    funext fun ω ↦ by dsimp only [G]; rw [← Real.exp_add]; congr 1; ring
  have hpull : P[Z (k + 1) | ℱ k] =ᵐ[P] Z k * P[G | ℱ k] :=
    hfact ▸ condExp_mul_of_stronglyMeasurable_left (hadp k) (hfact ▸ hintZ (k + 1))
      (hG_eq ▸ ((hY_subG k).integrable_exp_mul t).const_mul _)
  have hcond_G : P[G | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω, G ω ∂P :=
    condExp_comp_of_indep hY_sm (hY_indep.indep_prefixFiltration hY_meas)
      (fun y ↦ Real.exp (t * y - t ^ 2 * (c : ℝ) / 2))
      (Real.continuous_exp.measurable.comp ((measurable_id.const_mul t).sub measurable_const)) k
  have hint_G_le : ∫ ω, G ω ∂P ≤ 1 := by
    rw [hG_eq, integral_const_mul]
    calc Real.exp (-t ^ 2 * (c : ℝ) / 2) * mgf (Y k) P t
        ≤ Real.exp (-t ^ 2 * (c : ℝ) / 2) * Real.exp ((c : ℝ) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left ((hY_subG k).mgf_le t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -t ^ 2 * (c : ℝ) / 2 + (c : ℝ) * t ^ 2 / 2 = 0 by ring,
          Real.exp_zero]
  filter_upwards [hpull, hcond_G] with ω hp hcG
  rw [hp, Pi.mul_apply, hcG]; exact mul_le_of_le_one_right (Real.exp_pos _).le hint_G_le

/-- **Maximal sub-Gaussian partial-sum inequality (upper tail)** via Ville's inequality on
`prefixFiltration`. -/
theorem iIndepFun.measureReal_sup_sum_range_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ ∑ s ∈ Finset.range k, Y s ω} ≤
      Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · rw [show {ω | ∃ k ∈ Finset.Icc 1 0, x ≤ ∑ s ∈ Finset.range k, Y s ω} = ∅ from
      by ext ω; simp, measureReal_empty]; exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]; exact measureReal_le_one
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
  · rw [← hc0, mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  let t : ℝ := x / ((M : ℝ) * (c : ℝ))
  have ht_pos : 0 < t := div_pos hx_pos (mul_pos (Nat.cast_pos.mpr hM_pos) hc_pos)
  let Z : ℕ → Ω → ℝ :=
    fun k ω ↦ Real.exp (t * partialSumProcess Y k ω - t ^ 2 * (c : ℝ) * (k : ℝ) / 2)
  have hZ0 : ∫ ω, Z 0 ω ∂P = 1 := by
    rw [show (fun ω ↦ Z 0 ω) = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by simp [Z],
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hville := (supermartingale_exp_partialSum hY_indep hY_meas hY_subG
    t).measureReal_partialSups_ge_le (fun _ ↦ ae_of_all P fun _ ↦ (Real.exp_pos _).le)
    M (l := Real.exp (x ^ 2 / (2 * (M : ℝ) * (c : ℝ)))) (Real.exp_pos _)
  rw [hZ0, one_div, ← Real.exp_neg, neg_div'] at hville
  refine (measureReal_mono (fun ω (hω : ω ∈ {ω | _}) ↦ ?_)).trans hville
  rcases hω with ⟨k, hk, hxk⟩; rw [Finset.mem_Icc] at hk
  have hexp_ge : x ^ 2 / (2 * (M : ℝ) * (c : ℝ)) ≤
      t * partialSumProcess Y k ω - t ^ 2 * (c : ℝ) * (k : ℝ) / 2 := by
    have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk.2
    have h1 : t * x ≤ t * partialSumProcess Y k ω := mul_le_mul_of_nonneg_left hxk ht_pos.le
    have h2 : t ^ 2 * (c : ℝ) * (k : ℝ) / 2 ≤ t ^ 2 * (c : ℝ) * (M : ℝ) / 2 := by gcongr
    have hid : t * x - t ^ 2 * (c : ℝ) * (M : ℝ) / 2 = x ^ 2 / (2 * (M : ℝ) * (c : ℝ)) := by
      dsimp only [t]; field_simp; ring
    linarith
  exact (Real.exp_le_exp.mpr hexp_ge).trans (le_partialSups_of_le Z hk.2 ω)

/-- **Maximal sub-Gaussian partial-sum inequality (lower tail)**. -/
theorem iIndepFun.measureReal_inf_sum_range_le_neg_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, ∑ s ∈ Finset.range k, Y s ω ≤ -x} ≤
      Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  refine ((hY_indep.comp (fun _ y ↦ -y) (fun _ ↦ measurable_neg)).measureReal_sup_sum_range_ge_le
    (fun s ↦ (hY_meas s).neg) (fun s ↦ (hY_subG s).neg) M hx).trans_eq' (congrArg P.real ?_)
  ext ω; simp only [mem_ofPred_eq, Function.comp_apply, Finset.sum_neg_distrib, le_neg]

/-- **Two-sided maximal sub-Gaussian partial-sum inequality**. -/
theorem iIndepFun.measureReal_sup_abs_sum_range_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ |∑ s ∈ Finset.range k, Y s ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  have hsub : {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ |∑ s ∈ Finset.range k, Y s ω|} ⊆
      {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ ∑ s ∈ Finset.range k, Y s ω} ∪
        {ω | ∃ k ∈ Finset.Icc 1 M, ∑ s ∈ Finset.range k, Y s ω ≤ -x} := by
    rintro ω ⟨k, hk, habs⟩
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨k, hk, hpos⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  calc P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ |∑ s ∈ Finset.range k, Y s ω|}
      ≤ P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ ∑ s ∈ Finset.range k, Y s ω} +
          P.real {ω | ∃ k ∈ Finset.Icc 1 M, ∑ s ∈ Finset.range k, Y s ω ≤ -x} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
        linarith [hY_indep.measureReal_sup_sum_range_ge_le hY_meas hY_subG M hx,
          hY_indep.measureReal_inf_sum_range_le_neg_le hY_meas hY_subG M hx]

/-- **Forward shifted-block maximal sub-Gaussian inequality (upper tail)** over
`Finset.Ico n (n + k)`. -/
theorem iIndepFun.measureReal_sup_sum_Ico_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (n M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ ∑ s ∈ Finset.Ico n (n + k), Y s ω} ≤
      Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  refine ((hY_indep.precomp (add_right_injective n)).measureReal_sup_sum_range_ge_le
    (fun j ↦ hY_meas (n + j)) (fun j ↦ hY_subG (n + j)) M hx).trans_eq' (congrArg P.real ?_)
  ext ω; simp only [mem_ofPred_eq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- **Forward shifted-block maximal sub-Gaussian inequality (two-sided)** over
`Finset.Ico n (n + k)`. -/
theorem iIndepFun.measureReal_sup_abs_sum_Ico_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (n M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ |∑ s ∈ Finset.Ico n (n + k), Y s ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  refine ((hY_indep.precomp (add_right_injective n)).measureReal_sup_abs_sum_range_ge_le
    (fun j ↦ hY_meas (n + j)) (fun j ↦ hY_subG (n + j)) M hx).trans_eq' (congrArg P.real ?_)
  ext ω; simp only [mem_ofPred_eq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private def revPrefixEquiv (n : ℕ) : ℕ ≃ ℕ where
  toFun j := if j < n then n - 1 - j else j
  invFun j := if j < n then n - 1 - j else j
  left_inv j := by dsimp only; split_ifs with hj1 hj2 <;> omega
  right_inv j := by dsimp only; split_ifs with hj1 hj2 <;> omega

private lemma sum_range_revPrefixEquiv (f : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, f (revPrefixEquiv n j) = ∑ s ∈ Finset.Ico (n - k) n, f s := by
  rw [show ∑ j ∈ Finset.range k, f (revPrefixEquiv n j) = ∑ j ∈ Finset.range k, f (n - 1 - j)
    from Finset.sum_congr rfl fun j hj ↦ by
      simp [revPrefixEquiv, (Finset.mem_range.mp hj).trans_le hk]]
  refine Finset.sum_nbij' (fun j ↦ n - 1 - j) (fun s ↦ n - 1 - s)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega,
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hs; omega))
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
    (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega) fun _ _ ↦ rfl

/-- **Backward shifted-block maximal sub-Gaussian inequality (upper tail)** over
`Finset.Ico (n - k) n` for `M ≤ n`. -/
theorem iIndepFun.measureReal_sup_sum_Ico_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (n M : ℕ) (hM : M ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ ∑ s ∈ Finset.Ico (n - k) n, Y s ω} ≤
      Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  refine ((hY_indep.precomp (revPrefixEquiv n).injective).measureReal_sup_sum_range_ge_le
    (fun j ↦ hY_meas (revPrefixEquiv n j)) (fun j ↦ hY_subG (revPrefixEquiv n j))
    M hx).trans_eq' (congrArg P.real ?_)
  ext ω; simp only [mem_ofPred_eq]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by
    rw [sum_range_revPrefixEquiv (fun s ↦ Y s ω) ((Finset.mem_Icc.mp hk).2.trans hM)]

/-- **Backward shifted-block maximal sub-Gaussian inequality (two-sided)** over
`Finset.Ico (n - k) n` for `M ≤ n`. -/
theorem iIndepFun.measureReal_sup_abs_sum_Ico_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    (n M : ℕ) (hM : M ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 M, x ≤ |∑ s ∈ Finset.Ico (n - k) n, Y s ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (M : ℝ) * (c : ℝ))) := by
  refine ((hY_indep.precomp (revPrefixEquiv n).injective).measureReal_sup_abs_sum_range_ge_le
    (fun j ↦ hY_meas (revPrefixEquiv n j)) (fun j ↦ hY_subG (revPrefixEquiv n j))
    M hx).trans_eq' (congrArg P.real ?_)
  ext ω; simp only [mem_ofPred_eq]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by
    rw [sum_range_revPrefixEquiv (fun s ↦ Y s ω) ((Finset.mem_Icc.mp hk).2.trans hM)]

end MaximalSubgaussian

/-! ### 2. Local Sample-Mean Fluctuation Modulus -/

section LocalSampleMeanModulus

/-- The local sample-mean fluctuation modulus around index `n` with minimum fraction `α` and
window radius `H`, evaluating to `0` when the index set is empty. -/
noncomputable def localSampleMeanModulus {Ω : Type*} (Y : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ)
    (H : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun k : ℕ ↦
      |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
        (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|) ''
    {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ max 1 (min H (2 * n))})

/-- Definitional unfolding of `ProbabilityTheory.localSampleMeanModulus`. -/
theorem localSampleMeanModulus_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ)
    (H : ℝ) (ω : Ω) :
    localSampleMeanModulus Y α n H ω =
      sSup ((fun k : ℕ ↦
          |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
            (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|) ''
        {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ max 1 (min H (2 * n))}) :=
  rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.localSampleMeanModulus`. -/
theorem localSampleMeanModulus_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ)
    (H : ℝ) (ω : Ω) :
    0 ≤ localSampleMeanModulus Y α n H ω :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

private lemma localSampleMeanModulus_eq_zero_of_forall {Ω : Type*} (Y : ℕ → Ω → ℝ) (α : ℝ)
    (n : ℕ) (H : ℝ) (ω : Ω) (hY : ∀ s, Y s ω = 0) :
    localSampleMeanModulus Y α n H ω = 0 := by
  have hsub : ((fun k : ℕ ↦ |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
      (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|) ''
      {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ max 1 (min H (2 * n))}) ⊆ {0} := by
    rintro y ⟨k, _, rfl⟩; simp [hY]
  exact le_antisymm
    (Real.sSup_le (fun y hy ↦ (Set.mem_singleton_iff.mp (hsub hy)).le) le_rfl)
    (localSampleMeanModulus_nonneg Y α n H ω)

/-- For the identically zero sequence, `localSampleMeanModulus` vanishes everywhere. -/
@[simp]
theorem localSampleMeanModulus_zero {Ω : Type*} (α : ℝ) (n : ℕ) (H : ℝ) (ω : Ω) :
    localSampleMeanModulus (0 : ℕ → Ω → ℝ) α n H ω = 0 :=
  localSampleMeanModulus_eq_zero_of_forall 0 α n H ω fun _ ↦ rfl

private lemma finite_localModulusIndexSet (α : ℝ) (n : ℕ) (H : ℝ) :
    {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ max 1 (min H (2 * n))}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) + max 1 (min H (2 * n)))
  refine (Finset.range (N + 1)).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  have hk_le : (k : ℝ) - n ≤ max 1 (min H (2 * n)) := (le_abs_self _).trans hk.2
  exact Nat.cast_lt.mp (by push_cast; linarith : (k : ℝ) < (N + 1 : ℕ))

/-- Measurability of `ProbabilityTheory.localSampleMeanModulus`. -/
theorem measurable_localSampleMeanModulus {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ s, Measurable (Y s)) (α : ℝ) (n : ℕ) (H : ℝ) :
    Measurable (localSampleMeanModulus Y α n H) := by
  let hfin := finite_localModulusIndexSet α n H
  let K : Finset ℕ := hfin.toFinset
  let g : ℕ → Ω → ℝ := fun k ω ↦
    |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) - (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|
  by_cases hK : K.Nonempty
  · have h_eq : localSampleMeanModulus Y α n H = K.sup' hK g := by
      ext ω; rw [localSampleMeanModulus_def, Finset.sup'_apply, ← hfin.coe_toFinset]
      refine le_antisymm
        (Real.sSup_le (fun y ⟨k, hk, hy⟩ ↦ hy ▸ Finset.le_sup' (fun j ↦ g j ω) hk)
          (le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ g j ω) hK.choose_spec))) ?_
      obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' hK (fun j ↦ g j ω)
      rw [hsup]; exact le_csSup (K.finite_toSet.image fun j ↦ g j ω).bddAbove ⟨k₀, hk₀, rfl⟩
    rw [h_eq]
    refine Finset.measurable_sup' hK fun k _ ↦ continuous_abs.measurable.comp ?_
    exact (Finset.measurable_sum _ fun s _ ↦ hY_meas s).const_mul _ |>.sub
      ((Finset.measurable_sum _ fun s _ ↦ hY_meas s).const_mul _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    have hK_set : (hfin.toFinset : Set ℕ) = ∅ := by simpa [K] using hK
    rw [show localSampleMeanModulus Y α n H = fun _ ↦ 0 from funext fun ω ↦ by
      rw [localSampleMeanModulus_def, ← hfin.coe_toFinset, hK_set]; simp]
    exact measurable_const

/-- Pointwise dominance of any admissible local sample-mean difference by
`ProbabilityTheory.localSampleMeanModulus`. -/
theorem abs_sampleMean_sub_le_localSampleMeanModulus {Ω : Type*}
    (Y : ℕ → Ω → ℝ) {α : ℝ} {n k : ℕ} {H : ℝ}
    (hk_low : α * n ≤ k) (hk_win : |(k : ℝ) - n| ≤ max 1 (min H (2 * n))) (ω : Ω) :
    |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
        (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)| ≤
      localSampleMeanModulus Y α n H ω :=
  le_csSup ((finite_localModulusIndexSet α n H).image _).bddAbove ⟨k, ⟨hk_low, hk_win⟩, rfl⟩

private lemma exp_localModulus_block_le {α n x M c H : ℝ}
    (hM_pos : 0 < M) (hM_max : M ≤ max 1 H) (hc_pos : 0 < c) :
    2 * Real.exp (-(α * n * x / 2) ^ 2 / (2 * M * c)) ≤
      2 * Real.exp (-(α ^ 2 / 16) * n ^ 2 * x ^ 2 / (c * max 1 H)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [show -(α ^ 2 / 16) * n ^ 2 * x ^ 2 / (c * max 1 H) =
      -((α ^ 2 / 16) * n ^ 2 * x ^ 2 / (c * max 1 H)) by ring, neg_div, neg_le_neg_iff]
  calc (α * n * x / 2) ^ 2 / (2 * M * c) = (α ^ 2 * n ^ 2 * x ^ 2) / (8 * M * c) := by ring
    _ ≥ (α ^ 2 * n ^ 2 * x ^ 2) / (16 * c * max 1 H) := by
        have : 8 * M * c ≤ 16 * c * max 1 H := by nlinarith
        gcongr
    _ = (α ^ 2 / 16) * n ^ 2 * x ^ 2 / (c * max 1 H) := by ring

/-- **Exponential tail bound for `localSampleMeanModulus`**. -/
theorem iIndepFun.measureReal_localSampleMeanModulus_ge_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (_hH : 0 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ localSampleMeanModulus Y α n H ω} ≤
      6 * Real.exp (-(α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]; exact measureReal_le_one.trans (by norm_num)
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
  · rw [← hc0, zero_mul, div_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Hn : ℝ := max 1 (min H (2 * (n : ℝ)))
  have hHn_pos : 0 < Hn := zero_lt_one.trans_le (le_max_left 1 _)
  have hHn_le_max : Hn ≤ max 1 H := max_le_max_left 1 (min_le_left H _)
  have hHn_le_two_n : Hn ≤ 2 * (n : ℝ) :=
    max_le (by linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn]) (min_le_right _ _)
  let M₁ : ℕ := Nat.floor Hn
  have hM₁_pos : 1 ≤ M₁ := Nat.le_floor (by exact_mod_cast le_max_left (1 : ℝ) _)
  have hM₁_le : (M₁ : ℝ) ≤ Hn := Nat.floor_le hHn_pos.le
  let M₂ : ℕ := min n M₁
  have hM₂_pos : 1 ≤ M₂ := le_min hn hM₁_pos
  let u : ℝ := α * (n : ℝ) * x / 2
  have hu_pos : 0 < u := by positivity
  let v : ℝ := α * (n : ℝ) ^ 2 * x / (2 * Hn)
  let E₁ : Set Ω := {ω | ∃ m ∈ Finset.Icc 1 M₁, u ≤ |∑ s ∈ Finset.Ico n (n + m), Y s ω|}
  let E₂ : Set Ω := {ω | ∃ m ∈ Finset.Icc 1 M₂, u ≤ |∑ s ∈ Finset.Ico (n - m) n, Y s ω|}
  let E₃ : Set Ω := {ω | v ≤ |∑ s ∈ Finset.range n, Y s ω|}
  have hsub : {ω | x ≤ localSampleMeanModulus Y α n H ω} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω hω; rw [mem_ofPred_eq, localSampleMeanModulus_def] at hω
    let f : ℕ → ℝ := fun k ↦
      |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) - (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|
    have himg := (finite_localModulusIndexSet α n H).image f
    obtain ⟨k, hk, hy_eq⟩ :
        ∃ k ∈ {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ Hn},
          f k = sSup (f '' {k : ℕ | α * n ≤ k ∧ |(k : ℝ) - n| ≤ Hn}) :=
      himg.isClosed.csSup_mem ⟨f n, n, ⟨mul_le_of_le_one_left hn_pos.le hα1,
        by simp⟩, rfl⟩ himg.bddAbove
    rw [← hy_eq] at hω; dsimp only [f] at hω
    have hk_low : α * (n : ℝ) ≤ (k : ℝ) := hk.1
    have hk_win : |(k : ℝ) - (n : ℝ)| ≤ Hn := hk.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := (mul_pos hα0 hn_pos).trans_le hk_low
    set Sk : ℝ := ∑ s ∈ Finset.range k, Y s ω
    set Sn : ℝ := ∑ s ∈ Finset.range n, Y s ω
    have htri : x ≤ |(k : ℝ)⁻¹ * (Sk - Sn)| +
        |((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ)) * Sn| :=
      hω.trans (by rw [show (k : ℝ)⁻¹ * Sk - (n : ℝ)⁻¹ * Sn =
        (k : ℝ)⁻¹ * (Sk - Sn) + ((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ)) * Sn by
        field_simp; ring]; exact abs_add_le _ _)
    rcases le_or_gt (x / 2) |(k : ℝ)⁻¹ * (Sk - Sn)| with hterm1 | hterm1
    · have hu_le : u ≤ |Sk - Sn| := by
        rw [abs_mul, abs_inv, abs_of_pos hk_pos] at hterm1
        calc u = (α * (n : ℝ)) * (x / 2) := by dsimp [u]; ring
          _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * |Sk - Sn|) :=
              mul_le_mul hk_low hterm1 (by positivity) hk_pos.le
          _ = |Sk - Sn| := by field_simp
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · refine Or.inl (Or.inr ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, le_min (by omega)
          (Nat.le_floor (by rw [Nat.cast_sub hkn.le]; linarith [neg_le_abs ((k : ℝ) - (n : ℝ))]))⟩,
          ?_⟩)
        rw [show ∑ s ∈ Finset.Ico (n - (n - k)) n, Y s ω = Sn - Sk by
          rw [Nat.sub_sub_self hkn.le, Finset.sum_Ico_eq_sub _ hkn.le], abs_sub_comm]; exact hu_le
      · rw [sub_self, abs_zero] at hu_le; linarith
      · refine Or.inl (Or.inl ⟨k - n, Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor
          (by rw [Nat.cast_sub hnk.le]; linarith [le_abs_self ((k : ℝ) - (n : ℝ))])⟩, ?_⟩)
        rw [show ∑ s ∈ Finset.Ico n (n + (k - n)), Y s ω = Sk - Sn by
          rw [Nat.add_sub_cancel' hnk.le, Finset.sum_Ico_eq_sub _ hnk.le]]; exact hu_le
    · refine Or.inr ?_
      have hterm2 : x / 2 ≤ |((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ)) * Sn| := by linarith
      rw [abs_mul, abs_div, abs_sub_comm (n : ℝ) (k : ℝ),
        abs_of_pos (mul_pos hk_pos hn_pos)] at hterm2
      have hkn_low : α * (n : ℝ) ^ 2 ≤ (k : ℝ) * (n : ℝ) := by nlinarith [hk_low, hn_pos.le]
      have hmul : x / 2 ≤ (Hn / (α * (n : ℝ) ^ 2)) * |Sn| := hterm2.trans
        (mul_le_mul_of_nonneg_right (div_le_div₀ hHn_pos.le hk_win (by positivity) hkn_low)
          (abs_nonneg Sn))
      change v ≤ |Sn|; dsimp only [v]; rw [div_le_iff₀ (by positivity)]
      calc α * (n : ℝ) ^ 2 * x = (α * (n : ℝ) ^ 2 * 2) * (x / 2) := by ring
        _ ≤ (α * (n : ℝ) ^ 2 * 2) * ((Hn / (α * (n : ℝ) ^ 2)) * |Sn|) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = |Sn| * (2 * Hn) := by field_simp
  have hE₁ := (hY_indep.measureReal_sup_abs_sum_Ico_ge_le hY_meas hY_subG n M₁ hu_pos.le).trans
    (exp_localModulus_block_le (Nat.cast_pos.mpr hM₁_pos) (hM₁_le.trans hHn_le_max) hc_pos)
  have hE₂ := (hY_indep.measureReal_sup_abs_sum_Ico_sub_ge_le hY_meas hY_subG n M₂
    (min_le_left n M₁) hu_pos.le).trans (exp_localModulus_block_le (Nat.cast_pos.mpr hM₂_pos)
      ((Nat.cast_le.mpr (min_le_right n M₁)).trans (hM₁_le.trans hHn_le_max)) hc_pos)
  have hE₃ : P.real E₃ ≤
      2 * Real.exp (-(α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H)) := by
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.range n)
      (fun s _ ↦ hY_subG s)
    have hsum_c : ((∑ _s ∈ Finset.range n, c : ℝ≥0) : ℝ) = (n : ℝ) * (c : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : P.real E₃ ≤ 2 * Real.exp (-v ^ 2 / (2 * ((n : ℝ) * (c : ℝ)))) := by
      calc P.real E₃
          ≤ P.real {ω | v ≤ ∑ s ∈ Finset.range n, Y s ω} +
              P.real {ω | v ≤ -(∑ s ∈ Finset.range n, Y s ω)} := TauCeti.measureReal_le_abs_le_add
        _ ≤ Real.exp (-v ^ 2 / (2 * ((∑ _s ∈ Finset.range n, c : ℝ≥0) : ℝ))) +
              Real.exp (-v ^ 2 / (2 * ((∑ _s ∈ Finset.range n, c : ℝ≥0) : ℝ))) :=
            add_le_add (hsum.measure_ge_le (by positivity)) (hsum.neg.measure_ge_le (by positivity))
        _ = 2 * Real.exp (-v ^ 2 / (2 * ((n : ℝ) * (c : ℝ)))) := by rw [hsum_c]; ring
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [show -(α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H) =
        -((α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H)) by ring,
      neg_div, neg_le_neg_iff]
    have hHn_sq : Hn ^ 2 ≤ 2 * (n : ℝ) * max 1 H :=
      (sq Hn).symm ▸ mul_le_mul hHn_le_two_n hHn_le_max hHn_pos.le (by positivity)
    rw [show v ^ 2 / (2 * ((n : ℝ) * (c : ℝ))) =
        (α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * (Hn ^ 2 / (2 * (n : ℝ)))) by
      dsimp only [v]; field_simp; ring]
    have hdiv_le : Hn ^ 2 / (2 * (n : ℝ)) ≤ max 1 H :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hdiv_pos : 0 < Hn ^ 2 / (2 * (n : ℝ)) := by positivity
    gcongr
  calc P.real {ω | x ≤ localSampleMeanModulus Y α n H ω}
      ≤ P.real (E₁ ∪ E₂ ∪ E₃) := measureReal_mono hsub
    _ ≤ P.real E₁ + P.real E₂ + P.real E₃ :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ 6 * Real.exp (-(α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H)) := by linarith

/-- Pointwise dominance of the restricted sample-mean fluctuation modulus over
`α * n ≤ k ≤ (1 - α) * n` and `|k - n| ≤ max 1 (min H (2 * n))`. -/
theorem localSampleMeanModulus_restricted_le {Ω : Type*} (Y : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ)
    (H : ℝ) (ω : Ω) :
    sSup ((fun k : ℕ ↦
        |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
          (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|) ''
      {k : ℕ | α * n ≤ k ∧ (k : ℝ) ≤ (1 - α) * n ∧
        |(k : ℝ) - n| ≤ max 1 (min H (2 * n))}) ≤
      localSampleMeanModulus Y α n H ω := by
  let f : ℕ → ℝ := fun k ↦
    |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) - (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|
  let I_res : Set ℕ :=
    {k : ℕ | α * n ≤ k ∧ (k : ℝ) ≤ (1 - α) * n ∧ |(k : ℝ) - n| ≤ max 1 (min H (2 * n))}
  by_cases hne : (f '' I_res).Nonempty
  · exact csSup_le_csSup ((finite_localModulusIndexSet α n H).image f).bddAbove hne
      (Set.image_mono fun k hk ↦ ⟨hk.1, hk.2.2⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup (f '' I_res) ≤ localSampleMeanModulus Y α n H ω
    rw [hne, Real.sSup_empty]; exact localSampleMeanModulus_nonneg Y α n H ω

/-- **Restricted local sample-mean fluctuation modulus tail bound** over
`α * n ≤ k ≤ (1 - α) * n` and `|k - n| ≤ max 1 (min H (2 * n))`. -/
theorem iIndepFun.measureReal_localSampleMeanModulus_restricted_ge_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ sSup ((fun k : ℕ ↦
        |(k : ℝ)⁻¹ * (∑ s ∈ Finset.range k, Y s ω) -
          (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, Y s ω)|) ''
      {k : ℕ | α * n ≤ k ∧ (k : ℝ) ≤ (1 - α) * n ∧
        |(k : ℝ) - n| ≤ max 1 (min H (2 * n))})} ≤
      6 * Real.exp (-(α ^ 2 / 16) * (n : ℝ) ^ 2 * x ^ 2 / ((c : ℝ) * max 1 H)) :=
  (measureReal_mono fun _ hω ↦ le_trans hω (localSampleMeanModulus_restricted_le Y α n H _)).trans
    (hY_indep.measureReal_localSampleMeanModulus_ge_le hY_meas hY_subG hα0 hα1 hn hH hx)

/-- **Sub-Weibull tail bridge for `localSampleMeanModulus`**. -/
theorem iIndepFun.hasSubWeibullTail_localSampleMeanModulus {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hc : 0 < c) (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) :
    HasSubWeibullTail (localSampleMeanModulus Y α n H) P 6
      (4 * Real.sqrt ((c : ℝ) * max 1 H) / (α * (n : ℝ))) 2 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmax_pos : 0 < max (1 : ℝ) H := zero_lt_one.trans_le (le_max_left 1 H)
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨by norm_num, by positivity, by norm_num, fun t ht ↦ ?_⟩
  rw [show {ω | t ≤ |localSampleMeanModulus Y α n H ω|} =
      {ω | t ≤ localSampleMeanModulus Y α n H ω} from Set.ext fun ω ↦ by
    simp only [mem_ofPred_eq, abs_of_nonneg (localSampleMeanModulus_nonneg _ _ _ _ _)]]
  refine (hY_indep.measureReal_localSampleMeanModulus_ge_le
    hY_meas hY_subG hα0 hα1 hn hH ht).trans_eq ?_
  congr 2
  have hsq : Real.sqrt ((c : ℝ) * max 1 H) ^ 2 = (c : ℝ) * max 1 H :=
    Real.sq_sqrt (mul_nonneg hc_pos.le hmax_pos.le)
  rw [Real.rpow_two, div_pow, div_pow, mul_pow, hsq]; field_simp; ring

private lemma gamma_add_one_le_two_mul_rpow_aux :
    ∀ k : ℕ, ∀ u : ℝ, 1 / 2 ≤ u → u ≤ (k : ℝ) + 1 → Real.Gamma (u + 1) ≤ (2 * u) ^ u
  | 0, u, hu_low, hu_high => by
      simp only [Nat.cast_zero, zero_add] at hu_high
      exact (gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩).trans
        (Real.one_le_rpow (by linarith) (by linarith))
  | 1, u, hu_low, hu_high => by
      simp only [Nat.cast_one, one_add_one_eq_two] at hu_high
      rcases le_or_gt u 1 with hu1 | hu1
      · exact (gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩).trans
          (Real.one_le_rpow (by linarith) (by linarith))
      · have h1 := Real.Gamma_strictMonoOn_Ici.monotoneOn
          (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; norm_num)
          (by linarith : u + 1 ≤ 3)
        have h3 : Real.Gamma 3 = 2 := by
          rw [show (3 : ℝ) = ((2 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        exact (h1.trans_eq h3).trans ((Real.rpow_one 2).symm.trans_le
          ((Real.rpow_le_rpow zero_le_two (by linarith) zero_le_one).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hu1.le)))
  | k + 2, u, hu_low, hu_high => by
      rcases le_or_gt u 2 with hu2 | hu2
      · exact gamma_add_one_le_two_mul_rpow_aux 1 u hu_low
          (by exact_mod_cast hu2 : u ≤ ((1 : ℕ) : ℝ) + 1)
      · have ih := gamma_add_one_le_two_mul_rpow_aux (k + 1) (u - 1) (by linarith)
          (by push_cast at hu_high ⊢; linarith)
        rw [show (u - 1) + 1 = u by ring] at ih
        rw [Real.Gamma_add_one (by linarith : u ≠ 0)]
        have hpow1 : (2 * (u - 1)) ^ (u - 1) ≤ (2 * u) ^ (u - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hpow2 : u * (2 * u) ^ (u - 1) ≤ (2 * u) * (2 * u) ^ (u - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
        have hpow3 : (2 * u) * (2 * u) ^ (u - 1) = (2 * u) ^ u := by
          rw [mul_comm, ← Real.rpow_add_one (by linarith : 2 * u ≠ 0), sub_add_cancel]
        exact (mul_le_mul_of_nonneg_left (ih.trans hpow1) (by linarith)).trans
          (hpow2.trans_eq hpow3)

private lemma integrable_and_integral_localSampleMeanModulus_rpow_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ localSampleMeanModulus Y α n H ω ^ r) P ∧
      ∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P ≤
        6 * (4 * Real.sqrt ((c : ℝ) * max 1 H) / (α * (n : ℝ))) ^ r *
          Real.Gamma (r / 2 + 1) := by
  have hmeas : AEMeasurable (localSampleMeanModulus Y α n H) P :=
    (measurable_localSampleMeanModulus hY_meas α n H).aemeasurable
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
  · have hc_eq : c = 0 := Subtype.ext hc0.symm
    subst hc_eq
    have hae : (fun ω ↦ localSampleMeanModulus Y α n H ω ^ r) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_all_iff.mpr fun s ↦ (hY_subG s).ae_eq_zero_of_hasSubgaussianMGF_zero]
        with ω hω
      rw [localSampleMeanModulus_eq_zero_of_forall Y α n H ω hω, Real.zero_rpow hr.ne']
    refine ⟨(integrable_zero Ω ℝ P).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_zero]; simp [Real.zero_rpow hr.ne']
  · have hsw :=
      hY_indep.hasSubWeibullTail_localSampleMeanModulus hY_meas hc_pos hY_subG hα0 hα1 hn hH
    have habs : (fun ω ↦ |localSampleMeanModulus Y α n H ω| ^ r) =
        fun ω ↦ localSampleMeanModulus Y α n H ω ^ r :=
      funext fun ω ↦ by rw [abs_of_nonneg (localSampleMeanModulus_nonneg Y α n H ω)]
    exact ⟨habs ▸ hsw.integrable_abs_rpow hmeas hr, habs ▸ hsw.integral_abs_rpow_le hmeas hr⟩

/-- Integrability of `localSampleMeanModulus Y α n H ^ r` for every `0 < r`. -/
theorem iIndepFun.integrable_localSampleMeanModulus_rpow {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ localSampleMeanModulus Y α n H ω ^ r) P :=
  (integrable_and_integral_localSampleMeanModulus_rpow_le
    hY_indep hY_meas hY_subG hα0 hα1 hn hH hr).1

/-- Raw Gamma $L^r$ moment bound (`0 < r`) for `localSampleMeanModulus`. -/
theorem iIndepFun.integral_localSampleMeanModulus_rpow_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) {r : ℝ} (hr : 0 < r) :
    ∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P ≤
      6 * (4 * Real.sqrt ((c : ℝ) * max 1 H) / (α * (n : ℝ))) ^ r *
        Real.Gamma (r / 2 + 1) :=
  (integrable_and_integral_localSampleMeanModulus_rpow_le
    hY_indep hY_meas hY_subG hα0 hα1 hn hH hr).2

/-- **$L^r$ ($1 \le r$) moment bound for `localSampleMeanModulus`**. -/
theorem iIndepFun.rpow_integral_localSampleMeanModulus_rpow_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ s, Measurable (Y s))
    {c : ℝ≥0} (hY_subG : ∀ s, HasSubgaussianMGF (Y s) c P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ} (hH : 0 ≤ H) {r : ℝ} (hr : 1 ≤ r) :
    (∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P) ^ (1 / r) ≤
      24 * Real.sqrt (r * (c : ℝ) * max 1 H) / (α * (n : ℝ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmax_nonneg : 0 ≤ max (1 : ℝ) H := zero_le_one.trans (le_max_left 1 H)
  let K : ℝ := 4 * Real.sqrt ((c : ℝ) * max 1 H) / (α * (n : ℝ))
  have hK_nonneg : 0 ≤ K := by positivity
  have hgam : Real.Gamma (r / 2 + 1) ≤ r ^ (r / 2) := by
    simpa [show 2 * (r / 2) = r by ring] using gamma_add_one_le_two_mul_rpow_aux
      (Nat.ceil (r / 2)) (r / 2) (by linarith) (by linarith [Nat.le_ceil (r / 2)])
  have hint_nonneg : 0 ≤ ∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (localSampleMeanModulus_nonneg Y α n H ω) r
  have hle_pow : ∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P ≤ (6 * Real.sqrt r * K) ^ r := by
    calc ∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P
        ≤ 6 * K ^ r * Real.Gamma (r / 2 + 1) :=
          hY_indep.integral_localSampleMeanModulus_rpow_le hY_meas hY_subG hα0 hα1 hn hH hr_pos
      _ ≤ 6 ^ r * K ^ r * r ^ (r / 2) := mul_le_mul (mul_le_mul_of_nonneg_right
          ((Real.rpow_one 6).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr))
          (Real.rpow_nonneg hK_nonneg r)) hgam
          (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      _ = (6 * Real.sqrt r * K) ^ r := by
          rw [Real.mul_rpow (by positivity) hK_nonneg, Real.mul_rpow (by norm_num)
            (Real.sqrt_nonneg r), Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le,
            show (1 / 2 : ℝ) * r = r / 2 by ring]; ring
  calc (∫ ω, localSampleMeanModulus Y α n H ω ^ r ∂P) ^ (1 / r)
      ≤ ((6 * Real.sqrt r * K) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hint_nonneg hle_pow (one_div_nonneg.mpr hr_pos.le)
    _ = 6 * Real.sqrt r * K := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    _ = 24 * Real.sqrt (r * (c : ℝ) * max 1 H) / (α * (n : ℝ)) := by
        dsimp only [K]; rw [mul_assoc r (c : ℝ) (max 1 H), Real.sqrt_mul hr_pos.le]; ring

end LocalSampleMeanModulus

/-! ### 3. Layer-Cake Tail-to-$L^p$ Moment Transfer Lemmas -/

section LayerCakeTransfers

private lemma lintegral_mul_exp_neg_sq_mul_rpow {A b p : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hp : 0 < p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (A * Real.exp (-b * t ^ 2)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1)) := by
  have hI_eq : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)) =
      b ^ (-(p - 1 + 1) / 2) * (1 / 2) * Real.Gamma ((p - 1 + 1) / 2) :=
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)))
      (Ioi (0 : ℝ)) volume := by
    by_contra hnot
    have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)) := by
      rw [hI_eq]; have := Real.Gamma_pos_of_pos (by linarith : 0 < (p - 1 + 1) / 2); positivity
    rw [integral_undef hnot] at hI_pos; exact lt_irrefl 0 hI_pos
  have hlin : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (A * Real.exp (-b * t ^ 2)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (A * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ))) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul A)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg hA (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _)), Real.rpow_two]; congr 1; ring
  rw [hlin, ← ENNReal.ofReal_mul hp.le, hI_eq, show p - 1 + 1 = p by ring,
    show p * (A * (b ^ (-p / 2) * (1 / 2) * Real.Gamma (p / 2))) =
      A * b ^ (-p / 2) * ((p / 2) * Real.Gamma (p / 2)) by ring,
    ← Real.Gamma_add_one (half_pos hp).ne',
    show b ^ (-p / 2) = (1 / Real.sqrt b) ^ p by
      rw [one_div, Real.inv_rpow (Real.sqrt_nonneg b), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]; congr 1; ring]

private lemma lintegral_Ioc_mul_rpow {B M p : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hp : 0 < p) :
    ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (B * t ^ (p - 1)) =
      ENNReal.ofReal (B * M ^ p) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · simp [Real.zero_rpow hp.ne']
  · have hint : IntegrableOn (fun t : ℝ ↦ B * t ^ (p - 1)) (Ioc 0 M) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hM_pos).mpr
        (by linarith : (-1 : ℝ) < p - 1) |>.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul B
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht ↦ mul_nonneg hB (Real.rpow_nonneg (mem_Ioc.mp ht).1.le _)),
      ← intervalIntegral.integral_of_le hM_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
      Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero,
      show p - 1 + 1 = p by ring, ← ENNReal.ofReal_mul hp.le]
    congr 1; field_simp

private lemma integrable_and_integral_rpow_le_of_subgaussian_add_tail {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {A b p R : ℝ} (hA : 0 < A) (hb : 0 < b) (hp : 0 < p) (hR : 0 ≤ R) (g : ℝ → ℝ)
    (htail : ∀ t : ℝ, 0 < t →
      P {ω | t ≤ W ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (A * Real.exp (-b * t ^ 2)) * ENNReal.ofReal (t ^ (p - 1)) +
          ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)))
    (hg_int : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal R) :
    Integrable (fun ω ↦ W ω ^ p) P ∧
      ∫ ω, W ω ^ p ∂P ≤ A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + R := by
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (W ω ^ p) ∂P ≤
      ENNReal.ofReal (A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + R) := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul P hW_nonneg hW_meas hp]
    calc ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ W ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal (A * Real.exp (-b * t ^ 2)) * ENNReal.ofReal (t ^ (p - 1)) +
              ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
            (ae_of_all _ fun t ht ↦ htail t ht)) zero_le
      _ = ENNReal.ofReal p * (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (A * Real.exp (-b * t ^ 2)) * ENNReal.ofReal (t ^ (p - 1))) +
            ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) := by
          rw [lintegral_add_left (by fun_prop), mul_add]
      _ = ENNReal.ofReal (A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + R) := by
          rw [lintegral_mul_exp_neg_sq_mul_rpow hA.le hb hp, hg_int,
            ← ENNReal.ofReal_add (by positivity) hR]
  have hint : Integrable (fun ω ↦ W ω ^ p) P := ⟨(hW_meas.pow_const p).aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr_ae (hW_nonneg.mono fun ω hω ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hω p))]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hW_nonneg.mono fun ω hω ↦ Real.rpow_nonneg hω p)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le

private lemma integrable_and_integral_rpow_le_of_subgaussian_add_const {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {M : ℝ} (hM : 0 ≤ M) (hW_le : ∀ᵐ ω ∂P, W ω ≤ M)
    {A b B p : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B) (hp : 0 < p)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ W ω} ≤ A * Real.exp (-b * t ^ 2) + B) :
    Integrable (fun ω ↦ W ω ^ p) P ∧
      ∫ ω, W ω ^ p ∂P ≤ A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + B * M ^ p := by
  have hnull_gt : ∀ t : ℝ, M < t → P {ω | t ≤ W ω} = 0 := fun t htM ↦
    measure_mono_null (fun ω (hω : t ≤ W ω) ↦ not_not.mpr (htM.trans_le hω))
      (ae_iff.mp (hW_le.mono fun _ h ↦ not_lt.mpr h))
  let g : ℝ → ℝ := (Ioc 0 M).indicator fun _ ↦ B
  refine integrable_and_integral_rpow_le_of_subgaussian_add_tail hW_meas hW_nonneg hA hb hp
    (mul_nonneg hB (Real.rpow_nonneg hM p)) g (fun t ht_pos ↦ ?_) ?_
  · rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ zero_le
    by_cases htM : t ≤ M
    · have hg_eq : g t = B := Set.indicator_of_mem (⟨ht_pos, htM⟩ : t ∈ Ioc 0 M) _
      rw [hg_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← ENNReal.ofReal_add (mul_nonneg hA.le (Real.exp_nonneg _)) hB]
      exact ENNReal.ofReal_le_ofReal (htail t ht_pos.le)
    · push Not at htM
      simp only [g, Set.indicator_of_notMem (fun (h : t ∈ Ioc 0 M) ↦ not_le_of_gt htM h.2),
        ENNReal.ofReal_zero, add_zero, hnull_gt t htM]; exact zero_le
  · simp_rw [show ∀ t : ℝ, ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) =
        (Ioc 0 M).indicator (fun t ↦ ENNReal.ofReal (B * t ^ (p - 1))) t from
      fun t ↦ by by_cases h : t ∈ Ioc 0 M <;> simp [g, h, ← ENNReal.ofReal_mul hB]]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, lintegral_Ioc_mul_rpow hB hM hp]

/-- Integrability of `W ^ p` under a sub-Gaussian plus constant tail bound. -/
theorem integrable_rpow_of_subgaussian_add_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {M : ℝ} (hM : 0 ≤ M) (hW_le : ∀ᵐ ω ∂P, W ω ≤ M)
    {A b B p : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B) (hp : 0 < p)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ W ω} ≤ A * Real.exp (-b * t ^ 2) + B) :
    Integrable (fun ω ↦ W ω ^ p) P :=
  (integrable_and_integral_rpow_le_of_subgaussian_add_const
    hW_meas hW_nonneg hM hW_le hA hb hB hp htail).1

/-- **Layer-cake $L^p$ moment bound for bounded variables with sub-Gaussian plus constant
tails**. -/
theorem integral_rpow_le_of_subgaussian_add_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {M : ℝ} (hM : 0 ≤ M) (hW_le : ∀ᵐ ω ∂P, W ω ≤ M)
    {A b B p : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B) (hp : 0 < p)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ W ω} ≤ A * Real.exp (-b * t ^ 2) + B) :
    ∫ ω, W ω ^ p ∂P ≤ A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + B * M ^ p :=
  (integrable_and_integral_rpow_le_of_subgaussian_add_const
    hW_meas hW_nonneg hM hW_le hA hb hB hp htail).2

private lemma integrable_and_integral_rpow_le_of_subgaussian_add_rpow {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {A b B β p L : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B)
    (hβ : 0 < β) (hp : 0 < p) (hpβ : p < β) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ W ω} ≤
        A * Real.exp (-b * t ^ 2) + (if t < L then B else B * (L / t) ^ β)) :
    Integrable (fun ω ↦ W ω ^ p) P ∧
      ∫ ω, W ω ^ p ∂P ≤
        A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + B * L ^ p * (β / (β - p)) := by
  let g : ℝ → ℝ := fun t ↦ if t < L then B else B * (L / t) ^ β
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; split_ifs
    · exact hB
    · exact mul_nonneg hB (Real.rpow_nonneg (div_nonneg hL.le (by linarith)) β)
  refine integrable_and_integral_rpow_le_of_subgaussian_add_tail hW_meas hW_nonneg hA hb hp
    (by have hsub_pos : 0 < β - p := sub_pos.mpr hpβ; positivity) g (fun t ht_pos ↦ ?_) ?_
  · rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_add (mul_nonneg hA.le (Real.exp_nonneg _)) (hg_nn t)]
    exact ENNReal.ofReal_le_ofReal (htail t ht_pos.le)
  · have hIoc : ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) L,
        ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (B * L ^ p) := by
      rw [show ∫⁻ t in Ioc (0 : ℝ) L, ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) =
          ∫⁻ t in Ioc (0 : ℝ) L, ENNReal.ofReal (B * t ^ (p - 1)) from
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
          · simp only [g, ht_lt, ↓reduceIte, ← ENNReal.ofReal_mul hB]
          · simp [g, div_self hL.ne', Real.one_rpow, ← ENNReal.ofReal_mul hB],
        lintegral_Ioc_mul_rpow hB hL.le hp]
    have hIoi : ENNReal.ofReal p * ∫⁻ t in Ioi L,
        ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (B * L ^ p * (p / (β - p))) := by
      have hint2 : IntegrableOn (fun t : ℝ ↦ (B * L ^ β) * t ^ (p - β - 1)) (Ioi L) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : p - β - 1 < -1) hL).const_mul _
      rw [show ∫⁻ t in Ioi L, ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ (p - 1)) =
          ∫⁻ t in Ioi L, ENNReal.ofReal ((B * L ^ β) * t ^ (p - β - 1)) from
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          have ht_gt : L < t := mem_Ioi.mp ht
          have ht_pos : 0 < t := hL.trans ht_gt
          simp only [g, not_lt.mpr ht_gt.le, ↓reduceIte]
          rw [← ENNReal.ofReal_mul
            (mul_nonneg hB (Real.rpow_nonneg (div_nonneg hL.le ht_pos.le) β))]
          congr 1
          rw [Real.div_rpow hL.le ht_pos.le β, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
            mul_assoc, mul_assoc, ← Real.rpow_add ht_pos, show -β + (p - 1) = p - β - 1 by ring]
          ring,
        ← ofReal_integral_eq_lintegral_ofReal hint2 ((ae_restrict_mem measurableSet_Ioi).mono
          fun t ht ↦ mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hL.le β))
            (Real.rpow_nonneg (hL.trans (mem_Ioi.mp ht)).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - β - 1 < -1) hL,
        ← ENNReal.ofReal_mul hp.le]
      congr 1
      have hL_pow : L ^ β * L ^ (p - β - 1 + 1) = L ^ p := by
        rw [← Real.rpow_add hL]; congr 1; ring
      calc p * ((B * L ^ β) * (-L ^ (p - β - 1 + 1) / (p - β - 1 + 1)))
          = p * (B * (L ^ β * L ^ (p - β - 1 + 1)) / (-(p - β - 1 + 1))) := by field_simp
        _ = p * (B * L ^ p / (β - p)) := by rw [hL_pow, show -(p - β - 1 + 1) = β - p by ring]
        _ = B * L ^ p * (p / (β - p)) := by ring
    rw [← Ioc_union_Ioi_eq_Ioi hL.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      mul_add, hIoc, hIoi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring

/-- Integrability of `W ^ p` under a sub-Gaussian plus power-law tail bound for `0 < p < β`. -/
theorem integrable_rpow_of_subgaussian_add_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {A b B β p L : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B)
    (hβ : 0 < β) (hp : 0 < p) (hpβ : p < β) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ W ω} ≤
        A * Real.exp (-b * t ^ 2) + (if t < L then B else B * (L / t) ^ β)) :
    Integrable (fun ω ↦ W ω ^ p) P :=
  (integrable_and_integral_rpow_le_of_subgaussian_add_rpow
    hW_meas hW_nonneg hA hb hB hβ hp hpβ hL htail).1

/-- **Layer-cake $L^p$ moment bound for variables with sub-Gaussian plus power-law tails**. -/
theorem integral_rpow_le_of_subgaussian_add_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    {A b B β p L : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B)
    (hβ : 0 < β) (hp : 0 < p) (hpβ : p < β) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ W ω} ≤
        A * Real.exp (-b * t ^ 2) + (if t < L then B else B * (L / t) ^ β)) :
    ∫ ω, W ω ^ p ∂P ≤
      A * (1 / Real.sqrt b) ^ p * Real.Gamma (p / 2 + 1) + B * L ^ p * (β / (β - p)) :=
  (integrable_and_integral_rpow_le_of_subgaussian_add_rpow
    hW_meas hW_nonneg hA hb hB hβ hp hpβ hL htail).2

end LayerCakeTransfers

/-! ### 4. Rademacher Non-Vacuity Witnesses -/

section Witnesses

private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 2⁻¹ := by
  cases b <;> rw [fairBoolMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (by simp), Measure.dirac_apply' _ (by simp)] <;> simp

private lemma hasSubgaussianMGF_rademacherBool :
    HasSubgaussianMGF rademacherBool 1 fairBoolMeasure := by
  rw [show (1 : ℝ≥0) = (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 by ext; norm_num]
  refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun b ↦ by cases b <;> simp) integral_rademacherBool

/-- **Symmetric Rademacher non-vacuity witness** on `ℕ → Bool` equipped with `fairBoolMeasure`
product measure. -/
theorem exists_nontrivial_localSampleMeanModulus_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ (∀ s, Measurable (Y s)) ∧ (∀ s, HasSubgaussianMGF (Y s) 1 P) ∧
      (∀ s ω, Y s ω ∈ ({-1, 1} : Set ℝ)) ∧
      0 < P.real {ω | 1 ≤ localSampleMeanModulus Y (1 / 2) 2 1 ω} ∧
      P.real {ω | 1 ≤ localSampleMeanModulus Y (1 / 2) 2 1 ω} ≤
        6 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 16) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 /
          ((1 : ℝ) * max 1 1)) ∧
      (∫ ω, localSampleMeanModulus Y (1 / 2) 2 1 ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
        24 * Real.sqrt ((2 : ℝ) * (1 : ℝ) * max 1 1) / ((1 / 2 : ℝ) * (2 : ℝ)) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let Y : ℕ → (ℕ → Bool) → ℝ := fun s ω ↦ rademacherBool (ω s)
  have hY_meas : ∀ s, Measurable (Y s) :=
    fun s ↦ Measurable.of_discrete.comp (measurable_pi_apply s)
  have hY_indep : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairBoolMeasure) fun _ ↦ Measurable.of_discrete
  have hY_subG : ∀ s, HasSubgaussianMGF (Y s) 1 P := fun s ↦ by
    refine HasSubgaussianMGF.of_map (measurable_pi_apply s).aemeasurable ?_
    change HasSubgaussianMGF rademacherBool 1 (P.map (Function.eval s))
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairBoolMeasure) s).map_eq]
    exact hasSubgaussianMGF_rademacherBool
  have hpos : 0 < P.real {ω | 1 ≤ localSampleMeanModulus Y (1 / 2) 2 1 ω} := by
    let cyl : Set (ℕ → Bool) :=
      Set.pi ({0, 1} : Finset ℕ) fun i ↦ if i = 0 then {true} else {false}
    have hcyl_sub : cyl ⊆ {ω | 1 ≤ localSampleMeanModulus Y (1 / 2) 2 1 ω} := fun ω hω ↦ by
      rw [Set.mem_pi] at hω
      have h0 : ω 0 = true := by simpa using hω 0 (by simp)
      have h1 : ω 1 = false := by simpa using hω 1 (by simp)
      have hle := abs_sampleMean_sub_le_localSampleMeanModulus Y (α := 1 / 2) (n := 2) (k := 1)
        (H := 1) (by norm_num) (by norm_num) ω
      rwa [show |((1 : ℕ) : ℝ)⁻¹ * (∑ s ∈ Finset.range 1, Y s ω) -
          ((2 : ℕ) : ℝ)⁻¹ * (∑ s ∈ Finset.range 2, Y s ω)| = 1 by
        rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Y, h0, h1, rademacherBool_true, rademacherBool_false]; norm_num] at hle
    have hcyl_meas : P cyl = (1 / 4 : ℝ≥0∞) := by
      dsimp only [P, cyl]
      rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
        Finset.prod_pair (by decide)]
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [↓reduceIte, h10, fairBoolMeasure_singleton]
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
    exact (by rw [measureReal_def, hcyl_meas]; norm_num : (0 : ℝ) < P.real cyl).trans_le
      (measureReal_mono hcyl_sub)
  exact ⟨ℕ → Bool, inferInstance, inferInstance, P, hP, Y, hY_indep, hY_meas, hY_subG,
    (fun s ω ↦ by dsimp only [Y]; cases ω s <;> simp), hpos,
    hY_indep.measureReal_localSampleMeanModulus_ge_le hY_meas hY_subG
      (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one,
    hY_indep.rpow_integral_localSampleMeanModulus_rpow_le hY_meas hY_subG
      (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)⟩

/-- **Layer-cake Rademacher non-vacuity witness** on `(Bool, fairBoolMeasure)`. -/
theorem exists_nontrivial_layercake_transfer_witness :
    ∃ (W : Bool → ℝ), W true ≠ W false ∧ (∀ b, 0 ≤ W b ∧ W b ≤ 1) ∧
      ∫ b, W b ^ (2 : ℝ) ∂fairBoolMeasure = 1 / 2 ∧
      (∀ t : ℝ, 0 ≤ t →
        fairBoolMeasure.real {b | t ≤ W b} ≤ 2 * Real.exp (-t ^ 2) + 1 / 2) ∧
      (∀ t : ℝ, 0 ≤ t →
        fairBoolMeasure.real {b | t ≤ W b} ≤
          2 * Real.exp (-t ^ 2) + (if t < 1 then (1 : ℝ) else 1 * (1 / t) ^ (4 : ℝ))) ∧
      ∫ b, W b ^ (2 : ℝ) ∂fairBoolMeasure ≤
        2 * (1 / Real.sqrt 1) ^ (2 : ℝ) * Real.Gamma ((2 : ℝ) / 2 + 1) +
          (1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) ∧
      ∫ b, W b ^ (2 : ℝ) ∂fairBoolMeasure ≤
        2 * (1 / Real.sqrt 1) ^ (2 : ℝ) * Real.Gamma ((2 : ℝ) / 2 + 1) +
          (1 : ℝ) * (1 : ℝ) ^ (2 : ℝ) * ((4 : ℝ) / (4 - 2)) := by
  let W : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hbdd : ∀ b, 0 ≤ W b ∧ W b ≤ 1 := fun b ↦ by cases b <;> norm_num [W]
  have hexp_ge : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (1 : ℝ) ≤ 2 * Real.exp (-t ^ 2) + 1 / 2 := by
    intro t ht0 ht1
    have hexp1 : Real.exp (-1) ≤ Real.exp (-t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hrexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    linarith
  have hempty_of_gt : ∀ {t : ℝ}, 1 < t → {b | t ≤ W b} = ∅ := fun ht ↦ by
    ext b; cases b <;> simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      W] <;> split_ifs <;> linarith
  have htail1 : ∀ t : ℝ, 0 ≤ t →
      fairBoolMeasure.real {b | t ≤ W b} ≤ 2 * Real.exp (-t ^ 2) + 1 / 2 := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · exact measureReal_le_one.trans (hexp_ge ht ht1)
    · push Not at ht1; rw [hempty_of_gt ht1, measureReal_empty]; positivity
  have htail2 : ∀ t : ℝ, 0 ≤ t →
      fairBoolMeasure.real {b | t ≤ W b} ≤
        2 * Real.exp (-t ^ 2) + (if t < 1 then (1 : ℝ) else 1 * (1 / t) ^ (4 : ℝ)) := fun t ht ↦ by
    split_ifs with ht1
    · exact (htail1 t ht).trans (by linarith)
    · push Not at ht1
      rcases eq_or_lt_of_le ht1 with rfl | ht_gt
      · exact measureReal_le_one.trans (by
          have h := hexp_ge zero_le_one le_rfl; norm_num at h ⊢; linarith)
      · rw [hempty_of_gt ht_gt, measureReal_empty]; positivity
  exact ⟨W, (by norm_num [W]), hbdd, (by rw [integral_fairBoolMeasure]; norm_num [W]),
    htail1, htail2,
    integral_rpow_le_of_subgaussian_add_const Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun b ↦ (hbdd b).1) zero_le_one (ae_of_all _ fun b ↦ (hbdd b).2)
      two_pos one_pos (by norm_num) two_pos (by simpa using htail1),
    integral_rpow_le_of_subgaussian_add_rpow Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun b ↦ (hbdd b).1) two_pos one_pos zero_le_one (by norm_num) two_pos
      (by norm_num) one_pos (by simpa using htail2)⟩

end Witnesses

end ProbabilityTheory

end
