module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianChannel.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Converse Inequalities for AWGN and Linear-Gaussian Channels

This module develops continuous-output Fano inequalities, product and single-letter additive white
Gaussian noise (AWGN) mutual-information upper bounds, deterministic power-constrained block-code
converses, linear-Gaussian channel degradation inequalities, and rank-constrained vector Gaussian
mutual-information bounds:

1. **Continuous-output Fano inequalities**: extended-nonnegative and real-valued Fano error bounds
   `PaperLib.InformationTheory.ennreal_log_card_sub_le_mutualInfoRV` and
   `PaperLib.InformationTheory.log_card_mul_one_sub_error_le_of_mutualInfoRV_le` for uniform
   discrete messages observed through arbitrary measurable channels, valid for every nonempty
   finite alphabet (`1 ≤ Fintype.card α`).
2. **Mutual-information invariance and Gaussian capacity concavity**: pushforward-law invariance
   `PaperLib.InformationTheory.mutualInfoRV_eq_of_map_eq`, auxiliary independent observation
   invariance `PaperLib.InformationTheory.mutualInfoRV_append_indepFun`, and concavity and
   monotonicity of `PaperLib.InformationTheory.gaussianCapacityNats` on `[0, ∞)`.
3. **AWGN mutual-information upper bounds and block-code converses**: product additive Gaussian
   mutual-information bound `PaperLib.InformationTheory.mutualInfoRV_pi_add_gaussian_le` proved
   via the Kullback–Leibler golden formula and product Gaussian divergence, together with the
   average-error and maximum-error block-code converses
   `PaperLib.InformationTheory.one_sub_awgnAvgBlockError_mul_log_le` and
   `PaperLib.InformationTheory.one_sub_awgnMaxBlockError_mul_log_le`.
4. **Linear-Gaussian degradation and rank-constrained bounds**: stochastic degradation inequality
   `PaperLib.InformationTheory.mutualInfoRV_linear_gaussian_degraded_le` for linear-Gaussian
   channels with additive noise covariance reduction, and the rank-constrained vector Gaussian
   mutual-information upper bound `PaperLib.InformationTheory.mutualInfoRV_rank_gaussian_le` via
   orthogonal projection onto the channel column space.

## Main declarations

* `PaperLib.InformationTheory.ennreal_log_card_sub_le_mutualInfoRV`,
  `PaperLib.InformationTheory.log_card_mul_one_sub_error_le_of_mutualInfoRV_le`.
* `PaperLib.InformationTheory.mutualInfoRV_eq_of_map_eq`,
  `PaperLib.InformationTheory.mutualInfoRV_append_indepFun`,
  `PaperLib.InformationTheory.concaveOn_gaussianCapacityNats`,
  `PaperLib.InformationTheory.gaussianCapacityNats_monoOn`.
* `PaperLib.InformationTheory.mutualInfoRV_pi_add_gaussian_le`,
  `PaperLib.InformationTheory.one_sub_awgnAvgBlockError_mul_log_le`,
  `PaperLib.InformationTheory.one_sub_awgnMaxBlockError_mul_log_le`.
* `PaperLib.InformationTheory.mutualInfoRV_linear_gaussian_degraded_le`,
  `PaperLib.InformationTheory.mutualInfoRV_rank_gaussian_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Continuous-output Fano inequalities -/

section ContinuousFano

private lemma qaryEntropy_eq_add_binEntropy (q : ℕ) (p : ℝ) :
    Real.qaryEntropy q p = p * Real.log ((q : ℝ) - 1) + Real.binEntropy p := by
  let g : ℝ → ℝ :=
    fun x ↦ Real.qaryEntropy q x - (x * Real.log ((q : ℝ) - 1) + Real.binEntropy x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt g 0 x := fun x hx0 hx1 ↦ by
    have h3 : HasDerivAt (fun y : ℝ ↦ y * Real.log ((q : ℝ) - 1))
        (1 * Real.log ((q : ℝ) - 1)) x :=
      (hasDerivAt_id x).mul_const _
    convert (Real.hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h3.add (Real.hasDerivAt_binEntropy hx0 hx1)) using 1
    ring
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hdiff : DifferentiableOn ℝ g (interior s) := fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.le
    rcases le_total x y with h | h
    · exact le_antisymm (hm hx hy h) (ha hx hy h)
    · exact le_antisymm (ha hy hx h) (hm hy hx h)
  suffices g p = 0 by dsimp [g] at this; linarith
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by
      rw [interior_Iic, Set.mem_Iio] at hx
      exact ⟨hx.ne, (hx.trans zero_lt_one).ne⟩) hp0 le_rfl).trans (by simp [g])
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact ⟨hx.1.ne', hx.2.ne⟩) ⟨hp0.le, hp1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩) hp1.le le_rfl).trans
      (by simp [g, Int.cast_sub])

/-- **Continuous-output Fano inequality** (`ℝ≥0∞` form): for a uniformly distributed random
variable `M : Ω → α` on a nonempty finite discrete alphabet `α`, an arbitrary measurable channel
output `Y : Ω → β`, and any measurable estimator `gHat : β → α`, letting
`pe := P.real {ω | gHat (Y ω) ≠ M ω}`, we have
`ENNReal.ofReal ((1 - pe) * Real.log (Fintype.card α) - Real.log 2) ≤ mutualInfoRV M Y P`.
Valid for every `1 ≤ Fintype.card α`. -/
theorem ennreal_log_card_sub_le_mutualInfoRV
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β]
    {M : Ω → α} (hM : Measurable M)
    (hunif : ∀ x : α, (P.map M) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} (hY : Measurable Y)
    {gHat : β → α} (hg : Measurable gHat) :
    ENNReal.ofReal
        ((1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) - Real.log 2) ≤
      mutualInfoRV M Y P := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with hcard1 | hcard2
  · have hnonpos : (1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) -
        Real.log 2 ≤ 0 := by
      rw [← hcard1, Nat.cast_one, Real.log_one, mul_zero, zero_sub, neg_nonpos]
      exact Real.log_nonneg (by norm_num)
    rw [ENNReal.ofReal_of_nonpos hnonpos]
    exact zero_le
  · have hdpi : mutualInfoRV M (gHat ∘ Y) P ≤ mutualInfoRV M Y P :=
      mutualInfoRV_comp_le hM.aemeasurable hY.aemeasurable measurable_id hg
    have hfano := log_card_sub_toReal_mutualInfoRV_le_qaryEntropy (P := P) hcard2
      hM.aemeasurable (hg.comp_aemeasurable hY.aemeasurable) hunif measurable_id
    have hq_eq : P.real {ω | id ((gHat ∘ Y) ω) ≠ M ω} = P.real {ω | gHat (Y ω) ≠ M ω} := rfl
    rw [hq_eq, qaryEntropy_eq_add_binEntropy] at hfano
    have hcard_real : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard2
    have hlog_le : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmul_le : P.real {ω | gHat (Y ω) ≠ M ω} * Real.log ((Fintype.card α : ℝ) - 1) ≤
        P.real {ω | gHat (Y ω) ≠ M ω} * Real.log (Fintype.card α) :=
      mul_le_mul_of_nonneg_left hlog_le measureReal_nonneg
    have hbin_le : Real.binEntropy (P.real {ω | gHat (Y ω) ≠ M ω}) ≤ Real.log 2 :=
      Real.binEntropy_le_log_two
    have hreal_le : (1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) -
        Real.log 2 ≤ (mutualInfoRV M (gHat ∘ Y) P).toReal := by
      linarith
    have hne_top : mutualInfoRV M (gHat ∘ Y) P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype M (gHat ∘ Y) P
    calc
      ENNReal.ofReal
          ((1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) - Real.log 2)
          ≤ ENNReal.ofReal (mutualInfoRV M (gHat ∘ Y) P).toReal :=
        ENNReal.ofReal_le_ofReal hreal_le
      _ = mutualInfoRV M (gHat ∘ Y) P := ENNReal.ofReal_toReal hne_top
      _ ≤ mutualInfoRV M Y P := hdpi

/-- **Continuous-output Fano inequality** (`ℝ` form from an `ENNReal.ofReal` mutual-information
bound): if `mutualInfoRV M Y P ≤ ENNReal.ofReal B` for `0 ≤ B`, then
`(1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) - Real.log 2 ≤ B`. -/
theorem log_card_mul_one_sub_error_le_of_mutualInfoRV_le
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β]
    {M : Ω → α} (hM : Measurable M)
    (hunif : ∀ x : α, (P.map M) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} (hY : Measurable Y)
    {gHat : β → α} (hg : Measurable gHat)
    {B : ℝ} (hB : 0 ≤ B) (hmi : mutualInfoRV M Y P ≤ ENNReal.ofReal B) :
    (1 - P.real {ω | gHat (Y ω) ≠ M ω}) * Real.log (Fintype.card α) - Real.log 2 ≤ B :=
  (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ennreal_log_card_sub_le_mutualInfoRV hM hunif hY hg).trans hmi)

end ContinuousFano

/-! ### 2. Mutual-information invariance and Gaussian capacity concavity -/

section AuxiliaryLemmas

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Mutual information of random variables depends only on their joint pushforward law. -/
theorem mutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β}
    (hmap : P₁.map (fun ω ↦ (X₁ ω, Y₁ ω)) = P₂.map (fun ω ↦ (X₂ ω, Y₂ ω))) :
    mutualInfoRV X₁ Y₁ P₁ = mutualInfoRV X₂ Y₂ P₂ := by
  rw [mutualInfoRV_def, mutualInfoRV_def, hmap]

private lemma map_prodAssoc_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    ((μ₁.prod μ₂).prod μ₃).map MeasurableEquiv.prodAssoc = μ₁.prod (μ₂.prod μ₃) := by
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  ext E hE
  rw [Measure.map_apply e.measurable hE,
    Measure.prod_apply (e.measurable hE),
    Measure.prod_apply hE]
  have h1 : ∀ x : α,
      (∫⁻ y, μ₃ (Prod.mk (x, y) ⁻¹' (e ⁻¹' E)) ∂μ₂) =
        (μ₂.prod μ₃) (Prod.mk x ⁻¹' E) := fun x ↦ by
    rw [Measure.prod_apply (hE.preimage measurable_prodMk_left)]
    rfl
  calc
    ∫⁻ p : α × β, μ₃ (Prod.mk p ⁻¹' (e ⁻¹' E)) ∂(μ₁.prod μ₂)
        = ∫⁻ x : α, ∫⁻ y : β, μ₃ (Prod.mk (x, y) ⁻¹' (e ⁻¹' E)) ∂μ₂ ∂μ₁ := by
          refine lintegral_prod (fun p : α × β ↦ μ₃ (Prod.mk p ⁻¹' (e ⁻¹' E))) ?_
          exact (measurable_measure_prodMk_left (ν := μ₃) (e.measurable hE)).aemeasurable
    _ = ∫⁻ x : α, (μ₂.prod μ₃) (Prod.mk x ⁻¹' E) ∂μ₁ :=
          lintegral_congr h1

/-- Appending an auxiliary observation `W` that is independent of `(X, Y)` leaves the mutual
information between `X` and `Y` unchanged:
`mutualInfoRV X (fun ω ↦ (Y ω, W ω)) P = mutualInfoRV X Y P`. -/
theorem mutualInfoRV_append_indepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) W P) :
    mutualInfoRV X (fun ω ↦ (Y ω, W ω)) P = mutualInfoRV X Y P := by
  let μ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  let ν : Measure γ := P.map W
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map_of_measurable (hX.prodMk hY)
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_map_of_measurable hW
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have hjoint : P.map (fun ω ↦ ((X ω, Y ω), W ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hW.aemeasurable).mp hind
  have hmap : P.map (fun ω ↦ (X ω, (Y ω, W ω))) = (μ.prod ν).map e := by
    rw [← hjoint, Measure.map_map e.measurable ((hX.prodMk hY).prodMk hW)]
    rfl
  have hfst : ((μ.prod ν).map e).fst = μ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    have hcomp : Prod.fst ∘ (e : (α × β) × γ → α × (β × γ)) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, ← Measure.fst]
  have hsnd : ((μ.prod ν).map e).snd = μ.snd.prod ν := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    have hcomp : Prod.snd ∘ (e : (α × β) × γ → α × (β × γ)) = Prod.map Prod.snd id := rfl
    rw [hcomp, ← Measure.map_prod_map μ ν measurable_snd measurable_id, Measure.map_id,
      ← Measure.snd]
  rw [mutualInfoRV_def, mutualInfoRV_def, hmap, mutualInfo_def, mutualInfo_def,
    hfst, hsnd, ← map_prodAssoc_prod μ.fst μ.snd ν,
    klDiv_map_measurableEquiv (μ.prod ν) ((μ.fst.prod μ.snd).prod ν) e,
    Measure.klDiv_prod_left, measure_univ, one_mul]

/-- The AWGN capacity function `gaussianCapacityNats` is concave on `[0, ∞)`. -/
theorem concaveOn_gaussianCapacityNats :
    ConcaveOn ℝ (Set.Ici 0) gaussianCapacityNats := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ici] at hx hy
  simp only [gaussianCapacityNats_def, smul_eq_mul]
  have hx1 : 1 + x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hy1 : 1 + y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hlog
  have hlin : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    calc
      a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
      _ = 1 + (a * x + b * y) := by rw [hab]
  rw [hlin] at hlog
  linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-- The AWGN capacity function `gaussianCapacityNats` is monotone increasing on `[0, ∞)`. -/
theorem gaussianCapacityNats_monoOn :
    MonotoneOn gaussianCapacityNats (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [gaussianCapacityNats_def, gaussianCapacityNats_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity)

private lemma sum_gaussianCapacityNats_le {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {B : ℝ} (hsum : ∑ i, x i ≤ B) :
    ∑ i : ι, gaussianCapacityNats (x i) ≤
      (Fintype.card ι : ℝ) * gaussianCapacityNats ((Fintype.card ι : ℝ)⁻¹ * B) := by
  rcases eq_or_ne (Fintype.card ι) 0 with hcard0 | hcard_ne
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    simp
  · have hcard_pos : (0 : ℝ) < Fintype.card ι :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
    let n : ℝ := Fintype.card ι
    let w : ι → ℝ := fun _ ↦ n⁻¹
    have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw1 : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
      simp [w, n, mul_inv_cancel₀ hcard_pos.ne']
    have hxmem : ∀ i ∈ (Finset.univ : Finset ι), x i ∈ Set.Ici (0 : ℝ) := fun i _ ↦ hx i
    have hjensen := concaveOn_gaussianCapacityNats.le_map_sum hw0 hw1 hxmem
    simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
    have havg_nonneg : 0 ≤ n⁻¹ * ∑ i : ι, x i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hx i)
    have havg_le : n⁻¹ * ∑ i : ι, x i ≤ n⁻¹ * B :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hmono := gaussianCapacityNats_monoOn havg_nonneg (havg_nonneg.trans havg_le) havg_le
    rw [inv_mul_le_iff₀ hcard_pos] at hjensen
    exact hjensen.trans (mul_le_mul_of_nonneg_left hmono hcard_pos.le)

end AuxiliaryLemmas

/-! ### 3. Product and single-letter AWGN mutual-information upper bounds -/

section AWGNConverse

private lemma measurable_pi_gaussianReal {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (v : ι → ℝ≥0) :
    Measurable fun p : α × (ι → ℝ) ↦ Measure.pi fun i ↦ gaussianReal (p.2 i) (v i) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi
    (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have hgi : Measurable (fun p : α × (ι → ℝ) ↦ gaussianReal (p.2 i) (v i)) := by
      have hg : Measurable (Function.uncurry gaussianReal ∘
          fun p : α × (ι → ℝ) ↦ (p.2 i, v i)) :=
        measurable_gaussianReal.comp
          (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hg
    exact (Measure.measurable_coe (hs i (Set.mem_univ i))).comp hgi
  · intro t ht iht
    have hcompl : (fun p : α × (ι → ℝ) ↦
        (Measure.pi fun i ↦ gaussianReal (p.2 i) (v i)) tᶜ) =
        fun p ↦ 1 - (Measure.pi fun i ↦ gaussianReal (p.2 i) (v i)) t := by
      funext p
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rw [hcompl]
    exact measurable_const.sub iht
  · intro f hd hf ihf
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum ihf

private lemma pi_gaussianReal_eq_map_add {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → (ι → ℝ)} (v : ι → ℝ≥0)
    (hZlaw : P.map Z = Measure.pi (fun i ↦ gaussianReal 0 (v i))) (s : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (s i) (v i)) =
      (P.map Z).map (fun z i ↦ s i + z i) := by
  rw [hZlaw, Measure.pi_map_pi (fun i ↦ (measurable_const_add (s i)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_add, zero_add]

/-- **Product AWGN mutual-information upper bound**: for any finite index set `ι`, message `M`,
input vector `S : Ω → (ι → ℝ)` with `∫ ω, (S ω i) ^ 2 ∂P ≤ Q i`, and independent product Gaussian
noise `Z ~ ⨂ i, gaussianReal 0 (v i)` (`0 < v i`), the mutual information between `M` and `S + Z`
satisfies
`mutualInfoRV M (fun ω i ↦ S ω i + Z ω i) P ≤
  ENNReal.ofReal (∑ i : ι, gaussianCapacityNats (Q i / (v i : ℝ)))`. -/
theorem mutualInfoRV_pi_add_gaussian_le
    {ι α Ω : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M)
    {S : Ω → (ι → ℝ)} (hS : Measurable S)
    {Z : Ω → (ι → ℝ)} (hZ : Measurable Z)
    {v : ι → ℝ≥0} (hv : ∀ i, 0 < v i)
    (hZlaw : P.map Z = Measure.pi (fun i ↦ gaussianReal 0 (v i)))
    (hindep : IndepFun (fun ω ↦ (M ω, S ω)) Z P)
    {Q : ι → ℝ} (hQ0 : ∀ i, 0 ≤ Q i)
    (hS2 : ∀ i, MemLp (fun ω ↦ S ω i) 2 P)
    (hSQ : ∀ i, (∫ ω, (S ω i) ^ 2 ∂P) ≤ Q i) :
    mutualInfoRV M (fun ω i ↦ S ω i + Z ω i) P ≤
      ENNReal.ofReal (∑ i : ι, gaussianCapacityNats (Q i / (v i : ℝ))) := by
  let Y : Ω → (ι → ℝ) := fun ω i ↦ S ω i + Z ω i
  have hY : Measurable Y :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp hS).add ((measurable_pi_apply i).comp hZ)
  have hdpi : mutualInfoRV M Y P ≤ mutualInfoRV (fun ω ↦ (M ω, S ω)) Y P :=
    mutualInfoRV_comp_le (hM.prodMk hS).aemeasurable hY.aemeasurable measurable_fst measurable_id
  let ρ : Measure ((α × (ι → ℝ)) × (ι → ℝ)) :=
    P.map fun ω ↦ ((M ω, S ω), Y ω)
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_map_of_measurable ((hM.prodMk hS).prodMk hY)
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (Q i) + v i
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (add_pos_of_nonneg_of_pos zero_le (hv i)).ne'
  let ν : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (w i)
  have hgolden : mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod ν) :=
    mutualInfo_le_klDiv_fst_prod ρ ν
  let μ₀ : Measure (α × (ι → ℝ)) := P.map fun ω ↦ (M ω, S ω)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_map_of_measurable (hM.prodMk hS)
  have hρ_fst : ρ.fst = μ₀ := Measure.fst_map_prodMk (hM.prodMk hS) hY
  let κ : Kernel (α × (ι → ℝ)) (ι → ℝ) :=
    Kernel.mk (fun p ↦ Measure.pi fun i ↦ gaussianReal (p.2 i) (v i))
      (measurable_pi_gaussianReal v)
  let η : Kernel (α × (ι → ℝ)) (ι → ℝ) := Kernel.const (α × (ι → ℝ)) ν
  have hκ_markov : IsMarkovKernel κ := ⟨fun p ↦ by dsimp [κ]; infer_instance⟩
  have hη_markov : IsMarkovKernel η := ⟨fun _ ↦ inferInstance⟩
  have hcomp_η : μ₀ ⊗ₘ η = μ₀.prod ν := Measure.compProd_const
  have hcomp_κ : μ₀ ⊗ₘ κ = ρ := by
    let φ : (α × (ι → ℝ)) × (ι → ℝ) → (α × (ι → ℝ)) × (ι → ℝ) :=
      fun q ↦ (q.1, fun i ↦ q.1.2 i + q.2 i)
    have hφ : Measurable φ :=
      measurable_fst.prodMk (Measurable.of_eval fun i ↦
        (((measurable_pi_apply i).comp measurable_snd).comp measurable_fst).add
          ((measurable_pi_apply i).comp measurable_snd))
    have hind_map : P.map (fun ω ↦ ((M ω, S ω), Z ω)) = μ₀.prod (P.map Z) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hM.prodMk hS).aemeasurable hZ.aemeasurable).mp hindep
    have hρ_map : ρ = (μ₀.prod (P.map Z)).map φ := by
      rw [← hind_map, Measure.map_map hφ ((hM.prodMk hS).prodMk hZ)]
      rfl
    rw [hρ_map]
    ext E hE
    rw [Measure.compProd_apply hE, Measure.map_apply hφ hE,
      Measure.prod_apply (hφ hE)]
    refine lintegral_congr fun p ↦ ?_
    have hadd_meas : Measurable (fun z : ι → ℝ ↦ fun i ↦ p.2 i + z i) :=
      Measurable.of_eval fun i ↦ (measurable_const_add (p.2 i)).comp (measurable_pi_apply i)
    have hsec : MeasurableSet (Prod.mk p ⁻¹' E) := hE.preimage measurable_prodMk_left
    change (Measure.pi fun i ↦ gaussianReal (p.2 i) (v i)) (Prod.mk p ⁻¹' E) =
      (P.map Z) (Prod.mk p ⁻¹' (φ ⁻¹' E))
    rw [pi_gaussianReal_eq_map_add v hZlaw p.2, Measure.map_apply hadd_meas hsec]
    rfl
  have hkl_comp : klDiv ρ (ρ.fst.prod ν) = ∫⁻ p, klDiv (κ p) (η p) ∂μ₀ := by
    rw [hρ_fst, ← hcomp_κ, ← hcomp_η]
    exact TauCeti.klDiv_compProd_right
  let g : (ι → ℝ) → ℝ := fun s ↦
    2⁻¹ * ∑ i, (Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
      ((v i : ℝ) + s i ^ 2) / (Q i + (v i : ℝ)) - 1)
  have hw_coe : ∀ i, ((w i : ℝ≥0) : ℝ) = Q i + (v i : ℝ) := fun i ↦ by
    simp [w, Real.coe_toNNReal (Q i) (hQ0 i)]
  have hkl_eval : ∀ p : α × (ι → ℝ), klDiv (κ p) (η p) = ENNReal.ofReal (g p.2) := fun p ↦ by
    change klDiv (Measure.pi fun i ↦ gaussianReal (p.2 i) (v i))
        (Measure.pi fun i ↦ gaussianReal 0 (w i)) = ENNReal.ofReal (g p.2)
    rw [klDiv_pi_gaussianReal p.2 (fun _ ↦ 0) (fun i ↦ (hv i).ne') hw]
    dsimp only [g]
    simp_rw [hw_coe, sub_zero]
  have hg_nonneg : ∀ s : ι → ℝ, 0 ≤ g s := fun s ↦ by
    have htoReal := toReal_klDiv_pi_gaussianReal s (fun _ ↦ 0) (fun i ↦ (hv i).ne') hw
    dsimp only [g]
    simp_rw [hw_coe, sub_zero] at htoReal
    rw [← htoReal]
    exact ENNReal.toReal_nonneg
  have hg_meas : Measurable g := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (measurable_const.add
      ((measurable_const.add ((measurable_pi_apply i).pow_const 2)).div_const _)).sub_const _
  have hterm_int : ∀ i : ι, Integrable (fun ω ↦
      Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
        ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ)) - 1) P := fun i ↦
    ((integrable_const _).add
      (((integrable_const _).add (hS2 i).integrable_sq).div_const _)).sub (integrable_const 1)
  have hgS_int : Integrable (fun ω ↦ g (S ω)) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _
  have hlint_eq : (∫⁻ p, klDiv (κ p) (η p) ∂μ₀) = ENNReal.ofReal (∫ ω, g (S ω) ∂P) := by
    simp_rw [hkl_eval]
    change (∫⁻ p, ((fun s ↦ ENNReal.ofReal (g s)) ∘ Prod.snd) p ∂μ₀) =
      ENNReal.ofReal (∫ ω, g (S ω) ∂P)
    rw [lintegral_map (hg_meas.ennreal_ofReal.comp measurable_snd) (hM.prodMk hS)]
    dsimp only [Function.comp_def]
    exact (ofReal_integral_eq_lintegral_ofReal hgS_int
      (.of_forall fun ω ↦ hg_nonneg (S ω))).symm
  have hint_le : ∫ ω, g (S ω) ∂P ≤ ∑ i : ι, gaussianCapacityNats (Q i / (v i : ℝ)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv_pos : (0 : ℝ) < v i := hv i
    have hden_pos : 0 < Q i + (v i : ℝ) := add_pos_of_nonneg_of_pos (hQ0 i) hv_pos
    have hterm_eq : ∫ ω, (Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
          ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ)) - 1) ∂P =
        Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
          ((v i : ℝ) + ∫ ω, (S ω i) ^ 2 ∂P) / (Q i + (v i : ℝ)) - 1 := by
      have hi1 : Integrable (fun ω ↦ ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ))) P :=
        ((integrable_const _).add (hS2 i).integrable_sq).div_const _
      have hi2 : Integrable (fun ω ↦
          Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
            ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ))) P :=
        (integrable_const _).add hi1
      change (∫ ω, (Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
            ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ))) - (1 : ℝ) ∂P) = _
      rw [integral_sub hi2 (integrable_const 1)]
      change (∫ ω, Real.log ((Q i + (v i : ℝ)) / (v i : ℝ)) +
            ((v i : ℝ) + (S ω i) ^ 2) / (Q i + (v i : ℝ)) ∂P) - ∫ _ : Ω, (1 : ℝ) ∂P = _
      rw [integral_add (integrable_const _) hi1, integral_div,
        integral_add (integrable_const _) (hS2 i).integrable_sq,
        integral_const, integral_const, integral_const, probReal_univ]
      simp only [smul_eq_mul, one_mul]
    have hdiv_le : ((v i : ℝ) + ∫ ω, (S ω i) ^ 2 ∂P) / (Q i + (v i : ℝ)) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith [hSQ i]
    have hratio : (Q i + (v i : ℝ)) / (v i : ℝ) = 1 + Q i / (v i : ℝ) := by
      rw [add_div, div_self hv_pos.ne', add_comm]
    rw [hterm_eq, hratio, gaussianCapacityNats_def]
    linarith
  calc
    mutualInfoRV M Y P
        ≤ mutualInfoRV (fun ω ↦ (M ω, S ω)) Y P := hdpi
    _ = mutualInfo ρ := mutualInfoRV_def _ _ _
    _ ≤ klDiv ρ (ρ.fst.prod ν) := hgolden
    _ = ∫⁻ p, klDiv (κ p) (η p) ∂μ₀ := hkl_comp
    _ = ENNReal.ofReal (∫ ω, g (S ω) ∂P) := hlint_eq
    _ ≤ ENNReal.ofReal (∑ i : ι, gaussianCapacityNats (Q i / (v i : ℝ))) :=
        ENNReal.ofReal_le_ofReal hint_le

/-- **Scalar AWGN mutual-information upper bound**: for any message `M`, scalar channel input
`S : Ω → ℝ` with `∫ ω, S ω ^ 2 ∂P ≤ Q` (`0 ≤ Q`), and independent Gaussian noise
`Z ~ gaussianReal 0 v` (`0 < v`),
`mutualInfoRV M (fun ω ↦ S ω + Z ω) P ≤ ENNReal.ofReal (gaussianCapacityNats (Q / (v : ℝ)))`. -/
private theorem mutualInfoRV_add_gaussian_le
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M)
    {S : Ω → ℝ} (hS : Measurable S)
    {Z : Ω → ℝ} (hZ : Measurable Z)
    {v : ℝ≥0} (hv : 0 < v)
    (hZlaw : P.map Z = gaussianReal 0 v)
    (hindep : IndepFun (fun ω ↦ (M ω, S ω)) Z P)
    {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hS2 : MemLp S 2 P)
    (hSQ : (∫ ω, S ω ^ 2 ∂P) ≤ Q) :
    mutualInfoRV M (fun ω ↦ S ω + Z ω) P ≤
      ENNReal.ofReal (gaussianCapacityNats (Q / (v : ℝ))) := by
  let e : ℝ ≃ᵐ (Unit → ℝ) := (MeasurableEquiv.funUnique Unit ℝ).symm
  let S' : Ω → (Unit → ℝ) := fun ω _ ↦ S ω
  let Z' : Ω → (Unit → ℝ) := fun ω _ ↦ Z ω
  have hS' : Measurable S' := Measurable.of_eval fun _ ↦ hS
  have hZ' : Measurable Z' := Measurable.of_eval fun _ ↦ hZ
  have hZ'law : P.map Z' = Measure.pi (fun _ : Unit ↦ gaussianReal 0 v) := by
    have hZ'_eq : Z' = e ∘ Z := rfl
    rw [hZ'_eq, ← Measure.map_map e.measurable hZ, hZlaw]
    exact (measurePreserving_funUnique (gaussianReal 0 v) Unit).symm.map_eq
  have hindep' : IndepFun (fun ω ↦ (M ω, S' ω)) Z' P := by
    have h1 : (fun ω ↦ (M ω, S' ω)) = Prod.map id e ∘ fun ω ↦ (M ω, S ω) := rfl
    have h2 : Z' = e ∘ Z := rfl
    rw [h1, h2]
    exact hindep.comp (measurable_id.prodMap e.measurable) e.measurable
  have hpi := mutualInfoRV_pi_add_gaussian_le hM hS' hZ' (fun _ ↦ hv) hZ'law hindep'
    (fun _ ↦ hQ0) (fun _ ↦ hS2) (fun _ ↦ hSQ)
  simp only [Fintype.sum_unique] at hpi
  have hdpi : mutualInfoRV M (fun ω ↦ S ω + Z ω) P ≤
      mutualInfoRV M (fun ω (_ : Unit) ↦ S ω + Z ω) P := by
    have hcomp : (fun ω ↦ S ω + Z ω) =
        (MeasurableEquiv.funUnique Unit ℝ) ∘ (fun ω (_ : Unit) ↦ S ω + Z ω) := rfl
    rw [hcomp]
    exact mutualInfoRV_comp_le hM.aemeasurable (hS'.add hZ').aemeasurable
      measurable_id (MeasurableEquiv.funUnique Unit ℝ).measurable
  exact hdpi.trans hpi

/-- **Average-error AWGN block-code converse**: for any scalar AWGN channel `W` with positive
noise variance `0 < W.noiseVar`, blocklength `n : ℕ`, message count `1 ≤ M`, power budget
`0 ≤ P`, and deterministic `(n, M, P)` block code `C`,
`(1 - awgnAvgBlockError W C) * Real.log M - Real.log 2 ≤
  (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ))`. -/
theorem one_sub_awgnAvgBlockError_mul_log_le
    (W : GaussianChannel) (hv : 0 < W.noiseVar)
    {n M : ℕ} (hM : 1 ≤ M) {P : ℝ} (hP : 0 ≤ P)
    (C : PowerBlockCode n M P) :
    (1 - awgnAvgBlockError W C) * Real.log M - Real.log 2 ≤
      (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := by
  have hM_pos : 0 < M := hM
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  let μM : Measure (Fin M) := (M : ℝ≥0)⁻¹ • Measure.count
  have hμM_prob : IsProbabilityMeasure μM := by
    constructor
    dsimp [μM]
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin,
      ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top M)]
  let μZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 W.noiseVar
  let Ω := Fin M × (Fin n → ℝ)
  let Pprob : Measure Ω := μM.prod μZ
  let msg : Ω → Fin M := Prod.fst
  let Z : Ω → (Fin n → ℝ) := Prod.snd
  let S : Ω → (Fin n → ℝ) := fun ω t ↦ W.gain * C.encode ω.1 t
  have hS : Measurable S :=
    Measurable.of_eval fun t ↦ (measurable_of_countable fun m : Fin M ↦ W.gain * C.encode m t).comp
      measurable_fst
  have hunif : ∀ m : Fin M, (Pprob.map msg) {m} = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [Measure.map_fst_prod, measure_univ, one_smul, smul_apply, Measure.nnreal_smul_coe_apply,
      Measure.count_singleton m, mul_one, Fintype.card_fin,
      ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
  let Q : Fin n → ℝ := fun t ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, (W.gain * C.encode m t) ^ 2
  have hQ0 : ∀ t : Fin n, 0 ≤ Q t := fun t ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  have hS2 : ∀ t : Fin n, MemLp (fun ω ↦ S ω t) 2 Pprob := fun t ↦ by
    refine MemLp.of_bound ((measurable_pi_apply t).comp hS).aestronglyMeasurable
      (∑ m : Fin M, |W.gain * C.encode m t|) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun m : Fin M ↦ |W.gain * C.encode m t|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω.1)
  have hSQ : ∀ t : Fin n, (∫ ω, (S ω t) ^ 2 ∂Pprob) ≤ Q t := fun t ↦ by
    have hint_map : (∫ ω : Ω, (fun m : Fin M ↦ (W.gain * C.encode m t) ^ 2) ω.1 ∂Pprob) =
        ∫ m : Fin M, (W.gain * C.encode m t) ^ 2 ∂(Pprob.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable
        (measurable_of_countable
          fun m : Fin M ↦ (W.gain * C.encode m t) ^ 2).aestronglyMeasurable).symm
    change (∫ ω : Ω, (fun m : Fin M ↦ (W.gain * C.encode m t) ^ 2) ω.1 ∂Pprob) ≤ Q t
    rw [hint_map, Measure.map_fst_prod, measure_univ, one_smul, integral_smul_nnreal_measure,
      integral_fintype Integrable.of_finite]
    simp only [count_real_singleton, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast,
      smul_eq_mul, one_mul, Q]
    exact le_rfl
  have hZlaw : Pprob.map Z = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 W.noiseVar) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hindep : IndepFun (fun ω ↦ (msg ω, S ω)) Z Pprob :=
    indepFun_prod (measurable_of_countable fun m : Fin M ↦ (m, fun t ↦ W.gain * C.encode m t))
      measurable_id
  have hmi := mutualInfoRV_pi_add_gaussian_le measurable_fst hS measurable_snd
    (fun _ ↦ hv) hZlaw hindep hQ0 hS2 hSQ
  have hsumQ : ∑ t : Fin n, Q t ≤ (n : ℝ) * (W.gain ^ 2 * P) := by
    have hcomm : ∑ t : Fin n, Q t =
        (M : ℝ)⁻¹ * ∑ m : Fin M, W.gain ^ 2 * ∑ t : Fin n, (C.encode m t) ^ 2 := by
      calc
        ∑ t : Fin n, Q t
            = (M : ℝ)⁻¹ * ∑ t : Fin n, ∑ m : Fin M, (W.gain * C.encode m t) ^ 2 := by
                simp only [Q, ← Finset.mul_sum]
        _ = (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ t : Fin n, (W.gain * C.encode m t) ^ 2 := by
                rw [Finset.sum_comm]
        _ = (M : ℝ)⁻¹ * ∑ m : Fin M, W.gain ^ 2 * ∑ t : Fin n, (C.encode m t) ^ 2 := by
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                simp [mul_pow, Finset.mul_sum]
    rw [hcomm]
    have hpow : ∀ m : Fin M, W.gain ^ 2 * ∑ t : Fin n, (C.encode m t) ^ 2 ≤
        W.gain ^ 2 * ((n : ℝ) * P) := fun m ↦ by
      have hm := C.power_le m
      rw [satisfiesBlockPower_def] at hm
      exact mul_le_mul_of_nonneg_left hm (sq_nonneg W.gain)
    calc
      (M : ℝ)⁻¹ * ∑ m : Fin M, W.gain ^ 2 * ∑ t : Fin n, (C.encode m t) ^ 2
          ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, W.gain ^ 2 * ((n : ℝ) * P) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hpow m) (by positivity)
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * (W.gain ^ 2 * ((n : ℝ) * P))) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n : ℝ) * (W.gain ^ 2 * P) := by
            rw [← mul_assoc, inv_mul_cancel₀ hM_real_pos.ne', one_mul]
            ring
  have hcap_le : (∑ t : Fin n, gaussianCapacityNats (Q t / (W.noiseVar : ℝ))) ≤
      (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv_sum : (∑ t : Fin n, Q t / (W.noiseVar : ℝ)) ≤
          (n : ℝ) * (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := by
        rw [← Finset.sum_div]
        calc
          (∑ t : Fin n, Q t) / (W.noiseVar : ℝ)
              ≤ ((n : ℝ) * (W.gain ^ 2 * P)) / (W.noiseVar : ℝ) :=
                div_le_div_of_nonneg_right hsumQ (NNReal.coe_nonneg _)
          _ = (n : ℝ) * (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := mul_div_assoc _ _ _
      have hj := sum_gaussianCapacityNats_le (x := fun t : Fin n ↦ Q t / (W.noiseVar : ℝ))
        (fun t ↦ div_nonneg (hQ0 t) (NNReal.coe_nonneg _)) hdiv_sum
      simp only [Fintype.card_fin] at hj
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hj
  have hmi' : mutualInfoRV msg (fun ω t ↦ S ω t + Z ω t) Pprob ≤
      ENNReal.ofReal ((n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ))) :=
    hmi.trans (ENNReal.ofReal_le_ofReal hcap_le)
  have herr_eq : Pprob.real {ω | C.decode (fun t ↦ S ω t + Z ω t) ≠ msg ω} =
      awgnAvgBlockError W C := by
    let Y : Ω → (Fin n → ℝ) := fun ω t ↦ S ω t + Z ω t
    have hY : Measurable Y := hS.add measurable_snd
    have hset : MeasurableSet {ω : Ω | C.decode (Y ω) ≠ msg ω} :=
      (measurableSet_eq_fun (C.decode_measurable.comp hY) measurable_fst).compl
    rw [measureReal_def, Measure.prod_apply hset]
    have hfiber : ∀ m : Fin M,
        μZ (Prod.mk m ⁻¹' {ω : Ω | C.decode (Y ω) ≠ msg ω}) =
          W.blockMeasure n (C.encode m) {y | C.decode y ≠ m} := fun m ↦ by
      have hmap : μZ.map (fun z : Fin n → ℝ ↦ fun t ↦ W.gain * C.encode m t + z t) =
          W.blockMeasure n (C.encode m) := by
        rw [Measure.pi_map_pi (fun t ↦ (measurable_const_add (W.gain * C.encode m t)).aemeasurable),
          W.blockMeasure_def]
        congr 1
        funext t
        rw [gaussianReal_map_const_add, zero_add]
      have hadd_m : Measurable (fun z : Fin n → ℝ ↦ fun t ↦ W.gain * C.encode m t + z t) :=
        Measurable.of_eval fun t ↦
          (measurable_const_add (W.gain * C.encode m t)).comp (measurable_pi_apply t)
      have hdec_m : MeasurableSet {y : Fin n → ℝ | C.decode y ≠ m} :=
        (measurableSet_eq_fun C.decode_measurable measurable_const).compl
      rw [← hmap, Measure.map_apply hadd_m hdec_m]
      rfl
    simp_rw [hfiber]
    dsimp [μM]
    rw [← Measure.coe_nnreal_smul, lintegral_smul_measure, lintegral_fintype, smul_eq_mul]
    simp_rw [Measure.count_singleton, mul_one]
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun m _ ↦ measure_ne_top _ _)]
    simp only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, awgnAvgBlockError_def,
      awgnCodeWordError_def, measureReal_def, div_eq_inv_mul]
  have hY_meas : Measurable (fun ω t ↦ S ω t + Z ω t) := hS.add measurable_snd
  have hB_nonneg : 0 ≤ (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg n) (gaussianCapacityNats_nonneg (by positivity))
  have hfano := log_card_mul_one_sub_error_le_of_mutualInfoRV_le measurable_fst hunif
    hY_meas C.decode_measurable hB_nonneg hmi'
  rwa [herr_eq, Fintype.card_fin] at hfano

/-- **Maximum-error AWGN block-code converse**: for any scalar AWGN channel `W` with
`0 < W.noiseVar`, blocklength `n : ℕ`, message count `1 ≤ M`, power budget `0 ≤ P`, and
deterministic `(n, M, P)` block code `C`,
`(1 - awgnMaxBlockError W C) * Real.log M - Real.log 2 ≤
  (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ))`. -/
theorem one_sub_awgnMaxBlockError_mul_log_le
    (W : GaussianChannel) (hv : 0 < W.noiseVar)
    {n M : ℕ} (hM : 1 ≤ M) {P : ℝ} (hP : 0 ≤ P)
    (C : PowerBlockCode n M P) :
    (1 - awgnMaxBlockError W C) * Real.log M - Real.log 2 ≤
      (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := by
  have havg : awgnAvgBlockError W C ≤ awgnMaxBlockError W C := by
    rw [awgnAvgBlockError_def, awgnMaxBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
    have hbdd : BddAbove (Set.range fun m : Fin M ↦ awgnCodeWordError W C m) :=
      Set.Finite.bddAbove (Set.finite_range _)
    calc
      ∑ m : Fin M, awgnCodeWordError W C m
          ≤ ∑ _m : Fin M, sSup (Set.range fun m : Fin M ↦ awgnCodeWordError W C m) :=
            Finset.sum_le_sum fun m _ ↦ le_csSup hbdd ⟨m, rfl⟩
      _ = sSup (Set.range fun m : Fin M ↦ awgnCodeWordError W C m) * (M : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hmul : (1 - awgnMaxBlockError W C) * Real.log M ≤
      (1 - awgnAvgBlockError W C) * Real.log M :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left havg 1) hlog
  linarith [one_sub_awgnAvgBlockError_mul_log_le W hv hM hP C]

end AWGNConverse

/-! ### 4. Linear-Gaussian degradation and rank-constrained mutual-information bounds -/

section LinearGaussianConverse

private lemma toEuclideanLin_mul {ι κ d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d]
    (A : Matrix κ d ℝ) (B : Matrix d ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma map_add_toEuclideanLin_multivariateGaussian {κ d : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosSemidef)
    (A : Matrix κ d ℝ) {S₁ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef)
    (hsum : A * S₀ * Aᵀ + S₁ = 1) :
    ((multivariateGaussian 0 S₀).prod (multivariateGaussian 0 S₁)).map
        (fun q : EuclideanSpace ℝ d × EuclideanSpace ℝ κ ↦ A.toEuclideanLin q.1 + q.2) =
      multivariateGaussian 0 1 := by
  let f : EuclideanSpace ℝ d × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
    fun q ↦ A.toEuclideanLin q.1 + q.2
  have hf : Measurable f := by fun_prop
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop),
    integral_prod_symm _ (by
      have hnorm : ∀ q : EuclideanSpace ℝ d × EuclideanSpace ℝ κ,
          ‖Complex.exp (⟪f q, t⟫ * Complex.I)‖ ≤ 1 := fun q ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]
      exact Integrable.of_bound (by fun_prop) 1 (.of_forall hnorm))]
  have hinner : ∀ x : EuclideanSpace ℝ κ,
      (∫ z₀ : EuclideanSpace ℝ d, Complex.exp (⟪A.toEuclideanLin z₀ + x, t⟫ * Complex.I)
        ∂multivariateGaussian 0 S₀) =
        Complex.exp (⟪x, t⟫ * Complex.I) *
          Complex.exp (-((t.ofLp ⬝ᵥ (A * S₀ * Aᵀ) *ᵥ t.ofLp : ℝ) / 2)) := fun x ↦ by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ d) hS₀ A x
    rw [map_zero, zero_add] at haff
    have hcf : (∫ z₀ : EuclideanSpace ℝ d,
          Complex.exp (⟪A.toEuclideanLin z₀ + x, t⟫ * Complex.I) ∂multivariateGaussian 0 S₀) =
        charFun (multivariateGaussian x (A * S₀ * Aᵀ)) t := by
      rw [← haff, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hcov_psd : (A * S₀ * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.mul_mul_conjTranspose_same A
    rw [hcf, charFun_multivariateGaussian hcov_psd t, real_inner_comm t x,
      sub_eq_add_neg, Complex.exp_add]
  dsimp only [f]
  simp_rw [hinner]
  rw [integral_mul_const, ← charFun_apply, charFun_multivariateGaussian hS₁ t, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
    charFun_multivariateGaussian Matrix.PosSemidef.one t, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (A * S₀ * Aᵀ) *ᵥ t.ofLp + t.ofLp ⬝ᵥ S₁ *ᵥ t.ofLp =
      t.ofLp ⬝ᵥ (1 : Matrix κ κ ℝ) *ᵥ t.ofLp := by
    rw [← hsum, Matrix.add_mulVec, dotProduct_add]
  push_cast
  have hquad_c : ((t.ofLp ⬝ᵥ (A * S₀ * Aᵀ) *ᵥ t.ofLp : ℝ) : ℂ) +
      ((t.ofLp ⬝ᵥ S₁ *ᵥ t.ofLp : ℝ) : ℂ) =
      ((t.ofLp ⬝ᵥ (1 : Matrix κ κ ℝ) *ᵥ t.ofLp : ℝ) : ℂ) := by
    exact_mod_cast hquad
  linear_combination -hquad_c / 2

/-- **Linear-Gaussian channel degradation inequality**: if `Z₀ ~ N(0, S₀)` with `S₀` positive
definite and `Z ~ N(0, I)` are each independent of `(M, S)`, and `A` satisfies
`(1 - A * S₀ * Aᵀ).PosDef`, then the degraded linear-Gaussian channel `Y = (A * H₀) S + Z` has
no greater mutual information with `M` than `Y₀ = H₀ S + Z₀`:
`mutualInfoRV M (fun ω ↦ (A * H₀).toEuclideanLin (S ω) + Z ω) P ≤
  mutualInfoRV M (fun ω ↦ H₀.toEuclideanLin (S ω) + Z₀ ω) P`. -/
theorem mutualInfoRV_linear_gaussian_degraded_le
    {ι κ d α Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M)
    {S : Ω → EuclideanSpace ℝ ι} (hS : Measurable S)
    (H₀ : Matrix d ι ℝ)
    {Z₀ : Ω → EuclideanSpace ℝ d} (hZ₀ : Measurable Z₀)
    {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (hZ₀law : P.map Z₀ = multivariateGaussian 0 S₀)
    (hindep₀ : IndepFun (fun ω ↦ (M ω, S ω)) Z₀ P)
    (A : Matrix κ d ℝ) (hA : (1 - A * S₀ * Aᵀ).PosDef)
    {Z : Ω → EuclideanSpace ℝ κ} (hZ : Measurable Z)
    (hZlaw : P.map Z = multivariateGaussian 0 1)
    (hindep : IndepFun (fun ω ↦ (M ω, S ω)) Z P) :
    mutualInfoRV M (fun ω ↦ (A * H₀).toEuclideanLin (S ω) + Z ω) P ≤
      mutualInfoRV M (fun ω ↦ H₀.toEuclideanLin (S ω) + Z₀ ω) P := by
  let Sξ : Matrix κ κ ℝ := 1 - A * S₀ * Aᵀ
  let Ω' := Ω × EuclideanSpace ℝ κ
  let P' : Measure Ω' := P.prod (multivariateGaussian 0 Sξ)
  let M' : Ω' → α := M ∘ Prod.fst
  let S' : Ω' → EuclideanSpace ℝ ι := S ∘ Prod.fst
  let Z₀' : Ω' → EuclideanSpace ℝ d := Z₀ ∘ Prod.fst
  let ξ : Ω' → EuclideanSpace ℝ κ := Prod.snd
  let Y₀' : Ω' → EuclideanSpace ℝ d := fun ω' ↦ H₀.toEuclideanLin (S' ω') + Z₀' ω'
  let Y' : Ω' → EuclideanSpace ℝ κ := fun ω' ↦ A.toEuclideanLin (Y₀' ω') + ξ ω'
  have hM' : Measurable M' := hM.comp measurable_fst
  have hS' : Measurable S' := hS.comp measurable_fst
  have hZ₀' : Measurable Z₀' := hZ₀.comp measurable_fst
  have hξ : Measurable ξ := measurable_snd
  have hY₀' : Measurable Y₀' := by fun_prop
  have hY' : Measurable Y' := by fun_prop
  have hY'_eq : Y' = fun ω' ↦ (A * H₀).toEuclideanLin (S' ω') +
      (A.toEuclideanLin (Z₀' ω') + ξ ω') := by
    funext ω'
    simp only [Y', Y₀', map_add, toEuclideanLin_mul]
    abel
  have hlaw_eq : P.map (fun ω ↦ (M ω, (A * H₀).toEuclideanLin (S ω) + Z ω)) =
      P'.map (fun ω' ↦ (M' ω', Y' ω')) := by
    let μMS := P.map (fun ω ↦ (M ω, S ω))
    have hμMS_prob : IsProbabilityMeasure μMS :=
      isProbabilityMeasure_map_of_measurable (hM.prodMk hS)
    have hind₀_map : P.map (fun ω ↦ ((M ω, S ω), Z₀ ω)) = μMS.prod (multivariateGaussian 0 S₀) := by
      rw [← hZ₀law]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hM.prodMk hS).aemeasurable hZ₀.aemeasurable).mp
        hindep₀
    have hind_map : P.map (fun ω ↦ ((M ω, S ω), Z ω)) = μMS.prod (multivariateGaussian 0 1) := by
      rw [← hZlaw]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hM.prodMk hS).aemeasurable hZ.aemeasurable).mp
        hindep
    let g₁ : Ω' → (α × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ d × EuclideanSpace ℝ κ) :=
      fun ω' ↦ ((M' ω', S' ω'), (Z₀' ω', ξ ω'))
    have hg₁ : Measurable g₁ := ((hM'.prodMk hS').prodMk (hZ₀'.prodMk hξ))
    have hmap_g₁ : P'.map g₁ =
        μMS.prod ((multivariateGaussian 0 S₀).prod (multivariateGaussian 0 Sξ)) := by
      have hg₁_comp : g₁ =
          MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω ↦ ((M ω, S ω), Z₀ ω)) id := rfl
      rw [hg₁_comp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
          (((hM.prodMk hS).prodMk hZ₀).prodMap measurable_id),
        ← Measure.map_prod_map P (multivariateGaussian 0 Sξ)
          ((hM.prodMk hS).prodMk hZ₀) measurable_id,
        Measure.map_id, hind₀_map, map_prodAssoc_prod]
    let g₂ : Ω' → (α × EuclideanSpace ℝ ι) × EuclideanSpace ℝ κ :=
      fun ω' ↦ ((M' ω', S' ω'), A.toEuclideanLin (Z₀' ω') + ξ ω')
    have hmap_g₂ : P'.map g₂ = P.map (fun ω ↦ ((M ω, S ω), Z ω)) := by
      let addLin : EuclideanSpace ℝ d × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
        fun q ↦ A.toEuclideanLin q.1 + q.2
      have haddLin : Measurable addLin := by fun_prop
      have hg₂_comp : g₂ = Prod.map id addLin ∘ g₁ := rfl
      rw [hg₂_comp, ← Measure.map_map (measurable_id.prodMap haddLin) hg₁, hmap_g₁,
        ← Measure.map_prod_map μMS ((multivariateGaussian 0 S₀).prod (multivariateGaussian 0 Sξ))
          measurable_id haddLin,
        Measure.map_id,
        map_add_toEuclideanLin_multivariateGaussian hS₀.posSemidef A hA.posSemidef
          (add_sub_cancel (A * S₀ * Aᵀ) 1),
        ← hind_map]
    let outMap : (α × EuclideanSpace ℝ ι) × EuclideanSpace ℝ κ → α × EuclideanSpace ℝ κ :=
      fun q ↦ (q.1.1, (A * H₀).toEuclideanLin q.1.2 + q.2)
    have houtMap : Measurable outMap := by fun_prop
    have hleft : (fun ω ↦ (M ω, (A * H₀).toEuclideanLin (S ω) + Z ω)) =
        outMap ∘ fun ω ↦ ((M ω, S ω), Z ω) := rfl
    have hright : (fun ω' ↦ (M' ω', Y' ω')) = outMap ∘ g₂ := by
      rw [hY'_eq]
      rfl
    rw [hleft, hright, ← Measure.map_map houtMap ((hM.prodMk hS).prodMk hZ),
      ← Measure.map_map houtMap (by fun_prop), hmap_g₂]
  have hstep1 : mutualInfoRV M (fun ω ↦ (A * H₀).toEuclideanLin (S ω) + Z ω) P =
      mutualInfoRV M' Y' P' :=
    mutualInfoRV_eq_of_map_eq hlaw_eq
  have hstep2 : mutualInfoRV M' Y' P' ≤ mutualInfoRV M' (fun ω' ↦ (Y₀' ω', ξ ω')) P' := by
    have hY'_comp : Y' =
        (fun q : EuclideanSpace ℝ d × EuclideanSpace ℝ κ ↦ A.toEuclideanLin q.1 + q.2) ∘
          fun ω' ↦ (Y₀' ω', ξ ω') := rfl
    rw [hY'_comp]
    exact mutualInfoRV_comp_le hM'.aemeasurable (hY₀'.prodMk hξ).aemeasurable
      measurable_id (by fun_prop)
  have hstep3 : mutualInfoRV M' (fun ω' ↦ (Y₀' ω', ξ ω')) P' = mutualInfoRV M' Y₀' P' := by
    refine mutualInfoRV_append_indepFun hM' hY₀' hξ ?_
    exact indepFun_prod (X := fun ω ↦ (M ω, H₀.toEuclideanLin (S ω) + Z₀ ω))
      (Y := id) (by fun_prop) measurable_id
  have hstep4 : mutualInfoRV M' Y₀' P' =
      mutualInfoRV M (fun ω ↦ H₀.toEuclideanLin (S ω) + Z₀ ω) P := by
    refine mutualInfoRV_eq_of_map_eq ?_
    have hcomp : (fun ω' : Ω' ↦ (M' ω', Y₀' ω')) =
        (fun ω ↦ (M ω, H₀.toEuclideanLin (S ω) + Z₀ ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  exact hstep1.trans_le (hstep2.trans (hstep3.trans hstep4).le)

private lemma indepFun_prod_comp_of_indepFun {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {Z : Ω → β} {f₁ : β → γ} {f₂ : β → δ}
    (hU : Measurable U) (hZ : Measurable Z) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hUZ : IndepFun U Z P) (hff : IndepFun (f₁ ∘ Z) (f₂ ∘ Z) P) :
    IndepFun (fun ω ↦ (U ω, f₁ (Z ω))) (f₂ ∘ Z) P := by
  have hind_UZ : P.map (fun ω ↦ (U ω, Z ω)) = (P.map U).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable).mp hUZ
  have hind_ff : P.map (fun ω ↦ (f₁ (Z ω), f₂ (Z ω))) =
      (P.map (f₁ ∘ Z)).prod (P.map (f₂ ∘ Z)) :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (hf₁.comp hZ).aemeasurable (hf₂.comp hZ).aemeasurable).mp hff
  let fZ : β → γ × δ := fun z ↦ (f₁ z, f₂ z)
  have hfZ : Measurable fZ := hf₁.prodMk hf₂
  have hfZ_map : (P.map Z).map fZ = (P.map (f₁ ∘ Z)).prod (P.map (f₂ ∘ Z)) := by
    rw [Measure.map_map hfZ hZ]
    exact hind_ff
  have hU_prob : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_of_measurable hU
  have hZ_prob : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_measurable hZ
  have hf₁_prob : IsProbabilityMeasure (P.map (f₁ ∘ Z)) :=
    isProbabilityMeasure_map_of_measurable (hf₁.comp hZ)
  have hf₂_prob : IsProbabilityMeasure (P.map (f₂ ∘ Z)) :=
    isProbabilityMeasure_map_of_measurable (hf₂.comp hZ)
  have hassoc_symm :
      ((P.map U).prod ((P.map (f₁ ∘ Z)).prod (P.map (f₂ ∘ Z)))).map
        MeasurableEquiv.prodAssoc.symm =
      ((P.map U).prod (P.map (f₁ ∘ Z))).prod (P.map (f₂ ∘ Z)) := by
    rw [← map_prodAssoc_prod (P.map U) (P.map (f₁ ∘ Z)) (P.map (f₂ ∘ Z)),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    have hid : (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc :
        (α × γ) × δ → (α × γ) × δ) = id := by
      ext x <;> rfl
    rw [hid, Measure.map_id]
  have htriple : P.map (fun ω ↦ ((U ω, f₁ (Z ω)), f₂ (Z ω))) =
      (P.map (fun ω ↦ (U ω, f₁ (Z ω)))).prod (P.map (f₂ ∘ Z)) := by
    have h1 : (fun ω ↦ ((U ω, f₁ (Z ω)), f₂ (Z ω))) =
        MeasurableEquiv.prodAssoc.symm ∘ Prod.map id fZ ∘ fun ω ↦ (U ω, Z ω) := rfl
    have h2 : (fun ω ↦ (U ω, f₁ (Z ω))) = Prod.map id f₁ ∘ fun ω ↦ (U ω, Z ω) := rfl
    rw [h1, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        ((measurable_id.prodMap hfZ).comp (hU.prodMk hZ)),
      ← Measure.map_map (measurable_id.prodMap hfZ) (hU.prodMk hZ),
      hind_UZ, ← Measure.map_prod_map (P.map U) (P.map Z) measurable_id hfZ,
      Measure.map_id, hfZ_map, hassoc_symm, h2,
      ← Measure.map_map (measurable_id.prodMap hf₁) (hU.prodMk hZ),
      hind_UZ, ← Measure.map_prod_map (P.map U) (P.map Z) measurable_id hf₁,
      Measure.map_id, Measure.map_map hf₁ hZ]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (hU.prodMk (hf₁.comp hZ)).aemeasurable (hf₂.comp hZ).aemeasurable).mpr htriple

private lemma exists_range_orthonormal_matrix {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) :
    ∃ (d : ℕ) (Qmat : Matrix κ (Fin d) ℝ),
      d = H.rank ∧ Qmatᵀ * Qmat = 1 ∧
      (∀ x : EuclideanSpace ℝ ι,
        Qmat.toEuclideanLin (Qmatᵀ.toEuclideanLin (H.toEuclideanLin x)) = H.toEuclideanLin x) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), ‖Qmat.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2) := by
  let K : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.range H.toEuclideanLin
  let d : ℕ := Module.finrank ℝ K
  let b : OrthonormalBasis (Fin d) ℝ K := stdOrthonormalBasis ℝ K
  let Qmat : Matrix κ (Fin d) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ κ) i
  have hQmatT_mul_Qmat : Qmatᵀ * Qmat = 1 := by
    ext j₁ j₂
    have horth := b.inner_eq_ite j₁ j₂
    rw [Submodule.coe_inner, PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    rw [Matrix.mul_apply, Matrix.one_apply, ← horth]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Qmat, Matrix.of_apply]
    exact mul_comm _ _
  refine ⟨d, Qmat, (Matrix.rank_eq_finrank_range_toEuclideanLin H).symm, hQmatT_mul_Qmat, ?_, ?_⟩
  · intro x
    have hQmat_apply : ∀ u : EuclideanSpace ℝ (Fin d),
        Qmat.toEuclideanLin u = ∑ j : Fin d, u j • (b j : EuclideanSpace ℝ κ) := fun u ↦ by
      ext i
      dsimp only [Qmat, Matrix.toEuclideanLin]
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hQmatT_apply : ∀ (y : EuclideanSpace ℝ κ) (j : Fin d),
        (Qmatᵀ.toEuclideanLin y) j = ⟪(b j : EuclideanSpace ℝ κ), y⟫ := fun y j ↦ by
      change (Qmatᵀ *ᵥ y.ofLp) j = ⟪(b j : EuclideanSpace ℝ κ), y⟫
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Qmat]
      simp only [Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    have hproj : Qmat.toEuclideanLin (Qmatᵀ.toEuclideanLin (H.toEuclideanLin x)) =
        K.starProjection (H.toEuclideanLin x) := by
      rw [hQmat_apply, OrthonormalBasis.starProjection_eq_sum_rankOne b,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQmatT_apply (H.toEuclideanLin x) j, InnerProductSpace.rankOne_apply]
    exact hproj.trans (Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩)
  · intro u
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul,
      hQmatT_mul_Qmat, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma sq_norm_toEuclideanLin_le_frobenius {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖H.toEuclideanLin x‖ ^ 2 ≤ (∑ i, ∑ j, (H i j) ^ 2) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcs : ∀ i : κ, ‖(H.toEuclideanLin x) i‖ ^ 2 ≤
      (∑ j : ι, (H i j) ^ 2) * ∑ j : ι, (x j) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    have happly : (H.toEuclideanLin x) i = ∑ j : ι, H i j * x j := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [happly]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ H i j) (fun j ↦ x j)
  calc
    ∑ i : κ, ‖(H.toEuclideanLin x) i‖ ^ 2
        ≤ ∑ i : κ, (∑ j : ι, (H i j) ^ 2) * ∑ j : ι, (x j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
    _ = (∑ i : κ, ∑ j : ι, (H i j) ^ 2) * ∑ j : ι, (x j) ^ 2 :=
          (Finset.sum_mul Finset.univ _ _).symm
    _ = (∑ i : κ, ∑ j : ι, (H i j) ^ 2) * ‖x‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]

/-- **Rank-constrained linear-Gaussian mutual-information upper bound**: if `H : Matrix κ ι ℝ`
has `H.rank ≤ r`, `Z ~ multivariateGaussian 0 1` is independent of `(M, S)`, and
`∫ ω, ‖S ω‖ ^ 2 ∂P ≤ Q` (`0 ≤ Q`), then
`mutualInfoRV M (fun ω ↦ H.toEuclideanLin (S ω) + Z ω) P ≤
  ENNReal.ofReal ((r : ℝ) * gaussianCapacityNats ((∑ i, ∑ j, (H i j) ^ 2) * Q))`. -/
theorem mutualInfoRV_rank_gaussian_le
    {ι κ α Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M)
    {S : Ω → EuclideanSpace ℝ ι} (hS : Measurable S)
    (H : Matrix κ ι ℝ) {r : ℕ} (hr : H.rank ≤ r)
    {Z : Ω → EuclideanSpace ℝ κ} (hZ : Measurable Z)
    (hZlaw : P.map Z = multivariateGaussian 0 1)
    (hindep : IndepFun (fun ω ↦ (M ω, S ω)) Z P)
    {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hS2 : MemLp S 2 P)
    (hSQ : (∫ ω, ‖S ω‖ ^ 2 ∂P) ≤ Q) :
    mutualInfoRV M (fun ω ↦ H.toEuclideanLin (S ω) + Z ω) P ≤
      ENNReal.ofReal ((r : ℝ) * gaussianCapacityNats ((∑ i, ∑ j, (H i j) ^ 2) * Q)) := by
  rcases exists_range_orthonormal_matrix H with
    ⟨d, Qmat, hd_eq, hQmatT_mul_Qmat, hrange_fix, hQmat_norm_sq⟩
  let Pperp : Matrix κ κ ℝ := 1 - Qmat * Qmatᵀ
  let Zproj : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Qmatᵀ.toEuclideanLin (Z ω)
  let Zperp : Ω → EuclideanSpace ℝ κ := fun ω ↦ Pperp.toEuclideanLin (Z ω)
  let Yred : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (Qmatᵀ * H).toEuclideanLin (S ω) + Zproj ω
  have hZproj : Measurable Zproj := by fun_prop
  have hZperp : Measurable Zperp := by fun_prop
  have hYred : Measurable Yred := by fun_prop
  have hY_decomp : (fun ω ↦ H.toEuclideanLin (S ω) + Z ω) =
      fun ω ↦ Qmat.toEuclideanLin (Yred ω) + Zperp ω := by
    funext ω
    simp only [Yred, Zproj, Zperp, Pperp, map_add, map_sub, LinearMap.sub_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, toEuclideanLin_mul, hrange_fix]
    abel
  have hind_Z : IndepFun Zproj Zperp P := by
    have hZ_law : HasLaw Z (multivariateGaussian 0 1) P := ⟨hZ.aemeasurable, hZlaw⟩
    rw [indepFun_matrix_of_hasLaw_multivariateGaussian_iff Matrix.PosSemidef.one hZ_law
      Qmatᵀ Pperp]
    have hPperpT : (Pperp)ᵀ = Pperp := by
      simp [Pperp, Matrix.transpose_sub, Matrix.transpose_mul]
    rw [hPperpT, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hQmatT_mul_Qmat, Matrix.one_mul, sub_self]
  have hind_Yred_Zperp : IndepFun (fun ω ↦ (M ω, Yred ω)) Zperp P := by
    have hind_UZproj := indepFun_prod_comp_of_indepFun (hM.prodMk hS) hZ
      (by fun_prop : Measurable Qmatᵀ.toEuclideanLin)
      (by fun_prop : Measurable Pperp.toEuclideanLin) hindep hind_Z
    have hcomp : (fun ω ↦ (M ω, Yred ω)) =
        (fun q : (α × EuclideanSpace ℝ ι) × EuclideanSpace ℝ (Fin d) ↦
          (q.1.1, (Qmatᵀ * H).toEuclideanLin q.1.2 + q.2)) ∘
        fun ω ↦ ((M ω, S ω), Zproj ω) := rfl
    rw [hcomp]
    exact hind_UZproj.comp (by fun_prop) measurable_id
  have hmi_red : mutualInfoRV M (fun ω ↦ H.toEuclideanLin (S ω) + Z ω) P ≤
      mutualInfoRV M Yred P := by
    rw [hY_decomp]
    let gProj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
      fun q ↦ Qmat.toEuclideanLin q.1 + q.2
    have hcomp : (fun ω ↦ Qmat.toEuclideanLin (Yred ω) + Zperp ω) =
        gProj ∘ fun ω ↦ (Yred ω, Zperp ω) := rfl
    calc
      mutualInfoRV M (fun ω ↦ Qmat.toEuclideanLin (Yred ω) + Zperp ω) P
          = mutualInfoRV M (gProj ∘ fun ω ↦ (Yred ω, Zperp ω)) P := by rw [hcomp]
      _ ≤ mutualInfoRV M (fun ω ↦ (Yred ω, Zperp ω)) P :=
            mutualInfoRV_comp_le hM.aemeasurable (hYred.prodMk hZperp).aemeasurable
              measurable_id (by fun_prop)
      _ = mutualInfoRV M Yred P :=
            mutualInfoRV_append_indepFun hM hYred hZperp hind_Yred_Zperp
  let Sred : Ω → (Fin d → ℝ) := fun ω ↦ ((Qmatᵀ * H).toEuclideanLin (S ω)).ofLp
  let Zred : Ω → (Fin d → ℝ) := fun ω ↦ (Zproj ω).ofLp
  have hSred : Measurable Sred := by fun_prop
  have hZred : Measurable Zred := by fun_prop
  have hZred_law : P.map Zred = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    have hZproj_law : P.map Zproj = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have hcomp : Zproj = (fun z : EuclideanSpace ℝ κ ↦ Qmatᵀ.toEuclideanLin z + 0) ∘ Z := by
        funext ω
        simp [Zproj]
      rw [hcomp, ← Measure.map_map (by fun_prop) hZ, hZlaw,
        map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ) Matrix.PosSemidef.one Qmatᵀ 0,
        map_zero, zero_add, Matrix.mul_one, Matrix.transpose_transpose, hQmatT_mul_Qmat]
    rw [multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))] at hZproj_law
    have hZred_comp : Zred = WithLp.ofLp ∘ Zproj := rfl
    rw [hZred_comp, ← Measure.map_map (WithLp.measurable_ofLp 2 _) hZproj, hZproj_law,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
    rw [hid, Measure.map_id]
    simp [PiLp.zero_apply]
  have hindep_red : IndepFun (fun ω ↦ (M ω, Sred ω)) Zred P := by
    have h1 : (fun ω ↦ (M ω, Sred ω)) =
        Prod.map id (WithLp.ofLp ∘ (Qmatᵀ * H).toEuclideanLin) ∘ fun ω ↦ (M ω, S ω) := rfl
    have h2 : Zred = (WithLp.ofLp ∘ Qmatᵀ.toEuclideanLin) ∘ Z := rfl
    rw [h1, h2]
    exact hindep.comp (measurable_id.prodMap (by fun_prop)) (by fun_prop)
  let Qred : Fin d → ℝ := fun j ↦ ∫ ω, (Sred ω j) ^ 2 ∂P
  have hQred0 : ∀ j, 0 ≤ Qred j := fun j ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hSred2 : ∀ j, MemLp (fun ω ↦ Sred ω j) 2 P := fun j ↦ by
    have hcomp : (fun ω ↦ Sred ω j) =
        (EuclideanSpace.proj (𝕜 := ℝ) j) ∘
          (Qmatᵀ * H).toEuclideanLin.toContinuousLinearMap ∘ S := rfl
    rw [hcomp]
    exact (hS2.continuousLinearMap_comp
      (Qmatᵀ * H).toEuclideanLin.toContinuousLinearMap).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hpi := mutualInfoRV_pi_add_gaussian_le hM hSred hZred (fun _ ↦ zero_lt_one)
    hZred_law hindep_red hQred0 hSred2 (fun _ ↦ le_rfl)
  have hmi_red' : mutualInfoRV M Yred P =
      mutualInfoRV M (fun ω j ↦ Sred ω j + Zred ω j) P := by
    have hSredZred : Measurable (fun ω j ↦ Sred ω j + Zred ω j) :=
      Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp hSred).add ((measurable_pi_apply j).comp hZred)
    have hcomp1 : (fun ω ↦ (M ω, fun j ↦ Sred ω j + Zred ω j)) =
        Prod.map id WithLp.ofLp ∘ fun ω ↦ (M ω, Yred ω) := by
      funext ω
      exact Prod.ext rfl (funext fun j ↦ by simp [Sred, Zred, Yred])
    have hcomp2 : (fun ω ↦ (M ω, Yred ω)) =
        Prod.map id (WithLp.toLp 2) ∘ fun ω ↦ (M ω, fun j ↦ Sred ω j + Zred ω j) := by
      funext ω
      exact Prod.ext rfl (by ext j; simp [Sred, Zred, Yred])
    rw [mutualInfoRV_def, mutualInfoRV_def]
    refine le_antisymm ?_ ?_
    · rw [hcomp2, ← Measure.map_map (measurable_id.prodMap (WithLp.measurable_toLp 2 _))
        (hM.prodMk hSredZred)]
      exact mutualInfo_map_prodMap_le _ measurable_id (WithLp.measurable_toLp 2 _)
    · rw [hcomp1, ← Measure.map_map (measurable_id.prodMap (WithLp.measurable_ofLp 2 _))
        (hM.prodMk hYred)]
      exact mutualInfo_map_prodMap_le _ measurable_id (WithLp.measurable_ofLp 2 _)
  have hsum_Qred : ∑ j : Fin d, Qred j ≤ (∑ i, ∑ j, (H i j) ^ 2) * Q := by
    have hint_sum : ∑ j : Fin d, Qred j = ∫ ω, ∑ j : Fin d, (Sred ω j) ^ 2 ∂P :=
      (integral_finsetSum Finset.univ fun j _ ↦ (hSred2 j).integrable_sq).symm
    have hpt_le : ∀ ω : Ω, (∑ j : Fin d, (Sred ω j) ^ 2) ≤
        (∑ i, ∑ j, (H i j) ^ 2) * ‖S ω‖ ^ 2 := fun ω ↦ by
      have hnorm_red : (∑ j : Fin d, (Sred ω j) ^ 2) =
          ‖(Qmatᵀ * H).toEuclideanLin (S ω)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      have hnorm_H : ‖(Qmatᵀ * H).toEuclideanLin (S ω)‖ ^ 2 = ‖H.toEuclideanLin (S ω)‖ ^ 2 := by
        rw [← hQmat_norm_sq ((Qmatᵀ * H).toEuclideanLin (S ω)), toEuclideanLin_mul,
          hrange_fix (S ω)]
      rw [hnorm_red, hnorm_H]
      exact sq_norm_toEuclideanLin_le_frobenius H (S ω)
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, (Sred ω j) ^ 2) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hSred2 j).integrable_sq
    have hrhs_int : Integrable (fun ω ↦ (∑ i, ∑ j, (H i j) ^ 2) * ‖S ω‖ ^ 2) P :=
      ((memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).mp hS2).const_mul _
    calc
      ∑ j : Fin d, Qred j
          = ∫ ω, ∑ j : Fin d, (Sred ω j) ^ 2 ∂P := hint_sum
      _ ≤ ∫ ω, (∑ i, ∑ j, (H i j) ^ 2) * ‖S ω‖ ^ 2 ∂P :=
            integral_mono hsum_int hrhs_int hpt_le
      _ = (∑ i, ∑ j, (H i j) ^ 2) * ∫ ω, ‖S ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (∑ i, ∑ j, (H i j) ^ 2) * Q :=
            mul_le_mul_of_nonneg_left hSQ
              (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hcap_le : (∑ j : Fin d, gaussianCapacityNats (Qred j / ((1 : ℝ≥0) : ℝ))) ≤
      (r : ℝ) * gaussianCapacityNats ((∑ i, ∑ j, (H i j) ^ 2) * Q) := by
    simp only [NNReal.coe_one, div_one]
    set A : ℝ := (∑ i, ∑ j, (H i j) ^ 2) * Q
    have hA0 : 0 ≤ A :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hQ0
    rcases eq_or_ne d 0 with rfl | hd_ne
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg r) (gaussianCapacityNats_nonneg hA0)
    · have hd_one_le : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd_ne
      have hj := sum_gaussianCapacityNats_le hQred0 hsum_Qred
      simp only [Fintype.card_fin] at hj
      have hinv_le : (d : ℝ)⁻¹ * A ≤ A := by
        calc
          (d : ℝ)⁻¹ * A ≤ 1 * A :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd_one_le) hA0
          _ = A := one_mul A
      have hmono := gaussianCapacityNats_monoOn (mul_nonneg (by positivity) hA0) hA0 hinv_le
      have hdr : (d : ℝ) ≤ r := by exact_mod_cast hd_eq ▸ hr
      calc
        ∑ j : Fin d, gaussianCapacityNats (Qred j)
            ≤ (d : ℝ) * gaussianCapacityNats ((d : ℝ)⁻¹ * A) := hj
        _ ≤ (d : ℝ) * gaussianCapacityNats A :=
            mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg d)
        _ ≤ (r : ℝ) * gaussianCapacityNats A :=
            mul_le_mul_of_nonneg_right hdr (gaussianCapacityNats_nonneg hA0)
  exact hmi_red.trans (hmi_red'.trans_le (hpi.trans (ENNReal.ofReal_le_ofReal hcap_le)))

end LinearGaussianConverse

/-! ### 5. Domain-authentic non-vacuity witnesses -/

section ConverseWitnesses

/-- Non-vacuity witness for `one_sub_awgnAvgBlockError_mul_log_le` and
`one_sub_awgnMaxBlockError_mul_log_le` on the standard unit-noise AWGN channel with `n = 2`,
`M = 2`, `P = 1`, and the antipodal repetition code `antipodalBlockCode 2 zero_le_one`. -/
private theorem exists_awgn_converse_nonvacuous :
    ∃ (W : GaussianChannel) (n M : ℕ) (P : ℝ) (C : PowerBlockCode n M P),
      0 < W.noiseVar ∧ 1 ≤ M ∧ 0 ≤ P ∧
      0 < (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) ∧
      (1 - awgnAvgBlockError W C) * Real.log M - Real.log 2 ≤
        (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) ∧
      (1 - awgnMaxBlockError W C) * Real.log M - Real.log 2 ≤
        (n : ℝ) * gaussianCapacityNats (W.gain ^ 2 * P / (W.noiseVar : ℝ)) := by
  refine ⟨GaussianChannel.standard 1, 2, 2, 1, antipodalBlockCode 2 zero_le_one,
    by simp, by norm_num, zero_le_one, ?_,
    one_sub_awgnAvgBlockError_mul_log_le _ (by simp) (by norm_num) zero_le_one _,
    one_sub_awgnMaxBlockError_mul_log_le _ (by simp) (by norm_num) zero_le_one _⟩
  simp only [GaussianChannel.standard_gain, GaussianChannel.standard_noiseVar,
    NNReal.coe_one, one_pow, mul_one, div_one, Nat.cast_ofNat, gaussianCapacityNats_def]
  have hlog : 0 < Real.log (1 + 1) := Real.log_pos (by norm_num)
  positivity

/-- Non-vacuity witness for `mutualInfoRV_linear_gaussian_degraded_le` and
`mutualInfoRV_rank_gaussian_le` on a rank-1 bivariate Gaussian channel over
`EuclideanSpace ℝ (Fin 2)` with `Bool` message input and nontrivial signal power `Q = 1`. -/
private theorem exists_rank_gaussian_converse_nonvacuous :
    ∃ (P : Measure (Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure P)
      (H : Matrix (Fin 2) (Fin 2) ℝ),
      H.rank = 1 ∧
      0 < (1 : ℝ) * gaussianCapacityNats ((∑ i, ∑ j, (H i j) ^ 2) * 1) ∧
      mutualInfoRV (fun ω ↦ ω.1)
        (fun ω ↦ H.toEuclideanLin ω.2.1 + ω.2.2) P ≤
        ENNReal.ofReal
          ((1 : ℝ) * gaussianCapacityNats ((∑ i, ∑ j, (H i j) ^ 2) * 1)) := by
  let μM : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  have hμM : IsProbabilityMeasure μM := by
    constructor
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul, hhalf, one_smul]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let μS : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (-e0) + (2⁻¹ : ℝ≥0) • Measure.dirac e0
  have hμS : IsProbabilityMeasure μS := by
    constructor
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul, hhalf, one_smul]
  let P : Measure (Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    μM.prod (μS.prod (multivariateGaussian 0 1))
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hH_rank : H.rank = 1 := by
    have hdiag : H = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [hdiag, Matrix.rank_diagonal]
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Fintype.card_subtype]
    rw [Finset.card_eq_one]
    exact ⟨0, by ext i; simp⟩
  let M : Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Bool := fun ω ↦ ω.1
  let S : Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ ω.2.1
  let Z : Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ ω.2.2
  have hM : Measurable M := measurable_fst
  have hS : Measurable S := measurable_fst.comp measurable_snd
  have hZ : Measurable Z := measurable_snd.comp measurable_snd
  have hZlaw : P.map Z = multivariateGaussian 0 1 := by
    have hZ_comp : Z = Prod.snd ∘ Prod.snd := rfl
    rw [hZ_comp, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hindep : IndepFun (fun ω ↦ (M ω, S ω)) Z P := by
    let e : Bool × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ
        (Bool × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) :=
      MeasurableEquiv.prodAssoc.symm
    have hmap_e : P.map e = (μM.prod μS).prod (multivariateGaussian 0 1) := by
      refine MeasurableEquiv.map_measurableEquiv_injective MeasurableEquiv.prodAssoc ?_
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable e.measurable]
      have hid : (MeasurableEquiv.prodAssoc ∘ (e : _ → _)) = id := by
        ext x <;> rfl
      rw [hid, Measure.map_id, map_prodAssoc_prod μM μS (multivariateGaussian 0 1)]
    have h1 : (fun ω ↦ (M ω, S ω)) = Prod.fst ∘ e := rfl
    have h2 : Z = Prod.snd ∘ e := rfl
    rw [h1, h2]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp e.measurable).aemeasurable
      (measurable_snd.comp e.measurable).aemeasurable).mpr (by
        have hcomp : (fun x ↦ ((Prod.fst ∘ e) x, (Prod.snd ∘ e) x)) = e := rfl
        rw [hcomp, ← Measure.map_map measurable_fst e.measurable,
          ← Measure.map_map measurable_snd e.measurable, hmap_e,
          Measure.map_fst_prod, measure_univ, one_smul,
          Measure.map_snd_prod, measure_univ, one_smul])
  have hSmap : P.map S = μS := by
    have hS_comp : S = Prod.fst ∘ Prod.snd := rfl
    rw [hS_comp, ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hS2 : MemLp S 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable]
    have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by fun_prop
    have hint_map : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (P.map S) := by
      rw [hSmap]
      exact (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
        (integrable_dirac (by simp)).smul_measure_nnreal
    exact (integrable_map_measure hnorm_meas.aestronglyMeasurable hS.aemeasurable).mp hint_map
  have hSQ : (∫ ω, ‖S ω‖ ^ 2 ∂P) ≤ 1 := by
    have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by fun_prop
    rw [← integral_map hS.aemeasurable hnorm_meas.aestronglyMeasurable, hSmap,
      integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
        (integrable_dirac (by simp)).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac]
    have he0 : ‖e0‖ = 1 := by
      simp [e0, PiLp.norm_single]
    simp only [norm_neg, he0, one_pow, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat,
      smul_eq_mul]
    norm_num
  have hbound := mutualInfoRV_rank_gaussian_le hM hS H (le_of_eq hH_rank) hZ hZlaw hindep
    zero_le_one hS2 hSQ
  simp only [Nat.cast_one] at hbound
  have hsumH : (∑ i : Fin 2, ∑ j : Fin 2, (H i j) ^ 2) = 1 := by
    simp only [Fin.sum_univ_two, H, Matrix.of_apply]
    norm_num
  refine ⟨P, inferInstance, H, hH_rank, ?_, hbound⟩
  rw [hsumH, mul_one, one_mul, gaussianCapacityNats_def]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

end ConverseWitnesses

end PaperLib.InformationTheory

end
