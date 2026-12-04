module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.ResolventMonomials

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Monoid

/-!
# Multi-Variable Sign-Flip Integral Taylor Identity

Proves the exact 1D and `ℓ`-fold sign-flip integral Taylor identities for symbolic resolvent
monomials evaluated along `multiEntryUpdate X rows cols (signFlipVec S z)` under products of
independent centered entry distributions with finite third moments.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

private lemma foldr_max_norm_nonneg' {p n : ℕ} (L : List (ℂ × ResMonomial p n)) :
    0 ≤ L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0 := by
  induction L with
  | nil => simp
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

private lemma norm_le_foldr_max' {p n : ℕ} (L : List (ℂ × ResMonomial p n)) :
    ∀ t ∈ L, ‖t.1‖ ≤ L.foldr (fun s acc ↦ max ‖s.1‖ acc) 0 := by
  induction L with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro t ht; simp only [List.mem_cons] at ht
    rcases ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih t htl).trans (le_max_right _ _)

private def resDetBound (w : ℂ) : ℝ := max 1 (max 1 ‖w‖ / w.im)

private lemma one_le_resDetBound (w : ℂ) : 1 ≤ resDetBound w := le_max_left _ _

private lemma norm_linearizedResolvent_le_resDetBound {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : 0 < w.im) (a b : Fin p ⊕ Fin n) :
    ‖linearizedResolvent Y w a b‖ ≤ resDetBound w :=
  (norm_linearizedResolvent_apply_le Y hw a b).trans (le_max_right _ _)

private lemma norm_evalLinComb_det_le {p n k : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : 0 < w.im) (L : List (ℂ × ResMonomial p n))
    (hk : ∀ t ∈ L, t.2.length = k) :
    ‖evalLinComb Y w L‖ ≤
      (L.length : ℝ) * L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0 * resDetBound w ^ k := by
  have hB1 := one_le_resDetBound w
  simpa using norm_evalLinComb_le Y w id L (foldr_max_norm_nonneg' L)
    (zero_le_one.trans hB1) le_rfl hB1 (Nat.zero_le k)
    (fun t ht ↦ ⟨norm_le_foldr_max' L t ht, hk t ht, Nat.zero_le _⟩)
    (norm_linearizedResolvent_le_resDetBound Y hw)
    (fun a b _ ↦ norm_linearizedResolvent_le_resDetBound Y hw a b)

private lemma norm_evalLinComb_deriv3_det_le {p n k : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) {w : ℂ} (hw : 0 < w.im) (L : List (ℂ × ResMonomial p n))
    (hk : ∀ t ∈ L, t.2.length = k) (u : ℂ) :
    ‖evalLinComb Y w (deriv3LinComb i μ u L)‖ ≤
      ((8 * (k + 2) * (k + 1) * k * L.length : ℝ) *
        L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0 * resDetBound w ^ (k + 3)) * ‖u‖ ^ 3 := by
  have hB1 := one_le_resDetBound w
  let rep0 : Fin p ⊕ Fin n → Fin p ⊕ Fin n := fun _ ↦ Sum.inl i
  obtain ⟨hlen, hinv⟩ := deriv3LinComb_invariants rep0 rfl u (k := k) (c₀ := 0)
    (C := L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0)
    (foldr_max_norm_nonneg' L) (fun s hs ↦ ⟨norm_le_foldr_max' L s hs, hk s hs, Nat.zero_le _⟩)
  have hnb := norm_evalLinComb_le Y w rep0 (deriv3LinComb i μ u L)
    (mul_nonneg (foldr_max_norm_nonneg' L) (pow_nonneg (norm_nonneg u) 3))
    (zero_le_one.trans hB1) le_rfl hB1 (Nat.zero_le _) hinv
    (norm_linearizedResolvent_le_resDetBound Y hw)
    (fun a b _ ↦ norm_linearizedResolvent_le_resDetBound Y hw a b)
  refine hnb.trans_eq ?_; rw [hlen, pow_zero, mul_one, Nat.sub_zero]; push_cast; ring

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  refine Finset.induction_on s (by simp) ?_ hf
  intro a s' ha ih hfa
  have heq : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
    ext x; exact Finset.sum_insert ha
  rw [heq]
  exact (hfa a (Finset.mem_insert_self a s')).add
    (ih fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  refine Finset.induction_on s (by simp) ?_ hf
  intro a s' ha ih hfa
  have heq : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
    ext x; exact Finset.sum_insert ha
  rw [heq, Finset.sum_insert ha, integral_add (hfa a (Finset.mem_insert_self a s'))
    (integrable_finset_sum_complex s' fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi))]
  congr 1; exact ih fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi)

private def prodProdProdCommEquiv (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  (((MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ α × (β × (γ × δ))).trans
    ((MeasurableEquiv.refl α).prodCongr
      ((((MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ β × (γ × δ)).symm.trans
        ((MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β).prodCongr (MeasurableEquiv.refl δ))).trans
        (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ γ × (β × δ)))))).trans
    (MeasurableEquiv.prodAssoc : (α × γ) × (β × δ) ≃ᵐ α × (γ × (β × δ))).symm)

private lemma measurePreserving_prodProdProdCommEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (prodProdProdCommEquiv α β γ δ)
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ _)
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
    measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2a : MeasurePreserving (MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ _).symm
      (μ₂.prod (μ₃.prod μ₄)) ((μ₂.prod μ₃).prod μ₄) :=
    (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
  have h2b : MeasurePreserving
      ((MeasurableEquiv.prodComm : β × γ ≃ᵐ _).prodCongr (MeasurableEquiv.refl δ))
      ((μ₂.prod μ₃).prod μ₄) ((μ₃.prod μ₂).prod μ₄) :=
    (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄)
  have h2c : MeasurePreserving (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ _)
      ((μ₃.prod μ₂).prod μ₄) (μ₃.prod (μ₂.prod μ₄)) :=
    measurePreserving_prodAssoc μ₃ μ₂ μ₄
  have h2 : MeasurePreserving ((MeasurableEquiv.refl α).prodCongr
        ((((MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ _).symm.trans
          ((MeasurableEquiv.prodComm : β × γ ≃ᵐ _).prodCongr (MeasurableEquiv.refl δ))).trans
          (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ _))))
      (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) (μ₁.prod (μ₃.prod (μ₂.prod μ₄))) :=
    (MeasurePreserving.id μ₁).prod (h2c.comp (h2b.comp h2a))
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × γ) × (β × δ) ≃ᵐ _).symm
      (μ₁.prod (μ₃.prod (μ₂.prod μ₄))) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) :=
    (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact h3.comp (h2.comp h1)

/-- 1D sign-flip integral Taylor identity for a uniform-length linear combination `L` on a single
centered coordinate measure `ν`. -/
theorem integral_signFlip_one {p n k : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) {w : ℂ} (hw : 0 < w.im)
    (L : List (ℂ × ResMonomial p n)) (hk : ∀ t ∈ L, t.2.length = k)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hmean : ∫ z, z ∂ν = 0)
    (h3 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) ν) :
    ∫ z : ℂ, (evalLinComb (singleEntryUpdate X i μ z 1) w L -
        evalLinComb (singleEntryUpdate X i μ (-z) 1) w L) ∂ν =
      (2 : ℂ)⁻¹ * ∫ t : ℝ, (((1 - t) ^ 2 : ℝ) : ℂ) *
        ∫ z : ℂ, (evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L) -
          evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) ∂ν
        ∂unitIccMeasure := by
  have hpt (z : ℂ) :
      evalLinComb (singleEntryUpdate X i μ z 1) w L -
        evalLinComb (singleEntryUpdate X i μ (-z) 1) w L =
      2 * evalLinComb X w (derivLinComb i μ z L) +
      (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) *
        (evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L) -
          evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) := by
    have hpos := taylor_three_of_hasDerivAt
      (f₀ := fun t ↦ evalLinComb (singleEntryUpdate X i μ z t) w L)
      (f₁ := fun t ↦ evalLinComb (singleEntryUpdate X i μ z t) w (derivLinComb i μ z L))
      (f₂ := fun t ↦ evalLinComb (singleEntryUpdate X i μ z t) w
        (derivLinComb i μ z (derivLinComb i μ z L)))
      (f₃ := fun t ↦ evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L))
      (fun t _ ↦ hasDerivAt_evalLinComb_singleEntryUpdate X i μ z hw L t)
      (fun t _ ↦ hasDerivAt_evalLinComb_singleEntryUpdate X i μ z hw _ t)
      (fun t _ ↦ by
        rw [deriv3LinComb_def]
        exact hasDerivAt_evalLinComb_singleEntryUpdate X i μ z hw _ t)
      (continuous_evalLinComb_singleEntryUpdate X i μ z hw _).continuousOn
    have hneg := taylor_three_of_hasDerivAt
      (f₀ := fun t ↦ evalLinComb (singleEntryUpdate X i μ (-z) t) w L)
      (f₁ := fun t ↦ evalLinComb (singleEntryUpdate X i μ (-z) t) w (derivLinComb i μ (-z) L))
      (f₂ := fun t ↦ evalLinComb (singleEntryUpdate X i μ (-z) t) w
        (derivLinComb i μ (-z) (derivLinComb i μ (-z) L)))
      (f₃ := fun t ↦ evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L))
      (fun t _ ↦ hasDerivAt_evalLinComb_singleEntryUpdate X i μ (-z) hw L t)
      (fun t _ ↦ hasDerivAt_evalLinComb_singleEntryUpdate X i μ (-z) hw _ t)
      (fun t _ ↦ by
        rw [deriv3LinComb_def]
        exact hasDerivAt_evalLinComb_singleEntryUpdate X i μ (-z) hw _ t)
      (continuous_evalLinComb_singleEntryUpdate X i μ (-z) hw _).continuousOn
    simp only [singleEntryUpdate_zero] at hpos hneg
    have hd1 : evalLinComb X w (derivLinComb i μ (-z) L) =
        -evalLinComb X w (derivLinComb i μ z L) := by
      rw [derivLinComb_neg, evalLinComb_map_neg]
    have hd2 : evalLinComb X w (derivLinComb i μ (-z) (derivLinComb i μ (-z) L)) =
        evalLinComb X w (derivLinComb i μ z (derivLinComb i μ z L)) := by
      rw [derivLinComb_neg, derivLinComb_neg, derivLinComb_map_neg,
        evalLinComb_map_neg, evalLinComb_map_neg, neg_neg]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (((1 - t) ^ 2 : ℝ) : ℂ) *
        evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L)) volume 0 1 :=
      ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow 2)).mul
        (continuous_evalLinComb_singleEntryUpdate X i μ z hw _)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (((1 - t) ^ 2 : ℝ) : ℂ) *
        evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) volume 0 1 :=
      ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow 2)).mul
        (continuous_evalLinComb_singleEntryUpdate X i μ (-z) hw _)).intervalIntegrable 0 1
    have hint_sub : (∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) *
          evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L)) -
        (∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) *
          evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) =
        ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) *
          (evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L) -
            evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]; congr 1; ext t; ring
    rw [hpos, hneg, hd1, hd2]
    linear_combination (2 : ℂ)⁻¹ * hint_sub
  obtain ⟨a_lin, b_lin, hlin⟩ := evalLinComb_derivLinComb_eq_lin X i μ w L
  have h1_int : Integrable (fun z : ℂ ↦ z) ν := by
    refine (h3.add (integrable_const (1 : ℝ))).mono' aestronglyMeasurable_id
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases hz : ‖z‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg z) 3]
    · push Not at hz
      have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      have hcb : ‖z‖ ≤ ‖z‖ ^ 3 := by nlinarith
      linarith
  have hconj_int : Integrable (fun z : ℂ ↦ star z) ν := by
    simpa [Complex.star_def] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1_int
  have hlin_int : Integrable (fun z : ℂ ↦ 2 * evalLinComb X w (derivLinComb i μ z L)) ν := by
    simp_rw [hlin]
    exact ((h1_int.const_mul a_lin).add (hconj_int.const_mul b_lin)).const_mul 2
  have hlin_zero : ∫ z : ℂ, 2 * evalLinComb X w (derivLinComb i μ z L) ∂ν = 0 := by
    simp_rw [hlin]
    have hconj : ∫ z : ℂ, star z ∂ν = 0 := by
      have h := Complex.conjCLE.integral_comp_comm (μ := ν) (fun z : ℂ ↦ z)
      simpa [Complex.star_def, hmean] using h
    rw [integral_const_mul, integral_add (h1_int.const_mul a_lin) (hconj_int.const_mul b_lin),
      integral_const_mul, integral_const_mul, hmean, hconj]; ring
  let K_bnd : ℝ := (8 * (k + 2) * (k + 1) * k * L.length : ℝ) *
      L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0 * resDetBound w ^ (k + 3)
  have hbound3 (u : ℂ) (t : ℝ) :
      ‖evalLinComb (singleEntryUpdate X i μ u t) w (deriv3LinComb i μ u L)‖ ≤ K_bnd * ‖u‖ ^ 3 :=
    norm_evalLinComb_deriv3_det_le (singleEntryUpdate X i μ u t) i μ hw L hk u
  let g : ℝ × ℂ → ℂ := fun q ↦
    (((1 - q.1) ^ 2 : ℝ) : ℂ) *
      (evalLinComb (singleEntryUpdate X i μ q.2 q.1) w (deriv3LinComb i μ q.2 L) -
        evalLinComb (singleEntryUpdate X i μ (-q.2) q.1) w (deriv3LinComb i μ (-q.2) L))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).pow 2)).mul
      ((continuous_evalLinComb_of_isContLinComb hw
          (continuous_singleEntryUpdate_entry (Y := fun _ : ℝ × ℂ ↦ X)
            (fun _ _ ↦ continuous_const) i μ continuous_snd continuous_fst)
          (isContLinComb_deriv3LinComb i μ continuous_snd (isContLinComb_const L))).sub
        (continuous_evalLinComb_of_isContLinComb hw
          (continuous_singleEntryUpdate_entry (Y := fun _ : ℝ × ℂ ↦ X)
            (fun _ _ ↦ continuous_const) i μ continuous_snd.neg continuous_fst)
          (isContLinComb_deriv3LinComb i μ continuous_snd.neg (isContLinComb_const L))))
  have hg_int : Integrable g (unitIccMeasure.prod ν) := by
    have hdom : Integrable (fun q : ℝ × ℂ ↦ (2 * K_bnd) * ‖q.2‖ ^ 3) (unitIccMeasure.prod ν) :=
      ((integrable_const (1 : ℝ)).mul_prod (h3.const_mul (2 * K_bnd))).congr
        (ae_of_all _ fun q ↦ by simp)
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ q : ℝ × ℂ ∂(unitIccMeasure.prod ν), q.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (by rw [unitIccMeasure_def]; exact ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with q hq
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1t : (1 - q.1) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
    have hb1 := hbound3 q.2 q.1; have hb2 := hbound3 (-q.2) q.1; rw [norm_neg] at hb2
    calc (1 - q.1) ^ 2 * ‖_‖ ≤ 1 * ((2 * K_bnd) * ‖q.2‖ ^ 3) :=
          mul_le_mul h1t ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
      _ = (2 * K_bnd) * ‖q.2‖ ^ 3 := one_mul _
  have hrem_eq (z : ℂ) :
      ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) *
        (evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L) -
          evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) =
      ∫ t, g (t, z) ∂unitIccMeasure := by
    rw [intervalIntegral.integral_of_le zero_le_one, unitIccMeasure_def,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc ∫ z : ℂ, (evalLinComb (singleEntryUpdate X i μ z 1) w L -
          evalLinComb (singleEntryUpdate X i μ (-z) 1) w L) ∂ν
      = ∫ z : ℂ, (2 * evalLinComb X w (derivLinComb i μ z L) +
          (2 : ℂ)⁻¹ * ∫ t, g (t, z) ∂unitIccMeasure) ∂ν :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hpt z, hrem_eq z])
    _ = (∫ z : ℂ, 2 * evalLinComb X w (derivLinComb i μ z L) ∂ν) +
          (2 : ℂ)⁻¹ * ∫ z : ℂ, (∫ t, g (t, z) ∂unitIccMeasure) ∂ν := by
        rw [integral_add hlin_int (hg_int.integral_prod_right.const_mul _)]
        congr 1; rw [integral_const_mul]
    _ = (2 : ℂ)⁻¹ * ∫ t, (∫ z, g (t, z) ∂ν) ∂unitIccMeasure := by
        rw [hlin_zero, zero_add, ← integral_prod_symm g hg_int, integral_prod g hg_int]
    _ = (2 : ℂ)⁻¹ * ∫ t : ℝ, (((1 - t) ^ 2 : ℝ) : ℂ) *
          ∫ z : ℂ, (evalLinComb (singleEntryUpdate X i μ z t) w (deriv3LinComb i μ z L) -
            evalLinComb (singleEntryUpdate X i μ (-z) t) w (deriv3LinComb i μ (-z) L)) ∂ν
          ∂unitIccMeasure := by
        congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only [g]; rw [integral_const_mul]

/-- Joint integrability of the weighted `ℓ`-fold sign-flip 3rd-derivative sum on
`(Fin ℓ → ℝ) × (Fin ℓ → ℂ)`. -/
theorem integrable_iterDeriv3_weighted {p n ℓ k : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : 0 < w.im) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (L : List (ℂ × ResMonomial p n)) (hk : ∀ t ∈ L, t.2.length = k)
    (ν : Fin ℓ → Measure ℂ) [∀ s, IsProbabilityMeasure (ν s)]
    (h3 : ∀ s, Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (ν s)) :
    Integrable (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
        (∏ s : Fin ℓ, (((1 - q.1 s) ^ 2 : ℝ) : ℂ)) *
          ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * signFlipVec S q.2 s))
              w (iterDeriv3LinComb rows cols (signFlipVec S q.2) L))
      ((Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure).prod (Measure.pi ν)) := by
  have hwt_cont : Continuous (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
      ∏ s : Fin ℓ, (((1 - q.1 s) ^ 2 : ℝ) : ℂ)) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin ℓ))
      (by simp only [Finset.prod_empty]; exact continuous_const) ?_
    intro a s ha ih
    have heq : (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
        ∏ x ∈ insert a s, (((1 - q.1 x) ^ 2 : ℝ) : ℂ)) =
        fun q ↦ (((1 - q.1 a) ^ 2 : ℝ) : ℂ) * ∏ x ∈ s, (((1 - q.1 x) ^ 2 : ℝ) : ℂ) := by
      ext q; exact Finset.prod_insert ha
    rw [heq]
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub ((continuous_apply a).comp continuous_fst)).pow 2)).mul ih
  have hcont : Continuous (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
      (∏ s : Fin ℓ, (((1 - q.1 s) ^ 2 : ℝ) : ℂ)) *
        ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
          evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * signFlipVec S q.2 s))
            w (iterDeriv3LinComb rows cols (signFlipVec S q.2) L)) := by
    refine hwt_cont.mul (continuous_finset_sum_complex Finset.univ fun S _ ↦ ?_)
    have hsf_cont (s : Fin ℓ) : Continuous (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
        signFlipVec S q.2 s) := by
      simp only [signFlipVec_apply]; split_ifs
      · exact ((continuous_apply s).comp continuous_snd).neg
      · exact (continuous_apply s).comp continuous_snd
    exact continuous_const.mul (continuous_evalLinComb_of_isContLinComb hw
      (fun a b ↦ (continuous_multiEntryUpdate_entry X rows cols a b).comp
        (continuous_fst.prodMk (continuous_pi hsf_cont)))
      (isContLinComb_iterDeriv3LinComb rows cols hsf_cont (isContLinComb_const L)))
  set Cmax : ℝ := L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0
  let K_full : ℝ := ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L.length : ℝ) * Cmax * resDetBound w ^ (k + 3 * ℓ)
  have hdom : Integrable (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
      ((Fintype.card (Finset (Fin ℓ)) : ℝ) * K_full) * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3)
      ((Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure).prod (Measure.pi ν)) :=
    ((integrable_const (1 : ℝ)).mul_prod
      ((integrable_prod_norm_cube ν h3).const_mul
        ((Fintype.card (Finset (Fin ℓ)) : ℝ) * K_full))).congr
      (ae_of_all _ fun q ↦ by simp)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_unitIcc_pi (ℓ := ℓ))] with q hq
  rw [norm_mul, norm_prod]
  have hwt_le : (∏ s : Fin ℓ, ‖(((1 - q.1 s) ^ 2 : ℝ) : ℂ)‖) ≤ 1 := by
    refine Finset.induction_on (Finset.univ : Finset (Fin ℓ)) (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha]
    have h1a : ‖(((1 - q.1 a) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [(hq a).1, (hq a).2]
    have h0s : 0 ≤ ∏ x ∈ s, ‖(((1 - q.1 x) ^ 2 : ℝ) : ℂ)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (((1 - q.1 a) ^ 2 : ℝ) : ℂ)]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    simp only [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      multiEntryUpdate_zero, iterDeriv3LinComb_zero, Fintype.card_finset, Fintype.card_fin]
    simpa [K_full, Cmax] using norm_evalLinComb_det_le X hw L hk
  · have hpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    let s0 : Fin ℓ := ⟨0, hpos⟩
    let repC : Fin p ⊕ Fin n → Fin p ⊕ Fin n := fun _ ↦ Sum.inl (rows s0)
    have hB1 := one_le_resDetBound w
    have hsum_le : ‖∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * signFlipVec S q.2 s)) w
          (iterDeriv3LinComb rows cols (signFlipVec S q.2) L)‖ ≤
        ((Fintype.card (Finset (Fin ℓ)) : ℝ) * K_full) * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))),
          ‖((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * signFlipVec S q.2 s))
              w (iterDeriv3LinComb rows cols (signFlipVec S q.2) L)‖ ≤
          K_full * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3 := fun S _ ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        obtain ⟨_, _, hinv⟩ := iterDeriv3LinComb_invariants repC (foldr_max_norm_nonneg' L) rows
          cols (fun _ ↦ rfl) (signFlipVec S q.2) L
          (fun t ht ↦ ⟨norm_le_foldr_max' L t ht, hk t ht, Nat.zero_le _⟩)
        let Y_S := multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * signFlipVec S q.2 s)
        have hnb := norm_evalLinComb_le Y_S w repC
          (iterDeriv3LinComb rows cols (signFlipVec S q.2) L)
          (mul_nonneg (foldr_max_norm_nonneg' L)
            (Finset.prod_nonneg fun s _ ↦ pow_nonneg (norm_nonneg _) 3))
          (zero_le_one.trans hB1) le_rfl hB1 (Nat.zero_le _) hinv
          (norm_linearizedResolvent_le_resDetBound Y_S hw)
          (fun a b _ ↦ norm_linearizedResolvent_le_resDetBound Y_S hw a b)
        have hlen_le := iterDeriv3LinComb_length_le rows cols (signFlipVec S q.2) L hk
        have hprod_sf : (∏ s : Fin ℓ, ‖signFlipVec S q.2 s‖ ^ 3) = ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3 :=
          Finset.prod_congr rfl fun s _ ↦ by simp only [signFlipVec_apply]; split_ifs <;> simp
        rw [hprod_sf, pow_zero, mul_one, Nat.sub_zero] at hnb
        refine hnb.trans ?_
        have hlenR : ((iterDeriv3LinComb rows cols (signFlipVec S q.2) L).length : ℝ) ≤
            ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L.length : ℝ) := by exact_mod_cast hlen_le
        dsimp only [K_full]
        calc ((iterDeriv3LinComb rows cols (signFlipVec S q.2) L).length : ℝ) *
              (Cmax * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3) * resDetBound w ^ (k + 3 * ℓ)
            = ((iterDeriv3LinComb rows cols (signFlipVec S q.2) L).length : ℝ) *
              (Cmax * resDetBound w ^ (k + 3 * ℓ) * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3) := by ring
          _ ≤ ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L.length : ℝ) *
              (Cmax * resDetBound w ^ (k + 3 * ℓ) * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3) :=
              mul_le_mul_of_nonneg_right hlenR
                (mul_nonneg
                  (mul_nonneg (foldr_max_norm_nonneg' L) (pow_nonneg (zero_le_one.trans hB1) _))
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3))
          _ = _ := by ring
      exact (Finset.sum_le_sum hle).trans (by simp [mul_assoc])
    calc (∏ s : Fin ℓ, ‖(((1 - q.1 s) ^ 2 : ℝ) : ℂ)‖) * ‖∑ S : Finset (Fin ℓ), _‖
        ≤ 1 * (((Fintype.card (Finset (Fin ℓ)) : ℝ) * K_full) * ∏ s : Fin ℓ, ‖q.2 s‖ ^ 3) :=
          mul_le_mul hwt_le hsum_le (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- Splitting a sum over `Finset (Fin (m + 1))` by membership of `Fin.last m`. -/
private lemma sum_finset_fin_succ {m : ℕ} (f : Finset (Fin (m + 1)) → ℂ) :
    ∑ S : Finset (Fin (m + 1)), f S =
      ∑ S₀ : Finset (Fin m),
        (f (S₀.map Fin.castSuccEmb) + f (insert (Fin.last m) (S₀.map Fin.castSuccEmb))) := by
  rw [Finset.sum_add_distrib]
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin (m + 1)))) (fun S ↦ Fin.last m ∉ S) f).symm
  rw [hpart]; symm; congr 1
  · refine Finset.sum_nbij (fun S₀ : Finset (Fin m) ↦ S₀.map Fin.castSuccEmb) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · intro S₀ _; simp [Finset.mem_filter]
    · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨S.preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_injective m h),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      refine Fin.lastCases (by simp [hS]) (fun y ↦ ?_) x
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ Fin.castSucc_injective m heq ▸ (Finset.mem_preimage.mp ha),
        fun hy ↦ ⟨y, Finset.mem_preimage.mpr hy, rfl⟩⟩
  · refine Finset.sum_nbij (fun S₀ : Finset (Fin m) ↦ insert (Fin.last m) (S₀.map Fin.castSuccEmb))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S₀ _; simp [Finset.mem_filter]
    · intro S₁ _ S₂ _ h
      have h1 : S₁.map Fin.castSuccEmb = S₂.map Fin.castSuccEmb := by
        simpa [Finset.erase_insert] using congrArg (fun S ↦ S.erase (Fin.last m)) h
      exact Finset.map_injective Fin.castSuccEmb h1
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      refine ⟨S.preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_injective m h),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      refine Fin.lastCases (by simp [hS]) (fun y ↦ ?_) x
      simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ Fin.castSucc_injective m heq ▸ (Finset.mem_preimage.mp ha),
        fun hy ↦ ⟨y, Finset.mem_preimage.mpr hy, rfl⟩⟩

/-- Exact `ℓ`-fold sign-flip integral Taylor identity on a product of `ℓ` independent centered
measures `ν : Fin ℓ → Measure ℂ` with finite 3rd moments. -/
theorem integral_signFlip_multi {p n : ℕ} {w : ℂ} (hw : 0 < w.im) :
    ∀ {ℓ k : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
      (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (L : List (ℂ × ResMonomial p n)), (∀ t ∈ L, t.2.length = k) →
      ∀ (ν : Fin ℓ → Measure ℂ) [∀ s, IsProbabilityMeasure (ν s)],
      (∀ s, ∫ z, z ∂(ν s) = 0) →
      (∀ s, Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (ν s)) →
      ∫ z : Fin ℓ → ℂ, (∑ S : Finset (Fin ℓ),
          ((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (signFlipVec S z)) w L) ∂(Measure.pi ν) =
        ((2 : ℂ)⁻¹ ^ ℓ) *
          ∫ t : Fin ℓ → ℝ,
            ((∏ s : Fin ℓ, (((1 - t s) ^ 2 : ℝ) : ℂ)) *
              ∫ z : Fin ℓ → ℂ, (∑ S : Finset (Fin ℓ),
                ((-1 : ℂ) ^ S.card) *
                  evalLinComb
                    (multiEntryUpdate X rows cols (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
                    (iterDeriv3LinComb rows cols (signFlipVec S z) L)) ∂(Measure.pi ν))
            ∂(Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure)
  | 0, _, X, rows, cols, L, _, ν, _, _, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    simp only [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      multiEntryUpdate_zero, iterDeriv3LinComb_zero, Finset.univ_eq_empty, Finset.prod_empty,
      integral_const, probReal_univ, one_smul]
  | m + 1, k, X, rows, cols, L, hk, ν, _, hmean, h3 => by
    let rows' : Fin m → Fin p := rows ∘ Fin.castSucc
    let cols' : Fin m → Fin n := cols ∘ Fin.castSucc
    let i_l : Fin p := rows (Fin.last m)
    let μ_l : Fin n := cols (Fin.last m)
    let ν' : Fin m → Measure ℂ := fun s ↦ ν s.castSucc
    let ν_l : Measure ℂ := ν (Fin.last m)
    let μT : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ unitIccMeasure
    let μT' : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ unitIccMeasure
    let eC := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmpC : MeasurePreserving eC (Measure.pi ν) (ν_l.prod (Measure.pi ν')) := by
      simpa only [Fin.succAbove_last] using measurePreserving_piFinSuccAbove ν (Fin.last m)
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmpR : MeasurePreserving eR μT (unitIccMeasure.prod μT') := by
      simpa only [Fin.succAbove_last] using
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unitIccMeasure) (Fin.last m)
    have hsf_cast (S₀ : Finset (Fin m)) (z_l : ℂ) (z' : Fin m → ℂ) :
        signFlipVec (S₀.map Fin.castSuccEmb) (eC.symm (z_l, z')) ∘ Fin.castSucc =
          signFlipVec S₀ z' ∧
        signFlipVec (S₀.map Fin.castSuccEmb) (eC.symm (z_l, z')) (Fin.last m) = z_l := by
      refine ⟨funext fun s ↦ ?_, by simp [signFlipVec_apply, eC, Fin.castSucc_ne_last]⟩
      simp only [Function.comp_apply, signFlipVec_apply, Finset.mem_map, Fin.castSuccEmb_apply,
        eC, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp
    have hsf_ins (S₀ : Finset (Fin m)) (z_l : ℂ) (z' : Fin m → ℂ) :
        signFlipVec (insert (Fin.last m) (S₀.map Fin.castSuccEmb)) (eC.symm (z_l, z')) ∘
            Fin.castSucc = signFlipVec S₀ z' ∧
        signFlipVec (insert (Fin.last m) (S₀.map Fin.castSuccEmb)) (eC.symm (z_l, z'))
            (Fin.last m) = -z_l := by
      refine ⟨funext fun s ↦ ?_, by simp [signFlipVec_apply, eC]⟩
      simp only [Function.comp_apply, signFlipVec_apply, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_ne_last, false_or,
        eC, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp
    set Cmax : ℝ := L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0
    let rep0 : Fin p ⊕ Fin n → Fin p ⊕ Fin n := fun _ ↦ Sum.inl i_l
    have hlhs_bnd (Y : Matrix (Fin p) (Fin n) ℂ) :
        ‖evalLinComb Y w L‖ ≤ (L.length : ℝ) * Cmax * resDetBound w ^ k :=
      norm_evalLinComb_det_le Y hw L hk
    let K3 : ℝ := (8 * (k + 2) * (k + 1) * k * L.length : ℝ) * Cmax * resDetBound w ^ (k + 3)
    have hK3_bnd (u : ℂ) (Y : Matrix (Fin p) (Fin n) ℂ) :
        ‖evalLinComb Y w (deriv3LinComb i_l μ_l u L)‖ ≤ K3 * ‖u‖ ^ 3 :=
      norm_evalLinComb_deriv3_det_le Y i_l μ_l hw L hk u
    -- Step 1: Change LHS to `(z_l, z')` via `eC` and integrate `z_l` first
    let F_lhs : ℂ × (Fin m → ℂ) → ℂ := fun q ↦
      ∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
        evalLinComb (multiEntryUpdate X rows cols (signFlipVec S (eC.symm q))) w L
    have heC_symm_cont (s : Fin (m + 1)) : Continuous (fun q : ℂ × (Fin m → ℂ) ↦ eC.symm q s) := by
      refine Fin.lastCases (by simpa [eC] using continuous_fst) (fun j ↦ ?_) s
      have hval (q : ℂ × (Fin m → ℂ)) : eC.symm q j.castSucc = q.2 j := by
        simp only [eC, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp
      simp_rw [hval]; exact (continuous_apply j).comp continuous_snd
    have hF_lhs_int : Integrable F_lhs (ν_l.prod (Measure.pi ν')) := by
      have hcont : Continuous F_lhs :=
        continuous_finset_sum_complex Finset.univ fun S _ ↦
          continuous_const.mul (continuous_evalLinComb_of_isContLinComb hw (fun a b ↦ by
            have hp : Continuous (fun q : ℂ × (Fin m → ℂ) ↦
                ((fun _ : Fin (m + 1) ↦ (1 : ℝ)), signFlipVec S (eC.symm q))) :=
              continuous_const.prodMk (continuous_pi fun s ↦ by
                simp only [signFlipVec_apply]; split_ifs
                · exact (heC_symm_cont s).neg
                · exact heC_symm_cont s)
            have hcomp := (continuous_multiEntryUpdate_entry X rows cols a b).comp hp
            convert hcomp using 1; ext q; simp)
            (isContLinComb_const L))
      refine (integrable_const ((Fintype.card (Finset (Fin (m + 1))) : ℝ) *
          ((L.length : ℝ) * Cmax * resDetBound w ^ k))).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))),
          ‖((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (signFlipVec S (eC.symm q))) w L‖ ≤
          (L.length : ℝ) * Cmax * resDetBound w ^ k := fun S _ ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hlhs_bnd _
      exact (Finset.sum_le_sum hle).trans (by simp)
    have hlhs_eq1 : ∫ z : Fin (m + 1) → ℂ, (∑ S : Finset (Fin (m + 1)),
          ((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (signFlipVec S z)) w L) ∂(Measure.pi ν) =
        ∫ z' : Fin m → ℂ, (∫ z_l : ℂ, F_lhs (z_l, z') ∂ν_l) ∂(Measure.pi ν') := by
      have hrew : (fun z : Fin (m + 1) → ℂ ↦ ∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (signFlipVec S z)) w L) =
          fun z ↦ F_lhs (eC z) := funext fun z ↦ by simp [F_lhs]
      rw [hrew, hmpC.integral_comp' F_lhs, integral_prod_symm F_lhs hF_lhs_int]
    -- Middle integrand `G_mid ((t_l, z_l), z')`
    let G_mid : (ℝ × ℂ) × (Fin m → ℂ) → ℂ := fun q ↦
      (((1 - q.1.1) ^ 2 : ℝ) : ℂ) *
        (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
          (evalLinComb
              (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.1.2 q.1.1) rows' cols'
                (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l q.1.2 L) -
            evalLinComb
              (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.1.2) q.1.1) rows' cols'
                (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l (-q.1.2) L)))
    have hae_Icc1 : ∀ᵐ q : ℝ × ℂ ∂(unitIccMeasure.prod ν_l), q.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (by rw [unitIccMeasure_def]; exact ae_restrict_mem measurableSet_Icc)
    have hG_mid_int : Integrable G_mid ((unitIccMeasure.prod ν_l).prod (Measure.pi ν')) := by
      have hG_cont : Continuous G_mid :=
        (Complex.continuous_ofReal.comp
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).pow 2)).mul
          (continuous_finset_sum_complex Finset.univ fun S₀ _ ↦ by
            have hbase (a : Fin p) (b : Fin n) : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦
                multiEntryUpdate X rows' cols' (signFlipVec S₀ q.2) a b) := by
              have hp : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦
                  ((fun _ : Fin m ↦ (1 : ℝ)), signFlipVec S₀ q.2)) :=
                continuous_const.prodMk (continuous_pi fun s ↦ by
                  simp only [signFlipVec_apply]; split_ifs
                  · exact ((continuous_apply s).comp continuous_snd).neg
                  · exact (continuous_apply s).comp continuous_snd)
              have hcomp := (continuous_multiEntryUpdate_entry X rows' cols' a b).comp hp
              convert hcomp using 1; ext q; simp
            have ht_cont : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦ q.1.1) :=
              continuous_fst.comp continuous_fst
            have hz_cont : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦ q.1.2) :=
              continuous_snd.comp continuous_fst
            have hz_neg : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦ -q.1.2) := hz_cont.neg
            have hmp (a : Fin p) (b : Fin n) : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦
                multiEntryUpdate (singleEntryUpdate X i_l μ_l q.1.2 q.1.1) rows' cols'
                  (signFlipVec S₀ q.2) a b) := by
              simpa only [multiEntryUpdate_singleEntryUpdate_comm] using
                continuous_singleEntryUpdate_entry hbase i_l μ_l hz_cont ht_cont a b
            have hmn (a : Fin p) (b : Fin n) : Continuous (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦
                multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.1.2) q.1.1) rows' cols'
                  (signFlipVec S₀ q.2) a b) := by
              simpa only [multiEntryUpdate_singleEntryUpdate_comm] using
                continuous_singleEntryUpdate_entry hbase i_l μ_l hz_neg ht_cont a b
            exact continuous_const.mul
              ((continuous_evalLinComb_of_isContLinComb hw hmp
                  (isContLinComb_deriv3LinComb i_l μ_l hz_cont (isContLinComb_const L))).sub
                (continuous_evalLinComb_of_isContLinComb hw hmn
                  (isContLinComb_deriv3LinComb i_l μ_l hz_neg (isContLinComb_const L)))))
      let M3 : ℝ := (Fintype.card (Finset (Fin m)) : ℝ) * (2 * K3)
      have hdom1 : Integrable (fun q : ℝ × ℂ ↦ M3 * ‖q.2‖ ^ 3) (unitIccMeasure.prod ν_l) :=
        ((integrable_const (1 : ℝ)).mul_prod ((h3 (Fin.last m)).const_mul M3)).congr
          (ae_of_all _ fun q ↦ by simp)
      have hdom : Integrable (fun q : (ℝ × ℂ) × (Fin m → ℂ) ↦ M3 * ‖q.1.2‖ ^ 3)
          ((unitIccMeasure.prod ν_l).prod (Measure.pi ν')) :=
        (hdom1.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun q ↦ by simp)
      refine hdom.mono' hG_cont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_Icc1] with q hq
      dsimp only [G_mid]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1t : (1 - q.1.1) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
      have hsum_le : ‖∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
          (evalLinComb
              (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.1.2 q.1.1) rows' cols'
                (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l q.1.2 L) -
            evalLinComb
              (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.1.2) q.1.1) rows' cols'
                (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l (-q.1.2) L))‖ ≤
          M3 * ‖q.1.2‖ ^ 3 := by
        refine (norm_sum_le _ _).trans ?_
        have hle : ∀ S₀ ∈ (Finset.univ : Finset (Finset (Fin m))),
            ‖((-1 : ℂ) ^ S₀.card) *
              (evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.1.2 q.1.1) rows' cols'
                    (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l q.1.2 L) -
                evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.1.2) q.1.1) rows' cols'
                    (signFlipVec S₀ q.2)) w (deriv3LinComb i_l μ_l (-q.1.2) L))‖ ≤
            (2 * K3) * ‖q.1.2‖ ^ 3 := fun S₀ _ ↦ by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hb1 := hK3_bnd q.1.2
            (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.1.2 q.1.1) rows' cols'
              (signFlipVec S₀ q.2))
          have hb2 := hK3_bnd (-q.1.2)
            (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.1.2) q.1.1) rows' cols'
              (signFlipVec S₀ q.2))
          rw [norm_neg] at hb2
          exact (norm_sub_le _ _).trans (by linarith)
        exact (Finset.sum_le_sum hle).trans (by simp [M3, mul_assoc])
      calc (1 - q.1.1) ^ 2 * ‖_‖ ≤ 1 * (M3 * ‖q.1.2‖ ^ 3) :=
            mul_le_mul h1t hsum_le (norm_nonneg _) zero_le_one
        _ = M3 * ‖q.1.2‖ ^ 3 := one_mul _
    -- Apply 1D `integral_signFlip_one` inside `∫ z_l, F_lhs (z_l, z') ∂ν_l`
    have hinner_eq (z' : Fin m → ℂ) :
        ∫ z_l : ℂ, F_lhs (z_l, z') ∂ν_l =
          (2 : ℂ)⁻¹ * ∫ q : ℝ × ℂ, G_mid (q, z') ∂(unitIccMeasure.prod ν_l) := by
      have hpt_Flhs (z_l : ℂ) :
          F_lhs (z_l, z') = ∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
            (evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l z_l 1) w L -
              evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l (-z_l) 1) w L) := by
        dsimp only [F_lhs]; rw [sum_finset_fin_succ]
        refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
        have hc1 : (S₀.map Fin.castSuccEmb).card = S₀.card := Finset.card_map _
        have hc2 : (insert (Fin.last m) (S₀.map Fin.castSuccEmb)).card = S₀.card + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), hc1]
        have h1 := hsf_cast S₀ z_l z'; have h2 := hsf_ins S₀ z_l z'
        rw [multiEntryUpdate_succ, multiEntryUpdate_succ, h1.1, h1.2, h2.1, h2.2, hc1, hc2,
          pow_succ]
        dsimp only [rows', cols', i_l, μ_l]; ring
      have hint_term (S₀ : Finset (Fin m)) : Integrable (fun z_l : ℂ ↦
          ((-1 : ℂ) ^ S₀.card) *
            (evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l z_l 1) w L -
              evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l (-z_l) 1) w L))
          ν_l := by
        let X₀ := multiEntryUpdate X rows' cols' (signFlipVec S₀ z')
        have hu_id : Continuous (fun z_l : ℂ ↦ z_l) := continuous_id
        have hu_neg : Continuous (fun z_l : ℂ ↦ -z_l) := continuous_id.neg
        have ht1 : Continuous (fun _ : ℂ ↦ (1 : ℝ)) := continuous_const
        have hcont : Continuous (fun z_l : ℂ ↦ ((-1 : ℂ) ^ S₀.card) *
            (evalLinComb (singleEntryUpdate X₀ i_l μ_l z_l 1) w L -
              evalLinComb (singleEntryUpdate X₀ i_l μ_l (-z_l) 1) w L)) :=
          continuous_const.mul
            ((continuous_evalLinComb_of_isContLinComb hw
                (continuous_singleEntryUpdate_entry (Y := fun _ : ℂ ↦ X₀)
                  (fun _ _ ↦ continuous_const) i_l μ_l hu_id ht1) (isContLinComb_const L)).sub
              (continuous_evalLinComb_of_isContLinComb hw
                (continuous_singleEntryUpdate_entry (Y := fun _ : ℂ ↦ X₀)
                  (fun _ _ ↦ continuous_const) i_l μ_l hu_neg ht1) (isContLinComb_const L)))
        refine (integrable_const (2 * ((L.length : ℝ) * Cmax * resDetBound w ^ k))).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun z_l ↦ ?_)
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hb1 := hlhs_bnd (singleEntryUpdate X₀ i_l μ_l z_l 1)
        have hb2 := hlhs_bnd (singleEntryUpdate X₀ i_l μ_l (-z_l) 1)
        exact (norm_sub_le _ _).trans (by linarith)
      have hS_prod_int (S₀ : Finset (Fin m)) : Integrable (fun q : ℝ × ℂ ↦
          (((1 - q.1) ^ 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ S₀.card) *
            (evalLinComb
                (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l q.2 L) -
              evalLinComb
                (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l (-q.2) L))))
          (unitIccMeasure.prod ν_l) := by
        let X₀ := multiEntryUpdate X rows' cols' (signFlipVec S₀ z')
        have hu_pos : Continuous (fun q : ℝ × ℂ ↦ q.2) := continuous_snd
        have hu_neg : Continuous (fun q : ℝ × ℂ ↦ -q.2) := continuous_snd.neg
        have ht_q : Continuous (fun q : ℝ × ℂ ↦ q.1) := continuous_fst
        have hmp (a : Fin p) (b : Fin n) : Continuous (fun q : ℝ × ℂ ↦
            multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
              (signFlipVec S₀ z') a b) := by
          simpa only [X₀, multiEntryUpdate_singleEntryUpdate_comm] using
            continuous_singleEntryUpdate_entry (Y := fun _ : ℝ × ℂ ↦ X₀)
              (fun _ _ ↦ continuous_const) i_l μ_l hu_pos ht_q a b
        have hmn (a : Fin p) (b : Fin n) : Continuous (fun q : ℝ × ℂ ↦
            multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
              (signFlipVec S₀ z') a b) := by
          simpa only [X₀, multiEntryUpdate_singleEntryUpdate_comm] using
            continuous_singleEntryUpdate_entry (Y := fun _ : ℝ × ℂ ↦ X₀)
              (fun _ _ ↦ continuous_const) i_l μ_l hu_neg ht_q a b
        have hcont : Continuous (fun q : ℝ × ℂ ↦
            (((1 - q.1) ^ 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ S₀.card) *
              (evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                    (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l q.2 L) -
                evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                    (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l (-q.2) L)))) :=
          (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).pow 2)).mul
            (continuous_const.mul
              ((continuous_evalLinComb_of_isContLinComb hw hmp
                  (isContLinComb_deriv3LinComb i_l μ_l hu_pos (isContLinComb_const L))).sub
                (continuous_evalLinComb_of_isContLinComb hw hmn
                  (isContLinComb_deriv3LinComb i_l μ_l hu_neg (isContLinComb_const L)))))
        have hdom : Integrable (fun q : ℝ × ℂ ↦ (2 * K3) * ‖q.2‖ ^ 3) (unitIccMeasure.prod ν_l) :=
          ((integrable_const (1 : ℝ)).mul_prod ((h3 (Fin.last m)).const_mul (2 * K3))).congr
            (ae_of_all _ fun q ↦ by simp)
        refine hdom.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [hae_Icc1] with q hq
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul,
          norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have h1t : (1 - q.1) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
        have hb1 := hK3_bnd q.2
          (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols' (signFlipVec S₀ z'))
        have hb2 := hK3_bnd (-q.2)
          (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
            (signFlipVec S₀ z'))
        rw [norm_neg] at hb2
        calc (1 - q.1) ^ 2 * ‖_‖ ≤ 1 * ((2 * K3) * ‖q.2‖ ^ 3) :=
              mul_le_mul h1t ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
          _ = (2 * K3) * ‖q.2‖ ^ 3 := one_mul _
      simp_rw [hpt_Flhs]
      rw [integral_finset_sum_complex Finset.univ (fun S₀ _ ↦ hint_term S₀)]
      have heach (S₀ : Finset (Fin m)) :
          ∫ z_l : ℂ, ((-1 : ℂ) ^ S₀.card) *
            (evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l z_l 1) w L -
              evalLinComb (singleEntryUpdate
                (multiEntryUpdate X rows' cols' (signFlipVec S₀ z')) i_l μ_l (-z_l) 1) w L) ∂ν_l =
          (2 : ℂ)⁻¹ * ∫ q : ℝ × ℂ, (((1 - q.1) ^ 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ S₀.card) *
            (evalLinComb
                (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l q.2 L) -
              evalLinComb
                (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l (-q.2) L)))
            ∂(unitIccMeasure.prod ν_l) := by
        rw [integral_const_mul,
          integral_signFlip_one (multiEntryUpdate X rows' cols' (signFlipVec S₀ z'))
            i_l μ_l hw L hk ν_l (hmean (Fin.last m)) (h3 (Fin.last m)),
          ← mul_assoc, mul_comm ((-1 : ℂ) ^ S₀.card), mul_assoc, integral_prod _ (hS_prod_int S₀)]
        congr 1; rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t_l ↦ ?_)
        dsimp only
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ S₀.card), mul_assoc, ← integral_const_mul,
          ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z_l ↦ ?_)
        dsimp only
        rw [multiEntryUpdate_singleEntryUpdate_comm, multiEntryUpdate_singleEntryUpdate_comm]
      simp_rw [heach, ← Finset.mul_sum]; congr 1
      rw [← integral_finset_sum_complex Finset.univ (fun S₀ _ ↦ hS_prod_int S₀)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only [G_mid]; rw [Finset.mul_sum])
    -- Step 2: Swap `∫ z'` inside `∫ (t_l, z_l)` via Fubini
    have hlhs_eq2 : ∫ z' : Fin m → ℂ, (∫ z_l : ℂ, F_lhs (z_l, z') ∂ν_l) ∂(Measure.pi ν') =
        (2 : ℂ)⁻¹ * ∫ q : ℝ × ℂ, (∫ z' : Fin m → ℂ, G_mid (q, z') ∂(Measure.pi ν'))
          ∂(unitIccMeasure.prod ν_l) := by
      simp_rw [hinner_eq, integral_const_mul]
      rw [← integral_prod_symm G_mid hG_mid_int, integral_prod G_mid hG_mid_int]
    -- Step 3: Apply IH to `∫ z', G_mid (q, z') ∂(Measure.pi ν')`
    have hIH_apply (q : ℝ × ℂ) :
        ∫ z' : Fin m → ℂ, G_mid (q, z') ∂(Measure.pi ν') =
          (((1 - q.1) ^ 2 : ℝ) : ℂ) * ((2 : ℂ)⁻¹ ^ m) *
            ∫ p' : (Fin m → ℝ) × (Fin m → ℂ),
              (∏ s : Fin m, (((1 - p'.1 s) ^ 2 : ℝ) : ℂ)) *
                (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
                  (evalLinComb
                      (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                        (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s)) w
                      (iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2)
                        (deriv3LinComb i_l μ_l q.2 L)) -
                    evalLinComb
                      (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                        (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s)) w
                      (iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2)
                        (deriv3LinComb i_l μ_l (-q.2) L))))
              ∂(μT'.prod (Measure.pi ν')) := by
      have hk_u (u : ℂ) : ∀ t ∈ deriv3LinComb i_l μ_l u L, t.2.length = k + 3 :=
        fun t ht ↦ ((deriv3LinComb_invariants rep0 rfl u (foldr_max_norm_nonneg' L)
          (fun s hs ↦ ⟨norm_le_foldr_max' L s hs, hk s hs, Nat.zero_le _⟩)).2 t ht).2.1
      have hih_u (u : ℂ) := integral_signFlip_multi hw (singleEntryUpdate X i_l μ_l u q.1)
        rows' cols' (deriv3LinComb i_l μ_l u L) (hk_u u) ν'
        (fun s ↦ hmean s.castSucc) (fun s ↦ h3 s.castSucc)
      have hJ_int (u : ℂ) := integrable_iterDeriv3_weighted (singleEntryUpdate X i_l μ_l u q.1) hw
        rows' cols' (deriv3LinComb i_l μ_l u L) (hk_u u) ν' (fun s ↦ h3 s.castSucc)
      have hih_prod (u : ℂ) :
          ∫ z' : Fin m → ℂ, (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
            evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l u q.1) rows' cols'
              (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l u L)) ∂(Measure.pi ν') =
          ((2 : ℂ)⁻¹ ^ m) * ∫ p' : (Fin m → ℝ) × (Fin m → ℂ),
            (∏ s : Fin m, (((1 - p'.1 s) ^ 2 : ℝ) : ℂ)) *
              (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
                evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l u q.1) rows' cols'
                    (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s)) w
                  (iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2) (deriv3LinComb i_l μ_l u L)))
            ∂(μT'.prod (Measure.pi ν')) := by
        rw [hih_u u, integral_prod _ (hJ_int u)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t' ↦ by dsimp only; rw [integral_const_mul])
      have hsplit_z (z' : Fin m → ℂ) :
          G_mid (q, z') = (((1 - q.1) ^ 2 : ℝ) : ℂ) *
            ((∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
                evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l q.2 L)) -
              (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
                evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                  (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l (-q.2) L))) := by
        dsimp only [G_mid]; rw [← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun S₀ _ ↦ by ring
      have hint_part (u : ℂ) : Integrable (fun z' : Fin m → ℂ ↦
          ∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
            evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l u q.1) rows' cols'
              (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l u L)) (Measure.pi ν') := by
        have hcont : Continuous (fun z' : Fin m → ℂ ↦
            ∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l u q.1) rows' cols'
                (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l u L)) :=
          continuous_finset_sum_complex Finset.univ fun S₀ _ ↦
            continuous_const.mul (continuous_evalLinComb_of_isContLinComb hw (fun a b ↦ by
              have hp : Continuous (fun z' : Fin m → ℂ ↦
                  ((fun _ : Fin m ↦ (1 : ℝ)), signFlipVec S₀ z')) :=
                continuous_const.prodMk (continuous_pi fun s ↦ by
                  simp only [signFlipVec_apply]; split_ifs
                  · exact (continuous_apply s).neg
                  · exact continuous_apply s)
              have hcomp := (continuous_multiEntryUpdate_entry
                (singleEntryUpdate X i_l μ_l u q.1) rows' cols' a b).comp hp
              convert hcomp using 1; ext z'; simp)
              (isContLinComb_const _))
        refine (integrable_const ((Fintype.card (Finset (Fin m)) : ℝ) * (K3 * ‖u‖ ^ 3))).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun z' ↦ ?_)
        refine (norm_sum_le _ _).trans ?_
        have hle : ∀ S₀ ∈ (Finset.univ : Finset (Finset (Fin m))),
            ‖((-1 : ℂ) ^ S₀.card) *
              evalLinComb (multiEntryUpdate (singleEntryUpdate X i_l μ_l u q.1) rows' cols'
                (signFlipVec S₀ z')) w (deriv3LinComb i_l μ_l u L)‖ ≤ K3 * ‖u‖ ^ 3 :=
          fun S₀ _ ↦ by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hK3_bnd u _
        exact (Finset.sum_le_sum hle).trans (by simp)
      simp_rw [hsplit_z]
      rw [integral_const_mul, integral_sub (hint_part q.2) (hint_part (-q.2)),
        hih_prod q.2, hih_prod (-q.2), ← mul_sub, ← mul_assoc,
        ← integral_sub (hJ_int q.2) (hJ_int (-q.2))]
      congr 1; refine integral_congr_ae (ae_of_all _ fun p' ↦ ?_)
      dsimp only
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun S₀ _ ↦ by ring
    -- Step 4: Match full RHS via `prodProdProdCommEquiv`
    let H_full : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ) → ℂ := fun p ↦
      (∏ s : Fin (m + 1), (((1 - p.1 s) ^ 2 : ℝ) : ℂ)) *
        ∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
          evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (p.1 s : ℂ) * signFlipVec S p.2 s)) w
            (iterDeriv3LinComb rows cols (signFlipVec S p.2) L)
    have hH_full_int : Integrable H_full (μT.prod (Measure.pi ν)) :=
      integrable_iterDeriv3_weighted X hw rows cols L hk ν h3
    let eAll : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ) ≃ᵐ
        (ℝ × ℂ) × ((Fin m → ℝ) × (Fin m → ℂ)) :=
      (eR.prodCongr eC).trans (prodProdProdCommEquiv ℝ (Fin m → ℝ) ℂ (Fin m → ℂ))
    have hmpAll : MeasurePreserving eAll (μT.prod (Measure.pi ν))
        ((unitIccMeasure.prod ν_l).prod (μT'.prod (Measure.pi ν'))) :=
      (measurePreserving_prodProdProdCommEquiv unitIccMeasure μT' ν_l (Measure.pi ν')).comp
        (hmpR.prod hmpC)
    have hH_trans_int : Integrable (fun r : (ℝ × ℂ) × ((Fin m → ℝ) × (Fin m → ℂ)) ↦
        H_full (eAll.symm r)) ((unitIccMeasure.prod ν_l).prod (μT'.prod (Measure.pi ν'))) :=
      (hmpAll.symm.integrable_comp_emb eAll.symm.measurableEmbedding).mpr hH_full_int
    have hH_match (q : ℝ × ℂ) (p' : (Fin m → ℝ) × (Fin m → ℂ)) :
        H_full (eAll.symm (q, p')) =
          (((1 - q.1) ^ 2 : ℝ) : ℂ) * ((∏ s : Fin m, (((1 - p'.1 s) ^ 2 : ℝ) : ℂ)) *
            (∑ S₀ : Finset (Fin m), ((-1 : ℂ) ^ S₀.card) *
              (evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
                    (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s)) w
                  (iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2)
                    (deriv3LinComb i_l μ_l q.2 L)) -
                evalLinComb
                  (multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
                    (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s)) w
                  (iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2)
                    (deriv3LinComb i_l μ_l (-q.2) L))))) := by
      have heAll_eq : eAll.symm (q, p') = (eR.symm (q.1, p'.1), eC.symm (q.2, p'.2)) := rfl
      rw [heAll_eq]; dsimp only [H_full]
      have ht_last : eR.symm (q.1, p'.1) (Fin.last m) = q.1 := by simp [eR]
      have ht_cast (s : Fin m) : eR.symm (q.1, p'.1) s.castSucc = p'.1 s := by
        simp only [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp
      have hprod_t : (∏ s : Fin (m + 1), (((1 - eR.symm (q.1, p'.1) s) ^ 2 : ℝ) : ℂ)) =
          (((1 - q.1) ^ 2 : ℝ) : ℂ) * ∏ s : Fin m, (((1 - p'.1 s) ^ 2 : ℝ) : ℂ) := by
        rw [Fin.prod_univ_castSucc, mul_comm, ht_last]
        congr 1; exact Finset.prod_congr rfl fun s _ ↦ by rw [ht_cast s]
      rw [hprod_t, sum_finset_fin_succ, mul_assoc]; congr 2
      refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
      have hc1 : (S₀.map Fin.castSuccEmb).card = S₀.card := Finset.card_map _
      have hc2 : (insert (Fin.last m) (S₀.map Fin.castSuccEmb)).card = S₀.card + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), hc1]
      have h1 := hsf_cast S₀ q.2 p'.2; have h2 := hsf_ins S₀ q.2 p'.2
      have hup_pos :
          multiEntryUpdate X rows cols
              (fun s ↦ (eR.symm (q.1, p'.1) s : ℂ) *
                signFlipVec (S₀.map Fin.castSuccEmb) (eC.symm (q.2, p'.2)) s) =
            multiEntryUpdate (singleEntryUpdate X i_l μ_l q.2 q.1) rows' cols'
              (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s) := by
        rw [multiEntryUpdate_succ, ht_last, h1.2, ← singleEntryUpdate_eq_scale_one,
          multiEntryUpdate_singleEntryUpdate_comm]
        congr 1; ext s; have hs1 := congrFun h1.1 s
        simp only [Function.comp_apply] at hs1 ⊢; rw [ht_cast s, hs1]
      have hup_neg :
          multiEntryUpdate X rows cols
              (fun s ↦ (eR.symm (q.1, p'.1) s : ℂ) *
                signFlipVec (insert (Fin.last m) (S₀.map Fin.castSuccEmb))
                  (eC.symm (q.2, p'.2)) s) =
            multiEntryUpdate (singleEntryUpdate X i_l μ_l (-q.2) q.1) rows' cols'
              (fun s ↦ (p'.1 s : ℂ) * signFlipVec S₀ p'.2 s) := by
        rw [multiEntryUpdate_succ, ht_last, h2.2, ← singleEntryUpdate_eq_scale_one,
          multiEntryUpdate_singleEntryUpdate_comm]
        congr 1; ext s; have hs2 := congrFun h2.1 s
        simp only [Function.comp_apply] at hs2 ⊢; rw [ht_cast s, hs2]
      have hid_pos :
          iterDeriv3LinComb rows cols
              (signFlipVec (S₀.map Fin.castSuccEmb) (eC.symm (q.2, p'.2))) L =
            iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2) (deriv3LinComb i_l μ_l q.2 L) := by
        rw [iterDeriv3LinComb_succ, h1.1, h1.2]
      have hid_neg :
          iterDeriv3LinComb rows cols
              (signFlipVec (insert (Fin.last m) (S₀.map Fin.castSuccEmb))
                (eC.symm (q.2, p'.2))) L =
            iterDeriv3LinComb rows' cols' (signFlipVec S₀ p'.2)
              (deriv3LinComb i_l μ_l (-q.2) L) := by
        rw [iterDeriv3LinComb_succ, h2.1, h2.2]
      rw [hup_pos, hup_neg, hid_pos, hid_neg, hc1, hc2, pow_succ]; ring
    have hRHS_eq : ∫ t : Fin (m + 1) → ℝ, ((∏ s : Fin (m + 1), (((1 - t s) ^ 2 : ℝ) : ℂ)) *
          ∫ z : Fin (m + 1) → ℂ, (∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
            evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
              (iterDeriv3LinComb rows cols (signFlipVec S z) L)) ∂(Measure.pi ν)) ∂μT =
        ∫ q : ℝ × ℂ, (∫ p' : (Fin m → ℝ) × (Fin m → ℂ), H_full (eAll.symm (q, p'))
          ∂(μT'.prod (Measure.pi ν'))) ∂(unitIccMeasure.prod ν_l) := by
      have h1 : ∫ t : Fin (m + 1) → ℝ, ((∏ s : Fin (m + 1), (((1 - t s) ^ 2 : ℝ) : ℂ)) *
            ∫ z : Fin (m + 1) → ℂ, (∑ S : Finset (Fin (m + 1)), ((-1 : ℂ) ^ S.card) *
              evalLinComb (multiEntryUpdate X rows cols (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
                (iterDeriv3LinComb rows cols (signFlipVec S z) L)) ∂(Measure.pi ν)) ∂μT =
          ∫ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ), H_full p ∂(μT.prod (Measure.pi ν)) := by
        rw [integral_prod H_full hH_full_int]
        refine integral_congr_ae
          (ae_of_all _ fun t ↦ by dsimp only [H_full]; rw [integral_const_mul])
      rw [h1, ← hmpAll.symm.integral_comp' H_full, integral_prod _ hH_trans_int]
    rw [hlhs_eq1, hlhs_eq2, hRHS_eq, pow_succ', mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [hIH_apply q]
    simp_rw [hH_match q]
    rw [integral_const_mul]; ring

end ProbabilityTheory
