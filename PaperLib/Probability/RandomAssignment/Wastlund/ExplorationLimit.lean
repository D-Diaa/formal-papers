module

public import PaperLib.Probability.RandomAssignment.Wastlund.CavityTailBounds
public import PaperLib.Probability.RandomAssignment.Wastlund.WeibullMatrix

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Depth Exploration Game Limits for Weibull Assignment Arrays

This module proves the depth-induction theorem `tendsto_gameL_survival`: for every `d ≥ 1`,
`lam > 0`, depth `k : ℕ`, and vertex-deletion budget `c : ℕ`, the 1-vertex and 2-vertex survival
probabilities of `lowerGameL` and `upperGameL` on rescaled Weibull weight matrices converge
uniformly to `cavityLowerIter` / `cavityUpperIter` and their products.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### Unified exploration game and cavity iterate notation -/

/-- Unified depth-`k` exploration game value: `upper = false` gives `lowerGameL` and
`upper = true` gives `upperGameL`. -/
noncomputable def gameL {ι : Type*} [DecidableEq ι] (upper : Bool) (lam : ℝ) (k : ℕ)
    (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) : ℝ :=
  if upper then upperGameL lam k A B W v else lowerGameL lam k A B W v

/-- Unified depth-`k` cavity iterate: `upper = false` gives `cavityLowerIter` and
`upper = true` gives `cavityUpperIter`. -/
noncomputable def cavityIter (upper : Bool) (d lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if upper then cavityUpperIter d lam k x else cavityLowerIter d lam k x

@[simp] lemma gameL_false {ι : Type*} [DecidableEq ι] (lam : ℝ) (k : ℕ) (A B : Finset ι)
    (W : ι → ι → ℝ) (v : ι) :
    gameL false lam k A B W v = lowerGameL lam k A B W v := by
  unfold gameL; rfl

@[simp] lemma gameL_true {ι : Type*} [DecidableEq ι] (lam : ℝ) (k : ℕ) (A B : Finset ι)
    (W : ι → ι → ℝ) (v : ι) :
    gameL true lam k A B W v = upperGameL lam k A B W v := by
  unfold gameL; rfl

@[simp] lemma cavityIter_false (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityIter false d lam k x = cavityLowerIter d lam k x := by
  unfold cavityIter; rfl

@[simp] lemma cavityIter_true (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityIter true d lam k x = cavityUpperIter d lam k x := by
  unfold cavityIter; rfl

lemma gameL_zero {ι : Type*} [DecidableEq ι] (upper : Bool) (lam : ℝ) (A B : Finset ι)
    (W : ι → ι → ℝ) (v : ι) :
    gameL upper lam 0 A B W v = if upper then lam else -lam := by
  cases upper <;> rfl

lemma gameL_succ {ι : Type*} [DecidableEq ι] (upper : Bool) (lam : ℝ) (k : ℕ)
    (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    gameL upper lam (k + 1) A B W v =
      finsetMinWith lam B (fun j ↦ W v j - gameL (!upper) lam k B (A.erase v)
        (fun b a ↦ W a b) j) := by
  cases upper with
  | false =>
    simp only [gameL_false, Bool.not_false, gameL_true, lowerGameL_succ, upperGameR_eq]
  | true =>
    simp only [gameL_true, Bool.not_true, gameL_false, upperGameL_succ, lowerGameR_eq]

lemma cavityIter_zero (upper : Bool) (d lam x : ℝ) :
    cavityIter upper d lam 0 x = if upper then 1 else 0 := by
  cases upper
  · rw [cavityIter_false, cavityLowerIter_zero]; rfl
  · rw [cavityIter_true, cavityUpperIter_zero]; rfl

lemma cavityIter_succ (upper : Bool) (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityIter upper d lam (k + 1) x =
      truncatedCavityOp d lam (cavityIter (!upper) d lam k) x := by
  cases upper with
  | false =>
    rw [cavityIter_false, cavityLowerIter_succ]
    congr 1
  | true =>
    rw [cavityIter_true, cavityUpperIter_succ]
    congr 1

lemma cavityIter_mem_Icc (upper : Bool) (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityIter upper d lam k x ∈ Icc 0 1 := by
  cases upper
  · exact cavityLowerIter_mem_Icc d lam k x
  · exact cavityUpperIter_mem_Icc d lam k x

lemma cavityIter_aestronglyMeasurable {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    (upper : Bool) (k : ℕ) :
    AEStronglyMeasurable (cavityIter upper d lam k) (volume.restrict (Icc (-lam) lam)) := by
  cases upper
  · exact cavityLowerIter_aestronglyMeasurable hd hlam k
  · exact cavityUpperIter_aestronglyMeasurable hd hlam k

lemma gameL_mem_Icc_both {ι : Type*} [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (upper : Bool) (k : ℕ) (A B : Finset ι) {W : ι → ι → ℝ} (hW : ∀ a b, 0 ≤ W a b) (v : ι) :
    gameL upper lam k A B W v ∈ Icc (-lam) lam := by
  cases upper
  · exact (gameL_mem_Icc hlam k A B hW v).1
  · exact (gameL_mem_Icc hlam k A B hW v).2

lemma gameL_congr_weights_both {ι : Type*} [DecidableEq ι] (upper : Bool) (lam : ℝ) (k : ℕ)
    (A B : Finset ι) {W₁ W₂ : ι → ι → ℝ} (v : ι)
    (hW : ∀ i ∈ insert v A, ∀ j ∈ B, W₁ i j = W₂ i j) :
    gameL upper lam k A B W₁ v = gameL upper lam k A B W₂ v := by
  cases upper
  · exact (gameL_congr_weights lam k A B v hW).1
  · exact (gameL_congr_weights lam k A B v hW).2

lemma continuous_gameL_both {ι : Type*} [DecidableEq ι] (upper : Bool) (lam : ℝ) (k : ℕ)
    (A B : Finset ι) (v : ι) :
    Continuous (fun W : ι → ι → ℝ ↦ gameL upper lam k A B W v) := by
  cases upper
  · exact (continuous_gameL lam k A B v).1
  · exact (continuous_gameL lam k A B v).2

lemma measurable_gameL_rescaled {d lam : ℝ} {n : ℕ} (upper : Bool) (k : ℕ)
    (A B : Finset (Fin n)) (v : Fin n) :
    Measurable (fun X : Fin n → Fin n → ℝ ↦ gameL upper lam k A B (rescaledW d n X) v) :=
  ((continuous_gameL_both upper lam k A B v).comp (continuous_rescaledW d n)).measurable

lemma measurable_gameL_rescaled_transpose {d lam : ℝ} {n : ℕ} (upper : Bool) (k : ℕ)
    (A B : Finset (Fin n)) (v : Fin n) :
    Measurable (fun X : Fin n → Fin n → ℝ ↦
      gameL upper lam k A B (fun b a ↦ rescaledW d n X a b) v) := by
  have htrans : Continuous (fun (X : Fin n → Fin n → ℝ) b a ↦ rescaledW d n X a b) :=
    continuous_pi fun b ↦ continuous_pi fun a ↦
      (continuous_apply (A := fun _ : Fin n ↦ ℝ) b).comp
        ((continuous_apply a).comp (continuous_rescaledW d n))
  exact ((continuous_gameL_both upper lam k A B v).comp htrans).measurable

lemma gameL_erase_left_eq_of_not_canReach {ι : Type*} [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (upper : Bool) (k : ℕ) (A B : Finset ι) {W : ι → ι → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (v t : ι) (hnot : ¬ CanReach true lam k A B W v t) :
    gameL upper lam k (A.erase t) B W v = gameL upper lam k A B W v := by
  cases upper
  · exact ((gameL_erase_eq_of_not_canReach hlam k A B hW v t).1 hnot).1
  · exact ((gameL_erase_eq_of_not_canReach hlam k A B hW v t).1 hnot).2

/-! ### Fubini integral formulas for truncated cavity expectations -/

/-- Exact kernel integral representation of `truncatedCavityOp` over the full interval `[-λ, λ]`. -/
lemma truncatedCavityOp_eq_exp_neg_setIntegral_Icc {d lam : ℝ} (hd : 1 ≤ d)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc (-lam) lam)))
    (hh_range : ∀ y ∈ Icc (-lam) lam, h y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam h x =
      exp (- ∫ t in Icc (-lam) lam, cavityKernel d (x + t) * h t) := by
  rw [truncatedCavityOp_eq_setIntegral hd hh_meas hh_range hx]
  congr 2
  have hsplit : Icc (-lam) lam = Ico (-lam) (-x) ∪ Icc (-x) lam :=
    (Ico_union_Icc_eq_Icc (by linarith [hx.2]) (by linarith [hx.1])).symm
  have hdisj : Disjoint (Ico (-lam) (-x)) (Icc (-x) lam) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hzero1 : EqOn (fun t ↦ cavityKernel d (x + t) * h t) (fun _ ↦ 0) (Ico (-lam) (-x)) :=
    fun t ht ↦ by dsimp only; rw [cavityKernel_of_neg (by linarith [ht.2]), zero_mul]
  have hint1 : IntegrableOn (fun t ↦ cavityKernel d (x + t) * h t) (Ico (-lam) (-x)) volume :=
    (integrableOn_zero (s := Ico (-lam) (-x))).congr_fun hzero1.symm measurableSet_Ico
  have heq2 : EqOn (fun t ↦ cavityKernel d (x + t) * h t)
      (fun t ↦ d * (x + t) ^ (d - 1) * h t) (Icc (-x) lam) := fun t ht ↦ by
    dsimp only; rw [cavityKernel_of_nonneg (by linarith [ht.1])]
  have hint2 : IntegrableOn (fun t ↦ cavityKernel d (x + t) * h t) (Icc (-x) lam) volume :=
    (integrableOn_truncatedCavityKernel hd hh_meas hh_range hx).congr_fun
      heq2.symm measurableSet_Icc
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
    setIntegral_congr_fun measurableSet_Ico hzero1, integral_zero, zero_add,
    setIntegral_congr_fun measurableSet_Icc heq2]

/-- Integral of `cavityKernel d (x + t)` over `[-λ, λ]` equals `(max (x + lam) 0) ^ d`. -/
lemma setIntegral_cavityKernel_add_Icc {d lam x : ℝ} (hd : 1 ≤ d)
    (hx : x ∈ Icc (-lam) lam) :
    ∫ t in Icc (-lam) lam, cavityKernel d (x + t) = (max (x + lam) 0) ^ d := by
  have h := rpow_max_eq_integral_Icc hd hx ⟨by linarith [hx.1, hx.2], le_rfl⟩
  rw [h]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  exact (indicator_of_mem (mem_Iic.mpr ht.2) (fun t ↦ cavityKernel d (x + t))).symm

/-- 1D Fubini formula: for any probability measure `P` and measurable `G` taking values in
`[-λ, λ]` a.e., `E[(max (x + G) 0) ^ d] = ∫ t in [-λ, λ], cavityKernel d (x + t) * P(t ≤ G)`. -/
lemma integral_rpow_max_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d lam x : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hx : x ∈ Icc (-lam) lam) {G : Ω → ℝ} (hG_meas : Measurable G)
    (hG_range : ∀ᵐ ω ∂P, G ω ∈ Icc (-lam) lam) :
    ∫ ω, (max (x + G ω) 0) ^ d ∂P =
      ∫ t in Icc (-lam) lam, cavityKernel d (x + t) * P.real {ω | t ≤ G ω} := by
  have h1 : ∫ ω, (max (x + G ω) 0) ^ d ∂P =
      ∫ ω, (∫ t in Icc (-lam) lam,
        (Iic (G ω)).indicator (fun t ↦ cavityKernel d (x + t)) t) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hG_range] with ω hω
    exact rpow_max_eq_integral_Icc hd hx hω
  rw [h1]
  set F : Ω × ℝ → ℝ :=
    {p : Ω × ℝ | p.2 ≤ G p.1}.indicator (fun p ↦ cavityKernel d (x + p.2))
  have hF_eq : ∀ ω t, (Iic (G ω)).indicator (fun t ↦ cavityKernel d (x + t)) t = F (ω, t) := by
    intro ω t
    by_cases h : t ≤ G ω
    · simp only [F, Set.indicator, mem_Iic, Set.mem_ofPred_eq, h, ↓reduceIte]
    · simp only [F, Set.indicator, mem_Iic, Set.mem_ofPred_eq, h, ↓reduceIte]
  simp_rw [hF_eq]
  have hF_meas : Measurable F :=
    ((measurable_cavityKernel d).comp (measurable_const.add measurable_snd)).indicator
      (measurableSet_le measurable_snd (hG_meas.comp measurable_fst))
  have hF_int : Integrable F (P.prod (volume.restrict (Icc (-lam) lam))) := by
    refine (integrable_const (d * (2 * lam) ^ (d - 1))).mono' hF_meas.aestronglyMeasurable ?_
    have hI := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-lam) lam)
    have hprod_ae : ∀ᵐ p ∂(P.prod (volume.restrict (Icc (-lam) lam))), p.2 ∈ Icc (-lam) lam :=
      (Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_Icc)).mpr
        (ae_of_all _ fun _ ↦ hI.mono fun _ hy ↦ ⟨trivial, hy⟩) |>.mono fun _ h ↦ h.2
    filter_upwards [hprod_ae] with ⟨ω, t⟩ ht
    have hnn : 0 ≤ F (ω, t) :=
      indicator_nonneg (fun _ _ ↦ cavityKernel_nonneg hd _) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (indicator_le_self' (fun _ _ ↦ cavityKernel_nonneg hd _) _).trans
      (cavityKernel_le_bound hd (by linarith) (by linarith [hx.2, ht.2]))
  rw [MeasureTheory.integral_integral_swap (f := fun ω t ↦ F (ω, t)) hF_int]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hslice : (fun ω ↦ F (ω, t)) = {ω | t ≤ G ω}.indicator (fun _ ↦ cavityKernel d (x + t)) := by
    ext ω; simp [F, Set.indicator]
  rw [hslice, integral_indicator_const _ (measurableSet_le measurable_const hG_meas),
    smul_eq_mul, mul_comm]

/-- 2D Fubini formula for products `E[(max (x₁ + G₁) 0)^d * (max (x₂ + G₂) 0)^d]`. -/
lemma integral_mul_rpow_max_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d lam x₁ x₂ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hx₁ : x₁ ∈ Icc (-lam) lam) (hx₂ : x₂ ∈ Icc (-lam) lam)
    {G₁ G₂ : Ω → ℝ} (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_range : ∀ᵐ ω ∂P, G₁ ω ∈ Icc (-lam) lam)
    (hG₂_range : ∀ᵐ ω ∂P, G₂ ω ∈ Icc (-lam) lam) :
    ∫ ω, (max (x₁ + G₁ ω) 0) ^ d * (max (x₂ + G₂ ω) 0) ^ d ∂P =
      ∫ t₁ in Icc (-lam) lam, ∫ t₂ in Icc (-lam) lam,
        cavityKernel d (x₁ + t₁) * cavityKernel d (x₂ + t₂) *
          P.real {ω | t₁ ≤ G₁ ω ∧ t₂ ≤ G₂ ω} := by
  set μI := volume.restrict (Icc (-lam) lam)
  set F : Ω × (ℝ × ℝ) → ℝ :=
    {p : Ω × (ℝ × ℝ) | p.2.1 ≤ G₁ p.1 ∧ p.2.2 ≤ G₂ p.1}.indicator
      (fun p ↦ cavityKernel d (x₁ + p.2.1) * cavityKernel d (x₂ + p.2.2))
  have hF_meas : Measurable F := by
    have hs1 : MeasurableSet {p : Ω × (ℝ × ℝ) | p.2.1 ≤ G₁ p.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) (hG₁_meas.comp measurable_fst)
    have hs2 : MeasurableSet {p : Ω × (ℝ × ℝ) | p.2.2 ≤ G₂ p.1} :=
      measurableSet_le (measurable_snd.comp measurable_snd) (hG₂_meas.comp measurable_fst)
    have hk1 : Measurable (fun p : Ω × (ℝ × ℝ) ↦ cavityKernel d (x₁ + p.2.1)) :=
      (measurable_cavityKernel d).comp (measurable_const.add (measurable_fst.comp measurable_snd))
    have hk2 : Measurable (fun p : Ω × (ℝ × ℝ) ↦ cavityKernel d (x₂ + p.2.2)) :=
      (measurable_cavityKernel d).comp (measurable_const.add (measurable_snd.comp measurable_snd))
    exact (hk1.mul hk2).indicator (hs1.inter hs2)
  have hF_int : Integrable F (P.prod (μI.prod μI)) := by
    refine (integrable_const ((d * (2 * lam) ^ (d - 1)) ^ 2)).mono'
      hF_meas.aestronglyMeasurable ?_
    have hI := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-lam) lam)
    have hII : ∀ᵐ q ∂(μI.prod μI), q.1 ∈ Icc (-lam) lam ∧ q.2 ∈ Icc (-lam) lam :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (by filter_upwards [hI] with t₁ ht₁; filter_upwards [hI] with t₂ ht₂; exact ⟨ht₁, ht₂⟩)
    have hPII : ∀ᵐ p ∂(P.prod (μI.prod μI)),
        p.2.1 ∈ Icc (-lam) lam ∧ p.2.2 ∈ Icc (-lam) lam :=
      (Measure.ae_prod_iff_ae_ae
        (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
        (ae_of_all _ fun _ ↦ hII.mono fun _ h ↦ ⟨trivial, h⟩) |>.mono fun _ h ↦ h.2
    filter_upwards [hPII] with ⟨ω, t₁, t₂⟩ ⟨ht₁, ht₂⟩
    have hnn : 0 ≤ F (ω, t₁, t₂) := indicator_nonneg
      (fun _ _ ↦ mul_nonneg (cavityKernel_nonneg hd _) (cavityKernel_nonneg hd _)) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine (indicator_le_self'
      (fun _ _ ↦ mul_nonneg (cavityKernel_nonneg hd _) (cavityKernel_nonneg hd _)) _).trans ?_
    rw [sq]
    exact mul_le_mul
      (cavityKernel_le_bound hd (by linarith) (by linarith [hx₁.2, ht₁.2]))
      (cavityKernel_le_bound hd (by linarith) (by linarith [hx₂.2, ht₂.2]))
      (cavityKernel_nonneg hd _) (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith) _))
  have hstep1 : ∫ ω, (max (x₁ + G₁ ω) 0) ^ d * (max (x₂ + G₂ ω) 0) ^ d ∂P =
      ∫ ω, (∫ q, F (ω, q) ∂(μI.prod μI)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hG₁_range, hG₂_range] with ω hω₁ hω₂
    rw [rpow_max_eq_integral_Icc hd hx₁ hω₁, rpow_max_eq_integral_Icc hd hx₂ hω₂,
      ← MeasureTheory.integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun ⟨t₁, t₂⟩ ↦ ?_)
    by_cases h1 : t₁ ≤ G₁ ω <;> by_cases h2 : t₂ ≤ G₂ ω <;>
      simp [F, h1, h2]
  rw [hstep1, MeasureTheory.integral_integral_swap (f := fun ω q ↦ F (ω, q)) hF_int]
  have hinner_int : Integrable (fun q : ℝ × ℝ ↦ ∫ ω, F (ω, q) ∂P) (μI.prod μI) :=
    hF_int.integral_prod_right
  rw [MeasureTheory.integral_prod _ hinner_int]
  refine setIntegral_congr_fun measurableSet_Icc fun t₁ _ ↦
    setIntegral_congr_fun measurableSet_Icc fun t₂ _ ↦ ?_
  have hslice : (fun ω ↦ F (ω, t₁, t₂)) =
      {ω | t₁ ≤ G₁ ω ∧ t₂ ≤ G₂ ω}.indicator
        (fun _ ↦ cavityKernel d (x₁ + t₁) * cavityKernel d (x₂ + t₂)) := by
    ext ω; simp [F, Set.indicator]
  have hmeas_set : MeasurableSet {ω | t₁ ≤ G₁ ω ∧ t₂ ≤ G₂ ω} :=
    (measurableSet_le measurable_const hG₁_meas).inter (measurableSet_le measurable_const hG₂_meas)
  rw [hslice, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_comm]

/-- 2D Fubini formula for `(d / (d + 1)) * E[(max (G₁ + G₂) 0) ^ (d + 1)]`. -/
lemma integral_rpow_add_one_max_eq_double_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {G₁ G₂ : Ω → ℝ} (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_range : ∀ᵐ ω ∂P, G₁ ω ∈ Icc (-lam) lam)
    (hG₂_range : ∀ᵐ ω ∂P, G₂ ω ∈ Icc (-lam) lam) :
    (d / (d + 1)) * ∫ ω, (max (G₁ ω + G₂ ω) 0) ^ (d + 1) ∂P =
      d * ∫ s in Icc (-lam) lam, ∫ t in Icc (-lam) lam,
        cavityKernel d (s + t) * P.real {ω | s ≤ G₁ ω ∧ t ≤ G₂ ω} := by
  set μI := volume.restrict (Icc (-lam) lam)
  set F : Ω × (ℝ × ℝ) → ℝ :=
    {p : Ω × (ℝ × ℝ) | p.2.1 ≤ G₁ p.1 ∧ p.2.2 ≤ G₂ p.1}.indicator
      (fun p ↦ cavityKernel d (p.2.1 + p.2.2))
  have hF_meas : Measurable F := by
    have hs1 : MeasurableSet {p : Ω × (ℝ × ℝ) | p.2.1 ≤ G₁ p.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) (hG₁_meas.comp measurable_fst)
    have hs2 : MeasurableSet {p : Ω × (ℝ × ℝ) | p.2.2 ≤ G₂ p.1} :=
      measurableSet_le (measurable_snd.comp measurable_snd) (hG₂_meas.comp measurable_fst)
    have hk : Measurable (fun p : Ω × (ℝ × ℝ) ↦ cavityKernel d (p.2.1 + p.2.2)) :=
      (measurable_cavityKernel d).comp
        ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
    exact hk.indicator (hs1.inter hs2)
  have hF_int : Integrable F (P.prod (μI.prod μI)) := by
    refine (integrable_const (d * (2 * lam) ^ (d - 1))).mono' hF_meas.aestronglyMeasurable ?_
    have hI := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-lam) lam)
    have hII : ∀ᵐ q ∂(μI.prod μI), q.1 ∈ Icc (-lam) lam ∧ q.2 ∈ Icc (-lam) lam :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (by filter_upwards [hI] with s hs; filter_upwards [hI] with t ht; exact ⟨hs, ht⟩)
    have hPII : ∀ᵐ p ∂(P.prod (μI.prod μI)),
        p.2.1 ∈ Icc (-lam) lam ∧ p.2.2 ∈ Icc (-lam) lam :=
      (Measure.ae_prod_iff_ae_ae
        (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
        (ae_of_all _ fun _ ↦ hII.mono fun _ h ↦ ⟨trivial, h⟩) |>.mono fun _ h ↦ h.2
    filter_upwards [hPII] with ⟨ω, s, t⟩ ⟨hs, ht⟩
    have hnn : 0 ≤ F (ω, s, t) := indicator_nonneg (fun _ _ ↦ cavityKernel_nonneg hd _) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (indicator_le_self' (fun _ _ ↦ cavityKernel_nonneg hd _) _).trans
      (cavityKernel_le_bound hd (by linarith) (by linarith [hs.2, ht.2]))
  rw [← integral_const_mul]
  have hstep1 : ∫ ω, (d / (d + 1)) * (max (G₁ ω + G₂ ω) 0) ^ (d + 1) ∂P =
      d * ∫ ω, (∫ q, F (ω, q) ∂(μI.prod μI)) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG₁_range, hG₂_range] with ω hω₁ hω₂
    rw [rpow_add_one_max_eq_double_integral hd hω₁ hω₂]
    congr 1
    have hslice_int : Integrable (fun q : ℝ × ℝ ↦ F (ω, q)) (μI.prod μI) := by
      refine (integrable_const (d * (2 * lam) ^ (d - 1))).mono'
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      have hI := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-lam) lam)
      have hII : ∀ᵐ q ∂(μI.prod μI), q.1 ∈ Icc (-lam) lam ∧ q.2 ∈ Icc (-lam) lam :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (by filter_upwards [hI] with s hs; filter_upwards [hI] with t ht; exact ⟨hs, ht⟩)
      filter_upwards [hII] with ⟨s, t⟩ ⟨hs, ht⟩
      have hnn : 0 ≤ F (ω, s, t) := indicator_nonneg (fun _ _ ↦ cavityKernel_nonneg hd _) _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (indicator_le_self' (fun _ _ ↦ cavityKernel_nonneg hd _) _).trans
        (cavityKernel_le_bound hd (by linarith) (by linarith [hs.2, ht.2]))
    rw [MeasureTheory.integral_prod _ hslice_int]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦
      setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    by_cases h1 : s ≤ G₁ ω <;> by_cases h2 : t ≤ G₂ ω <;> simp [F, h1, h2]
  rw [hstep1, MeasureTheory.integral_integral_swap (f := fun ω q ↦ F (ω, q)) hF_int,
    MeasureTheory.integral_prod _ hF_int.integral_prod_right]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hslice : (fun ω ↦ F (ω, s, t)) =
      {ω | s ≤ G₁ ω ∧ t ≤ G₂ ω}.indicator (fun _ ↦ cavityKernel d (s + t)) := by
    ext ω; simp [F, Set.indicator]
  have hmeas_set : MeasurableSet {ω | s ≤ G₁ ω ∧ t ≤ G₂ ω} :=
    (measurableSet_le measurable_const hG₁_meas).inter (measurableSet_le measurable_const hG₂_meas)
  rw [hslice, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_comm]

/-! ### Variance contraction and depth induction -/

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a) - exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hle : exp (-b) ≤ exp (-a) := exp_le_exp.mpr (neg_le_neg hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h1 : exp (-a) - exp (-b) = exp (-a) * (1 - exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h2 : 1 - exp (-(b - a)) ≤ b - a := by linarith [add_one_le_exp (-(b - a))]
  have h3 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h4 : 0 ≤ 1 - exp (-(b - a)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [h1]
  exact (mul_le_of_le_one_left h4 h3).trans h2

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_int : Integrable (fun ω ↦ |Z ω|) P)
    (hZ_sq : Integrable (fun ω ↦ (Z ω) ^ 2) P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  set m := ∫ ω, |Z ω| ∂P
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hvar_nn : 0 ≤ ∫ ω, (|Z ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∀ ω, (|Z ω| - m) ^ 2 = (Z ω) ^ 2 - 2 * m * |Z ω| + m ^ 2 := fun ω ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hexpand] at hvar_nn
  have hint1 : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * m * |Z ω|) P :=
    hZ_sq.sub (hZ_int.const_mul (2 * m))
  rw [integral_add hint1 (integrable_const _), integral_sub hZ_sq (hZ_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
  have hsq : m ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂P := by linarith
  exact (Real.sqrt_sq hm_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Core L1 contraction bound for the exponential of the empirical cavity sum `S(X)`. -/
lemma integral_abs_exp_neg_avg_sub_le {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {n : ℕ} (hn : 0 < n) (k c : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (A' B : Finset (Fin n))
    (hB_card : n ≤ B.card + c) (upper : Bool) {x : ℝ} (hx : x ∈ Icc (-lam) lam)
    (h1v : ∀ j ∈ B, ∀ t ∈ Ioc (-lam) lam,
      |(weibullMatrixMeasure d n).real
          {X | t ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j} -
        cavityIter (!upper) d lam k t| ≤ δ)
    (h2v : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ → ∀ t₁ ∈ Ioc (-lam) lam, ∀ t₂ ∈ Ioc (-lam) lam,
      |(weibullMatrixMeasure d n).real
          {X | t₁ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₁ ∧
               t₂ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₂} -
        cavityIter (!upper) d lam k t₁ * cavityIter (!upper) d lam k t₂| ≤ δ) :
    ∫ X, |exp (- (1 / (n : ℝ)) *
            ∑ j ∈ B, (max (x + gameL (!upper) lam k B A'
              (fun b a ↦ rescaledW d n X a b) j) 0) ^ d) -
          cavityIter upper d lam (k + 1) x| ∂weibullMatrixMeasure d n ≤
      Real.sqrt (((2 * lam) ^ d) ^ 2 * (3 * δ + (2 * (c : ℝ) + 1) / (n : ℝ))) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set P := weibullMatrixMeasure d n
  set G : Fin n → (Fin n → Fin n → ℝ) → ℝ := fun j X ↦
    gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j
  set Y : Fin n → (Fin n → Fin n → ℝ) → ℝ := fun j X ↦ (max (x + G j X) 0) ^ d
  set S : (Fin n → Fin n → ℝ) → ℝ := fun X ↦ (1 / (n : ℝ)) * ∑ j ∈ B, Y j X
  set h : ℝ → ℝ := cavityIter (!upper) d lam k
  set I : ℝ := ∫ t in Icc (-lam) lam, cavityKernel d (x + t) * h t
  set M : ℝ := (2 * lam) ^ d
  have hM_nn : 0 ≤ M := rpow_nonneg (by linarith) d
  have hiter_eq : cavityIter upper d lam (k + 1) x = exp (- I) := by
    rw [cavityIter_succ]
    exact truncatedCavityOp_eq_exp_neg_setIntegral_Icc hd
      (cavityIter_aestronglyMeasurable hd hlam.le (!upper) k)
      (fun y _ ↦ cavityIter_mem_Icc (!upper) d lam k y) hx
  have hG_meas : ∀ j, Measurable (G j) := fun j ↦
    measurable_gameL_rescaled_transpose (!upper) k B A' j
  have hG_range : ∀ j, ∀ᵐ X ∂P, G j X ∈ Icc (-lam) lam := fun j ↦ by
    filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
    exact gameL_mem_Icc_both hlam.le (!upper) k B A' (fun a b ↦ hX b a) j
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦
    ((measurable_const.add (hG_meas j)).max measurable_const).pow_const d
  have hY_le_M : ∀ j, ∀ᵐ X ∂P, 0 ≤ Y j X ∧ Y j X ≤ M := fun j ↦ by
    filter_upwards [hG_range j] with X hX
    exact ⟨rpow_nonneg (le_max_right _ _) _,
      rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hx.2, hX.2]) (by linarith)) hd_pos.le⟩
  have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
    (integrable_const M).mono' (hY_meas j).aestronglyMeasurable
      ((hY_le_M j).mono fun X ⟨h0, hM⟩ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hM)
  have hY_mul_int : ∀ j₁ j₂, Integrable (fun X ↦ Y j₁ X * Y j₂ X) P := fun j₁ j₂ ↦
    (integrable_const (M * M)).mono' ((hY_meas j₁).mul (hY_meas j₂)).aestronglyMeasurable
      (by
        filter_upwards [hY_le_M j₁, hY_le_M j₂] with X ⟨h0₁, hM₁⟩ ⟨h0₂, hM₂⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0₁ h0₂)]
        exact mul_le_mul hM₁ hM₂ h0₂ hM_nn)
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum B fun j _ ↦ hY_meas j)
  have hS_nn : ∀ X, 0 ≤ S X := fun X ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ rpow_nonneg (le_max_right _ _) _)
  have hS_le_M : ∀ᵐ X ∂P, S X ≤ M := by
    have hall : ∀ᵐ X ∂P, ∀ j ∈ B, Y j X ≤ M :=
      (ae_ball_iff B.countable_toSet).mpr fun j _ ↦ (hY_le_M j).mono fun _ h ↦ h.2
    filter_upwards [hall] with X hX
    have hsum : ∑ j ∈ B, Y j X ≤ (B.card : ℝ) * M := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hX
    have hcard : (B.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    calc S X ≤ (1 / (n : ℝ)) * ((B.card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM_nn) (by positivity)
      _ = M := by field_simp
  have hS_int : Integrable S P :=
    (integrable_const M).mono' hS_meas.aestronglyMeasurable
      (hS_le_M.mono fun X hX ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn X)]; exact hX)
  have hS_sq_int : Integrable (fun X ↦ (S X) ^ 2) P :=
    (integrable_const (M ^ 2)).mono' (hS_meas.pow_const 2).aestronglyMeasurable
      (hS_le_M.mono fun X hX ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hS_nn X, hM_nn]) hX)
  have hK_int : IntegrableOn (fun t ↦ cavityKernel d (x + t)) (Icc (-lam) lam) volume :=
    ((continuousOn_const (c := d * (2 * lam) ^ (d - 1))).integrableOn_Icc (μ := volume)).mono'
      ((measurable_cavityKernel d).comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (cavityKernel_nonneg hd _)]
        exact cavityKernel_le_bound hd (by linarith) (by linarith [hx.2, ht.2]))
  have hKh_int : IntegrableOn (fun t ↦ cavityKernel d (x + t) * h t) (Icc (-lam) lam) volume :=
    hK_int.mono' (hK_int.aestronglyMeasurable.mul
        (cavityIter_aestronglyMeasurable hd hlam.le (!upper) k))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        have hht := cavityIter_mem_Icc (!upper) d lam k t
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cavityKernel_nonneg hd _) hht.1)]
        exact mul_le_of_le_one_right (cavityKernel_nonneg hd _) hht.2)
  have hK_le_M : ∫ t in Icc (-lam) lam, cavityKernel d (x + t) ≤ M := by
    rw [setIntegral_cavityKernel_add_Icc hd hx]
    exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hx.2]) (by linarith)) hd_pos.le
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun t _ ↦
    mul_nonneg (cavityKernel_nonneg hd _) (cavityIter_mem_Icc (!upper) d lam k t).1
  have hI_le_M : I ≤ M := by
    calc I ≤ ∫ t in Icc (-lam) lam, cavityKernel d (x + t) :=
          setIntegral_mono_on hKh_int hK_int measurableSet_Icc fun t _ ↦
            mul_le_of_le_one_right (cavityKernel_nonneg hd _)
              (cavityIter_mem_Icc (!upper) d lam k t).2
      _ ≤ M := hK_le_M
  -- Step 1: reduce `E[|exp(-S) - exp(-I)|]` to `√(E[(S - I)^2])`.
  have hstep_lip : ∫ X, |exp (- (1 / (n : ℝ)) * ∑ j ∈ B, Y j X) -
      cavityIter upper d lam (k + 1) x| ∂P ≤ ∫ X, |S X - I| ∂P := by
    rw [hiter_eq]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hS_int.sub (integrable_const I)).abs (ae_of_all _ fun X ↦ ?_)
    dsimp only
    have hneg : - (1 / (n : ℝ)) * ∑ j ∈ B, Y j X = - S X := by simp [S]
    rw [hneg]
    exact abs_exp_neg_sub_exp_neg_le (hS_nn X) hI_nn
  have hCS : ∫ X, |S X - I| ∂P ≤ Real.sqrt (∫ X, (S X - I) ^ 2 ∂P) :=
    integral_abs_le_sqrt_integral_sq (hS_int.sub (integrable_const I)).abs
      (by
        have heq : (fun X ↦ (S X - I) ^ 2) = fun X ↦ (S X) ^ 2 - 2 * I * S X + I ^ 2 := by
          ext X; ring
        rw [heq]
        exact (hS_sq_int.sub (hS_int.const_mul (2 * I))).add (integrable_const _))
  -- Step 2: lower bound on `E[S]` (`I - E[S] ≤ M * δ + (c / n) * M`).
  have hEY_ge : ∀ j ∈ B, I - M * δ ≤ ∫ X, Y j X ∂P := fun j hj ↦ by
    rw [integral_rpow_max_eq_setIntegral hd hlam hx (hG_meas j) (hG_range j)]
    have hanti : Antitone (fun t ↦ P.real {X | t ≤ G j X}) :=
      fun _ _ hab ↦ measureReal_mono fun _ h ↦ hab.trans h
    have hKp_int : IntegrableOn (fun t ↦ cavityKernel d (x + t) * P.real {X | t ≤ G j X})
        (Icc (-lam) lam) volume :=
      (hK_int.mono' (hK_int.aestronglyMeasurable.mul hanti.measurable.aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (cavityKernel_nonneg hd _) measureReal_nonneg)]
          exact mul_le_of_le_one_right (cavityKernel_nonneg hd _) measureReal_le_one))
    have hdiff : I - ∫ t in Icc (-lam) lam, cavityKernel d (x + t) * P.real {X | t ≤ G j X} ≤
        ∫ t in Icc (-lam) lam, cavityKernel d (x + t) * δ := by
      rw [← integral_sub hKh_int hKp_int, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc]
      refine setIntegral_mono_on
        (IntegrableOn.mono_set (hKh_int.sub hKp_int) Ioc_subset_Icc_self)
        (IntegrableOn.mono_set (hK_int.mul_const δ) Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht ↦ ?_
      have h1 := h1v j hj t ht
      rw [abs_le] at h1
      have hsub : cavityKernel d (x + t) * h t - cavityKernel d (x + t) * P.real {X | t ≤ G j X} =
          cavityKernel d (x + t) * (h t - P.real {X | t ≤ G j X}) := by ring
      rw [hsub]
      exact mul_le_mul_of_nonneg_left (by linarith [h1.1]) (cavityKernel_nonneg hd _)
    rw [integral_mul_const] at hdiff
    have hKM : (∫ t in Icc (-lam) lam, cavityKernel d (x + t)) * δ ≤ M * δ :=
      mul_le_mul_of_nonneg_right hK_le_M hδ
    linarith
  have hES_diff : I - ∫ X, S X ∂P ≤ M * δ + (c : ℝ) / (n : ℝ) * M := by
    have hES_eq : ∫ X, S X ∂P = (1 / (n : ℝ)) * ∑ j ∈ B, ∫ X, Y j X ∂P := by
      dsimp only [S]
      rw [integral_const_mul, integral_finsetSum B fun j _ ↦ hY_int j]
    rw [hES_eq]
    have hsum_ge : (B.card : ℝ) * (I - M * δ) ≤ ∑ j ∈ B, ∫ X, Y j X ∂P := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hEY_ge
    have hBn : 1 - (c : ℝ) / (n : ℝ) ≤ (B.card : ℝ) / (n : ℝ) := by
      have hcard : (n : ℝ) ≤ (B.card : ℝ) + (c : ℝ) := by exact_mod_cast hB_card
      rw [sub_le_iff_le_add, ← add_div, one_le_div hn_pos]
      exact hcard
    have hBn_le : (B.card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    have hscaled : ((B.card : ℝ) / (n : ℝ)) * (I - M * δ) ≤
        (1 / (n : ℝ)) * ∑ j ∈ B, ∫ X, Y j X ∂P := by
      calc ((B.card : ℝ) / (n : ℝ)) * (I - M * δ)
          = (1 / (n : ℝ)) * ((B.card : ℝ) * (I - M * δ)) := by ring
        _ ≤ (1 / (n : ℝ)) * ∑ j ∈ B, ∫ X, Y j X ∂P :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have h1 : (1 - (c : ℝ) / (n : ℝ)) * I ≤ ((B.card : ℝ) / (n : ℝ)) * I :=
      mul_le_mul_of_nonneg_right hBn hI_nn
    have h2 : ((B.card : ℝ) / (n : ℝ)) * (M * δ) ≤ 1 * (M * δ) :=
      mul_le_mul_of_nonneg_right hBn_le (mul_nonneg hM_nn hδ)
    have h3 : (c : ℝ) / (n : ℝ) * I ≤ (c : ℝ) / (n : ℝ) * M :=
      mul_le_mul_of_nonneg_left hI_le_M (by positivity)
    linarith
  -- Step 3: upper bound on `E[S^2]` (`E[S^2] - I^2 ≤ M^2 / n + M^2 * δ`).
  have hEY2_off : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ →
      ∫ X, Y j₁ X * Y j₂ X ∂P ≤ I ^ 2 + M ^ 2 * δ := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    rw [integral_mul_rpow_max_eq_setIntegral hd hlam hx hx (hG_meas j₁) (hG_meas j₂)
      (hG_range j₁) (hG_range j₂)]
    have hlhs_int : ∀ t₁ : ℝ, IntegrableOn
        (fun t₂ ↦ cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
          P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X})
        (Icc (-lam) lam) volume := fun t₁ ↦ by
      have hanti : Antitone (fun t₂ ↦ P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X}) :=
        fun a b hab ↦ measureReal_mono fun X ⟨h1, h2⟩ ↦ ⟨h1, hab.trans h2⟩
      refine (hK_int.const_mul (cavityKernel d (x + t₁))).mono'
        ((hK_int.const_mul (cavityKernel d (x + t₁))).aestronglyMeasurable.mul
          hanti.measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t₂ _
      have hnn := mul_nonneg (cavityKernel_nonneg hd (x + t₁)) (cavityKernel_nonneg hd (x + t₂))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]
      exact mul_le_of_le_one_right hnn measureReal_le_one
    have hinner_le : ∀ t₁ ∈ Ioc (-lam) lam,
        ∫ t₂ in Icc (-lam) lam,
          cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
            P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X} ≤
        cavityKernel d (x + t₁) * (h t₁ * I + M * δ) := fun t₁ ht₁ ↦ by
      have hterm_le : ∀ t₂ ∈ Ioc (-lam) lam,
          cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
            P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X} ≤
          cavityKernel d (x + t₁) * (h t₁ * (cavityKernel d (x + t₂) * h t₂) +
            cavityKernel d (x + t₂) * δ) := fun t₂ ht₂ ↦ by
        have h2 := (abs_le.mp (h2v j₁ hj₁ j₂ hj₂ hne t₁ ht₁ t₂ ht₂)).2
        have hnn : 0 ≤ cavityKernel d (x + t₁) * cavityKernel d (x + t₂) :=
          mul_nonneg (cavityKernel_nonneg hd _) (cavityKernel_nonneg hd _)
        calc cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
              P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X}
            ≤ cavityKernel d (x + t₁) * cavityKernel d (x + t₂) * (h t₁ * h t₂ + δ) :=
              mul_le_mul_of_nonneg_left (by linarith) hnn
          _ = cavityKernel d (x + t₁) * (h t₁ * (cavityKernel d (x + t₂) * h t₂) +
              cavityKernel d (x + t₂) * δ) := by ring
      have hdom_int : IntegrableOn
          (fun t₂ ↦ cavityKernel d (x + t₁) *
            (h t₁ * (cavityKernel d (x + t₂) * h t₂) + cavityKernel d (x + t₂) * δ))
          (Icc (-lam) lam) volume :=
        ((hKh_int.const_mul (h t₁)).add (hK_int.mul_const δ)).const_mul _
      rw [integral_Icc_eq_integral_Ioc]
      refine (setIntegral_mono_on ((hlhs_int t₁).mono_set Ioc_subset_Icc_self)
        (hdom_int.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hterm_le).trans ?_
      rw [← integral_Icc_eq_integral_Ioc, integral_const_mul,
        integral_add (hKh_int.const_mul _) (hK_int.mul_const _),
        integral_const_mul, integral_mul_const]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_le_M hδ))
        (cavityKernel_nonneg hd _)
    have houter_lhs_int : IntegrableOn
        (fun t₁ ↦ ∫ t₂ in Icc (-lam) lam,
          cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
            P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X})
        (Icc (-lam) lam) volume := by
      have hmeas_int : AEStronglyMeasurable
          (fun t₁ ↦ ∫ t₂ in Icc (-lam) lam,
            cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
              P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X})
          (volume.restrict (Icc (-lam) lam)) := by
        have hjoint : Measurable (fun p : ℝ × ℝ ↦
            cavityKernel d (x + p.1) * cavityKernel d (x + p.2) *
              P.real {X | p.1 ≤ G j₁ X ∧ p.2 ≤ G j₂ X}) := by
          have hp_meas : Measurable (fun p : ℝ × ℝ ↦ P.real {X | p.1 ≤ G j₁ X ∧ p.2 ≤ G j₂ X}) := by
            have hset : MeasurableSet {q : (ℝ × ℝ) × (Fin n → Fin n → ℝ) |
                q.1.1 ≤ G j₁ q.2 ∧ q.1.2 ≤ G j₂ q.2} :=
              (measurableSet_le (measurable_fst.comp measurable_fst)
                ((hG_meas j₁).comp measurable_snd)).inter
                (measurableSet_le (measurable_snd.comp measurable_fst)
                  ((hG_meas j₂).comp measurable_snd))
            exact (measurable_measure_prodMk_left hset).ennreal_toReal
          exact (((measurable_cavityKernel d).comp (measurable_const.add measurable_fst)).mul
            ((measurable_cavityKernel d).comp (measurable_const.add measurable_snd))).mul hp_meas
        exact hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine (hK_int.mul_const M).mono' hmeas_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t₁ _
      have hnn_int : 0 ≤ ∫ t₂ in Icc (-lam) lam,
          cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
            P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X} :=
        setIntegral_nonneg measurableSet_Icc fun t₂ _ ↦
          mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) (cavityKernel_nonneg hd _))
            measureReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_int]
      have hle_t2 : ∫ t₂ in Icc (-lam) lam,
          cavityKernel d (x + t₁) * cavityKernel d (x + t₂) *
            P.real {X | t₁ ≤ G j₁ X ∧ t₂ ≤ G j₂ X} ≤
          ∫ t₂ in Icc (-lam) lam, cavityKernel d (x + t₁) * cavityKernel d (x + t₂) :=
        setIntegral_mono_on (hlhs_int t₁) (hK_int.const_mul (cavityKernel d (x + t₁)))
          measurableSet_Icc fun t₂ _ ↦
            mul_le_of_le_one_right
              (mul_nonneg (cavityKernel_nonneg hd _) (cavityKernel_nonneg hd _))
              measureReal_le_one
      rw [integral_const_mul] at hle_t2
      exact hle_t2.trans (mul_le_mul_of_nonneg_left hK_le_M (cavityKernel_nonneg hd _))
    have houter_rhs_int : IntegrableOn
        (fun t₁ ↦ cavityKernel d (x + t₁) * (h t₁ * I + M * δ)) (Icc (-lam) lam) volume := by
      have heq : (fun t₁ ↦ cavityKernel d (x + t₁) * (h t₁ * I + M * δ)) =
          fun t₁ ↦ (cavityKernel d (x + t₁) * h t₁) * I + cavityKernel d (x + t₁) * (M * δ) := by
        ext t₁; ring
      rw [heq]
      exact (hKh_int.mul_const I).add (hK_int.mul_const (M * δ))
    rw [integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_on (houter_lhs_int.mono_set Ioc_subset_Icc_self)
      (houter_rhs_int.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hinner_le).trans ?_
    rw [← integral_Icc_eq_integral_Ioc]
    have heq : (fun t₁ ↦ cavityKernel d (x + t₁) * (h t₁ * I + M * δ)) =
        fun t₁ ↦ (cavityKernel d (x + t₁) * h t₁) * I + cavityKernel d (x + t₁) * (M * δ) := by
      ext t₁; ring
    rw [heq, integral_add (hKh_int.mul_const I) (hK_int.mul_const (M * δ)),
      integral_mul_const, integral_mul_const]
    have hKM : (∫ t₁ in Icc (-lam) lam, cavityKernel d (x + t₁)) * (M * δ) ≤ M * (M * δ) :=
      mul_le_mul_of_nonneg_right hK_le_M (mul_nonneg hM_nn hδ)
    nlinarith
  have hES2_le : ∫ X, (S X) ^ 2 ∂P ≤ I ^ 2 + M ^ 2 / (n : ℝ) + M ^ 2 * δ := by
    have hS2_eq : (fun X ↦ (S X) ^ 2) =
        fun X ↦ (1 / (n : ℝ) ^ 2) * ∑ j₁ ∈ B, ∑ j₂ ∈ B, Y j₁ X * Y j₂ X := by
      ext X
      dsimp only [S]
      rw [mul_pow, sq (∑ j ∈ B, Y j X), Finset.sum_mul_sum]
      ring
    rw [hS2_eq, integral_const_mul, integral_finsetSum B fun j₁ _ ↦
      integrable_finsetSum B fun j₂ _ ↦ hY_mul_int j₁ j₂]
    simp_rw [integral_finsetSum B fun j₂ _ ↦ hY_mul_int _ j₂]
    have hsum_le : ∑ j₁ ∈ B, ∑ j₂ ∈ B, ∫ X, Y j₁ X * Y j₂ X ∂P ≤
        (B.card : ℝ) * M ^ 2 + (B.card : ℝ) ^ 2 * (I ^ 2 + M ^ 2 * δ) := by
      have hrow : ∀ j₁ ∈ B, ∑ j₂ ∈ B, ∫ X, Y j₁ X * Y j₂ X ∂P ≤
          M ^ 2 + (B.card : ℝ) * (I ^ 2 + M ^ 2 * δ) := fun j₁ hj₁ ↦ by
        rw [← Finset.add_sum_erase B _ hj₁]
        have hdiag : ∫ X, Y j₁ X * Y j₁ X ∂P ≤ M ^ 2 := by
          calc ∫ X, Y j₁ X * Y j₁ X ∂P ≤ ∫ _X, M ^ 2 ∂P := by
                refine integral_mono_ae (hY_mul_int j₁ j₁) (integrable_const _) ?_
                filter_upwards [hY_le_M j₁] with X ⟨h0, hM⟩
                rw [sq]; exact mul_le_mul hM hM h0 hM_nn
            _ = M ^ 2 := by simp
        have hoff : ∑ j₂ ∈ B.erase j₁, ∫ X, Y j₁ X * Y j₂ X ∂P ≤
            (B.card : ℝ) * (I ^ 2 + M ^ 2 * δ) := by
          refine (Finset.sum_le_sum fun j₂ hj₂ ↦
            hEY2_off j₁ hj₁ j₂ (Finset.mem_of_mem_erase hj₂)
              (Finset.mem_erase.mp hj₂).1.symm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((B.erase j₁).card : ℝ) ≤ (B.card : ℝ) := by
            exact_mod_cast Finset.card_erase_le
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        linarith
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      ring_nf; rfl
    have hBn : (B.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    calc (1 / (n : ℝ) ^ 2) * ∑ j₁ ∈ B, ∑ j₂ ∈ B, ∫ X, Y j₁ X * Y j₂ X ∂P
        ≤ (1 / (n : ℝ) ^ 2) * ((B.card : ℝ) * M ^ 2 + (B.card : ℝ) ^ 2 * (I ^ 2 + M ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * M ^ 2 + (n : ℝ) ^ 2 * (I ^ 2 + M ^ 2 * δ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hBn (sq_nonneg M))
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hBn 2)
              (by positivity))) (by positivity)
      _ = I ^ 2 + M ^ 2 / (n : ℝ) + M ^ 2 * δ := by field_simp; ring
  -- Step 4: combine `E[(S - I)^2] = (E[S^2] - I^2) + 2 * I * (I - E[S])`.
  have hvar_eq : ∫ X, (S X - I) ^ 2 ∂P =
      (∫ X, (S X) ^ 2 ∂P - I ^ 2) + 2 * I * (I - ∫ X, S X ∂P) := by
    have heq : (fun X ↦ (S X - I) ^ 2) = fun X ↦ ((S X) ^ 2 - 2 * I * S X) + I ^ 2 := by
      ext X; ring
    have hsub_int : Integrable (fun X ↦ (S X) ^ 2 - 2 * I * S X) P :=
      hS_sq_int.sub (hS_int.const_mul (2 * I))
    rw [heq, integral_add hsub_int (integrable_const (I ^ 2)),
      integral_sub hS_sq_int (hS_int.const_mul (2 * I)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  have hvar_le : ∫ X, (S X - I) ^ 2 ∂P ≤ M ^ 2 * (3 * δ + (2 * (c : ℝ) + 1) / (n : ℝ)) := by
    rw [hvar_eq]
    have h2I : 2 * I * (I - ∫ X, S X ∂P) ≤ 2 * M * (M * δ + (c : ℝ) / (n : ℝ) * M) := by
      have h1 : 2 * I * (I - ∫ X, S X ∂P) ≤ 2 * I * (M * δ + (c : ℝ) / (n : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hES_diff (by linarith)
      have h2 : 2 * I * (M * δ + (c : ℝ) / (n : ℝ) * M) ≤
          2 * M * (M * δ + (c : ℝ) / (n : ℝ) * M) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans h2
    have hsum : (∫ X, (S X) ^ 2 ∂P - I ^ 2) + 2 * I * (I - ∫ X, S X ∂P) ≤
        (M ^ 2 / (n : ℝ) + M ^ 2 * δ) + 2 * M * (M * δ + (c : ℝ) / (n : ℝ) * M) := by
      linarith
    exact hsum.trans_eq (by ring)
  exact hstep_lip.trans (hCS.trans (Real.sqrt_le_sqrt hvar_le))

/-- **Main finite-depth exploration convergence theorem**: for every `d ≥ 1`, `lam > 0`, depth
`k : ℕ`, deletion budget `c : ℕ`, and `ε > 0`, for all sufficiently large `n` and all
`A, B ⊆ Fin n` with `|A|, |B| ≥ n - c`, the 1-vertex and 2-vertex survival probabilities of
`lowerGameL` and `upperGameL` lie within `ε` of `cavityLowerIter`/`cavityUpperIter` and their
products, uniformly in `(A, B, v, x)`. -/
theorem tendsto_gameL_survival {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (k : ℕ) :
    ∀ (c : ℕ) {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      ∀ (A B : Finset (Fin n)), n ≤ A.card + c → n ≤ B.card + c →
      ∀ (upper : Bool),
        (∀ v ∈ A, ∀ x ∈ Ioc (-lam) lam,
          |(weibullMatrixMeasure d n).real
              {X | x ≤ gameL upper lam k A B (rescaledW d n X) v} -
            cavityIter upper d lam k x| < ε) ∧
        (∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ≠ v₂ → ∀ x₁ ∈ Ioc (-lam) lam, ∀ x₂ ∈ Ioc (-lam) lam,
          |(weibullMatrixMeasure d n).real
              {X | x₁ ≤ gameL upper lam k A B (rescaledW d n X) v₁ ∧
                   x₂ ≤ gameL upper lam k A B (rescaledW d n X) v₂} -
            cavityIter upper d lam k x₁ * cavityIter upper d lam k x₂| < ε) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  induction k with
  | zero =>
    intro c ε hε
    refine ⟨1, fun n _ _ A B _ _ upper ↦ ?_⟩
    let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
      isProbabilityMeasure_weibullMatrixMeasure hd_pos n
    constructor
    · intro v _ x hx
      cases upper with
      | true =>
        have hset : {X : Fin n → Fin n → ℝ |
            x ≤ gameL true lam 0 A B (rescaledW d n X) v} = univ := by
          ext X; simp [gameL_zero, hx.2]
        rw [hset, probReal_univ, cavityIter_zero]
        simpa using hε
      | false =>
        have hnot : ¬ x ≤ -lam := not_le.mpr hx.1
        have hset : {X : Fin n → Fin n → ℝ |
            x ≤ gameL false lam 0 A B (rescaledW d n X) v} = ∅ := by
          ext X; simp [gameL_zero, hnot]
        rw [hset, measureReal_empty, cavityIter_zero]
        simpa using hε
    · intro v₁ _ v₂ _ _ x₁ hx₁ x₂ hx₂
      cases upper with
      | true =>
        have hset : {X : Fin n → Fin n → ℝ |
            x₁ ≤ gameL true lam 0 A B (rescaledW d n X) v₁ ∧
            x₂ ≤ gameL true lam 0 A B (rescaledW d n X) v₂} = univ := by
          ext X; simp [gameL_zero, hx₁.2, hx₂.2]
        rw [hset, probReal_univ, cavityIter_zero, cavityIter_zero]
        simpa using hε
      | false =>
        have hnot : ¬ x₁ ≤ -lam := not_le.mpr hx₁.1
        have hset : {X : Fin n → Fin n → ℝ |
            x₁ ≤ gameL false lam 0 A B (rescaledW d n X) v₁ ∧
            x₂ ≤ gameL false lam 0 A B (rescaledW d n X) v₂} = ∅ := by
          ext X; simp [gameL_zero, hnot]
        rw [hset, measureReal_empty, cavityIter_zero, cavityIter_zero]
        simpa using hε
  | succ k ih =>
    intro c ε hε
    set M : ℝ := (2 * lam) ^ d
    have hM_nn : 0 ≤ M := rpow_nonneg (by linarith) d
    set δ : ℝ := (ε / 3) ^ 2 / (6 * (M ^ 2 + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := ih (c + 2) hδ_pos
    -- Choose `N₂` large enough for both the `O(1/n)` variance term and reachability error.
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt
      (max ((2 * ((c + 2 : ℕ) : ℝ) + 1) * (M ^ 2 + 1) / ((ε / 3) ^ 2 / 2))
           (2 * (reachConst d lam (k + 1) + 1) / (ε / 3)))
    refine ⟨max (max N₁ N₂) 1, fun n hn hn1 A B hAc hBc upper ↦ ?_⟩
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hnN₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
      isProbabilityMeasure_weibullRowMeasure hd_pos n
    let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
      isProbabilityMeasure_weibullMatrixMeasure hd_pos n
    have hmp_t := measurePreserving_transpose_weibullMatrixMeasure hd_pos n
    -- Helper: bound the L1 contraction error to `< ε / 3` for `A'` with `n ≤ A'.card + (c + 2)`.
    have hL1_lt : ∀ (A' : Finset (Fin n)), n ≤ A'.card + (c + 2) → ∀ x ∈ Icc (-lam) lam,
        ∫ X, |exp (- (1 / (n : ℝ)) *
                ∑ j ∈ B, (max (x + gameL (!upper) lam k B A'
                  (fun b a ↦ rescaledW d n X a b) j) 0) ^ d) -
              cavityIter upper d lam (k + 1) x| ∂weibullMatrixMeasure d n < ε / 3 := by
      intro A' hA'c x hx
      have hB_c2 : n ≤ B.card + (c + 2) := hBc.trans (by omega)
      have hIH := hN₁ n hnN₁ hn1 B A' hB_c2 hA'c (!upper)
      -- Transfer `hIH` from `rescaledW` to transposed `rescaledW` via `hmp_t`.
      have h1v : ∀ j ∈ B, ∀ t ∈ Ioc (-lam) lam,
          |(weibullMatrixMeasure d n).real
              {X | t ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j} -
            cavityIter (!upper) d lam k t| ≤ δ := fun j hj t ht ↦ by
        have hpre : (fun X i j ↦ X j i) ⁻¹'
            {X | t ≤ gameL (!upper) lam k B A' (rescaledW d n X) j} =
            {X | t ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j} := by
          ext X; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rescaledW_transpose]
        have heq : (weibullMatrixMeasure d n).real
            {X | t ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j} =
            (weibullMatrixMeasure d n).real
              {X | t ≤ gameL (!upper) lam k B A' (rescaledW d n X) j} := by
          rw [← hpre, measureReal_def, hmp_t.measure_preimage
            (measurableSet_le measurable_const
              (measurable_gameL_rescaled (!upper) k B A' j)).nullMeasurableSet,
            ← measureReal_def]
        rw [heq]
        exact (hIH.1 j hj t ht).le
      have h2v : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ → ∀ t₁ ∈ Ioc (-lam) lam, ∀ t₂ ∈ Ioc (-lam) lam,
          |(weibullMatrixMeasure d n).real
              {X | t₁ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₁ ∧
                   t₂ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₂} -
            cavityIter (!upper) d lam k t₁ * cavityIter (!upper) d lam k t₂| ≤ δ :=
        fun j₁ hj₁ j₂ hj₂ hne t₁ ht₁ t₂ ht₂ ↦ by
          have hmeas2 : MeasurableSet
              {X : Fin n → Fin n → ℝ |
                t₁ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₁ ∧
                t₂ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₂} :=
            (measurableSet_le measurable_const (measurable_gameL_rescaled (!upper) k B A' j₁)).inter
              (measurableSet_le measurable_const (measurable_gameL_rescaled (!upper) k B A' j₂))
          have hpre : (fun X i j ↦ X j i) ⁻¹'
              {X | t₁ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₁ ∧
                   t₂ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₂} =
              {X | t₁ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₁ ∧
                   t₂ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₂} := by
            ext X; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rescaledW_transpose]
          have heq : (weibullMatrixMeasure d n).real
              {X | t₁ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₁ ∧
                   t₂ ≤ gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j₂} =
              (weibullMatrixMeasure d n).real
                {X | t₁ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₁ ∧
                     t₂ ≤ gameL (!upper) lam k B A' (rescaledW d n X) j₂} := by
            rw [← hpre, measureReal_def, hmp_t.measure_preimage hmeas2.nullMeasurableSet,
              ← measureReal_def]
          rw [heq]
          exact (hIH.2 j₁ hj₁ j₂ hj₂ hne t₁ ht₁ t₂ ht₂).le
      have hbound := integral_abs_exp_neg_avg_sub_le hd hlam hn1 k (c + 2) hδ_pos.le A' B
        hB_c2 upper hx h1v h2v
      refine hbound.trans_lt ?_
      have hterm1 : M ^ 2 * (3 * δ) < (ε / 3) ^ 2 / 2 := by
        have hlt : M ^ 2 < M ^ 2 + 1 := by linarith
        calc M ^ 2 * (3 * δ) < (M ^ 2 + 1) * (3 * δ) :=
              mul_lt_mul_of_pos_right hlt (by positivity)
          _ = (ε / 3) ^ 2 / 2 := by
              dsimp only [δ]
              have hne : M ^ 2 + 1 ≠ 0 := by positivity
              field_simp
              ring
      have hterm2 : M ^ 2 * ((2 * ((c + 2 : ℕ) : ℝ) + 1) / (n : ℝ)) < (ε / 3) ^ 2 / 2 := by
        have hgt : (2 * ((c + 2 : ℕ) : ℝ) + 1) * (M ^ 2 + 1) / ((ε / 3) ^ 2 / 2) < (n : ℝ) :=
          (le_max_left _ _).trans_lt (hN₂.trans_le hnN₂)
        have hdiv : (2 * ((c + 2 : ℕ) : ℝ) + 1) * (M ^ 2 + 1) / (n : ℝ) < (ε / 3) ^ 2 / 2 := by
          rw [div_lt_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 3) ^ 2 / 2)).mp hgt
          linarith
        have hle : M ^ 2 * ((2 * ((c + 2 : ℕ) : ℝ) + 1) / (n : ℝ)) ≤
            (2 * ((c + 2 : ℕ) : ℝ) + 1) * (M ^ 2 + 1) / (n : ℝ) := by
          have hr : M ^ 2 * ((2 * ((c + 2 : ℕ) : ℝ) + 1) / (n : ℝ)) =
              (2 * ((c + 2 : ℕ) : ℝ) + 1) * M ^ 2 / (n : ℝ) := by ring
          rw [hr]
          gcongr
          linarith
        exact hle.trans_lt hdiv
      have hinside : M ^ 2 * (3 * δ + (2 * ((c + 2 : ℕ) : ℝ) + 1) / (n : ℝ)) < (ε / 3) ^ 2 := by
        linarith
      calc Real.sqrt (M ^ 2 * (3 * δ + (2 * ((c + 2 : ℕ) : ℝ) + 1) / (n : ℝ)))
          < Real.sqrt ((ε / 3) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
        _ = ε / 3 := Real.sqrt_sq (by linarith)
    constructor
    · -- 1-vertex survival convergence.
      intro v hv x hx
      have hmeasE : MeasurableSet
          {X : Fin n → Fin n → ℝ | x ≤ gameL upper lam (k + 1) A B (rescaledW d n X) v} :=
        measurableSet_le measurable_const (measurable_gameL_rescaled upper (k + 1) A B v)
      rw [measureReal_weibullMatrixMeasure_peel_row hd_pos n v hmeasE]
      have hinner : ∀ X, (weibullRowMeasure d n).real
          {r | Function.update X v r ∈
            {Y | x ≤ gameL upper lam (k + 1) A B (rescaledW d n Y) v}} =
          exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (x + gameL (!upper) lam k B (A.erase v)
            (fun b a ↦ rescaledW d n X a b) j) 0) ^ d) := fun X ↦ by
        have hset : {r : Fin n → ℝ | Function.update X v r ∈
            {Y | x ≤ gameL upper lam (k + 1) A B (rescaledW d n Y) v}} =
            {r : Fin n → ℝ | ∀ j ∈ B, x + gameL (!upper) lam k B (A.erase v)
              (fun b a ↦ rescaledW d n X a b) j ≤ (n : ℝ) ^ (1 / d) * r j} := by
          ext r
          simp only [Set.mem_ofPred_eq, gameL_succ, le_finsetMinWith_iff, hx.2, true_and]
          refine forall₂_congr fun j _ ↦ ?_
          have hcongr : gameL (!upper) lam k B (A.erase v)
              (fun b a ↦ rescaledW d n (Function.update X v r) a b) j =
              gameL (!upper) lam k B (A.erase v) (fun b a ↦ rescaledW d n X a b) j :=
            gameL_congr_weights_both (!upper) lam k B (A.erase v) j fun b _ a ha ↦ by
              simp only [rescaledW_apply, Function.update_of_ne (Finset.mem_erase.mp ha).1]
          rw [hcongr]
          simp only [rescaledW_apply, Function.update_self, le_sub_iff_add_le]
        rw [hset]
        exact weibullRowMeasure_real_rescaled_forall_ge hd_pos hn1 B _
      simp_rw [hinner]
      have hconst_int : cavityIter upper d lam (k + 1) x =
          ∫ _X, cavityIter upper d lam (k + 1) x ∂weibullMatrixMeasure d n := by simp
      have hexp_int : Integrable (fun X ↦ exp (- (1 / (n : ℝ)) * ∑ j ∈ B,
          (max (x + gameL (!upper) lam k B (A.erase v)
            (fun b a ↦ rescaledW d n X a b) j) 0) ^ d)) (weibullMatrixMeasure d n) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun X ↦ ?_)
        · exact (measurable_const.mul (Finset.measurable_sum B fun j _ ↦
            ((measurable_const.add (measurable_gameL_rescaled_transpose (!upper) k B
              (A.erase v) j)).max measurable_const).pow_const d)).exp.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
            (Finset.sum_nonneg fun j _ ↦ rpow_nonneg (le_max_right _ _) _))
      conv_lhs => rw [hconst_int, ← integral_sub hexp_int (integrable_const _)]
      have hcard_er : n ≤ (A.erase v).card + (c + 2) := by
        have h1 := Finset.card_erase_add_one hv
        omega
      calc |∫ X, (exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (x + gameL (!upper) lam k B (A.erase v)
              (fun b a ↦ rescaledW d n X a b) j) 0) ^ d) -
              cavityIter upper d lam (k + 1) x) ∂weibullMatrixMeasure d n|
          ≤ ∫ X, |exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (x + gameL (!upper) lam k B (A.erase v)
              (fun b a ↦ rescaledW d n X a b) j) 0) ^ d) -
              cavityIter upper d lam (k + 1) x| ∂weibullMatrixMeasure d n :=
            abs_integral_le_integral_abs
        _ < ε / 3 := hL1_lt (A.erase v) hcard_er x (Ioc_subset_Icc_self hx)
        _ < ε := by linarith
    · -- 2-vertex survival convergence via deletion stability and 2-row peeling.
      intro v₁ hv₁ v₂ hv₂ hne x₁ hx₁ x₂ hx₂
      set P := weibullMatrixMeasure d n
      set E_orig : Set (Fin n → Fin n → ℝ) :=
        {X | x₁ ≤ gameL upper lam (k + 1) A B (rescaledW d n X) v₁ ∧
             x₂ ≤ gameL upper lam (k + 1) A B (rescaledW d n X) v₂}
      set E_dec : Set (Fin n → Fin n → ℝ) :=
        {X | x₁ ≤ gameL upper lam (k + 1) (A.erase v₂) B (rescaledW d n X) v₁ ∧
             x₂ ≤ gameL upper lam (k + 1) (A.erase v₁) B (rescaledW d n X) v₂}
      set Bad : Set (Fin n → Fin n → ℝ) :=
        {X | CanReach true lam (k + 1) A B (rescaledW d n X) v₁ v₂} ∪
        {X | CanReach true lam (k + 1) A B (rescaledW d n X) v₂ v₁}
      -- Symmetric difference of `E_orig` and `E_dec` is a.e. contained in `Bad`.
      have hdiff_le : |P.real E_orig - P.real E_dec| ≤ P.real Bad := by
        have hsub1 : ∀ᵐ X ∂P, X ∈ E_orig → X ∈ E_dec ∪ Bad := by
          filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX hmem
          by_cases hbad : X ∈ Bad
          · exact Or.inr hbad
          · refine Or.inl ?_
            have hn1 : ¬ CanReach true lam (k + 1) A B (rescaledW d n X) v₁ v₂ :=
              fun h ↦ hbad (Or.inl h)
            have hn2 : ¬ CanReach true lam (k + 1) A B (rescaledW d n X) v₂ v₁ :=
              fun h ↦ hbad (Or.inr h)
            have heq1 := gameL_erase_left_eq_of_not_canReach hlam.le upper (k + 1) A B hX v₁ v₂ hn1
            have heq2 := gameL_erase_left_eq_of_not_canReach hlam.le upper (k + 1) A B hX v₂ v₁ hn2
            exact ⟨heq1.symm ▸ hmem.1, heq2.symm ▸ hmem.2⟩
        have hsub2 : ∀ᵐ X ∂P, X ∈ E_dec → X ∈ E_orig ∪ Bad := by
          filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX hmem
          by_cases hbad : X ∈ Bad
          · exact Or.inr hbad
          · refine Or.inl ?_
            have hn1 : ¬ CanReach true lam (k + 1) A B (rescaledW d n X) v₁ v₂ :=
              fun h ↦ hbad (Or.inl h)
            have hn2 : ¬ CanReach true lam (k + 1) A B (rescaledW d n X) v₂ v₁ :=
              fun h ↦ hbad (Or.inr h)
            exact ⟨(gameL_erase_left_eq_of_not_canReach hlam.le upper (k + 1) A B hX v₁ v₂ hn1) ▸
                hmem.1,
              (gameL_erase_left_eq_of_not_canReach hlam.le upper (k + 1) A B hX v₂ v₁ hn2) ▸
                hmem.2⟩
        have h1 : P.real E_orig ≤ P.real E_dec + P.real Bad := by
          have hm : P.real E_orig ≤ P.real (E_dec ∪ Bad) := by
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub1)
          exact hm.trans (measureReal_union_le E_dec Bad)
        have h2 : P.real E_dec ≤ P.real E_orig + P.real Bad := by
          have hm : P.real E_dec ≤ P.real (E_orig ∪ Bad) := by
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub2)
          exact hm.trans (measureReal_union_le E_orig Bad)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hBad_lt : P.real Bad < ε / 3 := by
        have hle : P.real Bad ≤ 2 * reachConst d lam (k + 1) / (n : ℝ) := by
          have h1 := prob_canReach_le hd_pos hlam.le hn1 (k + 1) true A B v₁ v₂ (fun _ ↦ hne.symm)
          have h2 := prob_canReach_le hd_pos hlam.le hn1 (k + 1) true A B v₂ v₁ (fun _ ↦ hne)
          have hu := measureReal_union_le (μ := P)
            {X | CanReach true lam (k + 1) A B (rescaledW d n X) v₁ v₂}
            {X | CanReach true lam (k + 1) A B (rescaledW d n X) v₂ v₁}
          exact (hu.trans (add_le_add h1 h2)).trans_eq (by ring)
        refine hle.trans_lt ?_
        have hgt : 2 * (reachConst d lam (k + 1) + 1) / (ε / 3) < (n : ℝ) :=
          (le_max_right _ _).trans_lt (hN₂.trans_le hnN₂)
        have hdiv : 2 * (reachConst d lam (k + 1) + 1) / (n : ℝ) < ε / 3 := by
          rw [div_lt_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp hgt
          linarith
        have hle' : 2 * reachConst d lam (k + 1) / (n : ℝ) ≤
            2 * (reachConst d lam (k + 1) + 1) / (n : ℝ) := by
          gcongr; linarith
        exact hle'.trans_lt hdiv
      -- Compute `P.real E_dec` by peeling rows `v₁` and `v₂`.
      set A' := (A.erase v₁).erase v₂
      have hA'_comm : (A.erase v₂).erase v₁ = A' := Finset.erase_right_comm
      have hmeas_dec : MeasurableSet E_dec :=
        (measurableSet_le measurable_const
          (measurable_gameL_rescaled upper (k + 1) (A.erase v₂) B v₁)).inter
        (measurableSet_le measurable_const
          (measurable_gameL_rescaled upper (k + 1) (A.erase v₁) B v₂))
      set E1 : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
        exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (x₁ + gameL (!upper) lam k B A'
          (fun b a ↦ rescaledW d n X a b) j) 0) ^ d)
      set E2 : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
        exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (x₂ + gameL (!upper) lam k B A'
          (fun b a ↦ rescaledW d n X a b) j) 0) ^ d)
      have hPdec_eq : P.real E_dec = ∫ X, E1 X * E2 X ∂P := by
        rw [measureReal_weibullMatrixMeasure_peel_two_rows hd_pos n v₁ v₂ hmeas_dec]
        refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
        set S1 : Set (Fin n → ℝ) := {r₁ | ∀ j ∈ B, x₁ + gameL (!upper) lam k B A'
          (fun b a ↦ rescaledW d n X a b) j ≤ (n : ℝ) ^ (1 / d) * r₁ j}
        set S2 : Set (Fin n → ℝ) := {r₂ | ∀ j ∈ B, x₂ + gameL (!upper) lam k B A'
          (fun b a ↦ rescaledW d n X a b) j ≤ (n : ℝ) ^ (1 / d) * r₂ j}
        have hset : {q : (Fin n → ℝ) × (Fin n → ℝ) |
            Function.update (Function.update X v₁ q.1) v₂ q.2 ∈ E_dec} = S1 ×ˢ S2 := by
          ext ⟨r₁, r₂⟩
          simp only [Set.mem_ofPred_eq, Set.mem_prod, E_dec, S1, S2, gameL_succ,
            le_finsetMinWith_iff, hx₁.2, hx₂.2, true_and, hA'_comm]
          have hcongr : ∀ j, gameL (!upper) lam k B A'
              (fun b a ↦ rescaledW d n (Function.update (Function.update X v₁ r₁) v₂ r₂) a b) j =
              gameL (!upper) lam k B A' (fun b a ↦ rescaledW d n X a b) j := fun j ↦
            gameL_congr_weights_both (!upper) lam k B A' j fun b _ a ha ↦ by
              have ha2 : a ≠ v₂ := (Finset.mem_erase.mp ha).1
              have ha1 : a ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              simp only [rescaledW_apply, Function.update_of_ne ha2, Function.update_of_ne ha1]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
            · have := h1 j hj
              rw [hcongr j] at this
              simpa only [rescaledW_apply, Function.update_of_ne hne, Function.update_self,
                le_sub_iff_add_le] using this
            · have := h2 j hj
              rw [hcongr j] at this
              simpa only [rescaledW_apply, Function.update_self, le_sub_iff_add_le] using this
          · rintro ⟨h1, h2⟩
            refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
            · rw [hcongr j]
              simpa only [rescaledW_apply, Function.update_of_ne hne, Function.update_self,
                le_sub_iff_add_le] using h1 j hj
            · rw [hcongr j]
              simpa only [rescaledW_apply, Function.update_self, le_sub_iff_add_le] using h2 j hj
        dsimp only
        rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def]
        exact congrArg₂ (· * ·)
          (weibullRowMeasure_real_rescaled_forall_ge hd_pos hn1 B _)
          (weibullRowMeasure_real_rescaled_forall_ge hd_pos hn1 B _)
      -- Compare `∫ E1 * E2` to `c₁ * c₂` using `|a₁ a₂ - b₁ b₂| ≤ |a₁ - b₁| + |a₂ - b₂|`.
      set c₁ := cavityIter upper d lam (k + 1) x₁
      set c₂ := cavityIter upper d lam (k + 1) x₂
      have hc₁_mem := cavityIter_mem_Icc upper d lam (k + 1) x₁
      have hc₂_mem := cavityIter_mem_Icc upper d lam (k + 1) x₂
      have hE_mem : ∀ X, E1 X ∈ Icc 0 1 ∧ E2 X ∈ Icc 0 1 := fun X ↦
        ⟨⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity))
            (Finset.sum_nonneg fun j _ ↦ rpow_nonneg (le_max_right _ _) _))⟩,
         ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity))
            (Finset.sum_nonneg fun j _ ↦ rpow_nonneg (le_max_right _ _) _))⟩⟩
      have hE1_meas : Measurable E1 := (measurable_const.mul (Finset.measurable_sum B fun j _ ↦
        ((measurable_const.add (measurable_gameL_rescaled_transpose (!upper) k B A' j)).max
          measurable_const).pow_const d)).exp
      have hE2_meas : Measurable E2 := (measurable_const.mul (Finset.measurable_sum B fun j _ ↦
        ((measurable_const.add (measurable_gameL_rescaled_transpose (!upper) k B A' j)).max
          measurable_const).pow_const d)).exp
      have hE1_int : Integrable E1 P :=
        (integrable_const (1 : ℝ)).mono' hE1_meas.aestronglyMeasurable
          (ae_of_all _ fun X ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hE_mem X).1.1]; exact (hE_mem X).1.2)
      have hE2_int : Integrable E2 P :=
        (integrable_const (1 : ℝ)).mono' hE2_meas.aestronglyMeasurable
          (ae_of_all _ fun X ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hE_mem X).2.1]; exact (hE_mem X).2.2)
      have hE12_int : Integrable (fun X ↦ E1 X * E2 X) P :=
        (integrable_const (1 : ℝ)).mono' (hE1_meas.mul hE2_meas).aestronglyMeasurable
          (ae_of_all _ fun X ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hE_mem X).1.1 (hE_mem X).2.1)]
            exact (mul_le_of_le_one_left (hE_mem X).2.1 (hE_mem X).1.2).trans (hE_mem X).2.2)
      have hcard_A' : n ≤ A'.card + (c + 2) := by
        have hv₂' : v₂ ∈ A.erase v₁ := Finset.mem_erase.mpr ⟨hne.symm, hv₂⟩
        have h1 := Finset.card_erase_add_one hv₁
        have h2 := Finset.card_erase_add_one hv₂'
        dsimp only [A']
        omega
      have hdec_lt : |P.real E_dec - c₁ * c₂| < 2 * (ε / 3) := by
        rw [hPdec_eq]
        have hc12 : c₁ * c₂ = ∫ _X, c₁ * c₂ ∂P := by simp
        conv_lhs => rw [hc12, ← integral_sub hE12_int (integrable_const _)]
        have hpt : ∀ X, |E1 X * E2 X - c₁ * c₂| ≤ |E1 X - c₁| + |E2 X - c₂| := fun X ↦ by
          have hid : E1 X * E2 X - c₁ * c₂ = (E1 X - c₁) * E2 X + c₁ * (E2 X - c₂) := by ring
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hE_mem X).2.1, abs_of_nonneg hc₁_mem.1]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hE_mem X).2.2)
            (mul_le_of_le_one_left (abs_nonneg _) hc₁_mem.2)
        have hle : |∫ X, (E1 X * E2 X - c₁ * c₂) ∂P| ≤
            ∫ X, |E1 X - c₁| ∂P + ∫ X, |E2 X - c₂| ∂P := by
          calc |∫ X, (E1 X * E2 X - c₁ * c₂) ∂P|
              ≤ ∫ X, |E1 X * E2 X - c₁ * c₂| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ X, (|E1 X - c₁| + |E2 X - c₂|) ∂P :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  ((hE1_int.sub (integrable_const _)).abs.add
                    (hE2_int.sub (integrable_const _)).abs)
                  (ae_of_all _ hpt)
            _ = ∫ X, |E1 X - c₁| ∂P + ∫ X, |E2 X - c₂| ∂P :=
                integral_add (hE1_int.sub (integrable_const _)).abs
                  (hE2_int.sub (integrable_const _)).abs
        have h1 := hL1_lt A' hcard_A' x₁ (Ioc_subset_Icc_self hx₁)
        have h2 := hL1_lt A' hcard_A' x₂ (Ioc_subset_Icc_self hx₂)
        linarith
      calc |P.real E_orig - c₁ * c₂|
          ≤ |P.real E_orig - P.real E_dec| + |P.real E_dec - c₁ * c₂| := abs_sub_le _ _ _
        _ ≤ P.real Bad + |P.real E_dec - c₁ * c₂| := add_le_add hdiff_le le_rfl
        _ < ε / 3 + 2 * (ε / 3) := add_lt_add hBad_lt hdec_lt
        _ = ε := by ring


end

end ProbabilityTheory
