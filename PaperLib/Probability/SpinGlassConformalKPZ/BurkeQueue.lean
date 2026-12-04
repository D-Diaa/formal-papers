module

public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Burke Stationarity and Stationary Exponential LPP

Pure-formalization under standard Lean axioms of Burke's stationarity theorem on exponential
last-passage percolation
(LPP) grids, the stationary boundary recursion `statLPPRec`, exit-point decompositions, and
Chebyshev tail bounds for exponential boundary sums.

## Main results

- `gridMeasure`: product measure of $\mathrm{Exp}(1-\theta)$ bottom increments,
  $\mathrm{Exp}(\theta)$ left increments, and $\mathrm{Exp}(1)$ bulk weights.
- `statLPPRec`: stationary LPP recursion and its exit-point decomposition `exists_exit_statLPPRec`.
- `statLPP_tail_bound`: two-sided Chebyshev tail bound for stationary LPP via Burke's theorem.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section PiHelpers

/-- Restricting a finite i.i.d. product measure along any embedding `e : ι' ↪ ι` preserves
product measures. -/
lemma measurePreserving_pi_precomp_emb {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (e : ι' ↪ ι) :
    MeasurePreserving (fun (x : ι → α) (i : ι') ↦ x (e i))
      (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : ι' ↦ ν) := by
  classical
  have hm : Measurable (fun (x : ι → α) (i : ι') ↦ x (e i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ι → Set α := fun j ↦
    if h : ∃ i : ι', e i = j then s h.choose else univ
  have hpre : (fun (x : ι → α) (i : ι') ↦ x (e i)) ⁻¹' univ.pi s = univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
    · dsimp only [t]; split_ifs with h
      · rw [← congrArg x h.choose_spec]; exact hx h.choose
      · exact Set.mem_univ _
    · have h : ∃ i' : ι', e i' = e i := ⟨i, rfl⟩
      have hj := hx (e i)
      dsimp only [t] at hj
      rw [dite_eq_left h] at hj
      have heq : h.choose = i := e.injective h.choose_spec
      rwa [heq] at hj
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ j : ι, ν (t j)) = ∏ j ∈ Finset.univ.map e, ν (t j) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : ¬ ∃ i : ι', e i = j := fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, mem_univ i, hi⟩)
    simp only [t, hnot, ↓reduceDIte, measure_univ]
  rw [hprod, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h : ∃ i' : ι', e i' = e i := ⟨i, rfl⟩
  have heq : h.choose = i := e.injective h.choose_spec
  simp only [t, h, ↓reduceDIte, heq]

/-- Currying a flat product `Fin m × Fin n → ℝ` into `Fin n → Fin m → ℝ` preserves i.i.d.
product measures. -/
lemma measurePreserving_curry_pi (m n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (x : Fin m × Fin n → ℝ) (r : Fin n) (c : Fin m) ↦ x (c, r))
      (Measure.pi fun _ : Fin m × Fin n ↦ ν)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ ν) := by
  have hm : Measurable (fun (x : Fin m × Fin n → ℝ) (r : Fin n) (c : Fin m) ↦ x (c, r)) :=
    Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ measurable_pi_apply (c, r)
  refine ⟨hm, ?_⟩
  let f : (Fin m × Fin n → ℝ) → (Fin n → Fin m → ℝ) := fun x r c ↦ x (c, r)
  let g : (Fin n → Fin m → ℝ) → (Fin m × Fin n → ℝ) := fun y p ↦ y p.2 p.1
  have hgm : Measurable g :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  have hfg : ∀ y, f (g y) = y := fun _ ↦ rfl
  suffices hback : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ ν).map g =
      Measure.pi fun _ : Fin m × Fin n ↦ ν by
    rw [← hback, Measure.map_map hm hgm]
    have hcomp : f ∘ g = id := funext hfg
    rw [hcomp, Measure.map_id]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hgm (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' univ.pi s = univ.pi fun r : Fin n ↦ univ.pi fun c : Fin m ↦ s (c, r) := by
    ext y
    simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h r c ↦ h (c, r), fun h ⟨c, r⟩ ↦ h r c⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type_right]

/-- Generic 4-factor product regrouping `(B × ((C × D) × E)) → ((C × D) × (B × E))`. -/
private lemma measurePreserving_regroup2x2 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 := measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2 := (MeasurePreserving.id μ₁).prod
    (((measurePreserving_prodAssoc μ₃ μ₂ μ₄).comp
      (((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄)).comp
        (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm)))
  have h3 := (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact h3.comp (h2.comp h1)

/-- Generic 3-factor swap `(A × (B × C)) → (B × (A × C))`. -/
private lemma measurePreserving_swap_triple {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2))
      (μ₁.prod (μ₂.prod μ₃)) (μ₂.prod (μ₁.prod μ₃)) :=
  (measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp
    (((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id μ₃)).comp
      (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm)

end PiHelpers

section BurkeCell

/-- Single-cell Burke involution $(i, j, w) \mapsto (w + (i - j)_+, w + (j - i)_+, \min(i, j))$
mapping incoming increments and bulk weight to outgoing increments and dual bulk weight. -/
private def burkeCellMap (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.2 + max (x.1 - x.2.1) 0, x.2.2 + max (x.2.1 - x.1) 0, min x.1 x.2.1)

private lemma measurable_burkeCellMap : Measurable burkeCellMap := by
  have h1 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.1 := measurable_fst
  have h2 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.1 := measurable_fst.comp measurable_snd
  have h3 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.2 := measurable_snd.comp measurable_snd
  exact (h3.add ((h1.sub h2).max measurable_const)).prodMk
    ((h3.add ((h2.sub h1).max measurable_const)).prodMk (h1.min h2))

private lemma burkeCellMap_shift_gt {d j w : ℝ} (hd : 0 < d) :
    burkeCellMap (d + j, j, w) = (d + w, w, j) := by
  dsimp only [burkeCellMap]
  have h1 : d + j - j = d := by ring
  have h2 : j - (d + j) = -d := by ring
  rw [h1, h2, max_eq_left hd.le, max_eq_right (by linarith : -d ≤ 0), min_eq_right (by linarith)]
  ext <;> ring

private lemma burkeCellMap_shift_lt {d i w : ℝ} (hd : 0 < d) :
    burkeCellMap (i, d + i, w) = (w, d + w, i) := by
  dsimp only [burkeCellMap]
  have h1 : i - (d + i) = -d := by ring
  have h2 : d + i - i = d := by ring
  rw [h1, h2, max_eq_right (by linarith : -d ≤ 0), max_eq_left hd.le, min_eq_left (by linarith)]
  ext <;> ring

private noncomputable def burkeCellDensity (θ i j w : ℝ) : ℝ≥0∞ :=
  exponentialPDF (1 - θ) i * (exponentialPDF θ j * exponentialPDF 1 w)

private lemma burkeCellDensity_eq_zero_of_neg {θ i j w : ℝ}
    (h : i < 0 ∨ j < 0 ∨ w < 0) : burkeCellDensity θ i j w = 0 := by
  dsimp only [burkeCellDensity]
  rcases h with hi | hj | hw
  · rw [exponentialPDF_of_neg hi, zero_mul]
  · rw [exponentialPDF_of_neg hj, zero_mul, mul_zero]
  · rw [exponentialPDF_of_neg hw, mul_zero, mul_zero]

private lemma burkeCellDensity_of_nonneg {θ i j w : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hw : 0 ≤ w) :
    burkeCellDensity θ i j w =
      ENNReal.ofReal ((1 - θ) * θ * Real.exp (-((1 - θ) * i + θ * j + w))) := by
  dsimp only [burkeCellDensity]
  rw [exponentialPDF_of_nonneg hi, exponentialPDF_of_nonneg hj, exponentialPDF_of_nonneg hw]
  have h1 : 0 ≤ (1 - θ) * Real.exp (-((1 - θ) * i)) :=
    mul_nonneg (by linarith) (Real.exp_nonneg _)
  have h2 : 0 ≤ θ * Real.exp (-(θ * j)) := mul_nonneg hθ0.le (Real.exp_nonneg _)
  rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1]
  congr 1
  calc
    (1 - θ) * Real.exp (-((1 - θ) * i)) *
        (θ * Real.exp (-(θ * j)) * (1 * Real.exp (-(1 * w))))
      = (1 - θ) * θ * (Real.exp (-((1 - θ) * i)) *
          (Real.exp (-(θ * j)) * Real.exp (-(1 * w)))) := by ring
    _ = (1 - θ) * θ * Real.exp (-((1 - θ) * i) + (-(θ * j) + -(1 * w))) := by
          rw [← Real.exp_add, ← Real.exp_add]
    _ = (1 - θ) * θ * Real.exp (-((1 - θ) * i + θ * j + w)) := by congr 2; ring

private lemma burkeCellDensity_shift_gt {θ d j w : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd : 0 < d) :
    burkeCellDensity θ (d + j) j w = burkeCellDensity θ (d + w) w j := by
  by_cases hj : 0 ≤ j
  · by_cases hw : 0 ≤ w
    · rw [burkeCellDensity_of_nonneg hθ0 hθ1 (by linarith) hj hw,
        burkeCellDensity_of_nonneg hθ0 hθ1 (by linarith) hw hj]
      refine congrArg ENNReal.ofReal (congrArg ((1 - θ) * θ * ·) (congrArg Real.exp (by ring)))
    · rw [burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inr (not_le.mp hw))),
        burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inl (not_le.mp hw)))]
  · rw [burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inl (not_le.mp hj))),
      burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inr (not_le.mp hj)))]

private lemma burkeCellDensity_shift_lt {θ d i w : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd : 0 < d) :
    burkeCellDensity θ i (d + i) w = burkeCellDensity θ w (d + w) i := by
  by_cases hi : 0 ≤ i
  · by_cases hw : 0 ≤ w
    · rw [burkeCellDensity_of_nonneg hθ0 hθ1 hi (by linarith) hw,
        burkeCellDensity_of_nonneg hθ0 hθ1 hw (by linarith) hi]
      refine congrArg ENNReal.ofReal (congrArg ((1 - θ) * θ * ·) (congrArg Real.exp (by ring)))
    · rw [burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inr (not_le.mp hw))),
        burkeCellDensity_eq_zero_of_neg (Or.inl (not_le.mp hw))]
  · rw [burkeCellDensity_eq_zero_of_neg (Or.inl (not_le.mp hi)),
      burkeCellDensity_eq_zero_of_neg (Or.inr (Or.inr (not_le.mp hi)))]

private lemma lintegral_split_lt_gt {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable fun x : ℝ × ℝ × ℝ ↦ H x.1 x.2.1 x.2.2) :
    (∫⁻ i : ℝ, ∫⁻ j : ℝ, ∫⁻ w : ℝ, H i j w) =
      (∫⁻ d : ℝ, if 0 < d then ∫⁻ j : ℝ, ∫⁻ w : ℝ, H (d + j) j w else 0) +
      (∫⁻ d : ℝ, if 0 < d then ∫⁻ i : ℝ, ∫⁻ w : ℝ, H i (d + i) w else 0) := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun i j ↦ ∫⁻ w : ℝ, H i j w
  have hg_m : Measurable (Function.uncurry g) :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hdiag : ∀ i : ℝ, (∫⁻ j : ℝ, g i j) =
      (∫⁻ j : ℝ, if j < i then g i j else 0) + (∫⁻ j : ℝ, if i < j then g i j else 0) :=
    fun i ↦ by
      have hae : (fun j : ℝ ↦ g i j) =ᵐ[volume]
          fun j : ℝ ↦ (if j < i then g i j else 0) + (if i < j then g i j else 0) := by
        have hne : ∀ᵐ j : ℝ ∂volume, j ≠ i := ae_iff.mpr (by simp)
        filter_upwards [hne] with j hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hgt, not_lt.mpr hgt.le]
      rw [lintegral_congr_ae hae]
      have hm1 : Measurable fun j : ℝ ↦ if j < i then g i j else 0 :=
        Measurable.ite measurableSet_Iio (hg_m.comp (measurable_const.prodMk measurable_id))
          measurable_const
      exact lintegral_add_left hm1 _
  have hm_gt : Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 then g p.1 p.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hg_m measurable_const
  change (∫⁻ i : ℝ, ∫⁻ j : ℝ, g i j) = _
  simp_rw [hdiag]
  rw [lintegral_add_left hm_gt.lintegral_prod_right']
  congr 1
  · rw [lintegral_lintegral_swap hm_gt.aemeasurable]
    have hshift : ∀ j : ℝ, (∫⁻ i : ℝ, if j < i then g i j else 0) =
        ∫⁻ d : ℝ, if 0 < d then g (d + j) j else 0 := fun j ↦ by
      rw [← lintegral_add_right_eq_self (fun i ↦ if j < i then g i j else 0) j]
      congr 1; ext d; simp only [lt_add_iff_pos_left]
    simp_rw [hshift]
    have hm_s : Measurable fun p : ℝ × ℝ ↦ if 0 < p.2 then g (p.2 + p.1) p.1 else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (hg_m.comp ((measurable_snd.add measurable_fst).prodMk measurable_fst)) measurable_const
    rw [lintegral_lintegral_swap hm_s.aemeasurable]
    refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]; rfl
    · simp only [hd, ↓reduceIte, lintegral_zero]
  · have hshift : ∀ i : ℝ, (∫⁻ j : ℝ, if i < j then g i j else 0) =
        ∫⁻ d : ℝ, if 0 < d then g i (d + i) else 0 := fun i ↦ by
      rw [← lintegral_add_right_eq_self (fun j ↦ if i < j then g i j else 0) i]
      congr 1; ext d; simp only [lt_add_iff_pos_left]
    simp_rw [hshift]
    have hm_s : Measurable fun p : ℝ × ℝ ↦ if 0 < p.2 then g p.1 (p.2 + p.1) else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (hg_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))) measurable_const
    rw [lintegral_lintegral_swap hm_s.aemeasurable]
    refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]; rfl
    · simp only [hd, ↓reduceIte, lintegral_zero]

private lemma lintegral_burkeCell_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (burkeCellMap x)
        ∂((expMeasure (1 - θ)).prod ((expMeasure θ).prod (expMeasure 1)))) =
      ∫⁻ x, F x ∂((expMeasure (1 - θ)).prod ((expMeasure θ).prod (expMeasure 1))) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm_pdf : ∀ r : ℝ, Measurable (exponentialPDF r) := fun r ↦
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hexpand : ∀ G : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable G →
      (∫⁻ x, G x ∂((expMeasure (1 - θ)).prod ((expMeasure θ).prod (expMeasure 1)))) =
        ∫⁻ i : ℝ, ∫⁻ j : ℝ, ∫⁻ w : ℝ, G (i, j, w) * burkeCellDensity θ i j w := fun G hG ↦ by
    rw [lintegral_prod _ hG.aemeasurable]
    have h1 : ∀ i : ℝ, (∫⁻ y : ℝ × ℝ, G (i, y) ∂((expMeasure θ).prod (expMeasure 1))) =
        ∫⁻ j : ℝ, ∫⁻ w : ℝ, G (i, j, w) * (exponentialPDF θ j * exponentialPDF 1 w) := fun i ↦ by
      rw [lintegral_prod (f := fun y : ℝ × ℝ ↦ G (i, y))
        (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      rw [TauCeti.Probability.expMeasure_eq_withDensity θ,
        lintegral_withDensity_eq_lintegral_mul _ (hm_pdf θ)]
      · refine lintegral_congr fun j ↦ ?_
        dsimp only [Pi.mul_apply]
        rw [TauCeti.Probability.expMeasure_eq_withDensity 1,
          lintegral_withDensity_eq_lintegral_mul _ (hm_pdf 1)]
        · have hm1 : Measurable fun a : ℝ ↦ (exponentialPDF 1 * fun y ↦ G (i, j, y)) a :=
            (hm_pdf 1).mul (hG.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id)))
          rw [← lintegral_const_mul _ hm1]
          refine lintegral_congr fun w ↦ ?_
          dsimp only [Pi.mul_apply]; ring
        · exact hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      · exact (hG.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
    simp_rw [h1]
    rw [TauCeti.Probability.expMeasure_eq_withDensity (1 - θ),
      lintegral_withDensity_eq_lintegral_mul _ (hm_pdf (1 - θ))]
    · refine lintegral_congr fun i ↦ ?_
      dsimp only [Pi.mul_apply]
      have hm_in : Measurable fun p : ℝ × ℝ ↦
          G (i, p.1, p.2) * (exponentialPDF θ p.1 * exponentialPDF 1 p.2) :=
        (hG.comp (measurable_const.prodMk measurable_id)).mul
          (((hm_pdf θ).comp measurable_fst).mul ((hm_pdf 1).comp measurable_snd))
      rw [← lintegral_const_mul _ hm_in.lintegral_prod_right']
      refine lintegral_congr fun j ↦ ?_
      have hm2 : Measurable fun y : ℝ ↦
          G (i, j, y) * (exponentialPDF θ j * exponentialPDF 1 y) :=
        hm_in.comp (measurable_const.prodMk measurable_id)
      dsimp only
      rw [← lintegral_const_mul _ hm2]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [burkeCellDensity]; ring
    · have hm_all : Measurable fun p : (ℝ × ℝ) × ℝ ↦
          G (p.1.1, p.1.2, p.2) * (exponentialPDF θ p.1.2 * exponentialPDF 1 p.2) :=
        (hG.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          (((hm_pdf θ).comp (measurable_snd.comp measurable_fst)).mul
            ((hm_pdf 1).comp measurable_snd))
      exact (hm_all.lintegral_prod_right').lintegral_prod_right'
  have hρ_m : Measurable fun x : ℝ × ℝ × ℝ ↦ burkeCellDensity θ x.1 x.2.1 x.2.2 :=
    ((hm_pdf (1 - θ)).comp measurable_fst).mul
      (((hm_pdf θ).comp (measurable_fst.comp measurable_snd)).mul
        ((hm_pdf 1).comp (measurable_snd.comp measurable_snd)))
  rw [hexpand (fun x ↦ F (burkeCellMap x)) (hF.comp measurable_burkeCellMap), hexpand F hF]
  rw [lintegral_split_lt_gt ((hF.comp measurable_burkeCellMap).mul hρ_m),
    lintegral_split_lt_gt (hF.mul hρ_m)]
  congr 1
  · refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]
      have hcongr : ∀ j w : ℝ, F (burkeCellMap (d + j, j, w)) * burkeCellDensity θ (d + j) j w =
          F (d + w, w, j) * burkeCellDensity θ (d + w) w j := fun j w ↦ by
        rw [burkeCellMap_shift_gt hd, burkeCellDensity_shift_gt hθ0 hθ1 hd]
      simp_rw [hcongr]
      have hm : Measurable fun p : ℝ × ℝ ↦
          F (d + p.2, p.2, p.1) * burkeCellDensity θ (d + p.2) p.2 p.1 :=
        (hF.comp ((measurable_const.add measurable_snd).prodMk
          (measurable_snd.prodMk measurable_fst))).mul
          (hρ_m.comp ((measurable_const.add measurable_snd).prodMk
            (measurable_snd.prodMk measurable_fst)))
      exact lintegral_lintegral_swap hm.aemeasurable
    · simp only [hd, ↓reduceIte]
  · refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]
      have hcongr : ∀ i w : ℝ, F (burkeCellMap (i, d + i, w)) * burkeCellDensity θ i (d + i) w =
          F (w, d + w, i) * burkeCellDensity θ w (d + w) i := fun i w ↦ by
        rw [burkeCellMap_shift_lt hd, burkeCellDensity_shift_lt hθ0 hθ1 hd]
      simp_rw [hcongr]
      have hm : Measurable fun p : ℝ × ℝ ↦
          F (p.2, d + p.2, p.1) * burkeCellDensity θ p.2 (d + p.2) p.1 :=
        (hF.comp (measurable_snd.prodMk
          ((measurable_const.add measurable_snd).prodMk measurable_fst))).mul
          (hρ_m.comp (measurable_snd.prodMk
            ((measurable_const.add measurable_snd).prodMk measurable_fst)))
      exact lintegral_lintegral_swap hm.aemeasurable
    · simp only [hd, ↓reduceIte]

/-- **1-cell Burke theorem**: `burkeCellMap` preserves
$\mathrm{Exp}(1 - \theta) \otimes \mathrm{Exp}(\theta) \otimes \mathrm{Exp}(1)$ for
$\theta \in (0, 1)$. -/
private lemma measurePreserving_burkeCellMap {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MeasurePreserving burkeCellMap
      ((expMeasure (1 - θ)).prod ((expMeasure θ).prod (expMeasure 1)))
      ((expMeasure (1 - θ)).prod ((expMeasure θ).prod (expMeasure 1))) := by
  refine ⟨measurable_burkeCellMap, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_burkeCellMap hs,
    ← lintegral_indicator_one (measurable_burkeCellMap hs), ← lintegral_indicator_one hs]
  have heq : (burkeCellMap ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) =
      fun x ↦ s.indicator 1 (burkeCellMap x) := by
    ext x; by_cases hx : burkeCellMap x ∈ s <;> simp [hx]
  rw [heq]
  exact lintegral_burkeCell_eq hθ0 hθ1 (measurable_const.indicator hs)

end BurkeCell

section BurkeGrid

/-- One-row Burke transformation processing $m$ cells left-to-right. -/
private def burkeRow : ∀ m : ℕ, (Fin m → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ) × ℝ × (Fin m → ℝ)
  | 0, x => x
  | m + 1, (I, j, w) =>
      let c := burkeCellMap (I 0, j, w 0)
      let rest := burkeRow m (Fin.tail I, c.2.1, Fin.tail w)
      (Fin.cons c.1 rest.1, rest.2.1, Fin.cons c.2.2 rest.2.2)

/-- Full $m \times n$ grid Burke transformation processing $n$ rows bottom-to-top. -/
private def burkeGrid (m : ℕ) : ∀ n : ℕ,
    (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) →
      (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)
  | 0, x => x
  | n + 1, (I, J, W) =>
      let row := burkeRow m (I, J 0, W 0)
      let rest := burkeGrid m n (row.1, Fin.tail J, Fin.tail W)
      (rest.1, Fin.cons row.2.1 rest.2.1, Fin.cons row.2.2 rest.2.2)

private noncomputable def rowMeasure (θ : ℝ) (m : ℕ) :
    Measure ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)).prod
    ((expMeasure θ).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))

/-- Stationary exponential product measure on the $m \times n$ grid with bottom increments
$\mathrm{Exp}(1 - \theta)$, left increments $\mathrm{Exp}(\theta)$, and bulk weights
$\mathrm{Exp}(1)$. -/
noncomputable def gridMeasure (θ : ℝ) (m n : ℕ) :
    Measure ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)).prod
    ((Measure.pi fun _ : Fin n ↦ expMeasure θ).prod
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ expMeasure 1))

private lemma measurePreserving_burkeRow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℕ) :
    MeasurePreserving (burkeRow m) (rowMeasure θ m) (rowMeasure θ m) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction m with
  | zero => exact MeasurePreserving.id _
  | succ m ih =>
      let μI := Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)
      let μW := Measure.pi fun _ : Fin m ↦ expMeasure 1
      let μ₁ := expMeasure (1 - θ)
      let μ₂ := expMeasure θ
      let μ₃ := expMeasure 1
      let eI := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      let eW := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have heI : MeasurePreserving eI (Measure.pi fun _ : Fin (m + 1) ↦ μ₁) (μ₁.prod μI) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0
      have heW : MeasurePreserving eW (Measure.pi fun _ : Fin (m + 1) ↦ μ₃) (μ₃.prod μW) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₃) 0
      have h1 := heI.prod ((MeasurePreserving.id μ₂).prod heW)
      have h2 := (measurePreserving_regroup2x2 μ₁ μI (μ₂.prod μ₃) μW).comp
        ((MeasurePreserving.id (μ₁.prod μI)).prod (measurePreserving_prodAssoc μ₂ μ₃ μW).symm)
      have h3 := (measurePreserving_burkeCellMap hθ0 hθ1).prod
        (MeasurePreserving.id (μI.prod μW))
      have h4a := ((MeasurePreserving.id μ₁).prod
        (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃))).prod
        (MeasurePreserving.id (μI.prod μW))
      have h4b := ((measurePreserving_prodAssoc μ₁ μ₃ μ₂).symm).prod
        (MeasurePreserving.id (μI.prod μW))
      have h4c := measurePreserving_prodAssoc (μ₁.prod μ₃) μ₂ (μI.prod μW)
      have h4d := (MeasurePreserving.id (μ₁.prod μ₃)).prod
        (measurePreserving_swap_triple μ₂ μI μW)
      have h4 := h4d.comp (h4c.comp (h4b.comp h4a))
      have _ : IsProbabilityMeasure (rowMeasure θ m) := by dsimp [rowMeasure]; infer_instance
      have h5 := (MeasurePreserving.id (μ₁.prod μ₃)).prod ih
      have h6 := ((MeasurePreserving.id (μ₁.prod μI)).prod
        (measurePreserving_swap_triple μ₃ μ₂ μW)).comp
        (measurePreserving_regroup2x2 μ₁ μ₃ μI (μ₂.prod μW))
      have h7 := (heI.symm eI).prod ((MeasurePreserving.id μ₂).prod (heW.symm eW))
      have hcomp := h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))
      change MeasurePreserving (burkeRow (m + 1))
        ((Measure.pi fun _ : Fin (m + 1) ↦ μ₁).prod
          (μ₂.prod (Measure.pi fun _ : Fin (m + 1) ↦ μ₃)))
        ((Measure.pi fun _ : Fin (m + 1) ↦ μ₁).prod
          (μ₂.prod (Measure.pi fun _ : Fin (m + 1) ↦ μ₃)))
      convert hcomp using 1
      have hpa : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          (a : α) (b : β) (c : γ),
          MeasurableEquiv.prodAssoc ((a, b), c) = (a, (b, c)) :=
        fun _ _ _ ↦ rfl
      have hpas : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          (a : α) (b : β) (c : γ),
          MeasurableEquiv.prodAssoc.symm (a, (b, c)) = ((a, b), c) :=
        fun _ _ _ ↦ rfl
      have hI0 : ∀ I : Fin (m + 1) → ℝ, eI I = (I 0, Fin.tail I) := fun _ ↦ rfl
      have hW0 : ∀ W : Fin (m + 1) → ℝ, eW W = (W 0, Fin.tail W) := fun _ ↦ rfl
      have heIs : ∀ (a : ℝ) (f : Fin m → ℝ), eI.symm (a, f) = Fin.cons a f := fun _ _ ↦ by
        ext c; cases c using Fin.cases <;> rfl
      have heWs : ∀ (a : ℝ) (f : Fin m → ℝ), eW.symm (a, f) = Fin.cons a f := fun _ _ ↦ by
        ext c; cases c using Fin.cases <;> rfl
      funext ⟨I, j, W⟩
      dsimp only [burkeRow, Function.comp_apply, Prod.map_apply, id_eq]
      rw [hI0, hW0, hpas]
      rcases hcell : burkeCellMap (I 0, j, W 0) with ⟨i', j', w'⟩
      dsimp only [Prod.map_apply, Prod.swap, id_eq]
      rw [hpas, hpa]
      rcases hrow : burkeRow m (Fin.tail I, j', Fin.tail W) with ⟨I'', j'', W''⟩
      dsimp only [Prod.map_apply, id_eq]
      rw [heIs, heWs]
      simp only [hcell, Prod.map_apply, Prod.swap, id_eq, hrow]

private lemma measurePreserving_burkeGrid {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m n : ℕ) :
    MeasurePreserving (burkeGrid m n) (gridMeasure θ m n) (gridMeasure θ m n) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
      let μI := Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)
      let μ₂ := expMeasure θ
      let μR := Measure.pi fun _ : Fin m ↦ expMeasure 1
      let μJ := Measure.pi fun _ : Fin n ↦ expMeasure θ
      let μW := Measure.pi fun _ : Fin n ↦ μR
      let eJ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let eW := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin m → ℝ) 0
      have heJ : MeasurePreserving eJ (Measure.pi fun _ : Fin (n + 1) ↦ μ₂) (μ₂.prod μJ) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₂) 0
      have heW : MeasurePreserving eW (Measure.pi fun _ : Fin (n + 1) ↦ μR) (μR.prod μW) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μR) 0
      have h1 := (MeasurePreserving.id μI).prod (heJ.prod heW)
      have h2 := (measurePreserving_prodAssoc μI (μ₂.prod μR) (μJ.prod μW)).symm.comp
        ((MeasurePreserving.id μI).prod (measurePreserving_regroup2x2 μ₂ μJ μR μW))
      have _ : IsProbabilityMeasure (rowMeasure θ m) := by dsimp [rowMeasure]; infer_instance
      have h3 := (measurePreserving_burkeRow hθ0 hθ1 m).prod (MeasurePreserving.id (μJ.prod μW))
      have h4 := (measurePreserving_prodAssoc (μ₂.prod μR) μI (μJ.prod μW)).comp
        ((Measure.measurePreserving_swap (μ := μI) (ν := μ₂.prod μR)).prod
          (MeasurePreserving.id (μJ.prod μW)))
      have _ : IsProbabilityMeasure (gridMeasure θ m n) := by dsimp [gridMeasure]; infer_instance
      have h5 := (MeasurePreserving.id (μ₂.prod μR)).prod ih
      have h6 :=
        ((MeasurePreserving.id μI).prod (measurePreserving_regroup2x2 μ₂ μR μJ μW)).comp
          (measurePreserving_swap_triple (μ₂.prod μR) μI (μJ.prod μW))
      have h7 := (MeasurePreserving.id μI).prod ((heJ.symm eJ).prod (heW.symm eW))
      have hcomp := h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))
      change MeasurePreserving (burkeGrid m (n + 1))
        (μI.prod ((Measure.pi fun _ : Fin (n + 1) ↦ μ₂).prod
          (Measure.pi fun _ : Fin (n + 1) ↦ μR)))
        (μI.prod ((Measure.pi fun _ : Fin (n + 1) ↦ μ₂).prod
          (Measure.pi fun _ : Fin (n + 1) ↦ μR)))
      convert hcomp using 1
      have hpa : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          (a : α) (b : β) (c : γ),
          MeasurableEquiv.prodAssoc ((a, b), c) = (a, (b, c)) :=
        fun _ _ _ ↦ rfl
      have hpas : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          (a : α) (b : β) (c : γ),
          MeasurableEquiv.prodAssoc.symm (a, (b, c)) = ((a, b), c) :=
        fun _ _ _ ↦ rfl
      have hJ0 : ∀ J : Fin (n + 1) → ℝ, eJ J = (J 0, Fin.tail J) := fun _ ↦ rfl
      have hW0 : ∀ W : Fin (n + 1) → Fin m → ℝ, eW W = (W 0, Fin.tail W) := fun _ ↦ rfl
      have heJs : ∀ (a : ℝ) (f : Fin n → ℝ), eJ.symm (a, f) = Fin.cons a f := fun _ _ ↦ by
        ext r; cases r using Fin.cases <;> rfl
      have heWs : ∀ (a : Fin m → ℝ) (f : Fin n → Fin m → ℝ), eW.symm (a, f) = Fin.cons a f :=
        fun _ _ ↦ by ext r; cases r using Fin.cases <;> rfl
      funext ⟨I, J, W⟩
      dsimp only [burkeGrid, Function.comp_apply, Prod.map_apply, id_eq]
      rw [hJ0, hW0, hpas]
      rcases hrow : burkeRow m (I, J 0, W 0) with ⟨I', j', W'⟩
      dsimp only [Prod.map_apply, Prod.swap, id_eq]
      rw [hpa]
      rcases hgrid : burkeGrid m n (I', Fin.tail J, Fin.tail W) with ⟨I'', J'', W''⟩
      dsimp only [Prod.map_apply, id_eq]
      rw [heJs, heWs]
      simp only [hrow, hgrid]

end BurkeGrid

section StationaryLPP

/-- Zero-indexed stationary LPP recursion with bottom increments `I`, left increments `J`, and
bulk weights `W`. -/
def statLPPRec (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | m + 1, 0 => statLPPRec I J W m 0 + I m
  | 0, n + 1 => statLPPRec I J W 0 n + J n
  | m + 1, n + 1 => max (statLPPRec I J W m (n + 1)) (statLPPRec I J W (m + 1) n) + W m n

lemma statLPPRec_zero_zero (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) :
    statLPPRec I J W 0 0 = 0 := by simp [statLPPRec]

@[simp] lemma statLPPRec_zero_right (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (m : ℕ) :
    statLPPRec I J W m 0 = ∑ c ∈ range m, I c := by
  induction m with
  | zero => simp [statLPPRec]
  | succ m ih => rw [statLPPRec, ih, Finset.sum_range_succ]

@[simp] lemma statLPPRec_zero_left (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (n : ℕ) :
    statLPPRec I J W 0 n = ∑ r ∈ range n, J r := by
  induction n with
  | zero => simp
  | succ n ih => rw [statLPPRec, ih, Finset.sum_range_succ]

private lemma statLPPRec_nonneg {I J : ℕ → ℝ} {W : ℕ → ℕ → ℝ}
    (hI : ∀ c, 0 ≤ I c) (hJ : ∀ r, 0 ≤ J r) (hW : ∀ c r, 0 ≤ W c r) :
    ∀ m n, 0 ≤ statLPPRec I J W m n
  | 0, 0 => by simp
  | m + 1, 0 => by rw [statLPPRec]; linarith [statLPPRec_nonneg hI hJ hW m 0, hI m]
  | 0, n + 1 => by rw [statLPPRec]; linarith [statLPPRec_nonneg hI hJ hW 0 n, hJ n]
  | m + 1, n + 1 => by
      rw [statLPPRec]
      have h1 := statLPPRec_nonneg hI hJ hW m (n + 1)
      have h2 := le_max_left (statLPPRec I J W m (n + 1)) (statLPPRec I J W (m + 1) n)
      linarith [hW m n]

private lemma statLPPRec_congr {I₁ I₂ J₁ J₂ : ℕ → ℝ} {W₁ W₂ : ℕ → ℕ → ℝ} {m n : ℕ}
    (hI : ∀ c < m, I₁ c = I₂ c) (hJ : ∀ r < n, J₁ r = J₂ r)
    (hW : ∀ c < m, ∀ r < n, W₁ c r = W₂ c r) :
    statLPPRec I₁ J₁ W₁ m n = statLPPRec I₂ J₂ W₂ m n := by
  induction m generalizing n with
  | zero =>
      rw [statLPPRec_zero_left, statLPPRec_zero_left]
      exact Finset.sum_congr rfl fun r hr ↦ hJ r (mem_range.mp hr)
  | succ m ihm =>
      induction n with
      | zero =>
          rw [statLPPRec_zero_right, statLPPRec_zero_right]
          exact Finset.sum_congr rfl fun c hc ↦ hI c (mem_range.mp hc)
      | succ n ihn =>
          rw [statLPPRec, statLPPRec]
          have h1 := ihm (fun c hc ↦ hI c (by omega)) hJ (fun c hc r hr ↦ hW c (by omega) r hr)
          have h2 := ihn (fun r hr ↦ hJ r (by omega)) (fun c hc r hr ↦ hW c hc r (by omega))
          rw [h1, h2, hW m (by omega) n (by omega)]

/-- Zero-extension of a finite vector `Fin k → ℝ` to `ℕ → ℝ`. -/
def extendFin {k : ℕ} (v : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h : i < k then v ⟨i, h⟩ else 0

/-- Zero-extension of a finite $n \times m$ matrix `Fin n → Fin m → ℝ` to `ℕ → ℕ → ℝ`. -/
def extendFinGrid {m n : ℕ} (W : Fin n → Fin m → ℝ) (c r : ℕ) : ℝ :=
  if hc : c < m then if hr : r < n then W ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0

@[simp] lemma extendFin_of_lt {k : ℕ} (v : Fin k → ℝ) {i : ℕ} (hi : i < k) :
    extendFin v i = v ⟨i, hi⟩ := dite_eq_left hi

@[simp] lemma extendFin_of_ge {k : ℕ} (v : Fin k → ℝ) {i : ℕ} (hi : k ≤ i) :
    extendFin v i = 0 := dite_eq_right (not_lt.mpr hi)

@[simp] lemma extendFinGrid_of_lt {m n : ℕ} (W : Fin n → Fin m → ℝ) {c r : ℕ}
    (hc : c < m) (hr : r < n) :
    extendFinGrid W c r = W ⟨r, hr⟩ ⟨c, hc⟩ := by simp [extendFinGrid, hc, hr]

@[simp] lemma extendFinGrid_of_ge_left {m n : ℕ} (W : Fin n → Fin m → ℝ) {c r : ℕ}
    (hc : m ≤ c) : extendFinGrid W c r = 0 := by
  simp [extendFinGrid, not_lt.mpr hc]

@[simp] lemma extendFinGrid_of_ge_right {m n : ℕ} (W : Fin n → Fin m → ℝ) {c r : ℕ}
    (hr : n ≤ r) : extendFinGrid W c r = 0 := by
  by_cases hc : c < m
  · simp [extendFinGrid, hc, not_lt.mpr hr]
  · simp [extendFinGrid, hc]

lemma measurable_extendFin (k i : ℕ) :
    Measurable (fun v : Fin k → ℝ ↦ extendFin v i) := by
  by_cases h : i < k
  · simpa only [extendFin_of_lt _ h] using (measurable_pi_apply (⟨i, h⟩ : Fin k))
  · simpa only [extendFin_of_ge _ (not_lt.mp h)] using measurable_const

lemma measurable_extendFinGrid (m n c r : ℕ) :
    Measurable (fun W : Fin n → Fin m → ℝ ↦ extendFinGrid W c r) := by
  by_cases hc : c < m
  · by_cases hr : r < n
    · have heq : (fun W : Fin n → Fin m → ℝ ↦ extendFinGrid W c r) =
          fun W ↦ W ⟨r, hr⟩ ⟨c, hc⟩ := funext fun W ↦ extendFinGrid_of_lt W hc hr
      rw [heq]
      exact (measurable_pi_apply (⟨c, hc⟩ : Fin m)).comp (measurable_pi_apply (⟨r, hr⟩ : Fin n))
    · have heq : (fun W : Fin n → Fin m → ℝ ↦ extendFinGrid W c r) = fun _ ↦ 0 :=
        funext fun W ↦ extendFinGrid_of_ge_right W (not_lt.mp hr)
      rw [heq]; exact measurable_const
  · have heq : (fun W : Fin n → Fin m → ℝ ↦ extendFinGrid W c r) = fun _ ↦ 0 :=
      funext fun W ↦ extendFinGrid_of_ge_left W (not_lt.mp hc)
    rw [heq]; exact measurable_const

private lemma sum_range_extendFin {k : ℕ} (v : Fin k → ℝ) :
    ∑ i ∈ range k, extendFin v i = ∑ i : Fin k, v i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [extendFin, i.isLt]

private lemma extendFin_tail {k : ℕ} (v : Fin (k + 1) → ℝ) (i : ℕ) :
    extendFin (Fin.tail v) i = extendFin v (i + 1) := by
  dsimp only [extendFin]
  by_cases h : i < k
  · have h' : i + 1 < k + 1 := by omega
    simp [h, h', Fin.tail]
  · have h' : ¬ i + 1 < k + 1 := by omega
    simp [h, h']

private lemma rowTop_shift {m : ℕ} (I : Fin (m + 1) → ℝ) (j : ℝ) (w : Fin (m + 1) → ℝ)
    {c : ℕ} (hc : c ≤ m) :
    statLPPRec (extendFin I) (fun _ ↦ j) (fun col _ ↦ extendFin w col) (c + 1) 1 =
      I 0 + statLPPRec (extendFin (Fin.tail I)) (fun _ ↦ w 0 + max (j - I 0) 0)
        (fun col _ ↦ extendFin (Fin.tail w) col) c 1 := by
  induction c with
  | zero =>
      simp only [statLPPRec, statLPPRec_zero_right, statLPPRec_zero_left, Finset.range_one,
        Finset.sum_singleton, extendFin, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero, zero_add]
      rcases le_or_gt (I 0) j with h | h
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_right h.le, max_eq_right (by linarith)]; ring
  | succ c ih =>
      have hbot : statLPPRec (extendFin I) (fun _ ↦ j) (fun col _ ↦ extendFin w col) (c + 2) 0 =
          I 0 + statLPPRec (extendFin (Fin.tail I)) (fun _ ↦ w 0 + max (j - I 0) 0)
            (fun col _ ↦ extendFin (Fin.tail w) col) (c + 1) 0 := by
        rw [statLPPRec_zero_right, statLPPRec_zero_right, Finset.sum_range_succ']
        have h0 : extendFin I 0 = I 0 := by simp [extendFin]
        rw [h0, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (extendFin_tail I k).symm
      conv_lhs => rw [statLPPRec]
      conv_rhs => rw [statLPPRec]
      rw [ih (by omega), hbot, ← add_max, extendFin_tail w c]
      ring

private lemma burkeRow_fst_eq_diff (m : ℕ) (I : Fin m → ℝ) (j : ℝ) (w : Fin m → ℝ) (c : Fin m) :
    (burkeRow m (I, j, w)).1 c =
      statLPPRec (extendFin I) (fun _ ↦ j) (fun col _ ↦ extendFin w col) (c.val + 1) 1 -
        statLPPRec (extendFin I) (fun _ ↦ j) (fun col _ ↦ extendFin w col) c.val 1 := by
  induction m generalizing j with
  | zero => exact Fin.elim0 c
  | succ m ih =>
      refine Fin.cases ?_ (fun c' ↦ ?_) c
      · simp only [burkeRow, burkeCellMap, Fin.cons_zero, Fin.val_zero, zero_add, statLPPRec,
          statLPPRec_zero_right, statLPPRec_zero_left, Finset.range_one, Finset.sum_singleton,
          extendFin, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero]
        rcases le_or_gt j (I 0) with h | h
        · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
        · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
      · simp only [burkeRow, burkeCellMap, Fin.cons_succ, Fin.val_succ]
        rw [ih (Fin.tail I) (w 0 + max (j - I 0) 0) (Fin.tail w) c',
          rowTop_shift I j w (by omega : c'.val + 1 ≤ m),
          rowTop_shift I j w (by omega : c'.val ≤ m)]
        ring

private lemma statLPPRec_shift_row {m n : ℕ} (I : Fin m → ℝ) (J : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → Fin m → ℝ) :
    ∀ r ≤ n, ∀ c ≤ m,
      statLPPRec (extendFin I) (extendFin J) (extendFinGrid W) c (r + 1) =
        J 0 + statLPPRec (extendFin (burkeRow m (I, J 0, W 0)).1)
          (extendFin (Fin.tail J)) (extendFinGrid (Fin.tail W)) c r := by
  intro r hr
  induction r with
  | zero =>
      intro c hc
      rw [statLPPRec_zero_right]
      have hcongr : statLPPRec (extendFin I) (extendFin J) (extendFinGrid W) c 1 =
          statLPPRec (extendFin I) (fun _ ↦ J 0) (fun col _ ↦ extendFin (W 0) col) c 1 := by
        refine statLPPRec_congr (fun _ _ ↦ rfl) (fun r hr ↦ ?_) (fun col hcol r hr ↦ ?_)
        · have hr0 : r = 0 := by omega
          subst hr0; simp [extendFin]
        · have hr0 : r = 0 := by omega
          subst hr0
          have hcm : col < m := by omega
          simp [extendFinGrid, extendFin, hcm]
      rw [hcongr]; clear hcongr
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [Finset.sum_range_succ, ← add_assoc, ← ihc (by omega)]
          have hcm : c < m := by omega
          have hdiff := burkeRow_fst_eq_diff m I (J 0) (W 0) ⟨c, hcm⟩
          have hext : extendFin (burkeRow m (I, J 0, W 0)).1 c =
              (burkeRow m (I, J 0, W 0)).1 ⟨c, hcm⟩ := by
            simp only [extendFin, hcm, ↓reduceDIte]
          rw [hext]
          linarith
  | succ r ihr =>
      intro c hc
      induction c with
      | zero =>
          conv_lhs => rw [statLPPRec]
          conv_rhs => rw [statLPPRec]
          rw [ihr (by omega) 0 (Nat.zero_le m), extendFin_tail J r]
          ring
      | succ c ihc =>
          conv_lhs => rw [statLPPRec]
          conv_rhs => rw [statLPPRec]
          rw [ihc (by omega), ihr (by omega) (c + 1) hc, ← add_max]
          have hW : extendFinGrid W c (r + 1) = extendFinGrid (Fin.tail W) c r := by
            have hcm : c < m := by omega
            have hrn : r < n := by omega
            have hrn1 : r + 1 < n + 1 := by omega
            simp [extendFinGrid, hcm, hrn, hrn1, Fin.tail]
          rw [hW]; ring

/-- Exact telescoping identity expressing stationary LPP via the left incoming increments and
top outgoing Burke increments. -/
private lemma statLPPRec_eq_sum_J_add_sum_burkeGrid (m n : ℕ) (I : Fin m → ℝ) (J : Fin n → ℝ)
    (W : Fin n → Fin m → ℝ) :
    statLPPRec (extendFin I) (extendFin J) (extendFinGrid W) m n =
      (∑ r : Fin n, J r) + ∑ c : Fin m, (burkeGrid m n (I, J, W)).1 c := by
  induction n generalizing I with
  | zero =>
      simp only [burkeGrid, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        statLPPRec_zero_right, sum_range_extendFin]
  | succ n ih =>
      rw [statLPPRec_shift_row I J W n le_rfl m le_rfl,
        ih (burkeRow m (I, J 0, W 0)).1 (Fin.tail J) (Fin.tail W), Fin.sum_univ_succ]
      simp only [burkeGrid, Fin.tail]
      ring

/-- Bulk LPP is bounded above by stationary LPP when boundary and bulk weights are nonnegative. -/
lemma directedLastPassageTime_le_statLPPRec {I J : ℕ → ℝ} {W : ℕ → ℕ → ℝ}
    (hI : ∀ c, 0 ≤ I c) (hJ : ∀ r, 0 ≤ J r) (hW : ∀ c r, 0 ≤ W c r) :
    ∀ m n : ℕ, directedLastPassageTime (fun i j ↦ W (i - 1) (j - 1)) m n ≤
      statLPPRec I J W m n
  | 0, n => by rw [directedLastPassageTime_zero_left]; exact statLPPRec_nonneg hI hJ hW 0 n
  | m + 1, 0 => by
      rw [directedLastPassageTime_zero_right]; exact statLPPRec_nonneg hI hJ hW (m + 1) 0
  | 1, 1 => by
      simp only [directedLastPassageTime_one_one, statLPPRec, statLPPRec_zero_left,
        statLPPRec_zero_right, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
      linarith [le_max_left (J 0) (I 0), hJ 0]
  | 1, n + 2 => by
      rw [directedLastPassageTime_one_succ, statLPPRec]
      have ih := directedLastPassageTime_le_statLPPRec hI hJ hW 1 (n + 1)
      have hmax := le_max_right (statLPPRec I J W 0 (n + 2)) (statLPPRec I J W 1 (n + 1))
      have h1 : (1 : ℕ) - 1 = 0 := rfl
      have h2 : n + 2 - 1 = n + 1 := rfl
      rw [h1, h2]
      linarith
  | m + 2, 1 => by
      rw [directedLastPassageTime_succ_one, statLPPRec]
      have ih := directedLastPassageTime_le_statLPPRec hI hJ hW (m + 1) 1
      have hmax := le_max_left (statLPPRec I J W (m + 1) 1) (statLPPRec I J W (m + 2) 0)
      have h1 : m + 2 - 1 = m + 1 := rfl
      have h2 : (1 : ℕ) - 1 = 0 := rfl
      rw [h1, h2]
      linarith
  | m + 2, n + 2 => by
      rw [directedLastPassageTime_succ_succ, statLPPRec]
      have ih1 := directedLastPassageTime_le_statLPPRec hI hJ hW (m + 1) (n + 2)
      have ih2 := directedLastPassageTime_le_statLPPRec hI hJ hW (m + 2) (n + 1)
      have h1 : m + 2 - 1 = m + 1 := rfl
      have h2 : n + 2 - 1 = n + 1 := rfl
      rw [h1, h2]
      linarith [max_le_max ih1 ih2]

/-- Shifting a nonnegative weight grid right by one column decreases or preserves LPP. -/
private lemma directedLastPassageTime_shift_col_one_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      directedLastPassageTime (fun i j ↦ W (i + 1) j) m n ≤
        directedLastPassageTime W (m + 1) n
  | 0, _, hm, _ => by omega
  | _, 0, _, hn => by omega
  | 1, 1, _, _ => by
      simp only [directedLastPassageTime_one_one, directedLastPassageTime_succ_one, zero_add]
      linarith [hW 1 1]
  | 1, n + 2, _, _ => by
      rw [directedLastPassageTime_one_succ, directedLastPassageTime_succ_succ]
      have ih := directedLastPassageTime_shift_col_one_le hW 1 (n + 1) le_rfl (by omega)
      linarith [le_max_right (directedLastPassageTime W 1 (n + 2))
        (directedLastPassageTime W 2 (n + 1))]
  | m + 2, 1, _, _ => by
      rw [directedLastPassageTime_succ_one, directedLastPassageTime_succ_one]
      have ih := directedLastPassageTime_shift_col_one_le hW (m + 1) 1 (by omega) le_rfl
      linarith
  | m + 2, n + 2, _, _ => by
      rw [directedLastPassageTime_succ_succ, directedLastPassageTime_succ_succ]
      have ih1 := directedLastPassageTime_shift_col_one_le hW (m + 1) (n + 2) (by omega) (by omega)
      have ih2 := directedLastPassageTime_shift_col_one_le hW (m + 2) (n + 1) (by omega) (by omega)
      linarith [max_le_max ih1 ih2]

/-- Shifting a nonnegative weight grid right by `c` columns decreases or preserves LPP. -/
lemma directedLastPassageTime_shift_col_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (c : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    directedLastPassageTime (fun i j ↦ W (c + i) j) m n ≤
      directedLastPassageTime W (c + m) n := by
  induction c generalizing W with
  | zero => simp
  | succ c ih =>
      have hstep := directedLastPassageTime_shift_col_one_le hW (c + m) n (by omega) hn
      have hih := ih (W := fun i j ↦ W (i + 1) j) (fun i j ↦ hW (i + 1) j)
      have hcongr : directedLastPassageTime (fun i j ↦ W (c + 1 + i) j) m n =
          directedLastPassageTime (fun i j ↦ W (c + i + 1) j) m n :=
        directedLastPassageTime_congr (fun i j _ _ ↦ by congr 1; omega) m n
      rw [hcongr]
      have hadd : c + 1 + m = c + m + 1 := by omega
      rw [hadd]
      exact hih.trans hstep

/-- Shifting a nonnegative weight grid up by one row decreases or preserves LPP. -/
private lemma directedLastPassageTime_shift_row_one_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      directedLastPassageTime (fun i j ↦ W i (j + 1)) m n ≤
        directedLastPassageTime W m (n + 1)
  | 0, _, hm, _ => by omega
  | _, 0, _, hn => by omega
  | 1, 1, _, _ => by
      simp only [directedLastPassageTime_one_one, directedLastPassageTime_one_succ, zero_add]
      linarith [hW 1 1]
  | 1, n + 2, _, _ => by
      rw [directedLastPassageTime_one_succ, directedLastPassageTime_one_succ]
      have ih := directedLastPassageTime_shift_row_one_le hW 1 (n + 1) le_rfl (by omega)
      linarith
  | m + 2, 1, _, _ => by
      rw [directedLastPassageTime_succ_one, directedLastPassageTime_succ_succ]
      have ih := directedLastPassageTime_shift_row_one_le hW (m + 1) 1 (by omega) le_rfl
      linarith [le_max_left (directedLastPassageTime W (m + 1) 2)
        (directedLastPassageTime W (m + 2) 1)]
  | m + 2, n + 2, _, _ => by
      rw [directedLastPassageTime_succ_succ, directedLastPassageTime_succ_succ]
      have ih1 := directedLastPassageTime_shift_row_one_le hW (m + 1) (n + 2) (by omega) (by omega)
      have ih2 := directedLastPassageTime_shift_row_one_le hW (m + 2) (n + 1) (by omega) (by omega)
      linarith [max_le_max ih1 ih2]

/-- Shifting a nonnegative weight grid up by `r` rows decreases or preserves LPP. -/
lemma directedLastPassageTime_shift_row_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (r : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    directedLastPassageTime (fun i j ↦ W i (r + j)) m n ≤
      directedLastPassageTime W m (r + n) := by
  induction r generalizing W with
  | zero => simp
  | succ r ih =>
      have hstep := directedLastPassageTime_shift_row_one_le hW m (r + n) hm (by omega)
      have hih := ih (W := fun i j ↦ W i (j + 1)) (fun i j ↦ hW i (j + 1))
      have hcongr : directedLastPassageTime (fun i j ↦ W i (r + 1 + j)) m n =
          directedLastPassageTime (fun i j ↦ W i (r + j + 1)) m n :=
        directedLastPassageTime_congr (fun i j _ _ ↦ by congr 1; omega) m n
      rw [hcongr]
      have hadd : r + 1 + n = r + n + 1 := by omega
      rw [hadd]
      exact hih.trans hstep

/-- Every stationary LPP value is achieved by exiting either the bottom boundary at some column
$k \in \{1, \dots, m\}$ or the left boundary at some row $l \in \{1, \dots, n\}$. -/
lemma exists_exit_statLPPRec (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
        statLPPRec I J W m n ≤
          (∑ c ∈ range k, I c) +
            directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (m - k + 1) n) ∨
      (∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧
        statLPPRec I J W m n ≤
          (∑ r ∈ range l, J r) +
            directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) m (n - l + 1))
  | 0, _, hm, _ => by omega
  | _, 0, _, hn => by omega
  | 1, 1, _, _ => by
      simp only [statLPPRec, statLPPRec_zero_left, statLPPRec_zero_right, zero_add,
        Finset.range_one, Finset.sum_singleton]
      rcases le_or_gt (J 0) (I 0) with h | h
      · exact Or.inl ⟨1, le_rfl, le_rfl, by simp [max_eq_right h]⟩
      · exact Or.inr ⟨1, le_rfl, le_rfl, by simp [max_eq_left h.le]⟩
  | 1, n + 2, _, _ => by
      rw [statLPPRec]
      rcases le_or_gt (statLPPRec I J W 1 (n + 1)) (statLPPRec I J W 0 (n + 2)) with h | h
      · rw [max_eq_left h, statLPPRec_zero_left]
        refine Or.inr ⟨n + 2, by omega, le_rfl, ?_⟩
        have hsub : n + 2 - (n + 2) + 1 = 1 := by omega
        rw [hsub, directedLastPassageTime_one_one]
        have heq : n + 2 - 1 + 1 - 1 = n + 1 := by omega
        rw [heq]
      · rw [max_eq_right h.le]
        rcases exists_exit_statLPPRec I J W 1 (n + 1) le_rfl (by omega) with
          ⟨k, hk1, hkm, hk⟩ | ⟨l, hl1, hln, hl⟩
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          refine Or.inl ⟨1, le_rfl, le_rfl, ?_⟩
          rw [directedLastPassageTime_one_succ]
          have h1 : (1 : ℕ) - 1 + 1 - 1 = 0 := rfl
          have h2 : n + 2 - 1 = n + 1 := rfl
          rw [h1, h2]
          simp only [Nat.sub_self, zero_add] at hk ⊢
          linarith
        · refine Or.inr ⟨l, hl1, by omega, ?_⟩
          have hstep : n + 2 - l + 1 = (n + 1 - l + 1) + 1 := by omega
          rw [hstep]
          have hge : 1 ≤ n + 1 - l + 1 := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge
          rw [hd, directedLastPassageTime_one_succ]
          have hind : l - 1 + (d + 1 + 1) - 1 = n + 1 := by omega
          rw [hind, ← hd]
          linarith
  | m + 2, 1, _, _ => by
      rw [statLPPRec]
      rcases le_or_gt (statLPPRec I J W (m + 1) 1) (statLPPRec I J W (m + 2) 0) with h | h
      · rw [max_eq_right h, statLPPRec_zero_right]
        refine Or.inl ⟨m + 2, by omega, le_rfl, ?_⟩
        have hsub : m + 2 - (m + 2) + 1 = 1 := by omega
        rw [hsub, directedLastPassageTime_one_one]
        have heq : m + 2 - 1 + 1 - 1 = m + 1 := by omega
        rw [heq]
      · rw [max_eq_left h.le]
        rcases exists_exit_statLPPRec I J W (m + 1) 1 (by omega) le_rfl with
          ⟨k, hk1, hkm, hk⟩ | ⟨l, hl1, hln, hl⟩
        · refine Or.inl ⟨k, hk1, by omega, ?_⟩
          have hstep : m + 2 - k + 1 = (m + 1 - k + 1) + 1 := by omega
          rw [hstep]
          have hge : 1 ≤ m + 1 - k + 1 := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge
          rw [hd, directedLastPassageTime_succ_one]
          have hind : k - 1 + (d + 1 + 1) - 1 = m + 1 := by omega
          rw [hind, ← hd]
          linarith
        · have hl_eq : l = 1 := by omega
          subst hl_eq
          refine Or.inr ⟨1, le_rfl, le_rfl, ?_⟩
          rw [directedLastPassageTime_succ_one]
          have h1 : m + 2 - 1 = m + 1 := rfl
          have h2 : (1 : ℕ) - 1 + 1 - 1 = 0 := rfl
          rw [h1, h2]
          simp only [Nat.sub_self, zero_add] at hl ⊢
          linarith
  | m + 2, n + 2, _, _ => by
      rw [statLPPRec]
      rcases le_or_gt (statLPPRec I J W (m + 2) (n + 1)) (statLPPRec I J W (m + 1) (n + 2))
        with h | h
      · rw [max_eq_left h]
        rcases exists_exit_statLPPRec I J W (m + 1) (n + 2) (by omega) (by omega) with
          ⟨k, hk1, hkm, hk⟩ | ⟨l, hl1, hln, hl⟩
        · refine Or.inl ⟨k, hk1, by omega, ?_⟩
          have hstep : m + 2 - k + 1 = (m + 1 - k + 1) + 1 := by omega
          rw [hstep]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - k + 1 by omega)
          rw [hd, directedLastPassageTime_succ_succ]
          have hind : k - 1 + (d + 1 + 1) - 1 = m + 1 := by omega
          have h2 : n + 2 - 1 = n + 1 := rfl
          rw [hind, h2]
          rw [hd] at hk
          have hle := le_max_left
            (directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (d + 1) (n + 2))
            (directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (d + 2) (n + 1))
          linarith
        · refine Or.inr ⟨l, hl1, hln, ?_⟩
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n + 2 - l + 1 by omega)
          rw [hd]
          rcases d with _ | d
          · rw [directedLastPassageTime_succ_one]
            have hind : l - 1 + 1 - 1 = n + 1 := by omega
            have h1 : m + 2 - 1 = m + 1 := rfl
            have hd1 : n + 2 - l + 1 = 1 := hd
            rw [hind, h1]
            rw [hd1] at hl
            linarith
          · rw [directedLastPassageTime_succ_succ]
            have hind : l - 1 + (d + 2) - 1 = n + 1 := by omega
            have h1 : m + 2 - 1 = m + 1 := rfl
            rw [hind, h1]
            rw [hd] at hl
            have hle := le_max_left
              (directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) (m + 1) (d + 2))
              (directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) (m + 2) (d + 1))
            linarith
      · rw [max_eq_right h.le]
        rcases exists_exit_statLPPRec I J W (m + 2) (n + 1) (by omega) (by omega) with
          ⟨k, hk1, hkm, hk⟩ | ⟨l, hl1, hln, hl⟩
        · refine Or.inl ⟨k, hk1, hkm, ?_⟩
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 2 - k + 1 by omega)
          rw [hd]
          rcases d with _ | d
          · rw [directedLastPassageTime_one_succ]
            have hind : k - 1 + 1 - 1 = m + 1 := by omega
            have h2 : n + 2 - 1 = n + 1 := rfl
            have hd1 : m + 2 - k + 1 = 1 := hd
            rw [hind, h2]
            rw [hd1] at hk
            linarith
          · rw [directedLastPassageTime_succ_succ]
            have hind : k - 1 + (d + 2) - 1 = m + 1 := by omega
            have h2 : n + 2 - 1 = n + 1 := rfl
            rw [hind, h2]
            rw [hd] at hk
            have hle := le_max_right
              (directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (d + 1) (n + 2))
              (directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (d + 2) (n + 1))
            linarith
        · refine Or.inr ⟨l, hl1, by omega, ?_⟩
          have hstep : n + 2 - l + 1 = (n + 1 - l + 1) + 1 := by omega
          rw [hstep]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n + 1 - l + 1 by omega)
          rw [hd, directedLastPassageTime_succ_succ]
          have hind : l - 1 + (d + 1 + 1) - 1 = n + 1 := by omega
          have h1 : m + 2 - 1 = m + 1 := rfl
          rw [hind, h1]
          rw [hd] at hl
          have hle := le_max_right
            (directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) (m + 1) (d + 2))
            (directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) (m + 2) (d + 1))
          linarith

end StationaryLPP

section ExpSumChebyshev

lemma exp_sum_tail_bound {k : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin k ↦ expMeasure r)
      {v : Fin k → ℝ | δ ≤ |(∑ i : Fin k, v i) - (k : ℝ) / r|} ≤
      ENNReal.ofReal ((k : ℝ) / (r ^ 2 * δ ^ 2)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure r
  let X : (Fin k → ℝ) → ℝ := fun v ↦ ∑ i : Fin k, v i
  have hmem : ∀ i : Fin k, MemLp (fun v : Fin k → ℝ ↦ v i) 2 μ := fun i ↦
    (TauCeti.Probability.memLp_id_expMeasure hr).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin k ↦ expMeasure r) i)
  have hXmem : MemLp X 2 μ := memLp_finsetSum Finset.univ fun i _ ↦ hmem i
  have hmean : ∫ v, X v ∂μ = (k : ℝ) / r := by
    dsimp only [X]
    rw [integral_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two]
    have heach : ∀ i : Fin k, ∫ v, v i ∂μ = r⁻¹ := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ expMeasure r) i
      rw [← TauCeti.Probability.integral_id_expMeasure hr, ← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
    simp_rw [heach]
    simp [div_eq_mul_inv]
  have hvar : variance X μ = (k : ℝ) / r ^ 2 := by
    have hv := variance_sum_pi (μ := fun _ : Fin k ↦ expMeasure r)
      (X := fun (_ : Fin k) ↦ (id : ℝ → ℝ))
      (fun _ ↦ TauCeti.Probability.memLp_id_expMeasure hr)
    have hXeq : X = ∑ i : Fin k, fun v : Fin k → ℝ ↦ v i := by
      ext v; simp [X]
    rw [hXeq]
    simpa [μ, TauCeti.Probability.variance_id_expMeasure hr, div_eq_mul_inv] using hv
  have hcheb := meas_ge_le_variance_div_sq hXmem hδ
  have hset : {v : Fin k → ℝ | δ ≤ |(∑ i : Fin k, v i) - (k : ℝ) / r|} =
      {v : Fin k → ℝ | δ ≤ |X v - μ[X]|} := by
    ext v; simp only [Set.mem_ofPred_eq, hmean]; rfl
  rw [hset]
  refine hcheb.trans_eq ?_
  rw [hvar, div_div]

lemma exp_prefix_sum_tail_bound {k b : ℕ} (hb : b ≤ k) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin k ↦ expMeasure r)
      {v : Fin k → ℝ | δ ≤ |(∑ c ∈ range b, extendFin v c) - (b : ℝ) / r|} ≤
      ENNReal.ofReal ((b : ℝ) / (r ^ 2 * δ ^ 2)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let e : Fin b ↪ Fin k := Fin.castLEEmb hb
  have hmp := measurePreserving_pi_precomp_emb (expMeasure r) e
  let S : Set (Fin b → ℝ) := {u : Fin b → ℝ | δ ≤ |(∑ i : Fin b, u i) - (b : ℝ) / r|}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable fun u : Fin b → ℝ ↦ |(∑ i : Fin b, u i) - (b : ℝ) / r| :=
      continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).sub measurable_const)
    exact measurableSet_le measurable_const hm
  have hpre : {v : Fin k → ℝ | δ ≤ |(∑ c ∈ range b, extendFin v c) - (b : ℝ) / r|} =
      (fun (v : Fin k → ℝ) (i : Fin b) ↦ v (e i)) ⁻¹' S := by
    ext v
    have hsum : (∑ c ∈ range b, extendFin v c) = ∑ i : Fin b, v (e i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hik : i.val < k := lt_of_lt_of_le i.isLt hb
      simp only [extendFin, hik, ↓reduceDIte, e, Fin.castLEEmb_apply]
      rfl
    simp [S, hsum]
  rw [hpre, ← Measure.map_apply hmp.measurable hS_meas, hmp.map_eq]
  exact exp_sum_tail_bound hr hδ

lemma statLPP_tail_bound {m n : ℕ} {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    gridMeasure θ m n
      {x | δ ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n -
          ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)|} ≤
      ENNReal.ofReal ((4 / δ ^ 2) * ((m : ℝ) / (1 - θ) ^ 2 + (n : ℝ) / θ ^ 2)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := gridMeasure θ m n
  let AJ : Set (Fin n → ℝ) := {J | δ / 2 ≤ |(∑ r : Fin n, J r) - (n : ℝ) / θ|}
  let AI : Set (Fin m → ℝ) := {I | δ / 2 ≤ |(∑ c : Fin m, I c) - (m : ℝ) / (1 - θ)|}
  have hAJ_m : MeasurableSet AJ :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r).sub measurable_const))
  have hAI_m : MeasurableSet AI :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun c _ ↦ measurable_pi_apply c).sub measurable_const))
  have hsub : {x | δ ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n -
      ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)|} ⊆
      ((fun x ↦ x.2.1) ⁻¹' AJ) ∪ ((fun x ↦ (burkeGrid m n x).1) ⁻¹' AI) := by
    intro x hx
    rw [Set.mem_ofPred_eq, statLPPRec_eq_sum_J_add_sum_burkeGrid] at hx
    have htri : |((∑ r : Fin n, x.2.1 r) + ∑ c : Fin m, (burkeGrid m n x).1 c) -
        ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)| ≤
        |(∑ r : Fin n, x.2.1 r) - (n : ℝ) / θ| +
          |(∑ c : Fin m, (burkeGrid m n x).1 c) - (m : ℝ) / (1 - θ)| := by
      have heq : ((∑ r : Fin n, x.2.1 r) + ∑ c : Fin m, (burkeGrid m n x).1 c) -
          ((m : ℝ) / (1 - θ) + (n : ℝ) / θ) =
          ((∑ r : Fin n, x.2.1 r) - (n : ℝ) / θ) +
            ((∑ c : Fin m, (burkeGrid m n x).1 c) - (m : ℝ) / (1 - θ)) := by ring
      rw [heq]; exact abs_add_le _ _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, AJ, AI, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith
  have hmpJ : MeasurePreserving (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.2.1)
      μ (Measure.pi fun _ : Fin n ↦ expMeasure θ) := by
    dsimp only [μ, gridMeasure]
    exact measurePreserving_fst.comp measurePreserving_snd
  have hmpI : MeasurePreserving
      (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ (burkeGrid m n x).1)
      μ (Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)) := by
    dsimp only [μ, gridMeasure]
    exact measurePreserving_fst.comp (measurePreserving_burkeGrid hθ0 hθ1 m n)
  calc
    μ {x | δ ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n -
        ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)|}
      ≤ μ (((fun x ↦ x.2.1) ⁻¹' AJ) ∪ ((fun x ↦ (burkeGrid m n x).1) ⁻¹' AI)) :=
        measure_mono hsub
    _ ≤ μ ((fun x ↦ x.2.1) ⁻¹' AJ) + μ ((fun x ↦ (burkeGrid m n x).1) ⁻¹' AI) :=
        measure_union_le _ _
    _ = (Measure.pi fun _ : Fin n ↦ expMeasure θ) AJ +
          (Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)) AI := by
        rw [← Measure.map_apply hmpJ.measurable hAJ_m, hmpJ.map_eq,
          ← Measure.map_apply hmpI.measurable hAI_m, hmpI.map_eq]
    _ ≤ ENNReal.ofReal ((n : ℝ) / (θ ^ 2 * (δ / 2) ^ 2)) +
          ENNReal.ofReal ((m : ℝ) / ((1 - θ) ^ 2 * (δ / 2) ^ 2)) :=
        add_le_add (exp_sum_tail_bound hθ0 (half_pos hδ))
          (exp_sum_tail_bound (by linarith) (half_pos hδ))
    _ = ENNReal.ofReal ((4 / δ ^ 2) * ((m : ℝ) / (1 - θ) ^ 2 + (n : ℝ) / θ ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne', hδ.ne']; ring

end ExpSumChebyshev


end ProbabilityTheory
