module

public import PaperLib.Probability.SpinGlassConformalKPZ.TasepYoungGrowth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step-Initial Finite-Box TASEP–LPP Duality and Height Concentration

Pure-proof under standard Lean axioms of exact duality between the finite-box TASEP semigroup
started from step initial
data `stepBox N k` and exponential directed last-passage percolation on `Fin M × Fin H`
(`M + H = 2 * N + 1`), together with quantitative `O(1 / T)` lower and upper height tail bounds
around the Burgers Hopf–Lax kernel `burgersHopfLaxKernel T (x - k)`.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section StepDuality

private noncomputable def youngExpect (N M H : ℕ) (f : BoxConfig N → ℝ)
    (D : Finset (Fin M × Fin H)) (t : ℝ) : ℝ :=
  ∫ w, f (youngToBox N M H (youngGrowth D w t)) ∂(Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1)


private def splitCornerCombine {ι : Type*} [DecidableEq ι] (C : Finset ι) (c₀ : ι)
    (p : ℝ × ({c : ι // c ∈ C ∧ c ≠ c₀} → ℝ) × ({c : ι // c ∉ C} → ℝ)) : ι → ℝ :=
  fun c ↦
    if h0 : c = c₀ then p.1
    else if h1 : c ∈ C then p.2.1 ⟨c, h1, h0⟩
    else p.2.2 ⟨c, h1⟩

private lemma measurePreserving_splitCornerCombine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} {c₀ : ι} (hc₀ : c₀ ∈ C) :
    MeasurePreserving (splitCornerCombine C c₀)
      ((expMeasure 1).prod
        ((Measure.pi fun _ : {c : ι // c ∈ C ∧ c ≠ c₀} ↦ expMeasure 1).prod
          (Measure.pi fun _ : {c : ι // c ∉ C} ↦ expMeasure 1)))
      (Measure.pi fun _ : ι ↦ expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmeas : Measurable (splitCornerCombine C c₀) := by
    refine Measurable.of_eval fun c ↦ ?_
    dsimp only [splitCornerCombine]
    split_ifs
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  refine ⟨hmeas, (Measure.pi_eq fun B hB ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hB)]
  have hpre : splitCornerCombine C c₀ ⁻¹' (Set.univ.pi B) =
      B c₀ ×ˢ ((Set.univ.pi fun c : {c : ι // c ∈ C ∧ c ≠ c₀} ↦ B c.1) ×ˢ
        (Set.univ.pi fun c : {c : ι // c ∉ C} ↦ B c.1)) := by
    ext ⟨s, v₁, v₂⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitCornerCombine]
    constructor
    · intro h
      refine ⟨by simpa using h c₀, fun ⟨c, hc1, hc2⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · simpa [hc2, hc1] using h c
      · have hne : c ≠ c₀ := fun heq ↦ hc (heq ▸ hc₀)
        simpa [hne, hc] using h c
    · rintro ⟨h0, h1, h2⟩ c
      split_ifs with heq hc
      · subst heq; exact h0
      · exact h1 ⟨c, hc, heq⟩
      · exact h2 ⟨c, hc⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hcard1 : (∏ c : {c : ι // c ∈ C ∧ c ≠ c₀}, expMeasure 1 (B c.1)) =
      ∏ c ∈ C.erase c₀, expMeasure 1 (B c) := by
    refine Finset.prod_bij (fun c _ ↦ c.1) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_erase.mpr ⟨c.2.2, c.2.1⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro c hc
      rw [Finset.mem_erase] at hc
      exact ⟨⟨c, hc.2, hc.1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hcard2 : (∏ c : {c : ι // c ∉ C}, expMeasure 1 (B c.1)) =
      ∏ c ∈ Cᶜ, expMeasure 1 (B c) := by
    refine Finset.prod_bij (fun c _ ↦ c.1) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_compl.mpr c.2
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro c hc
      exact ⟨⟨c, Finset.mem_compl.mp hc⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hcard1, hcard2, ← mul_assoc,
    Finset.mul_prod_erase C (fun c ↦ expMeasure 1 (B c)) hc₀, Finset.prod_mul_prod_compl]

private lemma measurableEmbedding_splitCornerCombine {ι : Type*} [DecidableEq ι]
    {C : Finset ι} {c₀ : ι} (hc₀ : c₀ ∈ C) :
    MeasurableEmbedding (splitCornerCombine C c₀) := by
  have hmeas : Measurable (splitCornerCombine C c₀) := by
    refine Measurable.of_eval fun c ↦ ?_
    dsimp only [splitCornerCombine]
    split_ifs
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  refine ⟨?_, hmeas, ?_⟩
  · intro p₁ p₂ hp
    have h1 : p₁.1 = p₂.1 := by
      have := congrFun hp c₀
      simpa [splitCornerCombine] using this
    have h2 : p₁.2.1 = p₂.2.1 := by
      funext ⟨c, hc1, hc2⟩
      have := congrFun hp c
      simpa [splitCornerCombine, hc1, hc2] using this
    have h3 : p₁.2.2 = p₂.2.2 := by
      funext ⟨c, hc⟩
      have hne : c ≠ c₀ := fun h ↦ hc (h ▸ hc₀)
      have := congrFun hp c
      simpa [splitCornerCombine, hc, hne] using this
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro s hs
    let C' := {c : ι // c ∈ C ∧ c ≠ c₀}
    let R := {c : ι // c ∉ C}
    let inv : (ι → ℝ) → ℝ × (C' → ℝ) × (R → ℝ) :=
      fun w ↦ (w c₀, (fun c ↦ w c.1), (fun c ↦ w c.1))
    have hinv_m : Measurable inv :=
      (measurable_pi_apply c₀).prodMk
        ((Measurable.of_eval fun c ↦ measurable_pi_apply c.1).prodMk
          (Measurable.of_eval fun c ↦ measurable_pi_apply c.1))
    have himg : splitCornerCombine C c₀ '' s = inv ⁻¹' s := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        have heq : inv (splitCornerCombine C c₀ p) = p := by
          refine Prod.ext (by simp [inv, splitCornerCombine])
            (Prod.ext (by funext ⟨c, hc1, hc2⟩; simp [inv, splitCornerCombine, hc1, hc2])
              (by funext ⟨c, hc⟩
                  have hne : c ≠ c₀ := fun h ↦ hc (h ▸ hc₀)
                  simp [inv, splitCornerCombine, hc, hne]))
        simpa [heq] using hp
      · intro hw
        refine ⟨inv w, hw, ?_⟩
        funext c
        simp only [splitCornerCombine, inv]
        split_ifs with h1 h2
        · subst h1; rfl
        · rfl
        · rfl
    rw [himg]
    exact hinv_m hs

private lemma youngExpect_jump_inner {N M H : ℕ} (f : BoxConfig N → ℝ)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D)
    {c₀ : Fin M × Fin H} (hc₀ : c₀ ∈ youngCorners D) {t s : ℝ} (hs : s ∈ Ioc 0 t) :
    ∫ q, ({w | 0 < w c₀ ∧ w c₀ ≤ t ∧ ∀ c' ∈ youngCorners D, c' ≠ c₀ → w c₀ < w c'} :
        Set (Fin M × Fin H → ℝ)).indicator
        (fun w ↦ f (youngToBox N M H (youngGrowth D w t)))
        (splitCornerCombine (youngCorners D) c₀ (s, q))
      ∂((Measure.pi fun _ : {c : Fin M × Fin H // c ∈ youngCorners D ∧ c ≠ c₀} ↦
          expMeasure 1).prod
        (Measure.pi fun _ : {c : Fin M × Fin H // c ∉ youngCorners D} ↦ expMeasure 1)) =
      Real.exp (-(((youngCorners D).card - 1 : ℕ) : ℝ) * s) *
        youngExpect N M H f (insert c₀ D) (t - s) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set C := youngCorners D
  let C' := {c : Fin M × Fin H // c ∈ C ∧ c ≠ c₀}
  let R := {c : Fin M × Fin H // c ∉ C}
  let μ₁ : Measure (C' → ℝ) := Measure.pi fun _ : C' ↦ expMeasure 1
  let μ₂ : Measure (R → ℝ) := Measure.pi fun _ : R ↦ expMeasure 1
  set g : (Fin M × Fin H → ℝ) → ℝ := fun w ↦ f (youngToBox N M H (youngGrowth D w t))
  let E_jump : Set (Fin M × Fin H → ℝ) :=
    {w | 0 < w c₀ ∧ w c₀ ≤ t ∧ ∀ c' ∈ C, c' ≠ c₀ → w c₀ < w c'}
  have hmp := measurePreserving_splitCornerCombine (C := C) hc₀
  have hemb := measurableEmbedding_splitCornerCombine (C := C) hc₀
  have hcard_sub : Fintype.card C' = C.card - 1 := by
    have hbij : (Finset.univ : Finset C').card = (C.erase c₀).card := by
      refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
      · intro c _; exact Finset.mem_erase.mpr ⟨c.2.2, c.2.1⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro c hc
        rw [Finset.mem_erase] at hc
        exact ⟨⟨c, hc.2, hc.1⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_univ, hbij, Finset.card_erase_of_mem hc₀]
  have hs0 : 0 ≤ s := hs.1.le
  have hst : s ≤ t := hs.2
  let A : Set (C' → ℝ) := {v₁ | ∀ c : C', s < v₁ c}
  have hA_eq : A = ⋂ c : C', {v₁ | s < v₁ c} := by ext v₁; simp [A]
  have hA_m : MeasurableSet A :=
    hA_eq ▸ MeasurableSet.iInter fun c ↦
      measurableSet_lt measurable_const (measurable_pi_apply c)
  have hind_eq : ∀ q : (C' → ℝ) × (R → ℝ),
      E_jump.indicator g (splitCornerCombine C c₀ (s, q)) =
        (A ×ˢ (Set.univ : Set (R → ℝ))).indicator
          (fun q ↦ g (splitCornerCombine C c₀ (s, q))) q := by
    intro ⟨v₁, v₂⟩
    have hiff : splitCornerCombine C c₀ (s, (v₁, v₂)) ∈ E_jump ↔
        (v₁, v₂) ∈ A ×ˢ (Set.univ : Set (R → ℝ)) := by
      simp only [E_jump, A, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
        splitCornerCombine, ↓reduceDIte, hs.1, hs.2, true_and]
      constructor
      · intro h ⟨c, hc1, hc2⟩
        simpa [hc1, hc2] using h c hc1 hc2
      · intro h c' hc' hne
        simpa [hc', hne] using h ⟨c', hc', hne⟩
    by_cases hmem : (v₁, v₂) ∈ A ×ˢ (Set.univ : Set (R → ℝ))
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mp hmem)]
  change ∫ q, E_jump.indicator g (splitCornerCombine C c₀ (s, q)) ∂(μ₁.prod μ₂) = _
  simp_rw [hind_eq]
  rw [integral_indicator (hA_m.prod MeasurableSet.univ), ← Measure.prod_restrict,
    Measure.restrict_univ, restrict_pi_expMeasure_Ioi_eq hs0, hcard_sub]
  have hsmul : (ENNReal.ofReal (Real.exp (-((C.card - 1 : ℕ) : ℝ) * s)) •
      μ₁.map (fun u₁ c ↦ s + u₁ c)).prod μ₂ =
      ENNReal.ofReal (Real.exp (-((C.card - 1 : ℕ) : ℝ) * s)) •
        (μ₁.prod μ₂).map (fun q : (C' → ℝ) × (R → ℝ) ↦ ((fun c ↦ s + q.1 c), q.2)) := by
    have hmeas1 : Measurable fun u₁ : C' → ℝ ↦ fun c ↦ s + u₁ c :=
      Measurable.of_eval fun c ↦ (measurable_const_add s).comp (measurable_pi_apply c)
    have hmp2 : (μ₁.map fun u₁ c ↦ s + u₁ c).prod μ₂ =
        (μ₁.prod μ₂).map (fun q : (C' → ℝ) × (R → ℝ) ↦ ((fun c ↦ s + q.1 c), q.2)) := by
      have h := Measure.map_prod_map μ₁ μ₂ hmeas1 measurable_id
      have hfun : Prod.map (fun u₁ : C' → ℝ ↦ fun c ↦ s + u₁ c) (id : (R → ℝ) → (R → ℝ)) =
          fun q : (C' → ℝ) × (R → ℝ) ↦ ((fun c ↦ s + q.1 c), q.2) := by
        funext ⟨u₁, u₂⟩; rfl
      rw [Measure.map_id, hfun] at h
      exact h
    rw [Measure.prod_smul_left, hmp2]
  rw [hsmul, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  congr 1
  have hmeas_shift : Measurable fun q : (C' → ℝ) × (R → ℝ) ↦
      ((fun c ↦ s + q.1 c), q.2) :=
    (Measurable.of_eval fun c ↦
      (measurable_const_add s).comp ((measurable_pi_apply c).comp measurable_fst)).prodMk
      measurable_snd
  have hg_sm : AEStronglyMeasurable (fun q : (C' → ℝ) × (R → ℝ) ↦
      g (splitCornerCombine C c₀ (s, q)))
      ((μ₁.prod μ₂).map fun q ↦ ((fun c ↦ s + q.1 c), q.2)) :=
    ((measurable_youngGrowth_indicator f D t).comp
      (hmp.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  rw [integral_map hmeas_shift.aemeasurable hg_sm]
  have hshift_eq : ∫ q, g (splitCornerCombine C c₀ (s, (fun c ↦ s + q.1 c), q.2))
      ∂(μ₁.prod μ₂) =
      ∫ q, f (youngToBox N M H
        (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ (0, q)) (t - s)))
      ∂(μ₁.prod μ₂) := by
    refine integral_congr_ae ?_
    have hpos1 : ∀ᵐ u₁ ∂μ₁, ∀ c : C', 0 < u₁ c := by
      rw [ae_all_iff]; intro c
      exact (measurePreserving_eval (fun _ : C' ↦ expMeasure 1) c).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)
    have hpos2 : ∀ᵐ u₂ ∂μ₂, ∀ c : R, 0 < u₂ c := by
      rw [ae_all_iff]; intro c
      exact (measurePreserving_eval (fun _ : R ↦ expMeasure 1) c).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)
    have hprod_pos : ∀ᵐ q ∂(μ₁.prod μ₂), (∀ c : C', 0 < q.1 c) ∧ (∀ c : R, 0 < q.2 c) := by
      have hm : MeasurableSet
          {q : (C' → ℝ) × (R → ℝ) | (∀ c : C', 0 < q.1 c) ∧ (∀ c : R, 0 < q.2 c)} := by
        have hEq : {q : (C' → ℝ) × (R → ℝ) | (∀ c : C', 0 < q.1 c) ∧ (∀ c : R, 0 < q.2 c)} =
            (⋂ c : C', {q : (C' → ℝ) × (R → ℝ) | 0 < q.1 c}) ∩
            (⋂ c : R, {q : (C' → ℝ) × (R → ℝ) | 0 < q.2 c}) := by
          ext q; simp
        rw [hEq]
        refine (MeasurableSet.iInter fun c ↦ ?_).inter (MeasurableSet.iInter fun c ↦ ?_)
        · exact measurableSet_lt measurable_const
            ((measurable_pi_apply c).comp
              (measurable_fst : Measurable fun q : (C' → ℝ) × (R → ℝ) ↦ q.1))
        · exact measurableSet_lt measurable_const
            ((measurable_pi_apply c).comp
              (measurable_snd : Measurable fun q : (C' → ℝ) × (R → ℝ) ↦ q.2))
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [hpos1] with u₁ hu₁
      filter_upwards [hpos2] with u₂ hu₂
      exact ⟨hu₁, hu₂⟩
    filter_upwards [hprod_pos] with ⟨u₁, u₂⟩ ⟨hu1, hu2⟩
    let w := splitCornerCombine C c₀ (s, (fun c ↦ s + u₁ c), u₂)
    have hw0 : ∀ c, 0 ≤ w c := fun c ↦ by
      dsimp only [w, splitCornerCombine]
      split_ifs with h1 h2
      · exact hs0
      · linarith [hu1 ⟨c, h2, h1⟩]
      · exact (hu2 ⟨c, h2⟩).le
    have hwc0 : w c₀ = s := by simp [w, splitCornerCombine]
    have hmin : ∀ c' ∈ C, w c₀ ≤ w c' := fun c' hc' ↦ by
      rw [hwc0]
      dsimp only [w, splitCornerCombine]
      by_cases heq : c' = c₀
      · rw [dite_eq_left heq]
      · rw [dite_eq_right heq, dite_eq_left hc']; linarith [hu1 ⟨c', hc', heq⟩]
    have hgr := youngGrowth_shift_corner hD hc₀ hw0 hmin (t := t) (by rw [hwc0]; exact hst)
    rw [hwc0] at hgr
    have hcongr_w : ∀ c,
        (if c ∈ C then w c - s else w c) = splitCornerCombine C c₀ (0, (u₁, u₂)) c := by
      intro c
      dsimp only [w, splitCornerCombine]
      by_cases h1 : c = c₀
      · rw [ite_eq_left (h1 ▸ hc₀), dite_eq_left h1, dite_eq_left h1, sub_self]
      · by_cases h2 : c ∈ C
        · rw [ite_eq_left h2, dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
          ring
        · rw [ite_eq_right h2, dite_eq_right h1, dite_eq_right h2, dite_eq_right h1,
            dite_eq_right h2]
    have heq_f : (fun c' ↦ if c' ∈ C then w c' - s else w c') =
        splitCornerCombine C c₀ (0, (u₁, u₂)) := funext hcongr_w
    change f (youngToBox N M H (youngGrowth D w t)) = _
    rw [hgr, heq_f]
  rw [hshift_eq]
  have hindep : ∀ u₀ : ℝ,
      (∫ q, f (youngToBox N M H
        (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ (0, q)) (t - s)))
        ∂(μ₁.prod μ₂)) =
      (∫ q, f (youngToBox N M H
        (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ (u₀, q)) (t - s)))
        ∂(μ₁.prod μ₂)) := by
    intro u₀
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    refine congrArg (fun E ↦ f (youngToBox N M H E)) ?_
    ext c
    rw [mem_youngGrowth_iff, mem_youngGrowth_iff]
    rw [youngLPP_congr_off_diagram (insert c₀ D) (fun c' hc' ↦ ?_)]
    have hne : c' ≠ c₀ := fun h ↦ hc' (h ▸ Finset.mem_insert_self _ _)
    simp [splitCornerCombine, hne]
  calc
    ∫ q, f (youngToBox N M H
        (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ (0, q)) (t - s))) ∂(μ₁.prod μ₂)
      = ∫ u₀, (∫ q, f (youngToBox N M H
          (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ (u₀, q)) (t - s)))
          ∂(μ₁.prod μ₂)) ∂(expMeasure 1) := by
          simp_rw [← hindep]
          rw [integral_const, probReal_univ, one_smul]
    _ = ∫ p, f (youngToBox N M H
          (youngGrowth (insert c₀ D) (splitCornerCombine C c₀ p) (t - s)))
          ∂((expMeasure 1).prod (μ₁.prod μ₂)) := by
          symm
          refine integral_prod _ ?_
          let B : ℝ := ∑ σ : BoxConfig N, |f σ|
          refine Integrable.of_bound
            ((measurable_youngGrowth_indicator f (insert c₀ D) (t - s)).comp
              hmp.measurable).aestronglyMeasurable B
            (ae_of_all _ fun p ↦ ?_)
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (fun σ _ ↦ abs_nonneg (f σ)) (Finset.mem_univ _)
    _ = youngExpect N M H f (insert c₀ D) (t - s) :=
          hmp.integral_comp hemb
            (fun w ↦ f (youngToBox N M H (youngGrowth (insert c₀ D) w (t - s))))

private lemma youngExpect_renewal {N M H : ℕ} (f : BoxConfig N → ℝ)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {t : ℝ} (ht : 0 ≤ t) :
    youngExpect N M H f D t =
      Real.exp (-((youngCorners D).card : ℝ) * t) * f (youngToBox N M H D) +
        ∑ c ∈ youngCorners D,
          ∫ s in (0 : ℝ)..t, Real.exp (-((youngCorners D).card : ℝ) * s) *
            youngExpect N M H f (insert c D) (t - s) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set μ := Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1
  set C := youngCorners D
  set g : (Fin M × Fin H → ℝ) → ℝ := fun w ↦ f (youngToBox N M H (youngGrowth D w t))
  have hg_int : Integrable g μ := integrable_youngGrowth_eval f D t
  let E_wait : Set (Fin M × Fin H → ℝ) := {w | ∀ c ∈ C, t < w c}
  let E_jump : Fin M × Fin H → Set (Fin M × Fin H → ℝ) :=
    fun c₀ ↦ {w | 0 < w c₀ ∧ w c₀ ≤ t ∧ ∀ c' ∈ C, c' ≠ c₀ → w c₀ < w c'}
  have hE_wait_eq : E_wait = ⋂ c ∈ (C : Set (Fin M × Fin H)), {w | t < w c} := by
    ext w; simp [E_wait]
  have hE_wait_m : MeasurableSet E_wait :=
    hE_wait_eq ▸ MeasurableSet.biInter C.countable_toSet fun c _ ↦
      measurableSet_lt measurable_const (measurable_pi_apply c)
  have hE_jump_m : ∀ c₀, MeasurableSet (E_jump c₀) := fun c₀ ↦ by
    have hEq : E_jump c₀ = ({w | 0 < w c₀} ∩ {w | w c₀ ≤ t}) ∩
        ⋂ c' ∈ (C : Set (Fin M × Fin H)), ⋂ (_ : c' ≠ c₀), {w | w c₀ < w c'} := by
      ext w; simp [E_jump, and_assoc]
    rw [hEq]
    exact ((measurableSet_lt measurable_const (measurable_pi_apply c₀)).inter
      (measurableSet_le (measurable_pi_apply c₀) measurable_const)).inter
      (MeasurableSet.biInter C.countable_toSet fun c' _ ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply c₀) (measurable_pi_apply c'))
  have hdisj_wait : ∀ c₀ ∈ C, Disjoint E_wait (E_jump c₀) := by
    intro c₀ hc₀
    rw [Set.disjoint_left]
    intro w hw1 hw2
    linarith [hw1 c₀ hc₀, hw2.2.1]
  have hdisj_jump : (C : Set (Fin M × Fin H)).PairwiseDisjoint E_jump := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (E_jump c₁) (E_jump c₂)
    rw [Set.disjoint_left]
    intro w hw1 hw2
    linarith [hw1.2.2 c₂ hc₂ (Ne.symm hne), hw2.2.2 c₁ hc₁ hne]
  have hae_cover : ∀ᵐ w ∂μ, w ∈ E_wait ∪ ⋃ c₀ ∈ C, E_jump c₀ := by
    filter_upwards [ae_pos_and_ne_pi_expMeasure (ι := Fin M × Fin H)] with w ⟨hpos, hne⟩
    by_cases hw : ∀ c ∈ C, t < w c
    · exact Or.inl hw
    · right
      push Not at hw
      obtain ⟨c₁, hc₁, hle1⟩ := hw
      have hneC : C.Nonempty := ⟨c₁, hc₁⟩
      obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image C w hneC
      refine Set.mem_biUnion hc₀ ⟨hpos c₀, (hmin c₁ hc₁).trans hle1, fun c' hc' hne' ↦ ?_⟩
      exact lt_of_le_of_ne (hmin c' hc') (hne c₀ c' (Ne.symm hne'))
  have hsplit : youngExpect N M H f D t =
      (∫ w in E_wait, g w ∂μ) + ∑ c₀ ∈ C, ∫ w in E_jump c₀, g w ∂μ := by
    have hEq_ae : ∫ w, g w ∂μ = ∫ w in E_wait ∪ ⋃ c₀ ∈ C, E_jump c₀, g w ∂μ := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      filter_upwards [hae_cover] with w hw
      simp [hw]
    have hdisj_union : Disjoint E_wait (⋃ c₀ ∈ C, E_jump c₀) := by
      rw [Set.disjoint_iUnion₂_right]
      exact hdisj_wait
    have hU_m : MeasurableSet (⋃ c₀ ∈ C, E_jump c₀) :=
      MeasurableSet.biUnion C.countable_toSet fun c₀ _ ↦ hE_jump_m c₀
    change ∫ w, g w ∂μ = _
    rw [hEq_ae, setIntegral_union hdisj_union hU_m hg_int.integrableOn hg_int.integrableOn,
      integral_biUnion_finset C (fun c₀ _ ↦ hE_jump_m c₀) hdisj_jump
        (fun c₀ _ ↦ hg_int.integrableOn)]
  have hwait : ∫ w in E_wait, g w ∂μ =
      Real.exp (-((C.card : ℕ) : ℝ) * t) * f (youngToBox N M H D) := by
    have hcongr : ∫ w in E_wait, g w ∂μ = ∫ _w in E_wait, f (youngToBox N M H D) ∂μ := by
      refine setIntegral_congr_ae hE_wait_m ?_
      filter_upwards [ae_pos_and_ne_pi_expMeasure (ι := Fin M × Fin H)] with w ⟨hpos, _⟩ hw
      dsimp only [g]
      rw [youngGrowth_eq_of_lt_corners hD (fun c ↦ (hpos c).le) ht hw]
    rw [hcongr, setIntegral_const, smul_eq_mul]
    congr 1
    have hpi : E_wait = Set.univ.pi fun c : Fin M × Fin H ↦ if c ∈ C then Ioi t else Set.univ := by
      ext w
      simp only [E_wait, Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h c; split_ifs with hc <;> [exact h c hc; trivial]
      · intro h c hc; simpa [hc] using h c
    rw [Measure.real, hpi, Measure.pi_pi]
    have hprod : (∏ c : Fin M × Fin H, expMeasure 1 (if c ∈ C then Ioi t else Set.univ)) =
        ENNReal.ofReal (Real.exp (-((C.card : ℕ) : ℝ) * t)) := by
      have h1 : (∏ c : Fin M × Fin H, expMeasure 1 (if c ∈ C then Ioi t else Set.univ)) =
          ∏ c ∈ C, expMeasure 1 (Ioi t) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c ↦ c ∈ C)]
        have hA : Finset.univ.filter (fun c ↦ c ∈ C) = C := by ext c; simp
        have hB : (∏ c ∈ Finset.univ.filter (fun c ↦ c ∉ C),
            expMeasure 1 (if c ∈ C then Ioi t else Set.univ)) = 1 :=
          Finset.prod_eq_one fun c hc ↦ by
            have hnot : c ∉ C := (Finset.mem_filter.mp hc).2
            rw [ite_eq_right hnot, measure_univ]
        rw [hA, hB, mul_one]
        exact Finset.prod_congr rfl fun c hc ↦ by rw [ite_eq_left hc]
      rw [h1, Finset.prod_const, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one,
        ite_eq_left ht, one_mul, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 2; ring
    rw [hprod, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hjump : ∀ c₀ ∈ C, ∫ w in E_jump c₀, g w ∂μ =
      ∫ s in (0 : ℝ)..t, Real.exp (-((C.card : ℕ) : ℝ) * s) *
        youngExpect N M H f (insert c₀ D) (t - s) := by
    intro c₀ hc₀
    let C' := {c : Fin M × Fin H // c ∈ C ∧ c ≠ c₀}
    let R := {c : Fin M × Fin H // c ∉ C}
    let μ₁ : Measure (C' → ℝ) := Measure.pi fun _ : C' ↦ expMeasure 1
    let μ₂ : Measure (R → ℝ) := Measure.pi fun _ : R ↦ expMeasure 1
    have hmp := measurePreserving_splitCornerCombine (C := C) hc₀
    have hemb := measurableEmbedding_splitCornerCombine (C := C) hc₀
    have hind : ∫ w in E_jump c₀, g w ∂μ =
        ∫ w, (E_jump c₀).indicator g w ∂μ := (integral_indicator (hE_jump_m c₀)).symm
    rw [hind, ← hmp.integral_comp hemb ((E_jump c₀).indicator g)]
    have hint_prod : Integrable (fun p : ℝ × (C' → ℝ) × (R → ℝ) ↦
        (E_jump c₀).indicator g (splitCornerCombine C c₀ p))
        ((expMeasure 1).prod (μ₁.prod μ₂)) := by
      have h1 : Integrable ((E_jump c₀).indicator g) μ := hg_int.indicator (hE_jump_m c₀)
      exact (hmp.integrable_comp_emb hemb).mpr h1
    rw [integral_prod _ hint_prod]
    have hinner : ∀ s : ℝ,
        ∫ q, (E_jump c₀).indicator g (splitCornerCombine C c₀ (s, q)) ∂(μ₁.prod μ₂) =
          (Ioc 0 t).indicator
            (fun s ↦ Real.exp (-((C.card - 1 : ℕ) : ℝ) * s) *
              youngExpect N M H f (insert c₀ D) (t - s)) s := by
      intro s
      by_cases hs : s ∈ Ioc 0 t
      · rw [Set.indicator_of_mem hs]
        exact youngExpect_jump_inner f hD hc₀ hs
      · rw [Set.indicator_of_notMem hs]
        have hzero : ∀ q, (E_jump c₀).indicator g (splitCornerCombine C c₀ (s, q)) = 0 := by
          intro q
          refine Set.indicator_of_notMem ?_ _
          intro hmem
          simp only [E_jump, Set.mem_ofPred_eq, splitCornerCombine] at hmem
          exact hs ⟨hmem.1, hmem.2.1⟩
        simp_rw [hzero]
        exact integral_zero _ _
    simp_rw [hinner]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    have hcard_pos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨c₀, hc₀⟩
    have hsub_int : ∫ s in Ioi (0 : ℝ), (1 * Real.exp (-(1 * s))) •
        (Ioc 0 t).indicator
          (fun s ↦ Real.exp (-((C.card - 1 : ℕ) : ℝ) * s) *
            youngExpect N M H f (insert c₀ D) (t - s)) s =
        ∫ s in Ioc (0 : ℝ) t, Real.exp (-((C.card : ℕ) : ℝ) * s) *
          youngExpect N M H f (insert c₀ D) (t - s) := by
      have h1 : ∀ s : ℝ, (1 * Real.exp (-(1 * s))) •
          (Ioc 0 t).indicator
            (fun s ↦ Real.exp (-((C.card - 1 : ℕ) : ℝ) * s) *
              youngExpect N M H f (insert c₀ D) (t - s)) s =
          (Ioc 0 t).indicator
            (fun s ↦ Real.exp (-((C.card : ℕ) : ℝ) * s) *
              youngExpect N M H f (insert c₀ D) (t - s)) s := by
        intro s
        by_cases hs : s ∈ Ioc 0 t
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, smul_eq_mul, one_mul, one_mul,
            ← mul_assoc, ← Real.exp_add]
          congr 2
          have hcast : ((C.card - 1 : ℕ) : ℝ) = ((C.card : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub hcard_pos, Nat.cast_one]
          rw [hcast]; ring
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, smul_zero]
      simp_rw [h1]
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]
    rw [hsub_int, intervalIntegral.integral_of_le ht]
  rw [hsplit, hwait]
  congr 1
  exact Finset.sum_congr rfl hjump

private lemma youngExpect_cont_and_deriv {N M H : ℕ} (f : BoxConfig N → ℝ) :
    ∀ k : ℕ, ∀ D : Finset (Fin M × Fin H), IsYoungDiagram D → M * H - D.card = k →
      ContinuousOn (youngExpect N M H f D) (Ici 0) ∧
        ∀ t : ℝ, 0 < t →
          HasDerivAt (youngExpect N M H f D)
            (∑ c ∈ youngCorners D,
              (youngExpect N M H f (insert c D) t - youngExpect N M H f D t)) t := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro D hD hk
    have hcard_le : D.card ≤ M * H := by
      have h := Finset.card_le_univ D
      simpa [Fintype.card_prod, Fintype.card_fin] using h
    have hIH : ∀ c ∈ youngCorners D, ContinuousOn (youngExpect N M H f (insert c D)) (Ici 0) := by
      intro c hc
      have hnot : c ∉ D := notMem_of_mem_youngCorners hc
      have hcard' : (insert c D).card = D.card + 1 := Finset.card_insert_of_notMem hnot
      have hcard'_le : (insert c D).card ≤ M * H := by
        have h := Finset.card_le_univ (insert c D)
        simpa [Fintype.card_prod, Fintype.card_fin] using h
      exact (ih (M * H - (insert c D).card) (by omega) (insert c D)
        (isYoungDiagram_insert_of_mem_corners hD hc) rfl).1
    set lam : ℝ := ((youngCorners D).card : ℝ)
    let G : ℝ → ℝ := fun t ↦
      Real.exp (-lam * t) *
        (f (youngToBox N M H D) +
          ∑ c ∈ youngCorners D,
            ∫ u in (0 : ℝ)..t, Real.exp (lam * u) * youngExpect N M H f (insert c D) u)
    have hEq : ∀ t ∈ Ici (0 : ℝ), youngExpect N M H f D t = G t := by
      intro t ht
      rw [youngExpect_renewal f hD ht]
      dsimp only [G]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ Real.exp (-lam * (t - u)) * youngExpect N M H f (insert c D) u) t
        (a := (0 : ℝ)) (b := t)
      simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
      change (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * youngExpect N M H f (insert c D) (t - s)) = _
      rw [hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hcont_int : ∀ c ∈ youngCorners D,
        ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t,
          Real.exp (lam * u) * youngExpect N M H f (insert c D) u) (Ici 0) := by
      intro c hc
      let g : ℝ → ℝ := fun u ↦
        Real.exp (lam * max u 0) * youngExpect N M H f (insert c D) (max u 0)
      have hg_cont : Continuous g :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).mul
          ((hIH c hc).comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _)
      have hprim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (Ici 0) :=
        (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b)
          0).continuousOn
      refine hprim.congr fun t ht ↦ ?_
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (Set.mem_Ici.mp ht)] at hu
      dsimp only [g]
      rw [max_eq_left hu.1]
    have hcontG : ContinuousOn G (Ici 0) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      refine continuousOn_const.add ?_
      have hsum_cont : ∀ s : Finset (Fin M × Fin H),
          (∀ c ∈ s, ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t,
            Real.exp (lam * u) * youngExpect N M H f (insert c D) u) (Ici 0)) →
          ContinuousOn (fun t ↦ ∑ c ∈ s, ∫ u in (0 : ℝ)..t,
            Real.exp (lam * u) * youngExpect N M H f (insert c D) u) (Ici 0) := by
        intro s
        refine Finset.induction_on s (fun _ ↦ by simpa using continuousOn_const)
          fun c s hcs ih hs ↦ ?_
        have h1 := hs c (Finset.mem_insert_self _ _)
        have h2 := ih fun c' hc' ↦ hs c' (Finset.mem_insert_of_mem hc')
        exact (h1.add h2).congr fun t _ ↦ by simp [Finset.sum_insert hcs]
      exact hsum_cont (youngCorners D) hcont_int
    refine ⟨hcontG.congr hEq, fun t ht ↦ ?_⟩
    have hderiv_int : ∀ c ∈ youngCorners D,
        HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s,
          Real.exp (lam * u) * youngExpect N M H f (insert c D) u)
          (Real.exp (lam * t) * youngExpect N M H f (insert c D) t) t := by
      intro c hc
      let g : ℝ → ℝ := fun u ↦
        Real.exp (lam * max u 0) * youngExpect N M H f (insert c D) (max u 0)
      have hg_cont : Continuous g :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).mul
          ((hIH c hc).comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _)
      have hd : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
      have hev : (fun s ↦ ∫ u in (0 : ℝ)..s,
            Real.exp (lam * u) * youngExpect N M H f (insert c D) u) =ᶠ[𝓝 t]
          fun s ↦ ∫ u in (0 : ℝ)..s, g u := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (Set.mem_Ioi.mp hs).le] at hu
        dsimp only [g]
        rw [max_eq_left hu.1]
      have hgt : g t = Real.exp (lam * t) * youngExpect N M H f (insert c D) t := by
        dsimp only [g]; rw [max_eq_left ht.le]
      rw [hgt] at hd
      exact hd.congr_of_eventuallyEq hev
    have hderiv_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
        ((-lam) * Real.exp (-lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam)).exp
    have hderiv_sum : HasDerivAt (fun s : ℝ ↦ f (youngToBox N M H D) +
        ∑ c ∈ youngCorners D,
          ∫ u in (0 : ℝ)..s, Real.exp (lam * u) * youngExpect N M H f (insert c D) u)
        (∑ c ∈ youngCorners D, Real.exp (lam * t) * youngExpect N M H f (insert c D) t) t :=
      (HasDerivAt.fun_sum fun c hc ↦ hderiv_int c hc).const_add (f (youngToBox N M H D))
    have hderivG : HasDerivAt G
        (((-lam) * Real.exp (-lam * t)) *
            (f (youngToBox N M H D) +
              ∑ c ∈ youngCorners D,
                ∫ u in (0 : ℝ)..t, Real.exp (lam * u) * youngExpect N M H f (insert c D) u) +
          Real.exp (-lam * t) *
            ∑ c ∈ youngCorners D, Real.exp (lam * t) * youngExpect N M H f (insert c D) t) t :=
      hderiv_exp.mul hderiv_sum
    have hderiv_eq :
        (((-lam) * Real.exp (-lam * t)) *
            (f (youngToBox N M H D) +
              ∑ c ∈ youngCorners D,
                ∫ u in (0 : ℝ)..t, Real.exp (lam * u) * youngExpect N M H f (insert c D) u) +
          Real.exp (-lam * t) *
            ∑ c ∈ youngCorners D, Real.exp (lam * t) * youngExpect N M H f (insert c D) t) =
        ∑ c ∈ youngCorners D, (youngExpect N M H f (insert c D) t - youngExpect N M H f D t) := by
      have hterm1 : ((-lam) * Real.exp (-lam * t)) *
          (f (youngToBox N M H D) +
            ∑ c ∈ youngCorners D,
              ∫ u in (0 : ℝ)..t, Real.exp (lam * u) * youngExpect N M H f (insert c D) u) =
          -lam * youngExpect N M H f D t := by
        rw [hEq t ht.le]; dsimp only [G]; ring
      have hterm2 : Real.exp (-lam * t) *
          ∑ c ∈ youngCorners D, Real.exp (lam * t) * youngExpect N M H f (insert c D) t =
          ∑ c ∈ youngCorners D, youngExpect N M H f (insert c D) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
          one_mul]
      rw [hterm1, hterm2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [lam]; ring
    have hev : youngExpect N M H f D =ᶠ[𝓝 t] G :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ici 0, Ici_mem_nhds ht, fun s hs ↦ hEq s hs⟩
    exact (hderivG.congr_of_eventuallyEq hev).congr_deriv hderiv_eq

private lemma jumpSemigroup_boxRate_eq_zero_of_zero_on_young {N M H : ℕ}
    (hMH : M + H = 2 * N + 1) {g : BoxConfig N → ℝ}
    (hg : ∀ D : Finset (Fin M × Fin H), IsYoungDiagram D → g (youngToBox N M H D) = 0)
    (t : ℝ) {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) :
    jumpSemigroup (boxRate N) t g (youngToBox N M H D) = 0 := by
  let q := boxRate N
  have hstep : ∀ h : BoxConfig N → ℝ,
      (∀ E : Finset (Fin M × Fin H), IsYoungDiagram E → h (youngToBox N M H E) = 0) →
      ∀ E : Finset (Fin M × Fin H), IsYoungDiagram E →
        unifStepCLM q h (youngToBox N M H E) = 0 := by
    intro h hh E hE
    rw [unifStepCLM_apply, jumpGenerator_boxRate_youngToBox hMH hE]
    have hsum : (∑ c ∈ youngCorners E,
        (h (youngToBox N M H (insert c E)) - h (youngToBox N M H E))) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rw [hh (insert c E) (isYoungDiagram_insert_of_mem_corners hE hc), hh E hE, sub_self]
    rw [hsum, hh E hE, mul_zero, add_zero]
  have hpow : ∀ n : ℕ, ∀ E : Finset (Fin M × Fin H), IsYoungDiagram E →
      (unifStepCLM q ^ n) g (youngToBox N M H E) = 0 := by
    intro n
    induction n with
    | zero => exact fun E hE ↦ hg E hE
    | succ n ih =>
        intro E hE
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hstep _ ih E hE
  change jumpSemigroup q t g (youngToBox N M H D) = 0
  rw [jumpSemigroup_eq_tsum_unif]
  simp_rw [hpow _ D hD, mul_zero, tsum_zero]

private lemma jumpSemigroup_boxRate_stepBox_eq_youngExpect {N M H : ℕ}
    (hMH : M + H = 2 * N + 1) (f : BoxConfig N → ℝ) {T : ℝ} (hT : 0 < T) :
    jumpSemigroup (boxRate N) T f (stepBox N ((M : ℤ) - (N : ℤ) - 1)) =
      youngExpect N M H f ∅ T := by
  classical
  let q := boxRate N
  let σ₀ := stepBox N ((M : ℤ) - (N : ℤ) - 1)
  have hσ₀ : σ₀ = youngToBox N M H ∅ := (youngToBox_empty hMH).symm
  have hD0 : IsYoungDiagram (∅ : Finset (Fin M × Fin H)) :=
    isYoungDiagram_empty
  let Reach : Finset (BoxConfig N) :=
    Finset.univ.filter fun σ ↦
      ∃ D : Finset (Fin M × Fin H), IsYoungDiagram D ∧ youngToBox N M H D = σ
  let F : ℝ → BoxConfig N → ℝ := fun s σ ↦
    if h : ∃ D : Finset (Fin M × Fin H), IsYoungDiagram D ∧ youngToBox N M H D = σ then
      youngExpect N M H f (Classical.choose h) s
    else 0
  have hF_young : ∀ s : ℝ, ∀ D : Finset (Fin M × Fin H), IsYoungDiagram D →
      F s (youngToBox N M H D) = youngExpect N M H f D s := by
    intro s D hD
    have hex : ∃ E : Finset (Fin M × Fin H),
        IsYoungDiagram E ∧ youngToBox N M H E = youngToBox N M H D :=
      ⟨D, hD, rfl⟩
    dsimp only [F]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [youngToBox_injective hMH hspec.1 hD hspec.2]
  have hF_zero : ∀ s : ℝ, ∀ σ ∉ Reach, F s σ = 0 := by
    intro s σ hσ
    simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    dsimp only [F]
    rw [dite_eq_right hσ]
  have hF_cont : ∀ σ ∈ Reach, ContinuousOn (fun s ↦ F s σ) (Ici 0) := by
    intro σ hσ
    simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨D, hD, rfl⟩ := hσ
    have heq : (fun s ↦ F s (youngToBox N M H D)) = youngExpect N M H f D :=
      funext fun s ↦ hF_young s D hD
    rw [heq]
    exact (youngExpect_cont_and_deriv f (M * H - D.card) D hD rfl).1
  have hF_deriv : ∀ σ ∈ Reach, ∀ s : ℝ, 0 < s →
      HasDerivAt (fun u ↦ F u σ) (jumpGenerator q (F s) σ) s := by
    intro σ hσ s hs
    simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨D, hD, rfl⟩ := hσ
    have heq : (fun u ↦ F u (youngToBox N M H D)) = youngExpect N M H f D :=
      funext fun u ↦ hF_young u D hD
    rw [heq, jumpGenerator_boxRate_youngToBox hMH hD]
    have hd := (youngExpect_cont_and_deriv f (M * H - D.card) D hD rfl).2 s hs
    refine hd.congr_deriv ?_
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hF_young s (insert c D) (isYoungDiagram_insert_of_mem_corners hD hc), hF_young s D hD]
  let ind : BoxConfig N → BoxConfig N → ℝ := fun σ τ ↦ if τ = σ then 1 else 0
  let G : ℝ → ℝ := fun s ↦ ∑ σ ∈ Reach, jumpSemigroup q (T - s) (ind σ) σ₀ * F s σ
  have hG_eq : ∀ s : ℝ, G s = jumpSemigroup q (T - s) (F s) σ₀ := by
    intro s
    have hF_dec : F s = ∑ σ ∈ Reach, F s σ • ind σ := by
      funext τ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
      by_cases hτ : τ ∈ Reach
      · rw [Finset.sum_eq_single τ (fun σ _ hne ↦ by rw [ite_eq_right (Ne.symm hne), mul_zero])
          (fun h ↦ absurd hτ h), ite_eq_left rfl, mul_one]
      · rw [hF_zero s τ hτ]
        exact (Finset.sum_eq_zero fun σ hσ ↦ by
          have hne : τ ≠ σ := fun h ↦ hτ (h ▸ hσ)
          rw [ite_eq_right hne, mul_zero]).symm
    conv_rhs => rw [hF_dec, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hsum_cont : ∀ s : Finset (BoxConfig N),
        (∀ σ ∈ s, ContinuousOn (fun u ↦ jumpSemigroup q (T - u) (ind σ) σ₀ * F u σ) (Icc 0 T)) →
        ContinuousOn (fun u ↦ ∑ σ ∈ s, jumpSemigroup q (T - u) (ind σ) σ₀ * F u σ) (Icc 0 T) := by
      intro s
      refine Finset.induction_on s (fun _ ↦ by simpa using continuousOn_const)
        fun σ s hσs ih hs ↦ ?_
      have h1 := hs σ (Finset.mem_insert_self _ _)
      have h2 := ih fun σ' hσ' ↦ hs σ' (Finset.mem_insert_of_mem hσ')
      exact (h1.add h2).congr fun u _ ↦ by simp [Finset.sum_insert hσs]
    refine hsum_cont Reach fun σ hσ ↦ ?_
    have h1 : Continuous fun s : ℝ ↦ jumpSemigroup q (T - s) (ind σ) σ₀ :=
      (continuous_jumpSemigroup_eval q (ind σ) σ₀).comp (continuous_const.sub continuous_id)
    exact h1.continuousOn.mul ((hF_cont σ hσ).mono Icc_subset_Ici_self)
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G 0 s := by
    intro s hs
    have hterm : ∀ σ ∈ Reach,
        HasDerivAt (fun u ↦ jumpSemigroup q (T - u) (ind σ) σ₀ * F u σ)
          ((-jumpSemigroup q (T - s) (jumpGenerator q (ind σ)) σ₀) * F s σ +
            jumpSemigroup q (T - s) (ind σ) σ₀ * jumpGenerator q (F s) σ) s := by
      intro σ hσ
      have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s := by
        have h := (hasDerivAt_const s T).fun_sub (hasDerivAt_id s)
        rwa [zero_sub] at h
      have h1 : HasDerivAt (fun u ↦ jumpSemigroup q (T - u) (ind σ) σ₀)
          (-jumpSemigroup q (T - s) (jumpGenerator q (ind σ)) σ₀) s := by
        have hc := (hasDerivAt_jumpSemigroup_backward q (ind σ) σ₀ (T - s)).comp s hsub
        rwa [mul_neg_one] at hc
      exact h1.mul (hF_deriv σ hσ s hs.1)
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hpart1 : (∑ σ ∈ Reach, (-jumpSemigroup q (T - s) (jumpGenerator q (ind σ)) σ₀) * F s σ) =
        -jumpSemigroup q (T - s) (jumpGenerator q (F s)) σ₀ := by
      have hF_dec : F s = ∑ σ ∈ Reach, F s σ • ind σ := by
        funext τ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
        by_cases hτ : τ ∈ Reach
        · rw [Finset.sum_eq_single τ (fun σ _ hne ↦ by rw [ite_eq_right (Ne.symm hne), mul_zero])
            (fun h ↦ absurd hτ h), ite_eq_left rfl, mul_one]
        · rw [hF_zero s τ hτ]
          exact (Finset.sum_eq_zero fun σ hσ ↦ by
            have hne : τ ≠ σ := fun h ↦ hτ (h ▸ hσ)
            rw [ite_eq_right hne, mul_zero]).symm
      have hL : jumpGenerator q (F s) = ∑ σ ∈ Reach, F s σ • jumpGenerator q (ind σ) := by
        conv_lhs => rw [hF_dec]
        rw [← jumpGeneratorCLM_apply, map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_smul, jumpGeneratorCLM_apply]
      rw [hL, map_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hpart2 : (∑ σ ∈ Reach, jumpSemigroup q (T - s) (ind σ) σ₀ * jumpGenerator q (F s) σ) =
        jumpSemigroup q (T - s) (∑ σ ∈ Reach, jumpGenerator q (F s) σ • ind σ) σ₀ := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hpart1, hpart2, neg_add_eq_zero]
    have hdiff_zero : jumpSemigroup q (T - s)
        (jumpGenerator q (F s) - ∑ σ ∈ Reach, jumpGenerator q (F s) σ • ind σ) σ₀ = 0 := by
      rw [hσ₀]
      refine jumpSemigroup_boxRate_eq_zero_of_zero_on_young hMH (fun E hE ↦ ?_) (T - s) hD0
      have hmem : youngToBox N M H E ∈ Reach := by
        simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨E, hE, rfl⟩
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
      rw [Finset.sum_eq_single (youngToBox N M H E)
        (fun σ _ hne ↦ by rw [ite_eq_right (Ne.symm hne), mul_zero])
        (fun h ↦ absurd hmem h), ite_eq_left rfl, mul_one, sub_self]
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hdiff_zero
    exact hdiff_zero
  have hconst : G T = G 0 := by
    by_contra hne
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ 0) hT hG_cont
      (fun s hs ↦ hG_deriv s hs)
    have h0 : G T - G 0 = 0 := by
      have : (G T - G 0) / (T - 0) = 0 := hsl.symm
      rw [sub_zero, div_eq_zero_iff] at this
      exact this.resolve_right hT.ne'
    exact hne (sub_eq_zero.mp h0)
  have hGT : G T = youngExpect N M H f ∅ T := by
    rw [hG_eq T, sub_self, jumpSemigroup_zero, ContinuousLinearMap.id_apply, hσ₀,
      hF_young T ∅ hD0]
  have hG0 : G 0 = jumpSemigroup q T f σ₀ := by
    rw [hG_eq 0, sub_zero]
    have hdiff : jumpSemigroup q T (F 0 - f) σ₀ = 0 := by
      rw [hσ₀]
      refine jumpSemigroup_boxRate_eq_zero_of_zero_on_young hMH (fun E hE ↦ ?_) T hD0
      simp only [Pi.sub_apply]
      rw [hF_young 0 E hE]
      have h0 : youngExpect N M H f E 0 = f (youngToBox N M H E) := by
        rw [youngExpect_renewal f hE le_rfl]
        simp
      rw [h0, sub_self]
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hdiff
    exact hdiff
  rw [← hG0, ← hconst, hGT]

/-! ### 4. Quantitative Step-Initial Height Concentration Bounds -/

private lemma measurable_finGridLPP_pos {q n : ℕ} (hq1 : 1 ≤ q) (hn1 : 1 ≤ n) :
    Measurable (finGridLPP q n) := by
  have hfun : finGridLPP q n =
      fun w ↦ youngLPP (∅ : Finset (Fin q × Fin n)) w (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
    funext fun w ↦ (youngLPP_empty_eq_finGridLPP hq1 le_rfl hn1 le_rfl w).symm
  rw [hfun]
  exact measurable_youngLPP ∅ (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩)

/-- **Step-initial lower height tail bound**: for every $\delta \in (0, 1)$, there exists $C > 0$
such that for every box size $N \ge R + 4T + 2$, every step location $k \in [-N - 1, N]$, and
every site $x \in [-R, R]$, the finite-box TASEP height at time $T > 0$ satisfies
$$\mathbb{P}_{\mathrm{step}(k)}\bigl(h_T(x) < \Psi_T(x - k) - \delta T\bigr) \le \frac{C}{T}.$$ -/
theorem jumpSemigroup_boxRate_stepBox_height_lt_le {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N R : ℕ} {T : ℝ}, 0 < T →
      (R : ℝ) + 4 * T + 2 ≤ (N : ℝ) →
      ∀ {k x : ℤ}, -(N : ℤ) - 1 ≤ k → k ≤ (N : ℤ) →
      -(R : ℤ) ≤ x → x ≤ (R : ℤ) →
      jumpSemigroup (boxRate N) T
        (fun σ ↦ if ((boxHeight N σ x : ℤ) : ℝ) <
            burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) - δ * T then (1 : ℝ) else 0)
        (stepBox N k) ≤ C / T := by
  set η : ℝ := 4 * δ / (1 + 4 * δ)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨C₁, hC₁, hlow⟩ := expLPP_lower_tail_pi hη0 hη1
  refine ⟨C₁, hC₁, fun {N R T} hT hN {k x} hkL hkR hxL hxR ↦ ?_⟩
  have hRN : (R : ℝ) ≤ (N : ℝ) := by linarith
  have hxL' : -(N : ℤ) - 1 ≤ x := by
    have : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast hRN
    omega
  have hxR' : x ≤ (N : ℤ) := by
    have : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast hRN
    omega
  set w : ℝ := (x : ℝ) - (k : ℝ)
  set Δ : ℝ := δ * T
  have hΔ : 0 < Δ := by positivity
  by_cases hk_emp : k = -(N : ℤ) - 1
  · rw [hk_emp, jumpSemigroup_boxRate_stepBox_empty,
      boxHeight_stepBox N le_rfl (by omega) hxL' hxR']
    have hxk : 0 ≤ x - (-(N : ℤ) - 1) := by omega
    rw [min_eq_right hxk, Int.cast_zero]
    have hw_ge : T ≤ w := by
      have : -(R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxL
      dsimp only [w]; rw [hk_emp]; push_cast; linarith
    rw [burgersHopfLaxKernel_of_ge hT hw_ge, zero_sub, ite_eq_right (by linarith)]
    positivity
  by_cases hk_full : k = (N : ℤ)
  · rw [hk_full, jumpSemigroup_boxRate_stepBox_full,
      boxHeight_stepBox N (by omega) le_rfl hxL' hxR']
    have hxk : x - (N : ℤ) ≤ 0 := by omega
    rw [min_eq_left hxk]
    have hw_le : w ≤ -T := by
      have : (x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hxR
      dsimp only [w]; rw [hk_full]; push_cast; linarith
    rw [burgersHopfLaxKernel_of_le_neg hT hw_le]
    have hnot : ¬ (((x - (N : ℤ) : ℤ) : ℝ) < w - Δ) := by
      dsimp only [w]; rw [hk_full]; push_cast; linarith
    rw [ite_eq_right hnot]
    positivity
  set M : ℕ := (k + (N : ℤ) + 1).toNat
  set H : ℕ := ((N : ℤ) - k).toNat
  have hMH : M + H = 2 * N + 1 := by omega
  have hk_eq : (M : ℤ) - (N : ℤ) - 1 = k := by omega
  have hstep_eq : stepBox N k = stepBox N ((M : ℤ) - (N : ℤ) - 1) := by rw [hk_eq]
  rw [hstep_eq, jumpSemigroup_boxRate_stepBox_eq_youngExpect hMH _ hT]
  dsimp only [youngExpect]
  set μ := Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E : Set (Fin M × Fin H → ℝ) :=
    {ω | ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) <
      burgersHopfLaxKernel T w - Δ}
  have hE_m : MeasurableSet E :=
    measurableSet_lt
      (measurable_youngGrowth_indicator
        (fun σ : BoxConfig N ↦ ((boxHeight N σ x : ℤ) : ℝ)) ∅ T)
      measurable_const
  have hint_eq : (∫ ω, (if ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) <
        burgersHopfLaxKernel T w - Δ then (1 : ℝ) else 0) ∂μ) = μ.real E := by
    have hfun : (fun ω ↦ if ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) <
        burgersHopfLaxKernel T w - Δ then (1 : ℝ) else 0) = E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]; exact ite_eq_left h
      · rw [Set.indicator_of_notMem h]; exact ite_eq_right h
    rw [hfun, integral_indicator_const _ hE_m, smul_eq_mul, mul_one]
  rw [hint_eq]
  have hpsi_nonpos : burgersHopfLaxKernel T w ≤ 0 := burgersHopfLaxKernel_le_zero T w
  have hpsi_le_w : burgersHopfLaxKernel T w ≤ w := burgersHopfLaxKernel_le_self T w
  set q : ℕ := ⌊-burgersHopfLaxKernel T w + Δ⌋₊ + 1
  have hq1 : 1 ≤ q := Nat.succ_pos _
  have hq_gt : -burgersHopfLaxKernel T w + Δ < (q : ℝ) := by
    dsimp only [q]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn_pos_z : 1 ≤ (q : ℤ) + x - k := by
    have : (k : ℝ) - (x : ℝ) < (q : ℝ) := by linarith
    have : (k - x : ℤ) < (q : ℤ) := by
      exact_mod_cast (by push_cast; linarith : ((k - x : ℤ) : ℝ) < (q : ℝ))
    omega
  set n : ℕ := ((q : ℤ) + x - k).toNat
  have hn1 : 1 ≤ n := by omega
  have hn_eq : (n : ℤ) = (q : ℤ) + x - k := by omega
  have hD0 : IsYoungDiagram (∅ : Finset (Fin M × Fin H)) :=
    isYoungDiagram_empty
  have hE_q : ∀ᵐ ω ∂μ, ω ∈ E →
      IsYoungDiagram (youngGrowth ∅ ω T) ∧
      (q : ℤ) ≤ -boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x := by
    filter_upwards [ae_pos_and_ne_pi_expMeasure (ι := Fin M × Fin H)] with ω ⟨hpos, _⟩ hmem
    refine ⟨isYoungDiagram_youngGrowth hD0 (fun c ↦ (hpos c).le) T, ?_⟩
    have hnonpos : boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x ≤ 0 :=
      boxHeight_nonpos N _ x
    set m_h : ℕ := (-boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x).toNat
    have hm_h : (m_h : ℤ) = -boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x := by omega
    have hlt : -burgersHopfLaxKernel T w + Δ < (m_h : ℝ) := by
      have : ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) <
          burgersHopfLaxKernel T w - Δ := hmem
      have hcast : (m_h : ℝ) =
          -((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) := by
        exact_mod_cast hm_h
      linarith
    have hfl : ⌊-burgersHopfLaxKernel T w + Δ⌋₊ < m_h :=
      (Nat.floor_lt (by linarith)).mpr hlt
    omega
  by_cases hbox : q ≤ M ∧ n ≤ H
  · obtain ⟨hqM, hnH⟩ := hbox
    obtain ⟨a, b, ha0, hb0, hab, ha2, hb2⟩ := hopfLaxKernel_split_params hT w
    have hq_ge : a ^ 2 + Δ ≤ (q : ℝ) := by linarith
    have hn_ge : b ^ 2 + Δ ≤ (n : ℝ) := by
      have hnr : (n : ℝ) = (q : ℝ) + w := by
        have := congrArg (Int.cast (R := ℝ)) hn_eq
        push_cast at this; linarith
      linarith
    have hprod_ge : (a * b + Δ) ^ 2 ≤ (q : ℝ) * (n : ℝ) := by
      have h1 : (a ^ 2 + Δ) * (b ^ 2 + Δ) ≤ (q : ℝ) * (n : ℝ) :=
        mul_le_mul hq_ge hn_ge (by positivity) (by positivity)
      have h2 : (a * b + Δ) ^ 2 ≤ (a ^ 2 + Δ) * (b ^ 2 + Δ) := by
        nlinarith [sq_nonneg (a - b), hΔ]
      exact h2.trans h1
    have hsqrt_prod : a * b + Δ ≤ Real.sqrt q * Real.sqrt n := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hprod_ge
    set L : ℝ := Real.sqrt q + Real.sqrt n
    have hL2_ge : T + 4 * Δ ≤ L ^ 2 := by
      have hsq : L ^ 2 = (q : ℝ) + (n : ℝ) + 2 * (Real.sqrt q * Real.sqrt n) := by
        dsimp only [L]
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      have hT_eq : (a + b) ^ 2 = T := by rw [hab, Real.sq_sqrt hT.le]
      have hT_exp : a ^ 2 + b ^ 2 + 2 * (a * b) = T := by linarith [add_sq a b]
      linarith
    have hT_le : T ≤ (1 - η) * L ^ 2 := by
      have h1m : 1 - η = 1 / (1 + 4 * δ) := by
        dsimp only [η]; field_simp [show (1 : ℝ) + 4 * δ ≠ 0 by positivity]; ring
      rw [h1m, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      dsimp only [Δ] at hL2_ge
      linarith
    let proj : (Fin M × Fin H → ℝ) → (Fin q × Fin n → ℝ) :=
      fun ω p ↦ ω (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
    let S : Set (Fin q × Fin n → ℝ) := {u | finGridLPP q n u ≤ (1 - η) * L ^ 2}
    have hS_m : MeasurableSet S :=
      measurableSet_le (measurable_finGridLPP_pos hq1 hn1) measurable_const
    have hae_sub : E ≤ᵐ[μ] proj ⁻¹' S := by
      filter_upwards [hE_q] with ω hω hmem
      obtain ⟨hD, hqle⟩ := hω hmem
      have hmemD := (le_neg_boxHeight_youngToBox_iff hMH hD hq1 hqM hn1 hnH
        (by rw [hk_eq]; exact hn_eq)).mp hqle
      rw [mem_youngGrowth_iff] at hmemD
      rw [youngLPP_empty_eq_finGridLPP hq1 hqM hn1 hnH] at hmemD
      exact hmemD.trans hT_le
    have hmp := measurePreserving_restrictFinGrid hqM hnH
    have hmeas : μ E ≤ ENNReal.ofReal (C₁ / T) := calc
      μ E ≤ μ (proj ⁻¹' S) := measure_mono_ae hae_sub
      _ = (Measure.pi fun _ : Fin q × Fin n ↦ expMeasure 1) S :=
          hmp.measure_preimage hS_m.nullMeasurableSet
      _ ≤ ENNReal.ofReal (C₁ / L ^ 2) := hlow hq1 hn1
      _ ≤ ENNReal.ofReal (C₁ / T) := ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hC₁.le hT (by linarith))
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · have hae_zero : μ E = 0 := by
      refine measure_mono_null_ae ?_ (measure_empty (μ := μ))
      filter_upwards [hE_q] with ω hω hmem
      obtain ⟨hD, hqle⟩ := hω hmem
      obtain ⟨hleM, hleN⟩ := neg_boxHeight_youngToBox_le hMH hD hxL' hxR'
      exfalso
      apply hbox
      exact ⟨by omega, by omega⟩
    rw [Measure.real, hae_zero, ENNReal.toReal_zero]
    positivity

private lemma stepBox_height_gt_interior {δ T : ℝ} (hδ0 : 0 < δ) (hT : 0 < T)
    (hΔ2 : 2 < δ * T) {N R M H : ℕ} (hN : (R : ℝ) + 4 * T + 2 ≤ (N : ℝ))
    (hMH : M + H = 2 * N + 1) {k x : ℤ}
    (hk_eq : (M : ℤ) - (N : ℤ) - 1 = k) (hxL : -(R : ℤ) ≤ x) (hxR : x ≤ (R : ℤ))
    (htriv : burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) + δ * T < min ((x : ℝ) - (k : ℝ)) 0) :
    (Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1).real
        {ω | burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) + δ * T <
          ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)} ≤
      (8 / δ ^ 2) / T := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set μ := Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1
  set w : ℝ := (x : ℝ) - (k : ℝ)
  set Δ : ℝ := δ * T
  have hΔ : 0 < Δ := by linarith
  have hlt0 : burgersHopfLaxKernel T w + Δ < 0 := htriv.trans_le (min_le_right _ _)
  have hltw : burgersHopfLaxKernel T w + Δ < w := htriv.trans_le (min_le_left _ _)
  have hw_lt : w < T := by
    by_contra hge
    have := burgersHopfLaxKernel_of_ge hT (not_lt.mp hge)
    linarith
  have hw_gt : -T < w := by
    by_contra hle
    have := burgersHopfLaxKernel_of_le_neg hT (not_lt.mp hle)
    linarith
  have hpsi_eq : burgersHopfLaxKernel T w = -(T - w) ^ 2 / (4 * T) :=
    burgersHopfLaxKernel_of_mem_Icc hT ⟨hw_gt.le, hw_lt.le⟩
  set q : ℕ := ⌈-burgersHopfLaxKernel T w - Δ⌉₊
  have hq1 : 1 ≤ q := Nat.ceil_pos.mpr (by linarith)
  have hq_ge : -burgersHopfLaxKernel T w - Δ ≤ (q : ℝ) := Nat.le_ceil _
  have hq_lt : (q : ℝ) < -burgersHopfLaxKernel T w - Δ + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hq_lt_half : (q : ℝ) < -burgersHopfLaxKernel T w - Δ / 2 := by linarith
  have hn_pos_z : 1 ≤ (q : ℤ) + x - k := by
    have : (0 : ℤ) < (q : ℤ) + x - k := by
      exact_mod_cast (by push_cast; linarith : ((0 : ℤ) : ℝ) < (((q : ℤ) + x - k : ℤ) : ℝ))
    omega
  set n : ℕ := ((q : ℤ) + x - k).toNat
  have hn1 : 1 ≤ n := by omega
  have hn_eq : (n : ℤ) = (q : ℤ) + x - k := by omega
  have hn_real : (n : ℝ) = (q : ℝ) + w := by
    have := congrArg (Int.cast (R := ℝ)) hn_eq
    push_cast at this; linarith
  have hq_lt_T : (q : ℝ) < T := by
    have h1 : (T - w) ^ 2 < 4 * T ^ 2 := by nlinarith
    have h2 : -burgersHopfLaxKernel T w < T := by
      rw [hpsi_eq, neg_div, neg_neg, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hn_lt_T : (n : ℝ) < T := by
    have h1 : (T + w) ^ 2 < 4 * T ^ 2 := by nlinarith
    have h2 : -burgersHopfLaxKernel T w + w = (T + w) ^ 2 / (4 * T) := by
      rw [hpsi_eq]; field_simp [hT.ne']; ring
    have h3 : -burgersHopfLaxKernel T w + w < T := by
      rw [h2, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hqM : q ≤ M := by
    have hxR_r : -(R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxL
    have hM_r : (q : ℝ) < (k : ℝ) + (N : ℝ) + 1 := by linarith
    have : (q : ℤ) < k + (N : ℤ) + 1 := by
      exact_mod_cast (by push_cast; linarith : ((q : ℤ) : ℝ) < ((k + (N : ℤ) + 1 : ℤ) : ℝ))
    omega
  have hnH : n ≤ H := by
    have hxR_r : (x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hxR
    have hH_r : (n : ℝ) < (N : ℝ) - (k : ℝ) := by linarith
    have : (n : ℤ) < (N : ℤ) - k := by
      exact_mod_cast (by push_cast; linarith : ((n : ℤ) : ℝ) < (((N : ℤ) - k : ℤ) : ℝ))
    omega
  set sT := Real.sqrt T
  have hsT : 0 < sT := Real.sqrt_pos.mpr hT
  have hsT2 : sT ^ 2 = T := Real.sq_sqrt hT.le
  set a : ℝ := (T - w) / (2 * sT)
  set b : ℝ := (T + w) / (2 * sT)
  have ha0 : 0 < a := div_pos (by linarith) (by positivity)
  have hb0 : 0 < b := div_pos (by linarith) (by positivity)
  have ha2 : a ^ 2 = -burgersHopfLaxKernel T w := by
    rw [hpsi_eq]; dsimp only [a]; rw [div_pow, mul_pow, hsT2]; ring
  have hb2 : b ^ 2 = -burgersHopfLaxKernel T w + w := by
    rw [hpsi_eq]; dsimp only [b]; rw [div_pow, mul_pow, hsT2]; field_simp [hT.ne']; ring
  have hab : a + b = sT := by
    dsimp only [a, b]; field_simp [hsT.ne']; nlinarith [hsT2]
  have hsq_le : Real.sqrt q ≤ a := (Real.sqrt_le_left ha0.le).mpr (by linarith)
  have hsn_le : Real.sqrt n ≤ b := (Real.sqrt_le_left hb0.le).mpr (by linarith)
  set L : ℝ := Real.sqrt q + Real.sqrt n
  have hL2_lt : L ^ 2 < T - Δ := by
    have hsq : L ^ 2 = (q : ℝ) + (n : ℝ) + 2 * (Real.sqrt q * Real.sqrt n) := by
      dsimp only [L]
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have hprod : Real.sqrt q * Real.sqrt n ≤ a * b :=
      mul_le_mul hsq_le hsn_le (Real.sqrt_nonneg _) ha0.le
    have hT_eq : (a + b) ^ 2 = T := by rw [hab, Real.sq_sqrt hT.le]
    have hT_exp : a ^ 2 + b ^ 2 + 2 * (a * b) = T := by linarith [add_sq a b]
    linarith
  set s : ℝ := T - L ^ 2
  have hs_gt : Δ < s := by dsimp only [s]; linarith
  have hs0 : 0 < s := hΔ.trans hs_gt
  let proj : (Fin M × Fin H → ℝ) → (Fin q × Fin n → ℝ) :=
    fun ω p ↦ ω (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let S : Set (Fin q × Fin n → ℝ) := {u | L ^ 2 + s ≤ finGridLPP q n u}
  have hS_m : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_finGridLPP_pos hq1 hn1)
  have hae_sub :
      {ω : Fin M × Fin H → ℝ | burgersHopfLaxKernel T w + Δ <
        ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)} ≤ᵐ[μ] proj ⁻¹' S := by
    filter_upwards [ae_pos_and_ne_pi_expMeasure (ι := Fin M × Fin H)] with ω ⟨hpos, _⟩ hmem
    have hD := isYoungDiagram_youngGrowth isYoungDiagram_empty (fun c ↦ (hpos c).le) T
    have hnot_le : ¬ (q : ℤ) ≤ -boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x := by
      intro hle
      have hler : (q : ℝ) ≤
          -((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) := by
        exact_mod_cast hle
      have : burgersHopfLaxKernel T w + Δ <
          ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) := hmem
      linarith
    have hnot_mem : (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩) ∉ youngGrowth ∅ ω T :=
      mt (le_neg_boxHeight_youngToBox_iff hMH hD hq1 hqM hn1 hnH
        (by rw [hk_eq]; exact hn_eq)).mpr hnot_le
    rw [mem_youngGrowth_iff, not_le] at hnot_mem
    rw [youngLPP_empty_eq_finGridLPP hq1 hqM hn1 hnH] at hnot_mem
    change L ^ 2 + s ≤ finGridLPP q n (proj ω)
    dsimp only [s, proj]
    linarith
  have hmp := measurePreserving_restrictFinGrid hqM hnH
  have hbound_r : 8 * L ^ 2 / s ^ 2 ≤ (8 / δ ^ 2) / T := by
    have hL2_le : L ^ 2 ≤ T := by linarith
    have hs2_ge : Δ ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs_gt.le
    have h1 : 8 * L ^ 2 / s ^ 2 ≤ 8 * T / s ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
    have h2 : 8 * T / s ^ 2 ≤ 8 * T / Δ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hΔ) hs2_ge
    have h3 : 8 * T / Δ ^ 2 = (8 / δ ^ 2) / T := by
      dsimp only [Δ]; field_simp [hδ0.ne', hT.ne']
    linarith
  have htail := expLPP_upper_tail_pi hq1 hn1 hs0
  have hmeas :
      μ {ω | burgersHopfLaxKernel T w + Δ <
          ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)} ≤
        ENNReal.ofReal ((8 / δ ^ 2) / T) := calc
    μ {ω | burgersHopfLaxKernel T w + Δ <
        ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)}
        ≤ μ (proj ⁻¹' S) := measure_mono_ae hae_sub
    _ = (Measure.pi fun _ : Fin q × Fin n ↦ expMeasure 1) S :=
        hmp.measure_preimage hS_m.nullMeasurableSet
    _ ≤ ENNReal.ofReal (8 * L ^ 2 / s ^ 2) := htail
    _ ≤ ENNReal.ofReal ((8 / δ ^ 2) / T) := ENNReal.ofReal_le_ofReal hbound_r
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Step-initial upper height tail bound**: for every $\delta \in (0, 1)$, there exists $C > 0$
such that for every box size $N \ge R + 4T + 2$, every step location $k \in [-N - 1, N]$, and
every site $x \in [-R, R]$, the finite-box TASEP height at time $T > 0$ satisfies
$$\mathbb{P}_{\mathrm{step}(k)}\bigl(h_T(x) > \Psi_T(x - k) + \delta T\bigr) \le \frac{C}{T}.$$ -/
theorem jumpSemigroup_boxRate_stepBox_height_gt_le {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N R : ℕ} {T : ℝ}, 0 < T →
      (R : ℝ) + 4 * T + 2 ≤ (N : ℝ) →
      ∀ {k x : ℤ}, -(N : ℤ) - 1 ≤ k → k ≤ (N : ℤ) →
      -(R : ℤ) ≤ x → x ≤ (R : ℤ) →
      jumpSemigroup (boxRate N) T
        (fun σ ↦ if burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) + δ * T <
            ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (stepBox N k) ≤ C / T := by
  set C : ℝ := max (2 / δ) (8 / δ ^ 2)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun {N R T} hT hN {k x} hkL hkR hxL hxR ↦ ?_⟩
  by_cases hT_small : T ≤ 2 / δ
  · have hle1 : jumpSemigroup (boxRate N) T
        (fun σ ↦ if burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) + δ * T <
            ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0) (stepBox N k) ≤ 1 := by
      have hm := jumpSemigroup_mono (hasNonnegOffDiag_boxRate N) hT.le
        (f := fun σ ↦ if burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) + δ * T <
            ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (g := fun _ ↦ (1 : ℝ)) (fun σ ↦ by split_ifs <;> norm_num) (stepBox N k)
      simpa [jumpSemigroup_const] using hm
    have h1 : (1 : ℝ) ≤ (2 / δ) / T := (le_div_iff₀ hT).mpr (by linarith)
    exact hle1.trans (h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hT.le))
  push Not at hT_small
  have hRN : (R : ℝ) ≤ (N : ℝ) := by linarith
  have hxL' : -(N : ℤ) - 1 ≤ x := by
    have : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast hRN
    omega
  have hxR' : x ≤ (N : ℤ) := by
    have : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast hRN
    omega
  set w : ℝ := (x : ℝ) - (k : ℝ)
  set Δ : ℝ := δ * T
  have hΔ2 : 2 < Δ := by
    have h1 : 2 < δ * T := (div_lt_iff₀ hδ0).mp hT_small |> fun h ↦ by linarith
    exact h1
  have hΔ : 0 < Δ := by linarith
  by_cases hk_emp : k = -(N : ℤ) - 1
  · rw [hk_emp, jumpSemigroup_boxRate_stepBox_empty,
      boxHeight_stepBox N le_rfl (by omega) hxL' hxR']
    have hxk : 0 ≤ x - (-(N : ℤ) - 1) := by omega
    rw [min_eq_right hxk, Int.cast_zero]
    have hw_ge : T ≤ w := by
      have : -(R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxL
      dsimp only [w]; rw [hk_emp]; push_cast; linarith
    rw [burgersHopfLaxKernel_of_ge hT hw_ge, zero_add, ite_eq_right (by linarith)]
    positivity
  by_cases hk_full : k = (N : ℤ)
  · rw [hk_full, jumpSemigroup_boxRate_stepBox_full,
      boxHeight_stepBox N (by omega) le_rfl hxL' hxR']
    have hxk : x - (N : ℤ) ≤ 0 := by omega
    rw [min_eq_left hxk]
    have hw_le : w ≤ -T := by
      have : (x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hxR
      dsimp only [w]; rw [hk_full]; push_cast; linarith
    rw [burgersHopfLaxKernel_of_le_neg hT hw_le]
    have hnot : ¬ (w + Δ < ((x - (N : ℤ) : ℤ) : ℝ)) := by
      dsimp only [w]; rw [hk_full]; push_cast; linarith
    rw [ite_eq_right hnot]
    positivity
  set M : ℕ := (k + (N : ℤ) + 1).toNat
  set H : ℕ := ((N : ℤ) - k).toNat
  have hMH : M + H = 2 * N + 1 := by omega
  have hk_eq : (M : ℤ) - (N : ℤ) - 1 = k := by omega
  have hstep_eq : stepBox N k = stepBox N ((M : ℤ) - (N : ℤ) - 1) := by rw [hk_eq]
  rw [hstep_eq, jumpSemigroup_boxRate_stepBox_eq_youngExpect hMH _ hT]
  dsimp only [youngExpect]
  set μ := Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E : Set (Fin M × Fin H → ℝ) :=
    {ω | burgersHopfLaxKernel T w + Δ <
      ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)}
  have hE_m : MeasurableSet E :=
    measurableSet_lt measurable_const
      (measurable_youngGrowth_indicator
        (fun σ : BoxConfig N ↦ ((boxHeight N σ x : ℤ) : ℝ)) ∅ T)
  have hint_eq : (∫ ω, (if burgersHopfLaxKernel T w + Δ <
        ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)
        then (1 : ℝ) else 0) ∂μ) = μ.real E := by
    have hfun : (fun ω ↦ if burgersHopfLaxKernel T w + Δ <
        ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ)
        then (1 : ℝ) else 0) = E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]; exact ite_eq_left h
      · rw [Set.indicator_of_notMem h]; exact ite_eq_right h
    rw [hfun, integral_indicator_const _ hE_m, smul_eq_mul, mul_one]
  rw [hint_eq]
  by_cases htriv : min w 0 ≤ burgersHopfLaxKernel T w + Δ
  · have hae_zero : μ E = 0 := by
      refine measure_mono_null_ae ?_ (measure_empty (μ := μ))
      filter_upwards [ae_pos_and_ne_pi_expMeasure (ι := Fin M × Fin H)] with ω ⟨hpos, _⟩ hmem
      have hD := isYoungDiagram_youngGrowth isYoungDiagram_empty (fun c ↦ (hpos c).le) T
      have hle := boxHeight_youngToBox_le_min hMH hD hxL' hxR'
      rw [hk_eq] at hle
      have hler : ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) ≤ min w 0 := by
        have h1 : ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) ≤ w := by
          have := le_trans hle (min_le_left _ _)
          have : ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) ≤
              ((x - k : ℤ) : ℝ) := by
            exact_mod_cast this
          push_cast at this; linarith
        have h2 : ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) ≤ 0 := by
          exact_mod_cast le_trans hle (min_le_right _ _)
        exact le_min h1 h2
      have : burgersHopfLaxKernel T w + Δ <
          ((boxHeight N (youngToBox N M H (youngGrowth ∅ ω T)) x : ℤ) : ℝ) := hmem
      linarith
    rw [Measure.real, hae_zero, ENNReal.toReal_zero]
    positivity
  push Not at htriv
  exact (stepBox_height_gt_interior hδ0 hT hΔ2 hN hMH hk_eq hxL hxR htriv).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hT.le)

end StepDuality

end ProbabilityTheory
