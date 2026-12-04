module

public import PaperLib.Probability.EmpiricalProcess.Bousquet
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import PaperLib.Probability.Concentration.Khintchine
import TauCeti.Analysis.Convex.Continuous

/-!
# Convex Contraction, Vector Rademacher Contraction, and Linear Bousquet Inequality

Reusable empirical process inequalities complementing `Symmetrization`, `ExpPowerOrlicz`, and
`Bousquet`:
1. Convex monotone Ledoux--Talagrand contraction (Theorem 4.12) in `Finset.sup'` and `sSup` forms,
   with scalar-Lipschitz and `F = id` two-sided weighted specializations.
2. Maurer's `√2` / `2 √2` Euclidean vector contraction on `Fin k → ℝ` via Khintchine's `L^1`
   bound, and Chi's `(3^k + 3^{k-1} - 2^k)` $\ell_\infty$ vector contraction (`sup'` and `sSup`).
3. Linear-form Bousquet inequality (Sen 2018) on countable and separable continuous index spaces.
4. Non-vacuity witnesses under standard Lean axioms.
-/

open Filter MeasureTheory Real Set
open scoped BigOperators Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

public section
noncomputable section

/-! ### 1. Convex Monotone Ledoux--Talagrand Contraction -/

section ConvexContraction

private lemma convexOn_comp_max_zero {F : ℝ → ℝ} (hF_conv : ConvexOn ℝ (Set.Ici 0) F)
    (hF_mono : MonotoneOn F (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ F (max z 0)) ∧ Monotone (fun z : ℝ ↦ F (max z 0)) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x y hxy ↦
    hF_mono (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)⟩
  simp only [smul_eq_mul]
  exact (hF_mono (le_max_right _ 0) (add_nonneg (mul_nonneg ha (le_max_right x 0))
    (mul_nonneg hb (le_max_right y 0))) (max_le (add_le_add (mul_le_mul_of_nonneg_left
      (le_max_left x 0) ha) (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)) (add_nonneg
        (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0))))).trans
    (hF_conv.2 (le_max_right x 0) (le_max_right y 0) ha hb hab)

private lemma bddAbove_abs_sum_rademacher {κ α : Type*} [Fintype κ] {T : Set (κ → α)}
    (g : κ → α → ℝ) (C : κ → ℝ) (hg : ∀ t ∈ T, ∀ i, |g i (t i)| ≤ C i) (ε : κ → ℤˣ) :
    BddAbove ((fun t : κ → α ↦ |∑ i, ((ε i : ℤ) : ℝ) * g i (t i)|) '' T) := by
  refine ⟨∑ i : κ, C i, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have heps : |((ε i : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  rw [abs_mul, heps, one_mul]; exact hg t ht i

/-- **Convex monotone Ledoux--Talagrand contraction** (Ledoux--Talagrand Theorem 4.12) in
`Finset.sup'` form with coordinatewise Lipschitz weights `M i ≥ 0`. -/
theorem expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F : ℝ → ℝ} (hF_conv : ConvexOn ℝ (Set.Ici 0) F)
    (hF_mono : MonotoneOn F (Set.Ici 0)) {T : Finset (κ → ℝ)} (hT : T.Nonempty)
    (M : κ → ℝ) (hM : ∀ i, 0 ≤ M i) (φ : κ → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ M i * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) ≤
      𝔼 ε : κ → ℤˣ, F (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) := by
  classical
  let Ψ : ℝ → ℝ := fun z ↦ F (max z 0)
  obtain ⟨hΨ_conv, hΨ_mono⟩ := convexOn_comp_max_zero hF_conv hF_mono
  let ψ (i : κ) (u : ℝ) : ℝ := if M i = 0 then 0 else φ i (u / M i)
  have hψ_lip (i : κ) (a b : ℝ) : |ψ i a - ψ i b| ≤ |a - b| := by
    by_cases hMi : M i = 0
    · simp [ψ, hMi]
    · have hpos : 0 < M i := lt_of_le_of_ne (hM i) (Ne.symm hMi); simp only [ψ, hMi, ↓reduceIte]
      exact (hφ i (a / M i) (b / M i)).trans_eq
        (by rw [← sub_div, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne'])
  have hψ0 (i : κ) : ψ i 0 = 0 := by by_cases hMi : M i = 0 <;> simp [ψ, hMi, hφ0 i]
  have hψ_eval (i : κ) (a : ℝ) : ψ i (M i * a) = φ i a := by
    by_cases hMi : M i = 0
    · have h0 := hφ i a 0; rw [hφ0 i, sub_zero, hMi, zero_mul] at h0
      simp [ψ, hMi, abs_nonpos_iff.mp h0]
    · simp [ψ, hMi, mul_div_cancel_left₀ _ hMi]
  let T₀ : Finset (κ → ℝ) := insert 0 (T.image fun t i ↦ M i * t i)
  have hT₀ : T₀.Nonempty := Finset.insert_nonempty 0 _
  let U (ε : κ → ℤˣ) : ℝ := T₀.sup' hT₀ fun s ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ i (s i)
  have hU_nn (ε : κ → ℤˣ) : 0 ≤ U ε :=
    (show (∑ i : κ, ((ε i : ℤ) : ℝ) * ψ i ((0 : κ → ℝ) i)) = 0 by simp [hψ0]).symm.trans_le
      (Finset.le_sup' (fun s : κ → ℝ ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ i (s i))
        (Finset.mem_insert_self (0 : κ → ℝ) _))
  have hlhs : (𝔼 ε : κ → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT fun t ↦
      |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) ≤ 𝔼 ε : κ → ℤˣ, Ψ (U ε) := by
    have hpt (ε : κ → ℤˣ) :
        F ((1 / 2 : ℝ) * T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) ≤
          (1 / 2 : ℝ) * Ψ (U ε) + (1 / 2 : ℝ) * Ψ (U (-ε)) := by
      have hsup_nn : 0 ≤ T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)| :=
        (abs_nonneg _).trans
          (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) hT.choose_spec)
      have hsup_le : T.sup' hT (fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) ≤ U ε + U (-ε) :=
        Finset.sup'_le hT _ fun t ht ↦ by
          have hs : (fun i ↦ M i * t i) ∈ T₀ :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
          refine abs_le'.mpr ⟨?_, ?_⟩
          · refine (Finset.sum_congr rfl fun i _ ↦
                congrArg (((ε i : ℤ) : ℝ) * ·) (hψ_eval i (t i)).symm).trans_le
              (le_add_of_le_of_nonneg
                (Finset.le_sup' (fun s ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ i (s i)) hs) (hU_nn (-ε)))
          · refine (show -(∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)) = ∑ i,
                (((-ε) i : ℤ) : ℝ) * ψ i (M i * t i) by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [hψ_eval]).trans_le
              (le_add_of_nonneg_of_le (hU_nn ε)
                (Finset.le_sup' (fun s ↦ ∑ i, (((-ε) i : ℤ) : ℝ) * ψ i (s i)) hs))
      have hconv := hF_conv.2 (hU_nn ε) (hU_nn (-ε)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, show F (U ε) = Ψ (U ε) from by simp [Ψ, max_eq_left (hU_nn ε)],
        show F (U (-ε)) = Ψ (U (-ε)) from by simp [Ψ, max_eq_left (hU_nn (-ε))]] at hconv
      exact (hF_mono (mul_nonneg (by norm_num) hsup_nn) (add_nonneg (mul_nonneg (by norm_num)
        (hU_nn ε)) (mul_nonneg (by norm_num) (hU_nn (-ε)))) (by linarith)).trans hconv
    refine (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans_eq ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, show
        (𝔼 ε : κ → ℤˣ, Ψ (U (-ε))) = 𝔼 ε : κ → ℤˣ, Ψ (U ε) from
      Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl]; ring
  have hcontr := expect_convex_sup'_sum_rademacher_lipschitz_le hΨ_conv hΨ_mono hT₀ ψ hψ_lip hψ0
  have hrhs : (𝔼 ε : κ → ℤˣ, Ψ (T₀.sup' hT₀ fun s ↦ ∑ i, ((ε i : ℤ) : ℝ) * s i)) ≤
      𝔼 ε : κ → ℤˣ, F (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) := by
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    have hr_nn : 0 ≤ T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)| :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) hT.choose_spec)
    refine hF_mono (le_max_right _ 0) hr_nn (max_le (Finset.sup'_le hT₀ _ fun s hs ↦ ?_) hr_nn)
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · simpa using hr_nn
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
      exact (le_abs_self _).trans
        (Finset.le_sup' (fun w : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * w i)|) ht)
  exact hlhs.trans (hcontr.trans hrhs)

/-- Scalar-Lipschitz specialization of
`expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le`. -/
theorem expect_convexOn_half_sup'_abs_sum_rademacher_scalar_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F : ℝ → ℝ} (hF_conv : ConvexOn ℝ (Set.Ici 0) F)
    (hF_mono : MonotoneOn F (Set.Ici 0)) {T : Finset (κ → ℝ)} (hT : T.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (φ : κ → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) ≤
      𝔼 ε : κ → ℤˣ, F (L * T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) := by
  refine (expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le hF_conv hF_mono hT
    (fun _ ↦ L) (fun _ ↦ hL) φ hφ hφ0).trans_eq (Finset.expect_congr rfl fun ε _ ↦ congrArg F ?_)
  rw [Finset.mul₀_sup' hL _ T hT]
  exact Finset.sup'_congr hT rfl fun t _ ↦ by
    simp_rw [mul_left_comm _ L _, ← Finset.mul_sum, abs_mul, abs_of_nonneg hL]

/-- **Convex monotone Ledoux--Talagrand contraction** (Ledoux--Talagrand Theorem 4.12) in
bounded nonempty `Set` (`sSup`) form with coordinatewise Lipschitz weights `M i ≥ 0`. -/
theorem expect_convexOn_half_sSup_abs_sum_rademacher_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F : ℝ → ℝ} (hF_conv : ConvexOn ℝ (Set.Ici 0) F)
    (hF_mono : MonotoneOn F (Set.Ici 0)) {T : Set (κ → ℝ)} (hT : T.Nonempty)
    (hbdd : ∃ B : ℝ, ∀ t ∈ T, ∀ i, |t i| ≤ B) (M : κ → ℝ) (hM : ∀ i, 0 ≤ M i)
    (φ : κ → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ M i * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ,
        F ((1 / 2 : ℝ) * sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T))) ≤
      𝔼 ε : κ → ℤˣ, F (sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) '' T)) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  have hF_cont : ContinuousOn F (Set.Ici 0) := hF_conv.continuousOn_Ici_of_monotoneOn hF_mono
  have hbdd_φ := bddAbove_abs_sum_rademacher φ (fun i ↦ M i * max B 0) fun t ht i ↦ by
    have h0 := hφ i (t i) 0; rw [hφ0 i, sub_zero, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left ((hB t ht i).trans (le_max_left B 0)) (hM i))
  have hbdd_M := bddAbove_abs_sum_rademacher (fun i u ↦ M i * u) (fun i ↦ M i * max B 0)
    fun t ht i ↦ by rw [abs_mul, abs_of_nonneg (hM i)]
                    exact mul_le_mul_of_nonneg_left ((hB t ht i).trans (le_max_left B 0)) (hM i)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex (ε : κ → ℤˣ) : ∃ t ∈ T, F ((1 / 2 : ℝ) * sSup ((fun t ↦
      |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T)) - η ≤
        F ((1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) := by
    set Sε : ℝ := sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T)
    have hhalf_mem : (1 / 2 : ℝ) * Sε ∈ Set.Ici 0 :=
      mul_nonneg (by norm_num) (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hF_cont _ hhalf_mem) η hη
    obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (hT.image _) (sub_lt_self Sε (by linarith : 0 < 2 * δ))
    have hle := le_csSup (hbdd_φ ε) (Set.mem_image_of_mem _ ht)
    have hdp := hclose (mul_nonneg (by norm_num) (abs_nonneg _))
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith :
        dist ((1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) ((1 / 2 : ℝ) * Sε) < δ)
    rw [Real.dist_eq] at hdp; exact ⟨t, ht, by linarith [(abs_lt.mp hdp).1]⟩
  choose t ht_mem ht_le using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image t
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t
  have hlhs : (𝔼 ε : κ → ℤˣ, F ((1 / 2 : ℝ) * sSup ((fun t ↦
      |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T))) - η ≤
      𝔼 ε : κ → ℤˣ, F ((1 / 2 : ℝ) * T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (s i)|) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun ε _ ↦ (ht_le ε).trans ?_
    have hsup := Finset.le_sup' (fun s : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (s i)|)
      (Finset.mem_image_of_mem t (Finset.mem_univ ε))
    exact hF_mono (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans hsup)) (by linarith)
  have hrhs : (𝔼 ε : κ → ℤˣ, F (T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * s i)|)) ≤
      𝔼 ε : κ → ℤˣ, F (sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) '' T)) := by
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    have h0 : 0 ≤ T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * s i)| :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun s : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * s i)|) hT₀.choose_spec)
    have hle : (T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * s i)|) ≤
        sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) '' T) :=
      Finset.sup'_le hT₀ _ fun s hs ↦ by
        obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hs
        exact le_csSup (hbdd_M ε) (Set.mem_image_of_mem _ (ht_mem δ))
    exact hF_mono h0 (h0.trans hle) hle
  linarith [hlhs, hrhs,
    expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le hF_conv hF_mono hT₀ M hM φ hφ hφ0]

/-- Scalar-Lipschitz specialization of
`expect_convexOn_half_sSup_abs_sum_rademacher_lipschitz_le`. -/
theorem expect_convexOn_half_sSup_abs_sum_rademacher_scalar_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F : ℝ → ℝ} (hF_conv : ConvexOn ℝ (Set.Ici 0) F)
    (hF_mono : MonotoneOn F (Set.Ici 0)) {T : Set (κ → ℝ)} (hT : T.Nonempty)
    (hbdd : ∃ B : ℝ, ∀ t ∈ T, ∀ i, |t i| ≤ B) {L : ℝ} (hL : 0 ≤ L) (φ : κ → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ,
        F ((1 / 2 : ℝ) * sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T))) ≤
      𝔼 ε : κ → ℤˣ, F (L * sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) '' T)) := by
  refine (expect_convexOn_half_sSup_abs_sum_rademacher_lipschitz_le hF_conv hF_mono hT hbdd
    (fun _ ↦ L) (fun _ ↦ hL) φ hφ hφ0).trans_eq (Finset.expect_congr rfl fun ε _ ↦ congrArg F ?_)
  have himg : (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * (L * t i)|) '' T =
      L • ((fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) '' T) := by
    have hmul (t : κ → ℝ) :
        |∑ i, ((ε i : ℤ) : ℝ) * (L * t i)| = L * |∑ i, ((ε i : ℤ) : ℝ) * t i| := by
      simp_rw [mul_left_comm _ L _, ← Finset.mul_sum, abs_mul, abs_of_nonneg hL]
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, (hmul t).symm⟩,
      by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, hmul t⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg hL, smul_eq_mul]

/-- Weighted two-sided Ledoux--Talagrand contraction in `Finset.sup'` form (from `F = id`). -/
theorem expect_sup'_abs_sum_rademacher_weighted_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Finset (κ → ℝ)} (hT : T.Nonempty) (M : κ → ℝ) (hM : ∀ i, 0 ≤ M i)
    (φ : κ → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ M i * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) ≤
      2 * 𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)| := by
  have h := expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le
    (convexOn_id (convex_Ici 0)) (fun _ _ _ _ hle ↦ hle) hT M hM φ hφ hφ0
  simp only [id_eq, ← Finset.mul_expect] at h; linarith

/-- Weighted two-sided Ledoux--Talagrand contraction in bounded nonempty `Set` (`sSup`) form. -/
theorem expect_sSup_abs_sum_rademacher_weighted_lipschitz_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Set (κ → ℝ)} (hT : T.Nonempty)
    (hbdd : ∃ B : ℝ, ∀ t ∈ T, ∀ i, |t i| ≤ B) (M : κ → ℝ) (hM : ∀ i, 0 ≤ M i)
    (φ : κ → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ M i * |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|) '' T)) ≤
      2 * 𝔼 ε : κ → ℤˣ, sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) '' T) := by
  have h := expect_convexOn_half_sSup_abs_sum_rademacher_lipschitz_le
    (convexOn_id (convex_Ici 0)) (fun _ _ _ _ hle ↦ hle) hT hbdd M hM φ hφ hφ0
  simp only [id_eq, ← Finset.mul_expect] at h; linarith

end ConvexContraction

/-! ### 2. Maurer Euclidean Vector Contraction and Chi $\ell_\infty$ Vector Contraction -/

section VectorContraction

private lemma fin_offset_sup'_l2_vector_contraction {ι : Type*} (n k : ℕ) {S : Finset ι}
    (hS : S.Nonempty) (v : ι → Fin n → Fin k → ℝ) (c : ι → ℝ) (L : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (f : Fin n → (Fin k → ℝ) → ℝ)
    (hf : ∀ i a b, |f i a - f i b| ≤ L i * √(∑ j : Fin k, (a j - b j) ^ 2)) :
    (𝔼 ε : Fin n → ℤˣ, S.sup' hS fun u ↦ c u + ∑ i, ((ε i : ℤ) : ℝ) * f i (v u i)) ≤
      𝔼 σ : (Fin n × Fin k) → ℤˣ, S.sup' hS fun u ↦
        c u + √2 * ∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * v u i j) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let eEps : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv (fun _ ↦ ℤˣ)
    let A0 (δ : Fin n → ℤˣ) (u : ι) : ℝ := c u + ∑ j, ((δ j : ℤ) : ℝ) * f j.succ (v u j.succ)
    have hsplit : (𝔼 ε : Fin (n + 1) → ℤˣ, S.sup' hS fun u ↦
        c u + ∑ i, ((ε i : ℤ) : ℝ) * f i (v u i)) = 𝔼 δ : Fin n → ℤˣ, (2 : ℝ)⁻¹ *
          ((S.sup' hS fun u ↦ A0 δ u + f 0 (v u 0)) +
            S.sup' hS fun u ↦ A0 δ u - f 0 (v u 0)) := by
      rw [← Fintype.expect_equiv eEps _ _ fun _ ↦ rfl, ← Finset.univ_product_univ,
        Finset.expect_product, Finset.expect_comm]
      refine Finset.expect_congr rfl fun δ _ ↦ ?_
      rw [Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
        show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
        show ({1, -1} : Finset ℤˣ).card = 2 by decide]
      have hterm (s : ℤˣ) : (S.sup' hS fun u ↦ c u + ∑ i, ((eEps (s, δ) i : ℤ) : ℝ) *
          f i (v u i)) = S.sup' hS fun u ↦ A0 δ u + ((s : ℤ) : ℝ) * f 0 (v u 0) :=
        Finset.sup'_congr hS rfl fun u _ ↦ by rw [Fin.sum_univ_succ]; simp [eEps, A0]; ring
      rw [hterm 1, hterm (-1)]; norm_num [← sub_eq_add_neg]; ring
    let B (u : ι) (τ : Fin k → ℤˣ) : ℝ := ∑ j : Fin k, ((τ j : ℤ) : ℝ) * (L 0 * v u 0 j)
    have hstep (δ : Fin n → ℤˣ) : (2 : ℝ)⁻¹ * ((S.sup' hS fun u ↦ A0 δ u + f 0 (v u 0)) +
          S.sup' hS fun u ↦ A0 δ u - f 0 (v u 0)) ≤ 𝔼 τ : Fin k → ℤˣ, S.sup' hS fun u ↦
            (c u + √2 * B u τ) + ∑ j, ((δ j : ℤ) : ℝ) * f j.succ (v u j.succ) := by
      obtain ⟨u₀, hu₀, hmax₀⟩ := S.exists_mem_eq_sup' hS fun u ↦ A0 δ u + f 0 (v u 0)
      obtain ⟨u₁, hu₁, hmax₁⟩ := S.exists_mem_eq_sup' hS fun u ↦ A0 δ u - f 0 (v u 0)
      rw [hmax₀, hmax₁]
      have hkh : (1 / √2) * √(∑ j : Fin k, (L 0 * (v u₀ 0 j - v u₁ 0 j)) ^ 2) ≤
          𝔼 τ : Fin k → ℤˣ, |B u₀ τ - B u₁ τ| :=
        (PaperLib.ProbabilityTheory.khintchine_l1_real
          (fun j : Fin k ↦ L 0 * (v u₀ 0 j - v u₁ 0 j))).1.trans_eq
          (Finset.expect_congr (by congr 1; exact Subsingleton.elim _ _) fun τ _ ↦ congrArg abs
            (by dsimp only [B]; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by ring))
      have hsq2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
      have hl2 : L 0 * √(∑ j : Fin k, (v u₀ 0 j - v u₁ 0 j) ^ 2) ≤
          √2 * 𝔼 τ : Fin k → ℤˣ, |B u₀ τ - B u₁ τ| := by
        have hmul := mul_le_mul_of_nonneg_left hkh hsq2.le
        rw [← mul_assoc, mul_one_div_cancel hsq2.ne', one_mul] at hmul
        simpa only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (hL 0)] using hmul
      have hpt : (2 : ℝ)⁻¹ * ((A0 δ u₀ + f 0 (v u₀ 0)) + (A0 δ u₁ - f 0 (v u₁ 0))) ≤
          𝔼 τ : Fin k → ℤˣ, (2 : ℝ)⁻¹ * (A0 δ u₀ + A0 δ u₁ + √2 * |B u₀ τ - B u₁ τ|) := by
        have hdiff := (le_abs_self _).trans (hf 0 (v u₀ 0) (v u₁ 0))
        rw [← Finset.mul_expect, Finset.expect_add_distrib,
          Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]; linarith
      have htau (τ : Fin k → ℤˣ) : (2 : ℝ)⁻¹ * (A0 δ u₀ + A0 δ u₁ + √2 * |B u₀ τ - B u₁ τ|) ≤
          (2 : ℝ)⁻¹ * (S.sup' hS (fun u ↦ A0 δ u + √2 * B u τ) +
            S.sup' hS (fun u ↦ A0 δ u + √2 * B u (-τ))) := by
        simp_rw [show ∀ u, B u (-τ) = -B u τ from fun u ↦ by simp [B, Finset.sum_neg_distrib]]
        rcases le_total (B u₁ τ) (B u₀ τ) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [Finset.le_sup' (fun u ↦ A0 δ u + √2 * B u τ) hu₀,
            Finset.le_sup' (fun u ↦ A0 δ u + √2 * -B u τ) hu₁]
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          linarith [Finset.le_sup' (fun u ↦ A0 δ u + √2 * B u τ) hu₁,
            Finset.le_sup' (fun u ↦ A0 δ u + √2 * -B u τ) hu₀]
      refine hpt.trans ((Finset.expect_le_expect fun τ _ ↦ htau τ).trans_eq ?_)
      rw [← Finset.mul_expect, Finset.expect_add_distrib, show (𝔼 τ : Fin k → ℤˣ, S.sup' hS
          fun u ↦ A0 δ u + √2 * B u (-τ)) = 𝔼 τ : Fin k → ℤˣ, S.sup' hS fun u ↦ A0 δ u +
            √2 * B u τ from Fintype.expect_equiv (Equiv.neg (Fin k → ℤˣ)) _ _ fun _ ↦ rfl]
      simp_rw [show ∀ τ : Fin k → ℤˣ, (S.sup' hS fun u ↦ A0 δ u + √2 * B u τ) =
          S.sup' hS fun u ↦ (c u + √2 * B u τ) + ∑ j, ((δ j : ℤ) : ℝ) * f j.succ (v u j.succ)
        from fun τ ↦ Finset.sup'_congr hS rfl fun u _ ↦ by dsimp only [A0]; ring]; ring
    have havg := (Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ℤˣ)))
      fun δ _ ↦ hstep δ).trans_eq (Finset.expect_comm _ _ _)
    have hih := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin k → ℤˣ)))
      fun τ _ ↦ ih (fun u j ↦ v u j.succ) (fun u ↦ c u + √2 * B u τ)
        (fun j ↦ L j.succ) (fun j ↦ hL j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let eSig : (Fin k → ℤˣ) × ((Fin n × Fin k) → ℤˣ) ≃ ((Fin (n + 1) × Fin k) → ℤˣ) :=
      ⟨fun p q ↦ Fin.cases p.1 (fun j l ↦ p.2 (j, l)) q.1 q.2,
        fun σ ↦ (fun l ↦ σ (0, l), fun p ↦ σ (p.1.succ, p.2)),
        fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun ⟨_, _⟩ ↦ rfl),
        fun σ ↦ funext fun ⟨i, _⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
    refine hsplit.trans_le (havg.trans (hih.trans_eq ?_))
    rw [← Finset.expect_product', Finset.univ_product_univ]
    refine Fintype.expect_equiv eSig _ _ fun ⟨τ, σ'⟩ ↦ Finset.sup'_congr hS rfl fun u _ ↦ ?_
    dsimp only [B]; rw [Fin.sum_univ_succ]
    simp only [eSig, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]; ring

/-- **Maurer's Euclidean vector contraction inequality** (one-sided `√2` factor): for any
nonempty finite set `T ⊆ (κ → Fin k → ℝ)` and coordinatewise `L_i`-Lipschitz maps
`f_i : (Fin k → ℝ) → ℝ` with respect to the Euclidean norm on `Fin k → ℝ`,
`𝔼_ε[sup_{t ∈ T} ∑ i, ε_i f_i(t_i)] ≤ √2 𝔼_σ[sup_{t ∈ T} ∑_{i, j} σ_{i, j} L_i t_{i, j}]`. -/
theorem expect_sup'_sum_rademacher_l2_vector_contraction_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} {T : Finset (κ → Fin k → ℝ)} (hT : T.Nonempty) (L : κ → ℝ)
    (hL : ∀ i, 0 ≤ L i) (f : κ → (Fin k → ℝ) → ℝ)
    (hf : ∀ i a b, |f i a - f i b| ≤ L i * √(∑ j : Fin k, (a j - b j) ^ 2)) :
    (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) ≤
      √2 * 𝔼 σ : (κ × Fin k) → ℤˣ,
        T.sup' hT fun t ↦ ∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j) := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have h1 : (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) =
      𝔼 δ : Fin (Fintype.card κ) → ℤˣ,
        T.sup' hT fun t ↦ 0 + ∑ m, ((δ m : ℤ) : ℝ) * f (e m) (t (e m)) :=
    Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun ε ↦
      Finset.sup'_congr hT rfl fun t _ ↦ by
        rw [zero_add, ← e.sum_comp]; exact Finset.sum_congr rfl fun m _ ↦ by simp
  have h2 : √2 * (𝔼 σ : (κ × Fin k) → ℤˣ,
        T.sup' hT fun t ↦ ∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)) =
      𝔼 τ : (Fin (Fintype.card κ) × Fin k) → ℤˣ, T.sup' hT fun t ↦
        0 + √2 * ∑ m, ∑ j : Fin k, ((τ (m, j) : ℤ) : ℝ) * (L (e m) * t (e m) j) := by
    rw [Finset.mul_expect]; refine Fintype.expect_equiv
      ((e.prodCongr (Equiv.refl (Fin k))).symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun σ ↦ ?_
    rw [Finset.mul₀_sup' (Real.sqrt_nonneg 2) _ T hT]
    refine Finset.sup'_congr hT rfl fun t _ ↦ ?_; rw [zero_add]; congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  rw [h1, h2]
  exact fin_offset_sup'_l2_vector_contraction (Fintype.card κ) k hT (fun t m ↦ t (e m))
    (fun _ ↦ 0) (fun m ↦ L (e m)) (fun m ↦ hL (e m)) (fun m ↦ f (e m)) (fun m ↦ hf (e m))

/-- **Two-sided Maurer Euclidean vector contraction inequality** (`2 √2` factor) for centered
coordinatewise `L_i`-Lipschitz maps (`f i 0 = 0`). -/
theorem expect_sup'_abs_sum_rademacher_l2_vector_contraction_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} {T : Finset (κ → Fin k → ℝ)} (hT : T.Nonempty) (L : κ → ℝ)
    (hL : ∀ i, 0 ≤ L i) (f : κ → (Fin k → ℝ) → ℝ)
    (hf : ∀ i a b, |f i a - f i b| ≤ L i * √(∑ j : Fin k, (a j - b j) ^ 2))
    (hf0 : ∀ i, f i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) ≤
      2 * √2 * 𝔼 σ : (κ × Fin k) → ℤˣ,
        T.sup' hT fun t ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)| := by
  classical
  let T₀ : Finset (κ → Fin k → ℝ) := insert 0 T
  have hT₀ : T₀.Nonempty := Finset.insert_nonempty 0 T
  let U (ε : κ → ℤˣ) : ℝ := T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)
  have hU_nn (ε : κ → ℤˣ) : 0 ≤ U ε :=
    (show ∑ i, ((ε i : ℤ) : ℝ) * f i ((0 : κ → Fin k → ℝ) i) = 0 by simp [hf0]).symm.trans_le
      (Finset.le_sup' (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) (Finset.mem_insert_self 0 T))
  have hlhs : (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) ≤
      2 * 𝔼 ε : κ → ℤˣ, U ε := by
    have hpt (ε : κ → ℤˣ) : (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) ≤
        U ε + U (-ε) := (Finset.sup'_le_iff hT _).mpr fun t ht ↦ abs_le'.mpr
      ⟨le_add_of_le_of_nonneg (Finset.le_sup' (fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (w i))
        (Finset.mem_insert_of_mem ht)) (hU_nn (-ε)),
       (show -(∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) = ∑ i, (((-ε) i : ℤ) : ℝ) * f i (t i) by
         simp [Finset.sum_neg_distrib]).trans_le (le_add_of_nonneg_of_le (hU_nn ε)
           (Finset.le_sup' (fun w ↦ ∑ i, (((-ε) i : ℤ) : ℝ) * f i (w i))
             (Finset.mem_insert_of_mem ht)))⟩
    linarith [Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε,
      Finset.univ.expect_add_distrib U (fun ε ↦ U (-ε)),
      Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) (fun ε ↦ U (-ε)) U fun _ ↦ rfl]
  have hrhs : (𝔼 σ : (κ × Fin k) → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)) ≤
      𝔼 σ : (κ × Fin k) → ℤˣ,
        T.sup' hT fun t ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)| :=
    Finset.expect_le_expect fun σ _ ↦ (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact (show ∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * (0 : κ → Fin k → ℝ) i j) = 0
          by simp).trans_le ((abs_nonneg _).trans (Finset.le_sup'
          (fun w : κ → Fin k → ℝ ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * w i j)|)
          hT.choose_spec))
      · exact (le_abs_self _).trans (Finset.le_sup'
          (fun w : κ → Fin k → ℝ ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (L i * w i j)|)
          htT)
  have hm := expect_sup'_sum_rademacher_l2_vector_contraction_le hT₀ L hL f hf
  exact hlhs.trans ((mul_assoc 2 (√2) _ ▸ mul_le_mul_of_nonneg_left hm zero_le_two).trans
    (mul_le_mul_of_nonneg_left hrhs (by positivity)))

private lemma iSup_abs_sub_le_sqrt_sum_sq {k : ℕ} (a b : Fin k → ℝ) :
    (⨆ j : Fin k, |a j - b j|) ≤ √(∑ j : Fin k, (a j - b j) ^ 2) := by
  rcases k with _ | k
  · simp
  · refine ciSup_le fun j ↦ ?_
    rw [← Real.sqrt_sq (abs_nonneg (a j - b j)), sq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (a l - b l)) (Finset.mem_univ j))

private lemma expect_prod_eval_snd {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (j : Fin k) (G : (κ → ℤˣ) → ℝ) :
    (𝔼 σ : (κ × Fin k) → ℤˣ, G (fun i ↦ σ (i, j))) = 𝔼 ε : κ → ℤˣ, G ε := by
  classical
  let e : ((κ × Fin k) → ℤˣ) ≃ (κ → ℤˣ) × ({l : Fin k // l ≠ j} → (κ → ℤˣ)) :=
    ((Equiv.curry κ (Fin k) ℤˣ).trans (Equiv.piComm fun _ _ ↦ ℤˣ)).trans
      (Equiv.piSplitAt j (fun _ ↦ (κ → ℤˣ)))
  rw [Fintype.expect_equiv e (fun σ ↦ G (fun i ↦ σ (i, j))) (fun p ↦ G p.1)
    (fun σ ↦ congrArg G (by ext i; simp [e])), ← Finset.univ_product_univ, Finset.expect_product]
  dsimp only; simp_rw [Finset.expect_const Finset.univ_nonempty]

private lemma two_mul_sqrt_two_le_chi_factor {k : ℕ} (hk : 2 ≤ k) :
    2 * √2 ≤ (3 : ℝ) ^ k + 3 ^ (k - 1) - 2 ^ k := by
  have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : (2 : ℝ) ^ m ≤ 3 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hm1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  rw [show m + 2 - 1 = m + 1 by omega]
  linarith [show (3 : ℝ) ^ (m + 2) + 3 ^ (m + 1) - 2 ^ (m + 2) = 4 * (3 * 3 ^ m - 2 ^ m) by ring]

/-- **Chi ℓ_∞ vector contraction inequality** (Chi 2010, Theorem 2.2) in `Finset.sup'` form. -/
theorem expect_sup'_abs_sum_rademacher_linf_vector_contraction_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} {T : Finset (κ → Fin k → ℝ)} (hT : T.Nonempty) (M : κ → ℝ)
    (hM : ∀ i, 0 ≤ M i) (f : κ → (Fin k → ℝ) → ℝ)
    (hf : ∀ i a b, |f i a - f i b| ≤ M i * (⨆ j : Fin k, |a j - b j|))
    (hf0 : ∀ i, f i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) ≤
      ((3 : ℝ) ^ k + 3 ^ (k - 1) - 2 ^ k) *
        ∑ j : Fin k, 𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)| := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    have hf_zero (i a) : f i a = 0 := by
      have h := hf i a 0; rw [hf0 i, sub_zero, Real.iSup_of_isEmpty, mul_zero] at h
      exact abs_nonpos_iff.mp h
    simp [hf_zero]
  · have h1d := expect_sup'_abs_sum_rademacher_weighted_lipschitz_le
      (T := T.image fun t i ↦ t i 0) (hT.image _) M hM (fun i u ↦ f i (fun _ ↦ u))
      (fun i a b ↦ (hf i (fun _ ↦ a) (fun _ ↦ b)).trans_eq (by congr 1; exact ciSup_const)) hf0
    rw [show ((3 : ℝ) ^ 1 + 3 ^ (1 - 1) - 2 ^ 1 : ℝ) = 2 by norm_num, Fin.sum_univ_one]
    have hlhs : (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) =
        𝔼 ε : κ → ℤˣ, (T.image fun t i ↦ t i 0).sup' (hT.image _)
          fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (fun _ ↦ t i)| :=
      Finset.expect_congr rfl fun ε _ ↦ by
        rw [Finset.sup'_image]; exact Finset.sup'_congr hT rfl fun t _ ↦ congrArg abs
          (Finset.sum_congr rfl fun i _ ↦ congrArg (((ε i : ℤ) : ℝ) * f i ·)
            (funext fun j ↦ congrArg (t i) (Fin.fin_one_eq_zero j)))
    exact hlhs.trans_le (h1d.trans_eq
      (congrArg (2 * ·) (Finset.expect_congr rfl fun ε _ ↦ by rw [Finset.sup'_image]; rfl)))
  · have hl2 := expect_sup'_abs_sum_rademacher_l2_vector_contraction_le hT M hM f
      (fun i a b ↦ (hf i a b).trans
        (mul_le_mul_of_nonneg_left (iSup_abs_sub_le_sqrt_sum_sq a b) (hM i))) hf0
    have htri : (𝔼 σ : (κ × Fin k) → ℤˣ,
          T.sup' hT fun t ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (M i * t i j)|) ≤
        ∑ j : Fin k, 𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)| := by
      have hpt (σ : (κ × Fin k) → ℤˣ) :
          (T.sup' hT fun t ↦ |∑ i, ∑ j : Fin k, ((σ (i, j) : ℤ) : ℝ) * (M i * t i j)|) ≤
            ∑ j : Fin k, T.sup' hT fun t ↦ |∑ i, ((σ (i, j) : ℤ) : ℝ) * (M i * t i j)| :=
        Finset.sup'_le hT _ fun t ht ↦ by
          rw [Finset.sum_comm]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            Finset.le_sup' (fun w ↦ |∑ i, ((σ (i, j) : ℤ) : ℝ) * (M i * w i j)|) ht)
      refine (Finset.expect_le_expect fun σ _ ↦ hpt σ).trans_eq ?_
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦
        expect_prod_eval_snd j fun ε ↦ T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)|
    have hsum_nn : 0 ≤ ∑ j : Fin k, 𝔼 ε : κ → ℤˣ,
        T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)| :=
      Finset.sum_nonneg fun j _ ↦ Finset.expect_nonneg fun ε _ ↦ (abs_nonneg _).trans
        (Finset.le_sup' (fun t : κ → Fin k → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)|)
          hT.choose_spec)
    exact hl2.trans ((mul_le_mul_of_nonneg_left htri (by positivity)).trans
      (mul_le_mul_of_nonneg_right (two_mul_sqrt_two_le_chi_factor hk2) hsum_nn))

/-- **Chi ℓ_∞ vector contraction inequality** (Chi 2010, Theorem 2.2) in bounded
nonempty `Set` (`sSup`) form. -/
theorem expect_sSup_abs_sum_rademacher_linf_vector_contraction_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} {T : Set (κ → Fin k → ℝ)} (hT : T.Nonempty)
    (hbdd : ∃ B : ℝ, ∀ t ∈ T, ∀ i j, |t i j| ≤ B) (M : κ → ℝ) (hM : ∀ i, 0 ≤ M i)
    (f : κ → (Fin k → ℝ) → ℝ)
    (hf : ∀ i a b, |f i a - f i b| ≤ M i * (⨆ j : Fin k, |a j - b j|))
    (hf0 : ∀ i, f i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) '' T)) ≤
      ((3 : ℝ) ^ k + 3 ^ (k - 1) - 2 ^ k) *
        ∑ j : Fin k, 𝔼 ε : κ → ℤˣ,
          sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)|) '' T) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_j (j : Fin k) := bddAbove_abs_sum_rademacher (fun i (v : Fin k → ℝ) ↦ M i * v j)
    (fun i ↦ M i * max B 0) fun t ht i ↦ by
      rw [abs_mul, abs_of_nonneg (hM i)]
      exact mul_le_mul_of_nonneg_left ((hB t ht i j).trans (le_max_left B 0)) (hM i)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex (ε : κ → ℤˣ) : ∃ t ∈ T, sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) '' T) -
      η < |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)| := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hT.image _) (sub_lt_self _ hη)
    exact ⟨t, ht, hlt⟩
  choose t ht_mem ht_lt using hex
  let T₀ : Finset (κ → Fin k → ℝ) := Finset.univ.image t
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t
  have hlhs : (𝔼 ε : κ → ℤˣ, sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) '' T)) - η ≤
      𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (s i)| := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun ε _ ↦ (ht_lt ε).le.trans
      (Finset.le_sup' (fun s : κ → Fin k → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (s i)|)
        (Finset.mem_image_of_mem t (Finset.mem_univ ε)))
  have hrhs : (∑ j : Fin k, 𝔼 ε : κ → ℤˣ,
        T₀.sup' hT₀ fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * s i j)|) ≤
      ∑ j : Fin k, 𝔼 ε : κ → ℤˣ,
        sSup ((fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i j)|) '' T) :=
    Finset.sum_le_sum fun j _ ↦ Finset.expect_le_expect fun ε _ ↦
      Finset.sup'_le hT₀ _ fun s hs ↦ by
        obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hs
        exact le_csSup (hbdd_j j ε) (Set.mem_image_of_mem _ (ht_mem δ))
  have hchi_nn : (0 : ℝ) ≤ (3 : ℝ) ^ k + 3 ^ (k - 1) - 2 ^ k := by
    rcases k with _ | _ | k <;> [norm_num; norm_num;
      exact le_trans (by positivity) (two_mul_sqrt_two_le_chi_factor (by omega))]
  linarith [hlhs, expect_sup'_abs_sum_rademacher_linf_vector_contraction_le hT₀ M hM f hf hf0,
    mul_le_mul_of_nonneg_left hrhs hchi_nn]

end VectorContraction

/-! ### 3. Linear-Form Bousquet Inequality on Countable and Separable Index Spaces -/

section LinearBousquet

private lemma bousquet_linear_rate_le {σsq M₀ S₀ E t : ℝ} (hM₀ : 0 < M₀) (hS₀ : 0 ≤ S₀)
    (hσ_nn : 0 ≤ σsq) (hσ_le : σsq ≤ S₀ ^ 2) (hE : 0 ≤ E) (ht : 0 < t) :
    let u := E + S₀ * √(2 * t) + 4 * M₀ * t
    t ≤ u ^ 2 / (2 * (σsq + 2 * M₀ * E) + (2 / 3) * M₀ * u) := by
  intro u; have hden_pos : 0 < 2 * (σsq + 2 * M₀ * E) + (2 / 3) * M₀ * u := by positivity
  rw [le_div_iff₀ hden_pos]
  have hsq : (S₀ * √(2 * t)) ^ 2 = 2 * S₀ ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : t * (2 * (σsq + 2 * M₀ * E) + (2 / 3) * M₀ * u) ≤
      t * (2 * (S₀ ^ 2 + 2 * M₀ * E) + (2 / 3) * M₀ * u) := by gcongr
  have h0 : 0 ≤ u ^ 2 - t * (2 * (S₀ ^ 2 + 2 * M₀ * E) + (2 / 3) * M₀ * u) := by
    rw [show u ^ 2 - t * (2 * (S₀ ^ 2 + 2 * M₀ * E) + (2 / 3) * M₀ * u) =
        E ^ 2 + 2 * E * (S₀ * √(2 * t)) + (10 / 3) * M₀ * E * t +
          (22 / 3) * M₀ * t * (S₀ * √(2 * t)) + (40 / 3) * M₀ ^ 2 * t ^ 2 by
      dsimp only [u]; nlinarith [hsq]]; positivity
  linarith

/-- **Linear-form Bousquet inequality** (Sen 2018) on countable nonempty index sets:
`μ.real {ω | 2 * E[Z] + S₀ * √(2 * t) + 4 * M₀ * t ≤ Z ω} ≤ exp (-t)` whenever `M₀, S₀ ≥ 0`
are not both zero. -/
theorem measureReal_iSup_abs_sum_ge_le_bousquet_linear {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {M₀ S₀ : ℝ} (hM₀ : 0 ≤ M₀) (hS₀ : 0 ≤ S₀) (hpos : 0 < M₀ ∨ 0 < S₀)
    (hbound : ∀ j x, |f j x| ≤ M₀) (hvar : ∀ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ S₀ ^ 2)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ + S₀ * √(2 * t) + 4 * M₀ * t ≤
      ⨆ j, |∑ i, f j (X i ω)|} ≤ Real.exp (-t) := by
  let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
  let E : ℝ := ∫ ω', Z ω' ∂μ; let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have ⟨hE_nn, hσ_nn⟩ : 0 ≤ E ∧ 0 ≤ σsq := by
    have h := integral_iSup_sum_nonneg_and_var_nonneg hX (f := Sum.elim f (fun j x ↦ -(f j x)))
      (Sum.rec hf fun j ↦ (hf j).neg) (Sum.rec hbound fun j x ↦ by simpa using hbound j x)
      (Sum.rec hmean fun j i ↦ by simp [integral_neg, hmean])
    simp_rw [hZ_eq, hσ_eq] at h; exact h
  rcases hM₀.eq_or_lt with rfl | hM₀_pos
  · have hS₀_pos : 0 < S₀ := hpos.resolve_left (lt_irrefl 0)
    have hZ0 (ω) : Z ω = 0 := by simp [Z, fun j x ↦ abs_nonpos_iff.mp (hbound j x)]
    have hempty : {ω | 2 * E + S₀ * √(2 * t) + 4 * 0 * t ≤ Z ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hZ0, show E = 0 by simp [E, hZ0]]; positivity
    change μ.real {ω | 2 * E + S₀ * √(2 * t) + 4 * 0 * t ≤ Z ω} ≤ Real.exp (-t)
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · let u : ℝ := E + S₀ * √(2 * t) + 4 * M₀ * t
    have hbq := measureReal_iSup_abs_sum_ge_le_bousquet hX h_indep hf hM₀_pos.le hbound hmean
      (by positivity : 0 ≤ u)
    have hset : {ω | 2 * E + S₀ * √(2 * t) + 4 * M₀ * t ≤ Z ω} = {ω | E + u ≤ Z ω} := by
      ext ω; change 2 * E + S₀ * √(2 * t) + 4 * M₀ * t ≤ Z ω ↔ E + u ≤ Z ω
      dsimp only [u]; ring_nf
    have hrate := bousquet_linear_rate_le hM₀_pos hS₀ hσ_nn (ciSup_le hvar) hE_nn ht_pos
    change μ.real {ω | 2 * E + S₀ * √(2 * t) + 4 * M₀ * t ≤ Z ω} ≤ Real.exp (-t)
    rw [hset]; exact hbq.trans (Real.exp_le_exp.mpr (neg_le_neg hrate))

/-- Strict-tail **linear-form Bousquet inequality** on countable nonempty index sets, holding
unconditionally for all `M₀ ≥ 0` and `S₀ ≥ 0` (including `M₀ = S₀ = 0`). -/
theorem measureReal_iSup_abs_sum_gt_le_bousquet_linear {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {M₀ S₀ : ℝ} (hM₀ : 0 ≤ M₀) (hS₀ : 0 ≤ S₀)
    (hbound : ∀ j x, |f j x| ≤ M₀) (hvar : ∀ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ S₀ ^ 2)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ + S₀ * √(2 * t) + 4 * M₀ * t <
      ⨆ j, |∑ i, f j (X i ω)|} ≤ Real.exp (-t) := by
  by_cases hpos : 0 < M₀ ∨ 0 < S₀
  · refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
      (measure_ne_top μ _)).trans (measureReal_iSup_abs_sum_ge_le_bousquet_linear
        hX h_indep hf hM₀ hS₀ hpos hbound hvar hmean ht)
  · have hM0 : M₀ = 0 := le_antisymm (not_lt.mp fun h ↦ hpos (Or.inl h)) hM₀
    have hZ0 (ω) : (⨆ j, |∑ i, f j (X i ω)|) = 0 := by
      simp [fun j x ↦ abs_nonpos_iff.mp (hM0 ▸ hbound j x)]
    have hempty : {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ +
        S₀ * √(2 * t) + 4 * M₀ * t < ⨆ j, |∑ i, f j (X i ω)|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hZ0, show (∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ) = 0 by simp [hZ0]]; positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Separable supremum reduction**: for any continuous uniformly bounded family `f : ι → S → ℝ`
and any dense subset `D ⊆ ι`, the supremum over `ι` coincides pointwise with the supremum over
`D`. -/
theorem iSup_abs_sum_eq_iSup_dense {S ι : Type*} [TopologicalSpace ι] [Nonempty ι] {n : ℕ}
    (x : Fin n → S) {f : ι → S → ℝ} (hcont : ∀ s, Continuous (fun j ↦ f j s))
    {M₀ : ℝ} (hbound : ∀ j s, |f j s| ≤ M₀) {D : Set ι} (hD : Dense D) :
    (⨆ j : ι, |∑ i, f j (x i)|) = ⨆ d : D, |∑ i, f d (x i)| := by
  have : Nonempty D := hD.nonempty.to_subtype
  let g : ι → ℝ := fun j ↦ |∑ i, f j (x i)|
  have hg_cont : Continuous g :=
    continuous_abs.comp (continuous_finset_sum_real _ fun i _ ↦ hcont (x i))
  have hle (j : ι) : g j ≤ (n : ℝ) * M₀ := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hbound j (x i)).trans_eq (by simp))
  have hg_bdd : BddAbove (Set.range g) := ⟨(n : ℝ) * M₀, by rintro _ ⟨j, rfl⟩; exact hle j⟩
  have hD_bdd : BddAbove (Set.range fun d : D ↦ g d.1) :=
    ⟨(n : ℝ) * M₀, by rintro _ ⟨d, rfl⟩; exact hle d.1⟩
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun d ↦ le_ciSup hg_bdd d.1)
  exact (hD.closure_eq ▸ closure_minimal (fun d hd ↦ le_ciSup hD_bdd ⟨d, hd⟩)
    (isClosed_Iic.preimage hg_cont)) (Set.mem_univ j)

/-- **Separable-space linear-form Bousquet inequality**: replaces countability of `ι` with
`[TopologicalSpace ι] [SeparableSpace ι]` and continuity `∀ x, Continuous (fun j ↦ f j x)`. -/
theorem measureReal_iSup_abs_sum_ge_le_bousquet_linear_of_separable {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [Nonempty ι] {f : ι → S → ℝ}
    (hf : ∀ j, Measurable (f j)) (hcont : ∀ x, Continuous (fun j ↦ f j x))
    {M₀ S₀ : ℝ} (hM₀ : 0 ≤ M₀) (hS₀ : 0 ≤ S₀) (hpos : 0 < M₀ ∨ 0 < S₀)
    (hbound : ∀ j x, |f j x| ≤ M₀) (hvar : ∀ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ S₀ ^ 2)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ + S₀ * √(2 * t) + 4 * M₀ * t ≤
      ⨆ j, |∑ i, f j (X i ω)|} ≤ Real.exp (-t) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ι
  have : Countable D := hD_count.to_subtype; have : Nonempty D := hD_dense.nonempty.to_subtype
  simpa only [fun ω ↦ iSup_abs_sum_eq_iSup_dense (fun i ↦ X i ω) hcont hbound hD_dense] using
    measureReal_iSup_abs_sum_ge_le_bousquet_linear hX h_indep (fun d : D ↦ hf d.1) hM₀ hS₀ hpos
      (fun d x ↦ hbound d.1 x) (fun d ↦ hvar d.1) (fun d i ↦ hmean d.1 i) ht

/-- Strict-tail **separable-space linear-form Bousquet inequality** for all `M₀ ≥ 0` and
`S₀ ≥ 0`. -/
theorem measureReal_iSup_abs_sum_gt_le_bousquet_linear_of_separable {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [Nonempty ι] {f : ι → S → ℝ}
    (hf : ∀ j, Measurable (f j)) (hcont : ∀ x, Continuous (fun j ↦ f j x))
    {M₀ S₀ : ℝ} (hM₀ : 0 ≤ M₀) (hS₀ : 0 ≤ S₀)
    (hbound : ∀ j x, |f j x| ≤ M₀) (hvar : ∀ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ S₀ ^ 2)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ + S₀ * √(2 * t) + 4 * M₀ * t <
      ⨆ j, |∑ i, f j (X i ω)|} ≤ Real.exp (-t) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ι
  have : Countable D := hD_count.to_subtype; have : Nonempty D := hD_dense.nonempty.to_subtype
  simpa only [fun ω ↦ iSup_abs_sum_eq_iSup_dense (fun i ↦ X i ω) hcont hbound hD_dense] using
    measureReal_iSup_abs_sum_gt_le_bousquet_linear hX h_indep (fun d : D ↦ hf d.1) hM₀ hS₀
      (fun d x ↦ hbound d.1 x) (fun d ↦ hvar d.1) (fun d i ↦ hmean d.1 i) ht

end LinearBousquet

/-! ### 4. `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

private lemma expect_fin2_units (g : (Fin 2 → ℤˣ) → ℝ) :
    (𝔼 ε : Fin 2 → ℤˣ, g ε) = (g ![1, 1] + g ![1, -1] + g ![-1, 1] + g ![-1, -1]) / 4 := by
  let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) := (finTwoArrowEquiv ℤˣ).symm
  have he (a b : ℤˣ) : e (a, b) = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [← Fintype.expect_equiv e _ _ fun _ ↦ rfl, Fintype.expect_eq_sum_div_card,
    ← Finset.univ_product_univ, Finset.sum_product, show Fintype.card (ℤˣ × ℤˣ) = 4 by decide,
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl]
  simp only [Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), he]; push_cast; ring

private lemma expect_fin2_prod_units (g : ((Fin 2 × Fin 2) → ℤˣ) → ℝ) :
    (𝔼 σ : (Fin 2 × Fin 2) → ℤˣ, g σ) =
      (∑ x₀ ∈ ({1, -1} : Finset ℤˣ), ∑ x₁ ∈ ({1, -1} : Finset ℤˣ),
        ∑ y₀ ∈ ({1, -1} : Finset ℤˣ), ∑ y₁ ∈ ({1, -1} : Finset ℤˣ),
          g (fun q ↦ if q.1 = 0 then (if q.2 = 0 then x₀ else x₁)
            else (if q.2 = 0 then y₀ else y₁))) / 16 := by
  let e : ((ℤˣ × ℤˣ) × (ℤˣ × ℤˣ)) ≃ ((Fin 2 × Fin 2) → ℤˣ) :=
    { toFun := fun p q ↦ if q.1 = 0 then (if q.2 = 0 then p.1.1 else p.1.2)
        else (if q.2 = 0 then p.2.1 else p.2.2)
      invFun := fun σ ↦ ((σ (0, 0), σ (0, 1)), (σ (1, 0), σ (1, 1)))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun σ ↦ funext fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl }
  rw [← Fintype.expect_equiv e _ _ fun _ ↦ rfl, Fintype.expect_eq_sum_div_card,
    show Fintype.card ((ℤˣ × ℤˣ) × (ℤˣ × ℤˣ)) = 16 by decide]
  simp_rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, e]; push_cast; rfl

/-- Concrete `Fin 2` witness where `expect_convexOn_half_sup'_abs_sum_rademacher_lipschitz_le`
holds with strictly positive expectation `1 / 2` and strict inequality `< 2` for `F(x) = x^2`. -/
theorem exists_strict_convexOn_half_rademacher_contraction :
    ∃ (F : ℝ → ℝ) (T : Finset (Fin 2 → ℝ)) (hT : T.Nonempty) (M : Fin 2 → ℝ)
      (φ : Fin 2 → ℝ → ℝ),
      ConvexOn ℝ (Set.Ici 0) F ∧ MonotoneOn F (Set.Ici 0) ∧ (∀ i, 0 ≤ M i) ∧
      (∀ i a b, |φ i a - φ i b| ≤ M i * |a - b|) ∧ (∀ i, φ i 0 = 0) ∧
      0 < (𝔼 ε : Fin 2 → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT
        fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) ∧
      (𝔼 ε : Fin 2 → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT
        fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) <
        𝔼 ε : Fin 2 → ℤˣ, F (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2; let t₀ : Fin 2 → ℝ := ![-1, 1]
  let T : Finset (Fin 2 → ℝ) := {t₀}; have hT : T.Nonempty := Finset.singleton_nonempty t₀
  let M : Fin 2 → ℝ := ![1, 1]; let φ : Fin 2 → ℝ → ℝ := fun _ x ↦ |x|
  have hlhs : (𝔼 ε : Fin 2 → ℤˣ, F ((1 / 2 : ℝ) * T.sup' hT
      fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)|)) = 1 / 2 := by
    rw [expect_fin2_units]; simp [F, T, t₀, φ, Fin.sum_univ_two]; norm_num
  have hrhs : (𝔼 ε : Fin 2 → ℤˣ, F (T.sup' hT
      fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (M i * t i)|)) = 2 := by
    rw [expect_fin2_units]; simp [F, T, t₀, M, Fin.sum_univ_two]; norm_num
  refine ⟨F, T, hT, M, φ, convexOn_pow 2, fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2,
    fun i ↦ by fin_cases i <;> norm_num [M], fun i a b ↦ ?_, fun _ ↦ abs_zero,
    by rw [hlhs]; norm_num, by rw [hlhs, hrhs]; norm_num⟩
  rw [show M i = 1 by fin_cases i <;> rfl, one_mul]; exact abs_abs_sub_abs_le_abs_sub a b

/-- Concrete `Fin 2 × Fin 2` witness satisfying all hypotheses of Maurer's ℓ_2 and Chi's ℓ_∞
vector contraction inequalities with strictly positive LHS `1` and strict inequality `< RHS`. -/
theorem exists_strict_l2_linf_vector_contraction_witness :
    ∃ (T : Finset (Fin 2 → Fin 2 → ℝ)) (hT : T.Nonempty) (L : Fin 2 → ℝ)
      (f : Fin 2 → (Fin 2 → ℝ) → ℝ),
      (∀ i, 0 ≤ L i) ∧ (∀ i, f i 0 = 0) ∧
      (∀ i a b, |f i a - f i b| ≤ L i * √(∑ j : Fin 2, (a j - b j) ^ 2)) ∧
      (∀ i a b, |f i a - f i b| ≤ L i * (⨆ j : Fin 2, |a j - b j|)) ∧
      0 < (𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) ∧
      (𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) <
        √2 * (𝔼 σ : (Fin 2 × Fin 2) → ℤˣ,
          T.sup' hT fun t ↦ ∑ i, ∑ j : Fin 2, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)) ∧
      (𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) <
        ((3 : ℝ) ^ 2 + 3 ^ (2 - 1) - 2 ^ 2) * ∑ j : Fin 2,
          𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (L i * t i j)| := by
  let tPos : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let tNeg : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -1
  let T : Finset (Fin 2 → Fin 2 → ℝ) := {tPos, tNeg}
  have hT : T.Nonempty := Finset.insert_nonempty tPos {tNeg}
  let L : Fin 2 → ℝ := ![1, 1]; let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ v ↦ v 0
  have hL1 (i : Fin 2) : L i = 1 := by fin_cases i <;> rfl
  have hlhs1 : (𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * f i (t i)) = 1 := by
    rw [expect_fin2_units]
    simp [T, tPos, tNeg, f, Fin.sum_univ_two, Finset.sup'_insert]; norm_num
  have hlhs2 :
      (𝔼 ε : Fin 2 → ℤˣ, T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * f i (t i)|) = 1 := by
    rw [expect_fin2_units]
    simp [T, tPos, tNeg, f, Fin.sum_univ_two, Finset.sup'_insert]; norm_num
  refine ⟨T, hT, L, f, fun i ↦ by rw [hL1]; exact zero_le_one, fun _ ↦ rfl, fun i a b ↦ ?_,
    fun i a b ↦ ?_, by rw [hlhs2]; norm_num, ?_, ?_⟩
  · rw [hL1 i, one_mul, Fin.sum_univ_two, ← Real.sqrt_sq (abs_nonneg (a 0 - b 0)), sq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [hL1 i, one_mul]; exact le_ciSup (f := fun j : Fin 2 ↦ |a j - b j|)
      (Set.Finite.bddAbove (Set.finite_range _)) 0
  · have hlow : (𝔼 σ : (Fin 2 × Fin 2) → ℤˣ, T.sup' hT fun t ↦
        ∑ i, ∑ j : Fin 2, ((σ (i, j) : ℤ) : ℝ) * (L i * t i j)) = 3 / 2 := by
      rw [expect_fin2_prod_units]
      simp only [Fin.isValue, hL1, one_mul, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
        Finset.singleton_nonempty, Finset.sup'_insert, mul_one, Finset.sup'_singleton, mul_neg,
        Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), Units.val_one, Int.cast_one, Units.val_neg,
        Int.reduceNeg, Int.cast_neg, neg_neg, add_neg_cancel, add_zero, neg_add_cancel,
        add_add_neg_add_cancel, add_neg_add_add_cancel, max_self, zero_add, T, tPos, tNeg]
      norm_num
    rw [hlhs1, hlow]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
  · have hj (j : Fin 2) : (𝔼 ε : Fin 2 → ℤˣ,
        T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * (L i * t i j)|) = 1 := by
      rw [expect_fin2_units]
      simp [T, tPos, tNeg, hL1, Fin.sum_univ_two, Finset.sup'_insert]; norm_num
    rw [hlhs2, Fin.sum_univ_two, hj 0, hj 1]; norm_num

/-- Non-vacuity witness for `measureReal_iSup_abs_sum_ge_le_bousquet_linear_of_separable` on the
uncountable separable interval `ι = Set.Icc (0 : ℝ) 1` over two independent Rademacher draws. -/
theorem exists_separable_bousquet_linear_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 2 → Ω → ℝ) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
      (M₀ S₀ : ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      (∀ x, Continuous (fun j ↦ f j x)) ∧
      0 < M₀ ∧ 0 < S₀ ∧ (∀ j x, |f j x| ≤ M₀) ∧
      (∀ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ S₀ ^ 2) ∧
      (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      0 < ∫ ω', (⨆ j : Set.Icc (0 : ℝ) 1, |∑ i, f j (X i ω')|) ∂μ ∧
      ∀ t ≥ 0, μ.real {ω | 2 * ∫ ω', (⨆ j, |∑ i, f j (X i ω')|) ∂μ + S₀ * √(2 * t) + 4 * M₀ * t ≤
        ⨆ j, |∑ i, f j (X i ω)|} ≤ Real.exp (-t) := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 2 → ℝ) := Measure.pi ν; let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let clip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ := fun θ x ↦ (θ : ℝ) * clip x
  have hcm : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hfm (θ : Set.Icc (0 : ℝ) 1) : Measurable (f θ) := measurable_const.mul hcm
  have hca (x : ℝ) : |clip x| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hX (i : Fin 2) : Measurable (X i) := measurable_pi_apply i
  have hint (g : ℝ → ℝ) (hg : Measurable g) (i : Fin 2) :
      ∫ ω, g (X i ω) ∂μ = ∫ x, g x ∂TauCeti.Probability.rademacherMeasure := by
    have hmap : μ.map (X i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval ν i).map_eq
    rw [← hmap, integral_map (hX i).aemeasurable hg.aestronglyMeasurable]
  have hbound (θ : Set.Icc (0 : ℝ) 1) (x : ℝ) : |f θ x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg θ.2.1]
    exact (mul_le_mul_of_nonneg_left (hca x) θ.2.1).trans (by linarith [θ.2.2])
  have hvar (θ : Set.Icc (0 : ℝ) 1) : ∑ i, ∫ ω, (f θ (X i ω)) ^ 2 ∂μ ≤ (√2) ^ 2 := by
    have hi (i : Fin 2) : ∫ ω, (f θ (X i ω)) ^ 2 ∂μ = (θ : ℝ) ^ 2 := by
      rw [hint _ ((hfm θ).pow_const 2) i, TauCeti.Probability.integral_rademacherMeasure]
      norm_num [f, clip]; ring
    simp only [hi, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [θ.2.1, θ.2.2, sq_nonneg (θ : ℝ)]
  have hmean (θ : Set.Icc (0 : ℝ) 1) (i : Fin 2) : ∫ ω, f θ (X i ω) ∂μ = 0 := by
    rw [hint _ (hfm θ) i, TauCeti.Probability.integral_rademacherMeasure]; norm_num [f, clip]
  have hZ_eq (ω : Fin 2 → ℝ) :
      (⨆ θ : Set.Icc (0 : ℝ) 1, |∑ i, f θ (X i ω)|) = |clip (ω 0) + clip (ω 1)| := by
    simp_rw [show ∀ θ : Set.Icc (0 : ℝ) 1, |∑ i, f θ (X i ω)| =
        (θ : ℝ) * |clip (ω 0) + clip (ω 1)| from fun θ ↦ by
      rw [Fin.sum_univ_two]; simp only [f, X, ← mul_add, abs_mul, abs_of_nonneg θ.2.1]]
    have hbdd : BddAbove (Set.range fun θ : Set.Icc (0 : ℝ) 1 ↦
        (θ : ℝ) * |clip (ω 0) + clip (ω 1)|) := ⟨|clip (ω 0) + clip (ω 1)|, by
      rintro _ ⟨θ, rfl⟩; exact mul_le_of_le_one_left (abs_nonneg _) θ.2.2⟩
    exact le_antisymm (ciSup_le fun θ ↦ mul_le_of_le_one_left (abs_nonneg _) θ.2.2)
      (by simpa using le_ciSup hbdd ⟨1, zero_le_one, le_rfl⟩)
  have hE_pos : 0 < ∫ ω', (⨆ θ : Set.Icc (0 : ℝ) 1, |∑ i, f θ (X i ω')|) ∂μ := by
    simp_rw [hZ_eq]; have hmp := measurePreserving_piFinTwo ν
    have hma : Measurable fun p : ℝ × ℝ ↦ |clip p.1 + clip p.2| :=
      continuous_abs.measurable.comp ((hcm.comp measurable_fst).add (hcm.comp measurable_snd))
    rw [show ∫ ω : Fin 2 → ℝ, |clip (ω 0) + clip (ω 1)| ∂μ = ∫ p : ℝ × ℝ,
        |clip p.1 + clip p.2| ∂((ν 0).prod (ν 1)) from by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hma.aestronglyMeasurable]; rfl,
      integral_prod _ (Integrable.of_bound hma.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_add_le (clip p.1) (clip p.2), hca p.1, hca p.2]))]
    simp only [ν, TauCeti.Probability.integral_rademacherMeasure]; norm_num [clip]
  have hfc (x : ℝ) : Continuous (fun θ : Set.Icc (0 : ℝ) 1 ↦ f θ x) :=
    continuous_subtype_val.mul continuous_const
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, inferInstance, X, f, 1, √2, hX, hind, hfm,
    hfc, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two, hbound, hvar, hmean, hE_pos, fun t ht ↦
      measureReal_iSup_abs_sum_ge_le_bousquet_linear_of_separable hX hind hfm hfc zero_le_one
        (Real.sqrt_nonneg 2) (Or.inl zero_lt_one) hbound hvar hmean ht⟩

end Witnesses

end
end

end ProbabilityTheory
