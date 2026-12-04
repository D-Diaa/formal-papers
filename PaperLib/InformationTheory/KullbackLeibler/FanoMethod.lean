module

public import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Generalized Fano's Method, KL Mixture Convexity, and Two-Point Le Cam Bounds

Non-asymptotic minimax lower bounds on arbitrary measurable spaces `(Ω, mΩ)` and parameter sets `Θ`
(requiring no measurable structure on `Θ` or measurability of `θ_hat`): `Fin n` product KL
tensorization, second-argument mixture convexity, disjoint-event and discrete Fano bounds,
excess-loss and semimetric Fano minimax bounds (`ℝ` and `ℝ≥0∞`), two-point Le Cam bounds (TV,
Bretagnolle–Huber, exponential, `lintegral`, semimetric), and positive/sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section ProductAndMixture

/-- Finite-product tensorization of relative entropy on `Fin n`. -/
theorem klDiv_pi_fin_eq_sum {α : Type*} [MeasurableSpace α] {n : ℕ} (P Q : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i : Fin n, klDiv (P i) (Q i) :=
  klDiv_pi_eq_sum P Q

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convexity of relative entropy in its second argument over finite convex combinations. -/
theorem klDiv_finset_sum_right_le {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ j ∈ s, w j = 1) (P : Measure Ω) [IsFiniteMeasure P] {Q : ι → Measure Ω}
    (hQ : ∀ j ∈ s, IsFiniteMeasure (Q j)) :
    klDiv P (∑ j ∈ s, w j • Q j) ≤ ∑ j ∈ s, w j * klDiv P (Q j) := by
  classical
  let μ : ι → Measure Ω := fun j ↦ if j ∈ s then P else 0
  let ν : ι → Measure Ω := fun j ↦ if j ∈ s then Q j else 0
  have : ∀ j, IsFiniteMeasure (μ j) := fun j ↦ by
    by_cases hj : j ∈ s <;> simp only [μ, hj, ↓reduceIte] <;> infer_instance
  have : ∀ j, IsFiniteMeasure (ν j) := fun j ↦ by
    by_cases hj : j ∈ s <;> [have := hQ j hj; skip] <;> simp only [ν, hj, ↓reduceIte] <;>
      infer_instance
  have hP_eq : ∑ j ∈ s, w j • μ j = P := by
    rw [Finset.sum_congr rfl (f := fun j ↦ w j • μ j) (g := fun j ↦ w j • P)
        fun j hj ↦ by simp [μ, hj],
      ← Finset.sum_smul, hw, one_smul]
  have hQ_eq : ∑ j ∈ s, w j • ν j = ∑ j ∈ s, w j • Q j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [ν, hj]
  have hkl_eq :
      ∑ j ∈ s, (w j : ℝ≥0∞) * klDiv (μ j) (ν j) = ∑ j ∈ s, (w j : ℝ≥0∞) * klDiv P (Q j) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [μ, ν, hj]
  simpa only [hP_eq, hQ_eq, hkl_eq] using
    klDiv_finset_sum_le (s := s) (w := w) hw (μ := μ) (ν := ν)

/-- Convexity of relative entropy in its second argument for `uniformMixture`. -/
theorem klDiv_uniformMixture_right_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (P : Measure Ω)
    [IsFiniteMeasure P] {Q : ι → Measure Ω} (hQ : ∀ j ∈ s, IsFiniteMeasure (Q j)) :
    klDiv P (uniformMixture s Q) ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ j ∈ s, klDiv P (Q j) := by
  let w : ι → ℝ≥0 := fun _ ↦ (s.card : ℝ≥0)⁻¹
  have hc0 : (s.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [show uniformMixture s Q = ∑ j ∈ s, w j • Q j by
    simp [w, uniformMixture_def, Finset.smul_sum, ← Measure.coe_nnreal_smul, ENNReal.coe_inv hc0],
    show (s.card : ℝ≥0∞)⁻¹ * ∑ j ∈ s, klDiv P (Q j) = ∑ j ∈ s, (w j : ℝ≥0∞) * klDiv P (Q j) by
      simp [w, Finset.mul_sum, ENNReal.coe_inv hc0]]
  exact klDiv_finset_sum_right_le (by simp [w, mul_inv_cancel₀ hc0]) P hQ

private lemma uniformMixture_klDiv_rhs_ne_top {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (P : Measure Ω) {Q : ι → Measure Ω} (hfin : ∀ j ∈ s, klDiv P (Q j) ≠ ∞) :
    (s.card : ℝ≥0∞)⁻¹ * ∑ j ∈ s, klDiv P (Q j) ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
    (ENNReal.sum_lt_top.mpr fun j hj ↦ (hfin j hj).lt_top).ne

/-- Finiteness of `klDiv P (uniformMixture s Q)` when each `klDiv P (Q j)` (`j ∈ s`) is finite. -/
theorem klDiv_uniformMixture_right_ne_top {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (P : Measure Ω) [IsFiniteMeasure P] {Q : ι → Measure Ω} (hQ : ∀ j ∈ s, IsFiniteMeasure (Q j))
    (hfin : ∀ j ∈ s, klDiv P (Q j) ≠ ∞) : klDiv P (uniformMixture s Q) ≠ ∞ :=
  ne_top_of_le_ne_top (uniformMixture_klDiv_rhs_ne_top hs P hfin)
    (klDiv_uniformMixture_right_le hs P hQ)

/-- Real-valued convexity of relative entropy in its second argument for `uniformMixture`. -/
theorem toReal_klDiv_uniformMixture_right_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (P : Measure Ω) [IsFiniteMeasure P] {Q : ι → Measure Ω} (hQ : ∀ j ∈ s, IsFiniteMeasure (Q j))
    (hfin : ∀ j ∈ s, klDiv P (Q j) ≠ ∞) :
    (klDiv P (uniformMixture s Q)).toReal ≤ (s.card : ℝ)⁻¹ * ∑ j ∈ s, (klDiv P (Q j)).toReal := by
  have hle := ENNReal.toReal_mono (uniformMixture_klDiv_rhs_ne_top hs P hfin)
    (klDiv_uniformMixture_right_le hs P hQ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hfin] at hle

/-- `Fin r` uniform-sum convexity of relative entropy in its second argument (`0 < r`). -/
theorem klDiv_fin_uniform_sum_right_le {r : ℕ} (hr : 0 < r) (P : Measure Ω) [IsFiniteMeasure P]
    (Q : Fin r → Measure Ω) [∀ j, IsFiniteMeasure (Q j)] :
    klDiv P ((r : ℝ≥0∞)⁻¹ • ∑ j : Fin r, Q j) ≤ (r : ℝ≥0∞)⁻¹ * ∑ j : Fin r, klDiv P (Q j) := by
  simpa [uniformMixture_def] using klDiv_uniformMixture_right_le (s := Finset.univ)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩ P (Q := Q) fun _ _ ↦ inferInstance

/-- Real-valued `Fin r` uniform-sum convexity of relative entropy in its second argument. -/
theorem toReal_klDiv_fin_uniform_sum_right_le {r : ℕ} (hr : 0 < r) (P : Measure Ω)
    [IsFiniteMeasure P] (Q : Fin r → Measure Ω) [∀ j, IsFiniteMeasure (Q j)]
    (hfin : ∀ j : Fin r, klDiv P (Q j) ≠ ∞) :
    (klDiv P ((r : ℝ≥0∞)⁻¹ • ∑ j : Fin r, Q j)).toReal ≤
      (r : ℝ)⁻¹ * ∑ j : Fin r, (klDiv P (Q j)).toReal := by
  simpa [uniformMixture_def] using toReal_klDiv_uniformMixture_right_le (s := Finset.univ)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩ P (Q := Q) (fun _ _ ↦ inferInstance) fun j _ ↦ hfin j

end ProductAndMixture

section DisjointAndDiscreteFano

private lemma sum_mul_log_div_le_of_zero_imp {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {B : ℝ}
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb_sum : ∑ j ∈ s, b j ≤ B) (hB : 0 < B)
    (hz : ∀ j ∈ s, b j = 0 → a j = 0) :
    (∑ j ∈ s, a j) * Real.log ((∑ j ∈ s, a j) / B) ≤ ∑ j ∈ s, a j * Real.log (a j / b j) := by
  classical
  set sPos : Finset ι := s.filter fun j ↦ 0 < b j
  have hzero : ∀ j ∈ s, j ∉ sPos → a j = 0 := fun j hj hjn ↦ hz j hj <| le_antisymm
    (by simp only [sPos, Finset.mem_filter, hj, true_and, not_lt] at hjn; exact hjn) (hb0 j hj)
  rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ 0 < b j) s) hzero,
    ← Finset.sum_subset (Finset.filter_subset (fun j ↦ 0 < b j) s) fun j hj hjn ↦ by
      rw [hzero j hj hjn, zero_mul]]
  have ha_pos : ∀ j ∈ sPos, 0 ≤ a j := fun j hj ↦ ha j (Finset.filter_subset _ _ hj)
  rcases (Finset.sum_nonneg ha_pos).eq_or_lt with hsum0 | hsum_pos
  · rw [← hsum0, zero_mul, Finset.sum_eq_zero fun j hj ↦ by
      rw [(Finset.sum_eq_zero_iff_of_nonneg ha_pos).mp hsum0.symm j hj, zero_mul]]
  · have hsPos_ne : sPos.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, Finset.sum_empty] at hsum_pos; exact lt_irrefl 0 hsum_pos
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hsum_pos hB)
      (div_le_div_of_nonneg_left hsum_pos.le
        (Finset.sum_pos (fun j hj ↦ (Finset.mem_filter.mp hj).2) hsPos_ne)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j hj _ ↦ hb0 j hj).trans hb_sum))) hsum_pos.le).trans
      (sum_mul_log_div_le hsPos_ne ha_pos fun j hj ↦ (Finset.mem_filter.mp hj).2)

private lemma pairwiseDisjoint_eq_fibers {Ω ι : Type*} (ψ : Ω → ι) :
    (Set.univ : Set ι).PairwiseDisjoint fun j ↦ {ω | ψ ω = j} :=
  fun _ _ _ _ hjk ↦ Set.disjoint_left.mpr fun _ hj hk ↦ hjk (hj.symm.trans hk)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Binary-entropy disjoint-event Fano inequality** for an anchor probability measure `Q`. -/
theorem fano_disjoint_events_binEntropy_le {ι : Type*} {s : Finset ι} (hs : 2 ≤ s.card)
    {A : ι → Set Ω} (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ j ∈ s, MeasurableSet (A j)) {P : ι → Measure Ω}
    (hP : ∀ j ∈ s, IsProbabilityMeasure (P j)) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hfin : ∀ j ∈ s, klDiv (P j) Q ≠ ∞) :
    let pBar := (∑ j ∈ s, (P j).real (A j)) / s.card
    pBar * Real.log s.card - Real.binEntropy pBar ≤
      (∑ j ∈ s, (klDiv (P j) Q).toReal) / s.card := by
  intro pBar
  let p : ι → ℝ := fun j ↦ (P j).real (A j); let q : ι → ℝ := fun j ↦ Q.real (A j)
  have hp0 : ∀ j ∈ s, 0 ≤ p j := fun _ _ ↦ measureReal_nonneg
  have hq0 : ∀ j ∈ s, 0 ≤ q j := fun _ _ ↦ measureReal_nonneg
  have hp1 : ∀ j ∈ s, p j ≤ 1 := fun j hj ↦ by
    have := hP j hj; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hq1 : ∀ j ∈ s, q j ≤ 1 := fun _ _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hbin : ∀ j (hj : j ∈ s),
      binaryKL ⟨p j, hp0 j hj, hp1 j hj⟩ ⟨q j, hq0 j hj, hq1 j hj⟩ ≤ klDiv (P j) Q :=
    fun j hj ↦ by have := hP j hj; exact binaryKL_measureReal_le_klDiv (P j) Q (hmeas j hj)
  have hz0 : ∀ j ∈ s, q j = 0 → p j = 0 := fun j hj hqj ↦ by_contra fun hpj ↦ by
    have hle := hbin j hj
    rw [show (⟨q j, hq0 j hj, hq1 j hj⟩ : unitInterval) = 0 from Subtype.ext hqj,
      binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hpj] at hle
    exact hfin j hj (top_le_iff.mp hle)
  have hz1 : ∀ j ∈ s, q j = 1 → p j = 1 := fun j hj hqj ↦ by_contra fun hpj ↦ by
    have hle := hbin j hj
    rw [show (⟨q j, hq0 j hj, hq1 j hj⟩ : unitInterval) = 1 from Subtype.ext hqj,
      binaryKL_one_right, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hpj] at hle
    exact hfin j hj (top_le_iff.mp hle)
  have hkl_term : ∀ j ∈ s, p j * Real.log (p j / q j) +
      (1 - p j) * Real.log ((1 - p j) / (1 - q j)) ≤ (klDiv (P j) Q).toReal := fun j hj ↦ by
    rcases (hq0 j hj).eq_or_lt with hq0' | hq_pos
    · rw [hz0 j hj hq0'.symm, ← hq0']; simp [ENNReal.toReal_nonneg]
    · rcases (hq1 j hj).eq_or_lt with hq1' | hq_lt1
      · rw [hz1 j hj hq1', hq1']; simp [ENNReal.toReal_nonneg]
      · have hle := hbin j hj
        rw [binaryKL_of_pos_of_lt_one ⟨p j, hp0 j hj, hp1 j hj⟩ hq_pos hq_lt1] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal (hfin j hj)).mp hle
  have hc_pos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have ht1 := sum_mul_log_div_le_of_zero_imp hp0 hq0
    ((sum_measureReal_le_measureReal_univ hmeas hdisj).trans_eq probReal_univ) zero_lt_one hz0
  have ht2 := sum_mul_log_div_le_of_zero_imp (fun j hj ↦ sub_nonneg.mpr (hp1 j hj))
    (fun j hj ↦ sub_nonneg.mpr (hq1 j hj))
    ((Finset.sum_le_sum (f := fun j ↦ 1 - q j) (g := fun _ ↦ (1 : ℝ))
      fun j hj ↦ sub_le_self 1 (hq0 j hj)).trans_eq (by simp)) hc_pos
    fun j hj h ↦ by rw [hz1 j hj (by linarith), sub_self]
  have hsum_p : ∑ j ∈ s, p j = s.card * pBar := (mul_div_cancel₀ _ hc_pos.ne').symm
  have hsum_1p : ∑ j ∈ s, (1 - p j) = s.card * (1 - pBar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_p]; ring
  have hmain := (add_le_add ht1 ht2).trans_eq (Finset.sum_add_distrib.symm) |>.trans
    (Finset.sum_le_sum hkl_term)
  rw [div_one, hsum_p, hsum_1p, mul_div_cancel_left₀ _ hc_pos.ne', show
    (s.card * pBar) * Real.log (s.card * pBar) =
      s.card * (pBar * Real.log s.card + pBar * Real.log pBar) by
    by_cases h0 : pBar = 0 <;> [simp [h0]; (rw [Real.log_mul hc_pos.ne' h0]; ring)]] at hmain
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  linarith [(le_div_iff₀ hc_pos).mpr (by linarith :
    (pBar * Real.log s.card + pBar * Real.log pBar + (1 - pBar) * Real.log (1 - pBar)) *
      s.card ≤ ∑ j ∈ s, (klDiv (P j) Q).toReal)]

/-- Disjoint-event average miss-probability Fano lower bound against an anchor `Q`. -/
theorem fano_disjoint_events_avg_compl_ge {ι : Type*} {s : Finset ι} (hs : 2 ≤ s.card)
    {A : ι → Set Ω} (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ j ∈ s, MeasurableSet (A j)) {P : ι → Measure Ω}
    (hP : ∀ j ∈ s, IsProbabilityMeasure (P j)) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hfin : ∀ j ∈ s, klDiv (P j) Q ≠ ∞) :
    1 - ((∑ j ∈ s, (klDiv (P j) Q).toReal) / s.card + Real.log 2) / Real.log s.card ≤
      (∑ j ∈ s, (P j).real (A j)ᶜ) / s.card := by
  have hbin := fano_disjoint_events_binEntropy_le hs hdisj hmeas hP Q hfin
  have hle2 := Real.binEntropy_le_log_two (p := (∑ j ∈ s, (P j).real (A j)) / s.card)
  have hlog_pos : 0 < Real.log s.card := Real.log_pos (by exact_mod_cast (by omega : 1 < s.card))
  have hc_pos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have hcompl : (∑ j ∈ s, (P j).real (A j)ᶜ) / s.card =
      1 - (∑ j ∈ s, (P j).real (A j)) / s.card := by
    rw [Finset.sum_congr rfl fun j hj ↦ (have := hP j hj; probReal_compl_eq_one_sub (hmeas j hj)),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hc_pos.ne']
  have hp_le : (∑ j ∈ s, (P j).real (A j)) / s.card ≤
      ((∑ j ∈ s, (klDiv (P j) Q).toReal) / s.card + Real.log 2) / Real.log s.card :=
    (le_div_iff₀ hlog_pos).mpr (by linarith)
  linarith

/-- `Fin r` disjoint-event worst-case miss-probability Fano lower bound against an anchor `Q`. -/
theorem fano_fin_disjoint_events_max_compl_ge {r : ℕ} (hr : 2 ≤ r) {A : Fin r → Set Ω}
    (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint A)
    (hmeas : ∀ j : Fin r, MeasurableSet (A j)) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hfin : ∀ j : Fin r, klDiv (P j) Q ≠ ∞) :
    1 - ((∑ j : Fin r, (klDiv (P j) Q).toReal) / r + Real.log 2) / Real.log r ≤
      ⨆ j : Fin r, (P j).real (A j)ᶜ := by
  have havg := fano_disjoint_events_avg_compl_ge (s := Finset.univ) (by simpa using hr)
    (by simpa only [Finset.coe_univ] using hdisj) (fun j _ ↦ hmeas j)
    (fun _ _ ↦ inferInstance) Q (fun j _ ↦ hfin j)
  simp only [Finset.card_univ, Fintype.card_fin] at havg
  exact havg.trans <| (div_le_iff₀ (by exact_mod_cast (by omega : 0 < r) : (0 : ℝ) < r)).mpr <|
    (Finset.sum_le_sum fun j _ ↦ Finite.le_ciSup (fun k ↦ (P k).real (A k)ᶜ) j).trans_eq
      (by simp [mul_comm])

private lemma avg_toReal_klDiv_le_of_anchor {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    (Q : Measure Ω) {β : ℝ} (hβ : 0 ≤ β) (hkl : ∀ j : Fin r, klDiv (P j) Q ≤ ENNReal.ofReal β) :
    (∑ j : Fin r, (klDiv (P j) Q).toReal) / r ≤ β :=
  (div_le_iff₀ (by exact_mod_cast (by omega : 0 < r) : (0 : ℝ) < r)).mpr <|
    (Finset.sum_le_sum fun j _ ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl j)).trans_eq
      (ENNReal.toReal_ofReal hβ)).trans_eq (by simp [mul_comm])

private lemma klDiv_anchor_le_of_pairwise {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] {β : ℝ}
    (hkl : ∀ j j' : Fin r, j ≠ j' → klDiv (P j) (P j') ≤ ENNReal.ofReal β) :
    ∀ j : Fin r, klDiv (P j) (P ⟨0, by omega⟩) ≤ ENNReal.ofReal β := fun j ↦ by
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj; rw [klDiv_self]; exact zero_le
  · exact hkl j ⟨0, by omega⟩ hj

/-- **Average discrete Fano error lower bound** against an anchor `Q`. -/
theorem fano_discrete_error_avg_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hfin : ∀ j : Fin r, klDiv (P j) Q ≠ ∞) {ψ : Ω → Fin r} (hψ : Measurable ψ) :
    1 - ((∑ j : Fin r, (klDiv (P j) Q).toReal) / r + Real.log 2) / Real.log r ≤
      (∑ j : Fin r, (P j).real {ω | ψ ω ≠ j}) / r := by
  simpa only [Finset.card_univ, Fintype.card_fin, Set.compl_ofPred] using
    fano_disjoint_events_avg_compl_ge (s := Finset.univ) (by simpa using hr)
      (A := fun j ↦ {ω | ψ ω = j})
      (by simpa only [Finset.coe_univ] using pairwiseDisjoint_eq_fibers ψ)
      (fun j _ ↦ hψ (measurableSet_singleton j)) (fun _ _ ↦ inferInstance) Q fun j _ ↦ hfin j

/-- **Discrete Fano error lower bound against an anchor measure `Q`**. -/
theorem fano_discrete_error_lower_bound_of_anchor {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure Ω) [IsProbabilityMeasure Q] {β : ℝ}
    (hβ : 0 ≤ β) (hkl : ∀ j : Fin r, klDiv (P j) Q ≤ ENNReal.ofReal β) {ψ : Ω → Fin r}
    (hψ : Measurable ψ) :
    1 - (β + Real.log 2) / Real.log r ≤ ⨆ j : Fin r, (P j).real {ω | ψ ω ≠ j} := by
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hd_le := avg_toReal_klDiv_le_of_anchor hr P Q hβ hkl
  exact (show 1 - (β + Real.log 2) / Real.log r ≤
      1 - ((∑ j : Fin r, (klDiv (P j) Q).toReal) / r + Real.log 2) / Real.log r by gcongr).trans
    (fano_fin_disjoint_events_max_compl_ge hr (pairwiseDisjoint_eq_fibers ψ)
      (fun j ↦ hψ (measurableSet_singleton j)) P Q
      fun j ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j))

/-- **Discrete Fano error lower bound (pairwise KL form)**. -/
theorem fano_discrete_error_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ j j' : Fin r, j ≠ j' → klDiv (P j) (P j') ≤ ENNReal.ofReal β) {ψ : Ω → Fin r}
    (hψ : Measurable ψ) :
    1 - (β + Real.log 2) / Real.log r ≤ ⨆ j : Fin r, (P j).real {ω | ψ ω ≠ j} :=
  fano_discrete_error_lower_bound_of_anchor hr P (P ⟨0, by omega⟩) hβ
    (klDiv_anchor_le_of_pairwise hr P hkl) hψ

/-- **Discrete Fano error lower bound (`.toReal` pairwise KL form)**. -/
theorem fano_discrete_error_lower_bound_of_toReal {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] {β : ℝ}
    (hkl : ∀ j j' : Fin r, klDiv (P j) (P j') ≠ ∞ ∧ (klDiv (P j) (P j')).toReal ≤ β)
    {ψ : Ω → Fin r} (hψ : Measurable ψ) :
    1 - (β + Real.log 2) / Real.log r ≤ ⨆ j : Fin r, (P j).real {ω | ψ ω ≠ j} :=
  fano_discrete_error_lower_bound hr P
    (ENNReal.toReal_nonneg.trans (hkl ⟨0, by omega⟩ ⟨0, by omega⟩).2)
    (fun j j' _ ↦ ENNReal.ofReal_toReal (hkl j j').1 ▸ ENNReal.ofReal_le_ofReal (hkl j j').2) hψ

/-- **Discrete Fano error lower bound via uniform mixture**. -/
theorem fano_discrete_error_lower_bound_of_uniformMixture {r : ℕ} (hr : 2 ≤ r)
    (P : Fin r → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (hfin : ∀ j j' : Fin r, klDiv (P j) (P j') ≠ ∞) {ψ : Ω → Fin r} (hψ : Measurable ψ) :
    1 - ((∑ j : Fin r, ∑ j' : Fin r, (klDiv (P j) (P j')).toReal) / (r : ℝ) ^ 2 + Real.log 2) /
        Real.log r ≤
      (∑ j : Fin r, (P j).real {ω | ψ ω ≠ j}) / r := by
  have hs : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Qbar : Measure Ω := uniformMixture Finset.univ P
  have : IsProbabilityMeasure Qbar := isProbabilityMeasure_uniformMixture hs fun _ _ ↦ inferInstance
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hmix_le : (∑ j : Fin r, (klDiv (P j) Qbar).toReal) / r ≤
      (∑ j : Fin r, ∑ j' : Fin r, (klDiv (P j) (P j')).toReal) / (r : ℝ) ^ 2 := by
    rw [show (∑ j : Fin r, ∑ j' : Fin r, (klDiv (P j) (P j')).toReal) / (r : ℝ) ^ 2 =
      (∑ j : Fin r, (r : ℝ)⁻¹ * ∑ j' : Fin r, (klDiv (P j) (P j')).toReal) / r by
        rw [← Finset.mul_sum, inv_mul_eq_div, div_div, sq]]
    gcongr with j _
    simpa only [Finset.card_univ, Fintype.card_fin] using toReal_klDiv_uniformMixture_right_le
      hs (P j) (fun _ _ ↦ inferInstance) fun j' _ ↦ hfin j j'
  exact (show 1 - ((∑ j : Fin r, ∑ j' : Fin r, (klDiv (P j) (P j')).toReal) / (r : ℝ) ^ 2 +
        Real.log 2) / Real.log r ≤
      1 - ((∑ j : Fin r, (klDiv (P j) Qbar).toReal) / r + Real.log 2) / Real.log r by gcongr).trans
    (fano_discrete_error_avg_lower_bound hr P Qbar (fun j ↦
      klDiv_uniformMixture_right_ne_top hs (P j) (fun _ _ ↦ inferInstance) fun j' _ ↦ hfin j j')
      hψ)

end DisjointAndDiscreteFano

section ExcessLossAndMetricFano

private lemma pairwiseDisjoint_excess_sublevel {Ω Θ : Type*} {r : ℕ} {L : Fin r → Θ → ℝ≥0∞}
    {α : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ j j' : Fin r, ∀ g : Θ, j ≠ j' → ENNReal.ofReal α ≤ L j g + L j' g)
    (θ_hat : Ω → Θ) :
    (Set.univ : Set (Fin r)).PairwiseDisjoint
      fun j ↦ {ω | L j (θ_hat ω) < ENNReal.ofReal (α / 2)} := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun ω hj hj' ↦
    ((by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] :
      ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) = ENNReal.ofReal α) ▸
        ENNReal.add_lt_add hj hj').not_ge (hsep _ _ (θ_hat ω) hne)

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- **Unconditional `ℝ≥0∞` generalized excess-loss Fano lower bound** (no integrability). -/
theorem fano_excess_loss_lintegral_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hfin : ∀ j : Fin r, klDiv (P j) Q ≠ ∞) (L : Fin r → Θ → ℝ≥0∞) (θ_hat : Ω → Θ)
    (hmeas : ∀ j : Fin r, Measurable fun ω ↦ L j (θ_hat ω)) {α : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ j j' : Fin r, ∀ g : Θ, j ≠ j' → ENNReal.ofReal α ≤ L j g + L j' g) :
    ENNReal.ofReal ((α / 2) *
        (1 - ((∑ j : Fin r, (klDiv (P j) Q).toReal) / r + Real.log 2) / Real.log r)) ≤
      ⨆ j : Fin r, ∫⁻ ω, L j (θ_hat ω) ∂(P j) := by
  let A : Fin r → Set Ω := fun j ↦ {ω | L j (θ_hat ω) < ENNReal.ofReal (α / 2)}
  have hmax := fano_fin_disjoint_events_max_compl_ge hr
    (pairwiseDisjoint_excess_sublevel hα hsep θ_hat)
    (fun j ↦ measurableSet_lt (hmeas j) measurable_const) P Q hfin
  set c := 1 - ((∑ j : Fin r, (klDiv (P j) Q).toReal) / r + Real.log 2) / Real.log r
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc)]
    exact zero_le
  · have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finite.le_ciSup_iff.mp hmax
    have hlin : ENNReal.ofReal ((α / 2) * (P j₀).real (A j₀)ᶜ) ≤ ∫⁻ ω, L j₀ (θ_hat ω) ∂(P j₀) := by
      rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal (measure_ne_top _ _),
        ← lintegral_indicator_const (measurableSet_lt (hmeas j₀) measurable_const).compl]
      refine lintegral_mono fun ω ↦ ?_
      simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      split_ifs with hω <;> [exact hω; exact zero_le]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hj₀ (by positivity))).trans
      (hlin.trans (le_iSup (fun j ↦ ∫⁻ ω, L j (θ_hat ω) ∂(P j)) j₀))

private lemma fano_real_risk_from_lintegral {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    (L : Fin r → Θ → ℝ) (θ_hat : Ω → Θ) (hL_nn : ∀ j : Fin r, ∀ g : Θ, 0 ≤ L j g)
    (hint : ∀ j : Fin r, Integrable (fun ω ↦ L j (θ_hat ω)) (P j)) {B : ℝ}
    (hbound : ENNReal.ofReal B ≤ ⨆ j : Fin r, ∫⁻ ω, ENNReal.ofReal (L j (θ_hat ω)) ∂(P j)) :
    B ≤ ⨆ j : Fin r, ∫ ω, L j (θ_hat ω) ∂(P j) := by
  have hbdd : BddAbove (Set.range fun j : Fin r ↦ ∫ ω, L j (θ_hat ω) ∂(P j)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  refine (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg fun _ ↦ hL_nn _ _).trans
    (le_ciSup hbdd ⟨0, by omega⟩))).mp (hbound.trans (iSup_le fun j ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint j)
    (Filter.Eventually.of_forall fun _ ↦ hL_nn j _)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)

/-- **Generalized excess-loss Fano lower bound (anchor form)**. -/
theorem fano_excess_loss_lower_bound_of_anchor {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (L : Fin r → Θ → ℝ) (θ_hat : Ω → Θ) (hL_nn : ∀ j : Fin r, ∀ g : Θ, 0 ≤ L j g)
    (hmeas : ∀ j : Fin r, Measurable fun ω ↦ L j (θ_hat ω))
    (hint : ∀ j : Fin r, Integrable (fun ω ↦ L j (θ_hat ω)) (P j)) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hsep : ∀ j j' : Fin r, ∀ g : Θ, j ≠ j' → α ≤ L j g + L j' g)
    (hkl : ∀ j : Fin r, klDiv (P j) Q ≤ ENNReal.ofReal β) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤ ⨆ j : Fin r, ∫ ω, L j (θ_hat ω) ∂(P j) := by
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hd_le := avg_toReal_klDiv_le_of_anchor hr P Q hβ hkl
  exact fano_real_risk_from_lintegral hr P L θ_hat hL_nn hint <|
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))).trans <|
      fano_excess_loss_lintegral_lower_bound hr P Q
        (fun j ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j))
        (fun j g ↦ ENNReal.ofReal (L j g)) θ_hat (fun j ↦ (hmeas j).ennreal_ofReal) hα
        fun j j' g hne ↦ (ENNReal.ofReal_add (hL_nn j g) (hL_nn j' g)).symm ▸
          ENNReal.ofReal_le_ofReal (hsep j j' g hne)

/-- **Generalized excess-loss Fano lower bound (pairwise KL form)**. -/
theorem fano_excess_loss_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (L : Fin r → Θ → ℝ) (θ_hat : Ω → Θ)
    (hL_nn : ∀ j : Fin r, ∀ g : Θ, 0 ≤ L j g)
    (hmeas : ∀ j : Fin r, Measurable fun ω ↦ L j (θ_hat ω))
    (hint : ∀ j : Fin r, Integrable (fun ω ↦ L j (θ_hat ω)) (P j)) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hsep : ∀ j j' : Fin r, ∀ g : Θ, j ≠ j' → α ≤ L j g + L j' g)
    (hkl : ∀ j j' : Fin r, j ≠ j' → klDiv (P j) (P j') ≤ ENNReal.ofReal β) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤ ⨆ j : Fin r, ∫ ω, L j (θ_hat ω) ∂(P j) :=
  fano_excess_loss_lower_bound_of_anchor hr P (P ⟨0, by omega⟩) L θ_hat hL_nn hmeas hint hα hβ
    hsep (klDiv_anchor_le_of_pairwise hr P hkl)

/-- **Generalized Fano minimax lower bound (pairwise KL form)**. -/
theorem fano_minimax_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (d : Θ → Θ → ℝ) (hd_nn : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (θ : Fin r → Θ)
    (θ_hat : Ω → Θ) (hmeas : ∀ j : Fin r, Measurable fun ω ↦ d (θ j) (θ_hat ω))
    (hint : ∀ j : Fin r, Integrable (fun ω ↦ d (θ j) (θ_hat ω)) (P j)) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hsep : ∀ j j' : Fin r, j ≠ j' → α ≤ d (θ j) (θ j'))
    (hkl : ∀ j j' : Fin r, j ≠ j' → klDiv (P j) (P j') ≤ ENNReal.ofReal β) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤
      ⨆ j : Fin r, ∫ ω, d (θ j) (θ_hat ω) ∂(P j) :=
  fano_excess_loss_lower_bound hr P (fun j g ↦ d (θ j) g) θ_hat
    (fun j g ↦ hd_nn (θ j) g) hmeas hint hα hβ (fun j j' g hne ↦
      (hsep j j' hne).trans ((hd_tri (θ j) g (θ j')).trans_eq (by rw [hd_symm g (θ j')]))) hkl

/-- **Generalized Fano minimax lower bound (`.toReal` pairwise KL form)**. -/
theorem fano_minimax_lower_bound_of_toReal {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (d : Θ → Θ → ℝ) (hd_nn : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (θ : Fin r → Θ)
    (θ_hat : Ω → Θ) (hmeas : ∀ j : Fin r, Measurable fun ω ↦ d (θ j) (θ_hat ω))
    (hint : ∀ j : Fin r, Integrable (fun ω ↦ d (θ j) (θ_hat ω)) (P j)) {α β : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ j j' : Fin r, j ≠ j' → α ≤ d (θ j) (θ j'))
    (hkl : ∀ j j' : Fin r, klDiv (P j) (P j') ≠ ∞ ∧ (klDiv (P j) (P j')).toReal ≤ β) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤
      ⨆ j : Fin r, ∫ ω, d (θ j) (θ_hat ω) ∂(P j) :=
  fano_minimax_lower_bound hr P d hd_nn hd_symm hd_tri θ θ_hat hmeas hint hα
    (ENNReal.toReal_nonneg.trans (hkl ⟨0, by omega⟩ ⟨0, by omega⟩).2) hsep fun j j' _ ↦
    ENNReal.ofReal_toReal (hkl j j').1 ▸ ENNReal.ofReal_le_ofReal (hkl j j').2

/-- **Unconditional `ℝ≥0∞` semimetric Fano minimax lower bound** (no integrability). -/
theorem fano_minimax_lintegral_lower_bound {r : ℕ} (hr : 2 ≤ r) (P : Fin r → Measure Ω)
    [∀ j, IsProbabilityMeasure (P j)] (d : Θ → Θ → ℝ) (hd_nn : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (θ : Fin r → Θ)
    (θ_hat : Ω → Θ) (hmeas : ∀ j : Fin r, Measurable fun ω ↦ d (θ j) (θ_hat ω)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsep : ∀ j j' : Fin r, j ≠ j' → α ≤ d (θ j) (θ j'))
    (hkl : ∀ j j' : Fin r, j ≠ j' → klDiv (P j) (P j') ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * (1 - (β + Real.log 2) / Real.log r)) ≤
      ⨆ j : Fin r, ∫⁻ ω, ENNReal.ofReal (d (θ j) (θ_hat ω)) ∂(P j) := by
  have hanc := klDiv_anchor_le_of_pairwise hr P hkl
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hd_le := avg_toReal_klDiv_le_of_anchor hr P (P ⟨0, by omega⟩) hβ hanc
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))).trans <|
    fano_excess_loss_lintegral_lower_bound hr P (P ⟨0, by omega⟩)
      (fun j ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hanc j))
      (fun j g ↦ ENNReal.ofReal (d (θ j) g)) θ_hat (fun j ↦ (hmeas j).ennreal_ofReal) hα
      fun j j' g hne ↦ (ENNReal.ofReal_add (hd_nn _ _) (hd_nn _ _)).symm ▸
        ENNReal.ofReal_le_ofReal ((hsep j j' hne).trans ((hd_tri (θ j) g (θ j')).trans_eq
          (by rw [hd_symm g (θ j')])))

end ExcessLossAndMetricFano

section LeCamTwoPoint

variable {Ω Θ : Type*} [MeasurableSpace Ω]

private lemma restrict_le_of_rnDeriv_le (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {t : Set Ω} (ht : MeasurableSet t)
    (hle : ∀ x ∈ t, P₀.rnDeriv (P₀ + P₁) x ≤ P₁.rnDeriv (P₀ + P₁) x) :
    P₀.restrict t ≤ P₁.restrict t := Measure.le_iff.mpr fun u hu ↦ by
  rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
    ← Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right P₁) (hu.inter ht),
    ← Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right' P₀) (hu.inter ht)]
  exact setLIntegral_mono (P₁.measurable_rnDeriv (P₀ + P₁)) fun x hx ↦ hle x hx.2

private lemma overlapMeasure_le_and_real_univ (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    let ρ := P₀ + P₁; let s := {ω | P₀.rnDeriv ρ ω ≤ P₁.rnDeriv ρ ω}
    let μ := P₀.restrict s + P₁.restrict sᶜ
    MeasurableSet s ∧ μ ≤ P₀ ∧ μ ≤ P₁ ∧ μ.real univ = P₀.real s + P₁.real sᶜ ∧
      1 - tvDist P₀ P₁ / 2 ≤ μ.real univ := by
  intro ρ s μ
  have hs : MeasurableSet s := measurableSet_le (P₀.measurable_rnDeriv ρ) (P₁.measurable_rnDeriv ρ)
  have h01 : P₀.restrict s ≤ P₁.restrict s :=
    restrict_le_of_rnDeriv_le P₀ P₁ hs fun _ hx ↦ hx
  have h10 : P₁.restrict sᶜ ≤ P₀.restrict sᶜ :=
    restrict_le_of_rnDeriv_le P₁ P₀ hs.compl fun _ hx ↦ by
      rw [add_comm P₁ P₀]; exact le_of_not_ge hx
  have hle₀ : μ ≤ P₀ := (add_le_add le_rfl h10).trans_eq (Measure.restrict_add_restrict_compl hs)
  have hle₁ : μ ≤ P₁ := (add_le_add h01 le_rfl).trans_eq (Measure.restrict_add_restrict_compl hs)
  have hreal : μ.real univ = P₀.real s + P₁.real sᶜ := by
    simp only [μ, measureReal_def, add_apply, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.toReal_add (measure_ne_top P₀ s) (measure_ne_top P₁ sᶜ)
  have htv_sum := tvDist_restrict_add_compl (μ := P₀) (ν := P₁) hs
  have hrr (ν : Measure Ω) (t : Set Ω) : (ν.restrict t).real univ = ν.real t := by
    simp [measureReal_def, Measure.restrict_apply .univ]
  rw [tvDist_of_le h01, tvDist_of_ge h10, hrr, hrr, hrr, hrr] at htv_sum
  exact ⟨hs, hle₀, hle₁, hreal, by
    linarith [probReal_compl_eq_one_sub (μ := P₀) hs, probReal_compl_eq_one_sub (μ := P₁) hs]⟩

/-- **Two-point Le Cam total-variation lower bound**. -/
theorem le_cam_two_point_tv_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : Θ → ℝ) (θ_hat : Ω → Θ) (hL₀ : ∀ g : Θ, 0 ≤ L₀ g)
    (hL₁ : ∀ g : Θ, 0 ≤ L₁ g) {α : ℝ} (hsep : ∀ g : Θ, α ≤ L₀ g + L₁ g)
    (hint₀ : Integrable (fun ω ↦ L₀ (θ_hat ω)) P₀)
    (hint₁ : Integrable (fun ω ↦ L₁ (θ_hat ω)) P₁) :
    (α / 2) * (1 - tvDist P₀ P₁ / 2) ≤ max (∫ ω, L₀ (θ_hat ω) ∂P₀) (∫ ω, L₁ (θ_hat ω) ∂P₁) := by
  obtain ⟨_, hle₀, hle₁, _, htv⟩ := overlapMeasure_le_and_real_univ P₀ P₁
  rcases le_or_gt α 0 with hα | hα
  · have h := tvDist_le_add (μ := P₀) (ν := P₁); rw [probReal_univ, probReal_univ] at h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (by linarith))).trans
      ((integral_nonneg fun _ ↦ hL₀ _).trans (le_max_left _ _))
  · let s := {ω | P₀.rnDeriv (P₀ + P₁) ω ≤ P₁.rnDeriv (P₀ + P₁) ω}
    let μ := P₀.restrict s + P₁.restrict sᶜ
    have : IsFiniteMeasure μ := isFiniteMeasure_of_le P₀ hle₀
    have h0 := hint₀.mono_measure hle₀; have h1 := hint₁.mono_measure hle₁
    have hsum_int : α * μ.real univ ≤ ∫ ω, L₀ (θ_hat ω) ∂P₀ + ∫ ω, L₁ (θ_hat ω) ∂P₁ := calc
      _ = ∫ _ω, α ∂μ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (L₀ (θ_hat ω) + L₁ (θ_hat ω)) ∂μ :=
          integral_mono (integrable_const α) (h0.add h1) fun ω ↦ hsep (θ_hat ω)
      _ = ∫ ω, L₀ (θ_hat ω) ∂μ + ∫ ω, L₁ (θ_hat ω) ∂μ := integral_add h0 h1
      _ ≤ _ := add_le_add
          (integral_mono_measure hle₀ (Filter.Eventually.of_forall fun _ ↦ hL₀ _) hint₀)
          (integral_mono_measure hle₁ (Filter.Eventually.of_forall fun _ ↦ hL₁ _) hint₁)
    linarith [mul_le_mul_of_nonneg_left htv (by positivity : 0 ≤ α / 2),
      le_max_left (∫ ω, L₀ (θ_hat ω) ∂P₀) (∫ ω, L₁ (θ_hat ω) ∂P₁),
      le_max_right (∫ ω, L₀ (θ_hat ω) ∂P₀) (∫ ω, L₁ (θ_hat ω) ∂P₁)]

private lemma one_sub_sqrt_one_sub_exp_nonneg (x : ℝ) : 0 ≤ 1 - √(1 - Real.exp (-x)) := by
  linarith [Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-x)] : 1 - Real.exp (-x) ≤ 1)]

/-- **Two-point Le Cam Bretagnolle–Huber lower bound**. -/
theorem le_cam_two_point_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : Θ → ℝ) (θ_hat : Ω → Θ) (hL₀ : ∀ g : Θ, 0 ≤ L₀ g)
    (hL₁ : ∀ g : Θ, 0 ≤ L₁ g) {α : ℝ} (hsep : ∀ g : Θ, α ≤ L₀ g + L₁ g) (hfin : klDiv P₀ P₁ ≠ ∞)
    (hint₀ : Integrable (fun ω ↦ L₀ (θ_hat ω)) P₀)
    (hint₁ : Integrable (fun ω ↦ L₁ (θ_hat ω)) P₁) :
    (α / 2) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) ≤
      max (∫ ω, L₀ (θ_hat ω) ∂P₀) (∫ ω, L₁ (θ_hat ω) ∂P₁) := by
  rcases le_or_gt α 0 with hα | hα
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (one_sub_sqrt_one_sub_exp_nonneg _)).trans
      ((integral_nonneg fun _ ↦ hL₀ _).trans (le_max_left _ _))
  · have htv_le : tvDist P₀ P₁ / 2 ≤ √(1 - Real.exp (-(klDiv P₀ P₁).toReal)) :=
      Real.le_sqrt_of_sq_le (by
        rw [div_pow]; linarith [tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin])
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
      (le_cam_two_point_tv_lower_bound P₀ P₁ L₀ L₁ θ_hat hL₀ hL₁ hsep hint₀ hint₁)

/-- **Two-point Le Cam exponential lower bound**. -/
theorem le_cam_two_point_exp_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : Θ → ℝ) (θ_hat : Ω → Θ) (hL₀ : ∀ g : Θ, 0 ≤ L₀ g)
    (hL₁ : ∀ g : Θ, 0 ≤ L₁ g) {α : ℝ} (hsep : ∀ g : Θ, α ≤ L₀ g + L₁ g) (hfin : klDiv P₀ P₁ ≠ ∞)
    (hint₀ : Integrable (fun ω ↦ L₀ (θ_hat ω)) P₀)
    (hint₁ : Integrable (fun ω ↦ L₁ (θ_hat ω)) P₁) :
    (α / 4) * Real.exp (-(klDiv P₀ P₁).toReal) ≤
      max (∫ ω, L₀ (θ_hat ω) ∂P₀) (∫ ω, L₁ (θ_hat ω) ∂P₁) := by
  set z := Real.exp (-(klDiv P₀ P₁).toReal)
  rcases le_or_gt α 0 with hα | hα
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le).trans
      ((integral_nonneg fun _ ↦ hL₀ _).trans (le_max_left _ _))
  · have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hsqrt_le : √(1 - z) ≤ 1 - 2⁻¹ * z :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg z]⟩
    exact (show (α / 4) * z ≤ (α / 2) * (1 - √(1 - z)) by
        rw [show (α / 4) * z = (α / 2) * (2⁻¹ * z) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
      (le_cam_two_point_lower_bound P₀ P₁ L₀ L₁ θ_hat hL₀ hL₁ hsep hfin hint₀ hint₁)

/-- **Unconditional `ℝ≥0∞` two-point Le Cam lower bound** (no integrability). -/
theorem le_cam_two_point_lintegral_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : Θ → ℝ≥0∞) (θ_hat : Ω → Θ) {α : ℝ}
    (hsep : ∀ g : Θ, ENNReal.ofReal α ≤ L₀ g + L₁ g) (hfin : klDiv P₀ P₁ ≠ ∞)
    (hm₀ : AEMeasurable (fun ω ↦ L₀ (θ_hat ω)) P₀) :
    ENNReal.ofReal ((α / 2) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal)))) ≤
      max (∫⁻ ω, L₀ (θ_hat ω) ∂P₀) (∫⁻ ω, L₁ (θ_hat ω) ∂P₁) := by
  rcases le_or_gt α 0 with hα | hα
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (one_sub_sqrt_one_sub_exp_nonneg _))]; exact zero_le
  · set s := {ω | P₀.rnDeriv (P₀ + P₁) ω ≤ P₁.rnDeriv (P₀ + P₁) ω}
    set μ := P₀.restrict s + P₁.restrict sᶜ
    obtain ⟨hs, hle₀, hle₁, hreal, _⟩ := overlapMeasure_le_and_real_univ P₀ P₁
    have hbh := one_sub_sqrt_one_sub_exp_le_measureReal_compl_add (μ := P₀) (ν := P₁) hfin hs.compl
    rw [compl_compl, ← hreal] at hbh
    have : IsFiniteMeasure μ := isFiniteMeasure_of_le P₀ hle₀
    have hsum_lin : ENNReal.ofReal α * μ univ ≤ ∫⁻ ω, L₀ (θ_hat ω) ∂P₀ + ∫⁻ ω, L₁ (θ_hat ω) ∂P₁ :=
      calc _ = ∫⁻ _ω, ENNReal.ofReal α ∂μ := (lintegral_const (ENNReal.ofReal α)).symm
        _ ≤ ∫⁻ ω, (L₀ (θ_hat ω) + L₁ (θ_hat ω)) ∂μ := lintegral_mono fun ω ↦ hsep (θ_hat ω)
        _ = ∫⁻ ω, L₀ (θ_hat ω) ∂μ + ∫⁻ ω, L₁ (θ_hat ω) ∂μ :=
            lintegral_add_left' (hm₀.mono_measure hle₀) _
        _ ≤ _ := add_le_add (lintegral_mono' hle₀ le_rfl) (lintegral_mono' hle₁ le_rfl)
    refine (show ENNReal.ofReal ((α / 2) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal)))) ≤
        ENNReal.ofReal (α / 2) * μ univ by
      rw [← ofReal_measureReal (measure_ne_top μ univ), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbh (by positivity))).trans ?_
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_ofNat, two_mul]
    exact hsum_lin.trans (add_le_add (le_max_left _ _) (le_max_right _ _))

/-- **Unconditional `ℝ≥0∞` two-point Le Cam lower bound for real-valued losses**. -/
theorem le_cam_two_point_ofReal_lintegral_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : Θ → ℝ) (θ_hat : Ω → Θ) (hL₀ : ∀ g : Θ, 0 ≤ L₀ g)
    (hL₁ : ∀ g : Θ, 0 ≤ L₁ g) {α : ℝ} (hsep : ∀ g : Θ, α ≤ L₀ g + L₁ g) (hfin : klDiv P₀ P₁ ≠ ∞)
    (hm₀ : AEMeasurable (fun ω ↦ L₀ (θ_hat ω)) P₀) :
    ENNReal.ofReal ((α / 2) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal)))) ≤
      max (∫⁻ ω, ENNReal.ofReal (L₀ (θ_hat ω)) ∂P₀)
        (∫⁻ ω, ENNReal.ofReal (L₁ (θ_hat ω)) ∂P₁) :=
  le_cam_two_point_lintegral_lower_bound P₀ P₁ (fun g ↦ ENNReal.ofReal (L₀ g))
    (fun g ↦ ENNReal.ofReal (L₁ g)) θ_hat
    (fun g ↦ (ENNReal.ofReal_add (hL₀ g) (hL₁ g)).symm ▸ ENNReal.ofReal_le_ofReal (hsep g))
    hfin hm₀.ennreal_ofReal

/-- **Two-point Le Cam semimetric lower bound**. -/
theorem le_cam_two_point_metric_lower_bound (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (d : Θ → Θ → ℝ) (hd_nn : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (θ₀ θ₁ : Θ)
    (θ_hat : Ω → Θ) {α : ℝ} (hsep : α ≤ d θ₀ θ₁) (hfin : klDiv P₀ P₁ ≠ ∞)
    (hint₀ : Integrable (fun ω ↦ d θ₀ (θ_hat ω)) P₀)
    (hint₁ : Integrable (fun ω ↦ d θ₁ (θ_hat ω)) P₁) :
    (α / 2) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) ≤
      max (∫ ω, d θ₀ (θ_hat ω) ∂P₀) (∫ ω, d θ₁ (θ_hat ω) ∂P₁) :=
  le_cam_two_point_lower_bound P₀ P₁ (fun g ↦ d θ₀ g) (fun g ↦ d θ₁ g) θ_hat
    (fun _ ↦ hd_nn _ _) (fun _ ↦ hd_nn _ _)
    (fun g ↦ hsep.trans ((hd_tri θ₀ g θ₁).trans_eq (by rw [hd_symm g θ₁]))) hfin hint₀ hint₁

end LeCamTwoPoint

section Witnesses

/-- Non-vacuity witness for `fano_minimax_lower_bound` on `Fin 3` with Dirac measures on `Bool`. -/
theorem fano_finThree_bernoulli_pos_witness (θ_hat : Bool → ℝ) :
    0 < (1 / 2 : ℝ) * (1 - Real.log 2 / Real.log (3 : ℕ)) ∧
      (1 / 2 : ℝ) * (1 - Real.log 2 / Real.log (3 : ℕ)) ≤
        ⨆ j : Fin 3, ∫ ω, dist (j.1 : ℝ) (θ_hat ω) ∂(Measure.dirac true : Measure Bool) := by
  refine ⟨mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num)))), ?_⟩
  simpa using fano_minimax_lower_bound (r := 3) (by omega)
    (fun _ : Fin 3 ↦ (Measure.dirac true : Measure Bool)) dist (fun _ _ ↦ dist_nonneg)
    (fun _ _ ↦ dist_comm _ _) dist_triangle (fun j : Fin 3 ↦ (j.1 : ℝ)) θ_hat
    (fun _ ↦ .of_discrete) (fun _ ↦ Integrable.of_finite) (α := 1) (β := 0) zero_le_one le_rfl
    (fun j j' hne ↦ by rw [Real.dist_eq]; fin_cases j <;> fin_cases j' <;> simp_all <;> norm_num)
    fun _ _ _ ↦ by rw [klDiv_self]; exact zero_le

/-- Non-vacuity witness for `le_cam_two_point_lower_bound` on Bernoulli measures on `Bool`. -/
theorem le_cam_two_point_bernoulli_pos_witness (θ_hat : Bool → ℝ) :
    let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
    let P₀ : Measure Bool := bernoulliMeasure true false 0
    let P₁ : Measure Bool := bernoulliMeasure true false q
    0 < klDiv P₀ P₁ ∧ klDiv P₀ P₁ ≠ ∞ ∧
      0 < (1 / 2 : ℝ) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) ∧
      (1 / 2 : ℝ) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) ≤
        max (∫ ω, dist (0 : ℝ) (θ_hat ω) ∂P₀) (∫ ω, dist (1 : ℝ) (θ_hat ω) ∂P₁) := by
  intro q P₀ P₁
  have hkl_val : klDiv P₀ P₁ = ENNReal.ofReal (Real.log 2) := by
    rw [← binaryKL_def, binaryKL_zero_left (q := q) (by norm_num [q]),
      show (1 : ℝ) - q = (2 : ℝ)⁻¹ by norm_num [q], Real.log_inv, neg_neg]
  have hpos : 0 < klDiv P₀ P₁ := hkl_val ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hfin : klDiv P₀ P₁ ≠ ∞ := hkl_val ▸ ENNReal.ofReal_ne_top
  have hbound : 0 < (1 / 2 : ℝ) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) := by
    rw [hkl_val, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log zero_lt_two]
    linarith [show √(1 - (2 : ℝ)⁻¹) < 1 by rw [Real.sqrt_lt' zero_lt_one]; norm_num]
  exact ⟨hpos, hfin, hbound, le_cam_two_point_metric_lower_bound P₀ P₁ dist (fun _ _ ↦ dist_nonneg)
    (fun _ _ ↦ dist_comm _ _) dist_triangle (0 : ℝ) 1 θ_hat (by rw [Real.dist_eq]; norm_num) hfin
    Integrable.of_finite Integrable.of_finite⟩

/-- Sharpness of `klDiv P₀ P₁ ≠ ∞` in `le_cam_two_point_lower_bound` on `Bool` Dirac laws. -/
theorem le_cam_two_point_sharpness_klDiv_top :
    let P₀ : Measure Bool := Measure.dirac false; let P₁ : Measure Bool := Measure.dirac true
    let L₀ : Bool → ℝ := fun b ↦ if b = false then 0 else 1
    let L₁ : Bool → ℝ := fun b ↦ if b = true then 0 else 1
    klDiv P₀ P₁ = ∞ ∧ max (∫ ω, L₀ (id ω) ∂P₀) (∫ ω, L₁ (id ω) ∂P₁) = 0 ∧
      max (∫ ω, L₀ (id ω) ∂P₀) (∫ ω, L₁ (id ω) ∂P₁) <
        (1 / 2 : ℝ) * (1 - √(1 - Real.exp (-(klDiv P₀ P₁).toReal))) := by
  intro P₀ P₁ L₀ L₁
  have htop : klDiv P₀ P₁ = ∞ := klDiv_of_not_ac fun hac ↦
    one_ne_zero ((by simp [P₀] : P₀ {false} = 1).symm.trans (hac (by simp [P₁])))
  exact ⟨htop, by simp [P₀, P₁, L₀, L₁], by simp [P₀, P₁, L₀, L₁, htop]⟩

end Witnesses

end InformationTheory
