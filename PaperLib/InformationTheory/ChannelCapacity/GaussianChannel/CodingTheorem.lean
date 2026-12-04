module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianChannel.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Random Gaussian Coding Theorem for Disturbed AWGN Channels

Direct random-coding theorem for real memoryless AWGN channels with bounded-energy disturbances,
via i.i.d.\ Gaussian codebooks, power-ball clipping, and Gaussian threshold decoding.

## Main declarations

* `PaperLib.InformationTheory.clipBlockWord`, `PaperLib.InformationTheory.gaussianThresholdScore`,
  `PaperLib.InformationTheory.gaussianThresholdDecode`,
  `PaperLib.InformationTheory.gaussianCodebookMeasure`,
  `PaperLib.InformationTheory.gaussianThresholdBlockCode`: clipping, threshold decoder, and
  codebook law.
* `PaperLib.InformationTheory.integral_exp_neg_sq_div_gaussianReal`,
  `PaperLib.InformationTheory.prob_gaussianThresholdScore_ge_le`,
  `PaperLib.InformationTheory.prob_gaussianThresholdScore_sub_ge_le`: MGF identity and
  false-alarm bounds.
* `PaperLib.InformationTheory.prob_sum_sq_gaussianReal_gt_le`,
  `PaperLib.InformationTheory.prob_sum_sq_gaussianReal_lt_le`: Chebyshev tails for Gaussian
  squares.
* `PaperLib.InformationTheory.gaussianThresholdScore_ge_of_bounds`,
  `PaperLib.InformationTheory.integral_disturbed_awgn_error_le`,
  `PaperLib.InformationTheory.tendsto_integral_disturbed_awgn_error_zero`,
  `PaperLib.InformationTheory.tendsto_integral_disturbed_awgn_avg_error_zero`: disturbed-AWGN
  bounds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace PaperLib.InformationTheory

/-! ### Power-ball clipping, threshold score, decoder, and codebook measure -/

section CodebookAndDecoder

/-- Euclidean power-ball clipping of `c : Fin m → ℝ` to block power budget `P`. -/
def clipBlockWord (m : ℕ) (P : ℝ) (c : Fin m → ℝ) : Fin m → ℝ :=
  if (∑ t : Fin m, (c t) ^ 2) ≤ (m : ℝ) * P then c else 0

/-- Definitional unfolding of `clipBlockWord`. -/
theorem clipBlockWord_def (m : ℕ) (P : ℝ) (c : Fin m → ℝ) :
    clipBlockWord m P c = if (∑ t : Fin m, (c t) ^ 2) ≤ (m : ℝ) * P then c else 0 := by
  rfl

/-- Evaluation of `clipBlockWord` on words within the block power budget. -/
@[simp]
theorem clipBlockWord_of_le {m : ℕ} {P : ℝ} {c : Fin m → ℝ}
    (hc : (∑ t : Fin m, (c t) ^ 2) ≤ (m : ℝ) * P) : clipBlockWord m P c = c := by
  rw [clipBlockWord_def]; split_ifs; rfl

/-- Borel measurability of `clipBlockWord m P` on `Fin m → ℝ`. -/
theorem measurable_clipBlockWord (m : ℕ) (P : ℝ) : Measurable (clipBlockWord m P) :=
  Measurable.ite (measurableSet_le (Finset.measurable_sum Finset.univ fun t _ ↦
    (measurable_pi_apply t).pow_const 2) measurable_const) measurable_id measurable_const

/-- Every clipped word satisfies `SatisfiesBlockPower m P` for `0 ≤ P`. -/
theorem satisfiesBlockPower_clipBlockWord {m : ℕ} {P : ℝ} (hP : 0 ≤ P) (c : Fin m → ℝ) :
    SatisfiesBlockPower m P (clipBlockWord m P c) := by
  rw [clipBlockWord_def]; split_ifs with hc
  · rw [satisfiesBlockPower_def]; exact hc
  · exact satisfiesBlockPower_zero m hP

/-- Mismatched Gaussian information-density threshold score of `c` and `y` at `(P', τ)`. -/
def gaussianThresholdScore (m : ℕ) (P' τ : ℝ) (c y : Fin m → ℝ) : ℝ :=
  (m : ℝ) / 2 * Real.log (1 + P' / τ) + (∑ t : Fin m, (y t) ^ 2) / (2 * (P' + τ)) -
    (∑ t : Fin m, (y t - c t) ^ 2) / (2 * τ)

/-- Definitional unfolding of `gaussianThresholdScore`. -/
theorem gaussianThresholdScore_def (m : ℕ) (P' τ : ℝ) (c y : Fin m → ℝ) :
    gaussianThresholdScore m P' τ c y = (m : ℝ) / 2 * Real.log (1 + P' / τ) +
      (∑ t : Fin m, (y t) ^ 2) / (2 * (P' + τ)) - (∑ t : Fin m, (y t - c t) ^ 2) / (2 * τ) := by
  rfl

private lemma measurable_gaussianThresholdScore_comp {α : Type*} [MeasurableSpace α]
    (m : ℕ) (P' τ : ℝ) {c y : α → (Fin m → ℝ)} (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun a ↦ gaussianThresholdScore m P' τ (c a) (y a)) := by
  simp_rw [gaussianThresholdScore_def]
  exact (measurable_const.add ((Finset.measurable_sum Finset.univ fun t _ ↦
    ((measurable_pi_apply t).comp hy).pow_const 2).div_const _)).sub
    ((Finset.measurable_sum Finset.univ fun t _ ↦
      (((measurable_pi_apply t).comp hy).sub ((measurable_pi_apply t).comp hc)).pow_const
        2).div_const _)

/-- Joint Borel measurability of `gaussianThresholdScore m P' τ` on the product space. -/
theorem measurable_gaussianThresholdScore_prod (m : ℕ) (P' τ : ℝ) :
    Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ gaussianThresholdScore m P' τ p.1 p.2) :=
  measurable_gaussianThresholdScore_comp m P' τ measurable_fst measurable_snd

/-- Borel measurability of `gaussianThresholdScore m P' τ c` in `y : Fin m → ℝ`. -/
theorem measurable_gaussianThresholdScore (m : ℕ) (P' τ : ℝ) (c : Fin m → ℝ) :
    Measurable (gaussianThresholdScore m P' τ c) :=
  measurable_gaussianThresholdScore_comp m P' τ measurable_const measurable_id

/-- Unique-threshold decoder returning the unique index `j` with
`(m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C j) y`, or `0` otherwise. -/
def gaussianThresholdDecode (m M : ℕ) [NeZero M] (P' τ R : ℝ)
    (C : Fin M → (Fin m → ℝ)) (y : Fin m → ℝ) : Fin M :=
  let s : Finset (Fin M) :=
    Finset.univ.filter (fun j : Fin M ↦ (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C j) y)
  if h : s.card = 1 then s.min' (Finset.card_pos.mp (h ▸ zero_lt_one)) else 0

/-- Definitional unfolding of `gaussianThresholdDecode`. -/
theorem gaussianThresholdDecode_def (m M : ℕ) [NeZero M] (P' τ R : ℝ)
    (C : Fin M → (Fin m → ℝ)) (y : Fin m → ℝ) :
    gaussianThresholdDecode m M P' τ R C y =
      let s : Finset (Fin M) :=
        Finset.univ.filter (fun j : Fin M ↦ (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C j) y)
      if h : s.card = 1 then s.min' (Finset.card_pos.mp (h ▸ zero_lt_one)) else 0 := by
  rfl

private lemma measurable_gaussianThresholdDecode_comp {α : Type*} [MeasurableSpace α]
    (m M : ℕ) [NeZero M] (P' τ R : ℝ) {C : α → Fin M → Fin m → ℝ} {y : α → Fin m → ℝ}
    (hC : Measurable C) (hy : Measurable y) :
    Measurable (fun a ↦ gaussianThresholdDecode m M P' τ R (C a) (y a)) := by
  let f : α → Fin M := fun a ↦ gaussianThresholdDecode m M P' τ R (C a) (y a)
  let s : α → Finset (Fin M) := fun a ↦ Finset.univ.filter
    (fun j : Fin M ↦ (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C a j) (y a))
  let B : Fin M → Set α :=
    fun j ↦ {a | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C a j) (y a)}
  have hB : ∀ j : Fin M, MeasurableSet (B j) := fun j ↦ measurableSet_le measurable_const
    (measurable_gaussianThresholdScore_comp m P' τ ((measurable_pi_apply j).comp hC) hy)
  let U : Fin M → Set α := fun k ↦ B k ∩ ⋂ j ∈ Finset.univ.erase k, (B j)ᶜ
  have hU : ∀ k : Fin M, MeasurableSet (U k) := fun k ↦
    (hB k).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hB j).compl)
  have hsU : ∀ a k, a ∈ U k ↔ s a = {k} := fun a k ↦ by
    simp only [U, B, s, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_singleton]
    refine ⟨fun ⟨hk, hne⟩ j ↦ ⟨fun hj ↦ ?_, (· ▸ hk)⟩,
      fun h ↦ ⟨(h k).mpr rfl, fun j hjk hj ↦ hjk ((h j).mp hj)⟩⟩
    by_contra hjk; exact hne j hjk hj
  have hval : ∀ a k, f a = k ↔ s a = {k} ∨ (k = 0 ∧ ∀ j : Fin M, s a ≠ {j}) := fun a k ↦ by
    dsimp only [f, gaussianThresholdDecode]
    change (if h : (s a).card = 1 then (s a).min' (Finset.card_pos.mp (h ▸ zero_lt_one))
      else 0) = k ↔ _
    split_ifs with hcard
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
      rw [show (s a).min' (Finset.card_pos.mp (hcard ▸ zero_lt_one)) = b from
        Finset.mem_singleton.mp (hb ▸ Finset.min'_mem (s a) _), hb]
      exact ⟨fun h ↦ Or.inl (by rw [h]), fun h ↦ h.elim (fun hb' ↦ Finset.singleton_injective hb')
        fun h0 ↦ absurd rfl (h0.2 b)⟩
    · exact ⟨fun h ↦ Or.inr ⟨h.symm, fun j hj ↦ hcard (by simp [hj])⟩,
        fun h ↦ h.elim (fun hj ↦ absurd (by simp [hj]) hcard) (·.1.symm)⟩
  have hsing : ∀ k : Fin M, MeasurableSet (f ⁻¹' {k}) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      rw [show f ⁻¹' {(0 : Fin M)} = U 0 ∪ (⋃ j : Fin M, U j)ᶜ by ext a; simp [hsU, hval a 0]]
      exact (hU 0).union (MeasurableSet.iUnion hU).compl
    · rw [show f ⁻¹' {k} = U k by ext a; simp [hsU, hval a k, hk0]]; exact hU k
  intro u _; rw [show f ⁻¹' u = ⋃ k ∈ u, f ⁻¹' {k} by ext a; simp]
  exact MeasurableSet.biUnion (Set.to_countable u) fun k _ ↦ hsing k

/-- Joint Borel measurability of `gaussianThresholdDecode m M P' τ R` in `(C, y)`. -/
theorem measurable_gaussianThresholdDecode_prod (m M : ℕ) [NeZero M] (P' τ R : ℝ) :
    Measurable (fun p : (Fin M → (Fin m → ℝ)) × (Fin m → ℝ) ↦
      gaussianThresholdDecode m M P' τ R p.1 p.2) :=
  measurable_gaussianThresholdDecode_comp m M P' τ R measurable_fst measurable_snd

/-- Borel measurability of `gaussianThresholdDecode m M P' τ R C` in `y : Fin m → ℝ`. -/
theorem measurable_gaussianThresholdDecode (m M : ℕ) [NeZero M] (P' τ R : ℝ)
    (C : Fin M → (Fin m → ℝ)) : Measurable (gaussianThresholdDecode m M P' τ R C) :=
  measurable_gaussianThresholdDecode_comp m M P' τ R measurable_const measurable_id

/-- Uniqueness recovery for `gaussianThresholdDecode`. -/
theorem gaussianThresholdDecode_eq_of_unique {m M : ℕ} [NeZero M] {P' τ R : ℝ}
    {C : Fin M → (Fin m → ℝ)} {y : Fin m → ℝ} {i : Fin M}
    (hi : (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C i) y)
    (hother : ∀ j ≠ i, gaussianThresholdScore m P' τ (C j) y < (m : ℝ) * R) :
    gaussianThresholdDecode m M P' τ R C y = i := by
  dsimp only [gaussianThresholdDecode]
  set s : Finset (Fin M) :=
    Finset.univ.filter (fun j : Fin M ↦ (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C j) y)
  have hs : s = {i} := by
    ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ by by_contra hji; exact absurd hj (not_le.mpr (hother j hji)), (· ▸ hi)⟩
  have hcard : s.card = 1 := by simp [hs]
  split_ifs with h
  · exact Finset.mem_singleton.mp
      (hs ▸ Finset.min'_mem s (Finset.card_pos.mp (hcard ▸ zero_lt_one)))
  · exact absurd hcard h

/-- I.i.d.\ $\mathcal{N}(0, P')$ random Gaussian codebook probability measure. -/
def gaussianCodebookMeasure (m M : ℕ) (P' : ℝ≥0) : Measure (Fin M → (Fin m → ℝ)) :=
  Measure.pi (fun _ : Fin M ↦ Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P'))

/-- Definitional unfolding of `gaussianCodebookMeasure`. -/
theorem gaussianCodebookMeasure_def (m M : ℕ) (P' : ℝ≥0) :
    gaussianCodebookMeasure m M P' = Measure.pi
      (fun _ : Fin M ↦ Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P')) := by
  rfl

/-- `gaussianCodebookMeasure m M P'` is a Borel probability measure. -/
instance instIsProbabilityMeasureGaussianCodebookMeasure (m M : ℕ) (P' : ℝ≥0) :
    IsProbabilityMeasure (gaussianCodebookMeasure m M P') := by
  rw [gaussianCodebookMeasure_def]; infer_instance

/-- Deterministic `(m, M, P)` block code from codebook `C` via clipping and threshold decoding. -/
def gaussianThresholdBlockCode (m M : ℕ) [NeZero M] {P : ℝ} (hP : 0 ≤ P)
    (P' τ R : ℝ) (C : Fin M → (Fin m → ℝ)) : PowerBlockCode m M P where
  encode j := clipBlockWord m P (C j)
  decode := gaussianThresholdDecode m M P' τ R C
  decode_measurable := measurable_gaussianThresholdDecode m M P' τ R C
  power_le j := satisfiesBlockPower_clipBlockWord hP (C j)

/-- Encoder action of `gaussianThresholdBlockCode`. -/
@[simp]
theorem gaussianThresholdBlockCode_encode (m M : ℕ) [NeZero M] {P : ℝ} (hP : 0 ≤ P)
    (P' τ R : ℝ) (C : Fin M → (Fin m → ℝ)) (j : Fin M) :
    (gaussianThresholdBlockCode m M hP P' τ R C).encode j = clipBlockWord m P (C j) := by
  rfl

/-- Decoder action of `gaussianThresholdBlockCode`. -/
@[simp]
theorem gaussianThresholdBlockCode_decode (m M : ℕ) [NeZero M] {P : ℝ} (hP : 0 ≤ P)
    (P' τ R : ℝ) (C : Fin M → (Fin m → ℝ)) :
    (gaussianThresholdBlockCode m M hP P' τ R C).decode =
      gaussianThresholdDecode m M P' τ R C := by
  rfl

end CodebookAndDecoder

/-! ### One-dimensional Gaussian MGF identity and false-alarm bounds -/

section FalseAlarmBounds

/-- One-dimensional Gaussian quadratic exponential integral identity for `0 < P'`, `0 < τ`. -/
theorem integral_exp_neg_sq_div_gaussianReal {P' : ℝ≥0} (hP' : 0 < P')
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ∫ c : ℝ, Real.exp (-(y - c) ^ 2 / (2 * τ)) ∂(gaussianReal 0 P') =
      Real.sqrt (τ / (P' + τ)) * Real.exp (-y ^ 2 / (2 * (P' + τ))) := by
  have hP'pos : (0 : ℝ) < P' := NNReal.coe_pos.mpr hP'
  have hsum_pos : (0 : ℝ) < (P' : ℝ) + τ := add_pos hP'pos hτ
  rw [integral_gaussianReal_eq_integral_smul (pos_iff_ne_zero.mp hP')]
  set b : ℝ := ((P' : ℝ) + τ) / (2 * (P' : ℝ) * τ)
  set m₀ : ℝ := (P' : ℝ) * y / ((P' : ℝ) + τ)
  have hcomp : ∀ c : ℝ, -(c - 0) ^ 2 / (2 * (P' : ℝ)) + (-(y - c) ^ 2 / (2 * τ)) =
      -b * (c - m₀) ^ 2 + (-y ^ 2 / (2 * ((P' : ℝ) + τ))) := fun c ↦ by
    dsimp only [b, m₀]; field_simp [hP'pos.ne', hτ.ne', hsum_pos.ne']; ring
  have hint : (fun c : ℝ ↦ gaussianPDFReal 0 P' c • Real.exp (-(y - c) ^ 2 / (2 * τ))) =
      fun c : ℝ ↦ ((Real.sqrt (2 * Real.pi * P'))⁻¹ * Real.exp (-y ^ 2 / (2 * ((P' : ℝ) + τ)))) *
        Real.exp (-b * (c - m₀) ^ 2) := funext fun c ↦ by
    rw [smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add, hcomp c, Real.exp_add]; ring
  have hshift : (∫ c : ℝ, Real.exp (-b * (c - m₀) ^ 2)) = Real.sqrt (Real.pi / b) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun c : ℝ ↦ Real.exp (-b * c ^ 2)) (-m₀)).trans
        (integral_gaussian b)
  have hpi_div : Real.pi / b = (2 * Real.pi * (P' : ℝ)) * (τ / ((P' : ℝ) + τ)) := by
    dsimp only [b]; field_simp [hP'pos.ne', hτ.ne', hsum_pos.ne']
  have hsqrt_prod : Real.sqrt ((2 * Real.pi * (P' : ℝ)) * (τ / ((P' : ℝ) + τ))) =
      Real.sqrt (2 * Real.pi * (P' : ℝ)) * Real.sqrt (τ / ((P' : ℝ) + τ)) :=
    Real.sqrt_mul (by positivity) _
  rw [hint, integral_const_mul, hshift, hpi_div, hsqrt_prod]
  field_simp [(Real.sqrt_ne_zero'.mpr (by positivity) : Real.sqrt (2 * Real.pi * (P' : ℝ)) ≠ 0)]

private lemma prob_gaussianThresholdScore_pi_ge_le (m : ℕ) {P' : ℝ≥0} (hP' : 0 < P')
    {τ : ℝ} (hτ : 0 < τ) (R : ℝ) (y : Fin m → ℝ) :
    (Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P')).real
      {c | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ c y} ≤ Real.exp (-(m : ℝ) * R) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P')
  let S : Set (Fin m → ℝ) := {c | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ c y}
  let K : ℝ := Real.exp ((m : ℝ) / 2 * Real.log (1 + (P' : ℝ) / τ) +
    (∑ t : Fin m, (y t) ^ 2) / (2 * ((P' : ℝ) + τ)))
  let f : (Fin m → ℝ) → ℝ := fun c ↦ Real.exp (gaussianThresholdScore m P' τ c y)
  have hf_eq : ∀ c : Fin m → ℝ,
      f c = K * ∏ t : Fin m, Real.exp (-(y t - c t) ^ 2 / (2 * τ)) := fun c ↦ by
    dsimp only [f, K]
    rw [gaussianThresholdScore_def, sub_eq_add_neg, Real.exp_add, ← Real.exp_sum]
    congr 2; rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
  have hf_int : Integrable f μ := Integrable.of_bound (Real.continuous_exp.measurable.comp
    (measurable_gaussianThresholdScore_comp m P' τ measurable_id
      measurable_const)).aestronglyMeasurable K (ae_of_all _ fun c ↦ by
    have hprod : (∏ t : Fin m, Real.exp (-(y t - c t) ^ 2 / (2 * τ))) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc ‖f c‖ = f c := Real.norm_of_nonneg (Real.exp_pos _).le
      _ = K * ∏ t : Fin m, Real.exp (-(y t - c t) ^ 2 / (2 * τ)) := hf_eq c
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = K := mul_one K)
  have hint_f : ∫ c, f c ∂μ = 1 := by
    simp_rw [hf_eq, integral_const_mul]; dsimp only [μ]
    rw [integral_fintype_prod_eq_prod
      (fun (t : Fin m) (x : ℝ) ↦ Real.exp (-(y t - x) ^ 2 / (2 * τ)))]
    simp_rw [integral_exp_neg_sq_div_gaussianReal hP' hτ, Finset.prod_mul_distrib, ← Real.exp_sum]
    have hinv : τ / ((P' : ℝ) + τ) = (1 + (P' : ℝ) / τ)⁻¹ := by
      field_simp [hτ.ne', (add_pos (NNReal.coe_pos.mpr hP') hτ).ne']; ring
    have hsqrt_exp : Real.sqrt (τ / ((P' : ℝ) + τ)) =
        Real.exp (-(Real.log (1 + (P' : ℝ) / τ) / 2)) := by
      rw [hinv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.mpr (by positivity)),
        Real.log_inv]
      ring_nf
    simp_rw [hsqrt_exp, ← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    dsimp only [K]; simp_rw [← Real.exp_add]
    exact (congrArg Real.exp (by ring)).trans Real.exp_zero
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (measurable_gaussianThresholdScore_comp m P' τ measurable_id measurable_const)
  have hmarkov : Real.exp ((m : ℝ) * R) * μ.real S ≤ ∫ c, f c ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn
      hS_meas fun c hc ↦ Real.exp_le_exp.mpr hc).trans
      (setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
  rw [hint_f] at hmarkov
  calc μ.real S = (Real.exp ((m : ℝ) * R) * μ.real S) * Real.exp (-(m : ℝ) * R) := by
        rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    _ ≤ 1 * Real.exp (-(m : ℝ) * R) := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
    _ = Real.exp (-(m : ℝ) * R) := one_mul _

/-- Chernoff false-alarm bound under `gaussianCodebookMeasure m M P'` at threshold rate `R`. -/
theorem prob_gaussianThresholdScore_ge_le (m M : ℕ) {P' : ℝ≥0} (hP' : 0 < P')
    {τ : ℝ} (hτ : 0 < τ) (R : ℝ) (j : Fin M) (y : Fin m → ℝ) :
    (gaussianCodebookMeasure m M P').real
      {C | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (C j) y} ≤ Real.exp (-(m : ℝ) * R) := by
  set μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P')
  have hS : MeasurableSet {c | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ c y} :=
    measurableSet_le measurable_const
      (measurable_gaussianThresholdScore_comp m P' τ measurable_id measurable_const)
  have hmp : MeasurePreserving (fun C : Fin M → (Fin m → ℝ) ↦ C j)
      (gaussianCodebookMeasure m M P') μ := measurePreserving_eval (fun _ : Fin M ↦ μ) j
  change (gaussianCodebookMeasure m M P').real ((fun C : Fin M → (Fin m → ℝ) ↦ C j) ⁻¹'
    {c | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ c y}) ≤ _
  rw [hmp.measureReal_preimage hS.nullMeasurableSet]
  exact prob_gaussianThresholdScore_pi_ge_le m hP' hτ R y

/-- Chernoff false-alarm bound parameterized by backoff `η` below
$\frac{1}{2}\log(1 + P' / \tau)$. -/
theorem prob_gaussianThresholdScore_sub_ge_le (m M : ℕ) {P' : ℝ≥0} (hP' : 0 < P')
    {τ : ℝ} (hτ : 0 < τ) (η : ℝ) (j : Fin M) (y : Fin m → ℝ) :
    (gaussianCodebookMeasure m M P').real
      {C | (m : ℝ) * (Real.log (1 + P' / τ) / 2 - η) ≤
        gaussianThresholdScore m P' τ (C j) y} ≤
      Real.exp (-(m : ℝ) * (Real.log (1 + P' / τ) / 2 - η)) :=
  prob_gaussianThresholdScore_ge_le m M hP' hτ (Real.log (1 + (P' : ℝ) / τ) / 2 - η) j y

end FalseAlarmBounds

/-! ### Chebyshev second-moment tail bounds for i.i.d. Gaussian squares -/

section ChebyshevTails

private lemma prob_abs_sum_sq_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (v : ℝ≥0) (G : Fin m → Ω → ℝ)
    (hindep : iIndepFun G P) (hlaw : ∀ t : Fin m, HasLaw (G t) (gaussianReal 0 v) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | (m : ℝ) * η ≤ |(∑ t : Fin m, (G t ω) ^ 2) - (m : ℝ) * v|} ≤
      2 * (v : ℝ) ^ 2 / ((m : ℝ) * η ^ 2) := by
  let Y : Fin m → Ω → ℝ := fun t ω ↦ (G t ω) ^ 2
  have h4_int : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by decide)).congr
      (ae_of_all _ fun x ↦ by
        dsimp only [id]; rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs]; ring)
  have hY_memLp : ∀ t : Fin m, MemLp (Y t) 2 P := fun t ↦
    (memLp_two_iff_integrable_sq (((hlaw t).aemeasurable.pow_const 2).aestronglyMeasurable)).2
      ((hlaw t).integrable_fun_comp h4_int)
  have hY_mean : ∀ t : Fin m, ∫ ω, Y t ω ∂P = v := fun t ↦ by
    have h := (hlaw t).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    simpa [Y, Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal] using h
  have hY_var : ∀ t : Fin m, Var[Y t; P] = 2 * (v : ℝ) ^ 2 := fun t ↦ by
    rw [variance_eq_sub (hY_memLp t), hY_mean t]
    have h4_eq : ∫ ω, (Y t ω) ^ 2 ∂P = 3 * (v : ℝ) ^ 2 := by
      have h := (hlaw t).integral_comp (f := fun x : ℝ ↦ (x ^ 2) ^ 2) (by fun_prop)
      have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
      simp only [sub_zero] at h4
      rw [show (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ (x ^ 2) ^ 2 by ext x; ring] at h4
      rw [h4] at h; simpa [Y, Function.comp_def] using h
    simp only [Pi.pow_apply, h4_eq]; ring
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)
  let S : Ω → ℝ := fun ω ↦ ∑ t : Fin m, Y t ω
  have hS_eq : S = ∑ t : Fin m, Y t := by ext ω; simp [S]
  have hS_mean : ∫ ω, S ω ∂P = (m : ℝ) * v := by
    change ∫ ω, ∑ t : Fin m, Y t ω ∂P = (m : ℝ) * v
    rw [integral_finsetSum Finset.univ fun t _ ↦ (hY_memLp t).integrable one_le_two]
    simp [hY_mean]
  have hS_var : Var[S; P] = (m : ℝ) * (2 * (v : ℝ) ^ 2) := by
    rw [hS_eq, IndepFun.variance_sum (fun t _ ↦ hY_memLp t)
      (fun s _ t _ hst ↦ hY_indep.indepFun hst)]; simp [hY_var]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcheb := meas_ge_le_variance_div_sq
    (hS_eq ▸ memLp_finsetSum' Finset.univ fun t _ ↦ hY_memLp t) (mul_pos hm_pos hη)
  rw [hS_mean, hS_var, show (m : ℝ) * (2 * (v : ℝ) ^ 2) / ((m : ℝ) * η) ^ 2 =
    2 * (v : ℝ) ^ 2 / ((m : ℝ) * η ^ 2) by field_simp [hm_pos.ne', hη.ne']] at hcheb
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb

/-- Upper-tail Chebyshev bound for sums of squares of `m > 0` i.i.d.\ $\mathcal{N}(0, v)$ RVs. -/
theorem prob_sum_sq_gaussianReal_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (v : ℝ≥0) (G : Fin m → Ω → ℝ)
    (hindep : iIndepFun G P) (hlaw : ∀ t : Fin m, HasLaw (G t) (gaussianReal 0 v) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | (m : ℝ) * ((v : ℝ) + η) < ∑ t : Fin m, (G t ω) ^ 2} ≤
      2 * (v : ℝ) ^ 2 / ((m : ℝ) * η ^ 2) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (prob_abs_sum_sq_sub_ge_le hm v G hindep hlaw hη)
  intro ω (hω : (m : ℝ) * ((v : ℝ) + η) < ∑ t : Fin m, (G t ω) ^ 2); rw [Set.mem_ofPred_eq]
  exact (show (m : ℝ) * η ≤ (∑ t : Fin m, (G t ω) ^ 2) - (m : ℝ) * v by linarith).trans
    (le_abs_self _)

/-- Lower-tail Chebyshev bound for sums of squares of `m > 0` i.i.d.\ $\mathcal{N}(0, v)$ RVs. -/
theorem prob_sum_sq_gaussianReal_lt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (v : ℝ≥0) (G : Fin m → Ω → ℝ)
    (hindep : iIndepFun G P) (hlaw : ∀ t : Fin m, HasLaw (G t) (gaussianReal 0 v) P)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∑ t : Fin m, (G t ω) ^ 2 < (m : ℝ) * ((v : ℝ) - η)} ≤
      2 * (v : ℝ) ^ 2 / ((m : ℝ) * η ^ 2) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (prob_abs_sum_sq_sub_ge_le hm v G hindep hlaw hη)
  intro ω (hω : ∑ t : Fin m, (G t ω) ^ 2 < (m : ℝ) * ((v : ℝ) - η)); rw [Set.mem_ofPred_eq]
  exact (show (m : ℝ) * η ≤ -((∑ t : Fin m, (G t ω) ^ 2) - (m : ℝ) * v) by linarith).trans
    (neg_le_abs _)

end ChebyshevTails

/-! ### Disturbed-AWGN miss-event bound and random-coding theorem -/

section DisturbedAWGN

/-- Deterministic lower bound on `gaussianThresholdScore m P' τ c (fun t ↦ c t + e t + z t)`. -/
theorem gaussianThresholdScore_ge_of_bounds
    (m : ℕ) {P' τ δ A B : ℝ} (hP' : 0 < P') (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c e z : Fin m → ℝ}
    (hcz : (m : ℝ) * A ≤ ∑ t : Fin m, (c t + z t) ^ 2)
    (hz : (∑ t : Fin m, (z t) ^ 2) ≤ (m : ℝ) * B)
    (he : (∑ t : Fin m, (e t) ^ 2) ≤ (m : ℝ) * δ ^ 2) :
    (m : ℝ) * (Real.log (1 + P' / τ) / 2 +
      ((1 - δ) * A - δ * (1 - δ)) / (2 * (P' + τ)) -
      ((1 + δ) * B + δ * (1 + δ)) / (2 * τ)) ≤
      gaussianThresholdScore m P' τ c (fun t ↦ c t + e t + z t) := by
  have hy_pt : ∀ t : Fin m,
      (1 - δ) * (c t + z t) ^ 2 - ((1 - δ) / δ) * (e t) ^ 2 ≤ (c t + e t + z t) ^ 2 := fun t ↦ by
    refine le_of_mul_le_mul_left ?_ hδ0
    rw [show δ * ((1 - δ) * (c t + z t) ^ 2 - ((1 - δ) / δ) * (e t) ^ 2) =
        δ * (1 - δ) * (c t + z t) ^ 2 - (1 - δ) * (e t) ^ 2 by field_simp [hδ0.ne']]
    nlinarith [sq_nonneg (δ * (c t + z t) + e t)]
  have hez_pt : ∀ t : Fin m,
      (e t + z t) ^ 2 ≤ (1 + δ) * (z t) ^ 2 + ((1 + δ) / δ) * (e t) ^ 2 := fun t ↦ by
    refine le_of_mul_le_mul_left ?_ hδ0
    rw [show δ * ((1 + δ) * (z t) ^ 2 + ((1 + δ) / δ) * (e t) ^ 2) =
        δ * (1 + δ) * (z t) ^ 2 + (1 + δ) * (e t) ^ 2 by field_simp [hδ0.ne']]
    nlinarith [sq_nonneg (δ * z t - e t)]
  have hy_sum : (m : ℝ) * ((1 - δ) * A - δ * (1 - δ)) ≤ ∑ t : Fin m, (c t + e t + z t) ^ 2 := by
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hy_pt t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have h1 := mul_le_mul_of_nonneg_left hcz (sub_nonneg.mpr hδ1.le)
    have h2 := mul_le_mul_of_nonneg_left he (div_nonneg (sub_nonneg.mpr hδ1.le) hδ0.le)
    have hc : (1 - δ) * ((m : ℝ) * A) - ((1 - δ) / δ) * ((m : ℝ) * δ ^ 2) =
        (m : ℝ) * ((1 - δ) * A - δ * (1 - δ)) := by field_simp [hδ0.ne']
    linarith
  have hez_sum : (∑ t : Fin m, (c t + e t + z t - c t) ^ 2) ≤
      (m : ℝ) * ((1 + δ) * B + δ * (1 + δ)) := by
    rw [Finset.sum_congr rfl fun t _ ↦ show (c t + e t + z t - c t) ^ 2 = (e t + z t) ^ 2 by ring]
    have hsum2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hez_pt t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum2
    have h1 := mul_le_mul_of_nonneg_left hz (add_nonneg zero_le_one hδ0.le)
    have h2 := mul_le_mul_of_nonneg_left he (div_nonneg (add_nonneg zero_le_one hδ0.le) hδ0.le)
    have hc : (1 + δ) * ((m : ℝ) * B) + ((1 + δ) / δ) * ((m : ℝ) * δ ^ 2) =
        (m : ℝ) * ((1 + δ) * B + δ * (1 + δ)) := by field_simp [hδ0.ne']
    linarith
  rw [gaussianThresholdScore_def]
  have hd1 := div_le_div_of_nonneg_right hy_sum (show 0 ≤ 2 * (P' + τ) by positivity)
  have hd2 := div_le_div_of_nonneg_right hez_sum (show 0 ≤ 2 * τ by positivity)
  have hring : (m : ℝ) * (Real.log (1 + P' / τ) / 2 +
      ((1 - δ) * A - δ * (1 - δ)) / (2 * (P' + τ)) -
      ((1 + δ) * B + δ * (1 + δ)) / (2 * τ)) = (m : ℝ) / 2 * Real.log (1 + P' / τ) +
        (m : ℝ) * ((1 - δ) * A - δ * (1 - δ)) / (2 * (P' + τ)) -
        (m : ℝ) * ((1 + δ) * B + δ * (1 + δ)) / (2 * τ) := by ring
  linarith

private lemma iIndepFun_prod_add
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {m : ℕ} (v₁ v₂ : ℝ≥0)
    {X : Fin m → Ω₁ → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_ind : iIndepFun X μ₁)
    (hX_law : ∀ t, HasLaw (X t) (gaussianReal 0 v₁) μ₁)
    {Y : Fin m → Ω₂ → ℝ} (hY_meas : ∀ t, Measurable (Y t)) (hY_ind : iIndepFun Y μ₂)
    (hY_law : ∀ t, HasLaw (Y t) (gaussianReal 0 v₂) μ₂) :
    iIndepFun (fun t (p : Ω₁ × Ω₂) ↦ X t p.1 + Y t p.2) (μ₁.prod μ₂) ∧
      ∀ t, HasLaw (fun p : Ω₁ × Ω₂ ↦ X t p.1 + Y t p.2)
        (gaussianReal 0 (v₁ + v₂)) (μ₁.prod μ₂) := by
  have hW_law : ∀ t : Fin m,
      HasLaw (fun p : Ω₁ × Ω₂ ↦ X t p.1 + Y t p.2) (gaussianReal 0 (v₁ + v₂)) (μ₁.prod μ₂) := by
    intro t
    have h1 : HasLaw (fun p : Ω₁ × Ω₂ ↦ X t p.1) (gaussianReal 0 v₁) (μ₁.prod μ₂) :=
      (hX_law t).fun_comp measurePreserving_fst.hasLaw
    have h2 : HasLaw (fun p : Ω₁ × Ω₂ ↦ Y t p.2) (gaussianReal 0 v₂) (μ₁.prod μ₂) :=
      (hY_law t).fun_comp measurePreserving_snd.hasLaw
    have hind := indepFun_prod₀ (μ := μ₁) (ν := μ₂)
      (hX_law t).aemeasurable (hY_law t).aemeasurable
    simpa only [zero_add, gaussianReal_conv_gaussianReal] using hind.hasLaw_fun_add h1 h2
  refine ⟨(iIndepFun_iff_hasLaw_pi_pi hW_law).2 ⟨(Measurable.of_eval fun t ↦
    ((hX_meas t).comp measurable_fst).add ((hY_meas t).comp measurable_snd)).aemeasurable, ?_⟩,
    hW_law⟩
  set ν₁ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 v₁)
  set ν₂ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 v₂)
  let addVec : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) := fun q t ↦ q.1 t + q.2 t
  have hXvec : Measurable (fun ω₁ (t : Fin m) ↦ X t ω₁) := Measurable.of_eval hX_meas
  have hYvec : Measurable (fun ω₂ (t : Fin m) ↦ Y t ω₂) := Measurable.of_eval hY_meas
  have hadd : Measurable addVec := Measurable.of_eval fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  rw [show (fun p : Ω₁ × Ω₂ ↦ fun t : Fin m ↦ X t p.1 + Y t p.2) =
      addVec ∘ Prod.map (fun ω₁ t ↦ X t ω₁) (fun ω₂ t ↦ Y t ω₂) from rfl,
    ← Measure.map_map hadd (hXvec.prodMap hYvec), ← Measure.map_prod_map μ₁ μ₂ hXvec hYvec,
    (hX_ind.hasLaw_pi hX_law).map_eq, (hY_ind.hasLaw_pi hY_law).map_eq]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_prod]
  change ((ν₁.prod ν₂).map addVec).real (Set.pi Set.univ s) =
    ∏ t : Fin m, (gaussianReal 0 (v₁ + v₂)).real (s t)
  have hpi : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  rw [map_measureReal_apply hadd hpi]
  let g : Fin m → ℝ → ℝ → ℝ := fun t x y ↦ (s t).indicator (fun _ ↦ (1 : ℝ)) (x + y)
  have hg_meas : ∀ t, Measurable (Function.uncurry (g t)) := fun t ↦
    (measurable_indicator_const_iff 1).2 ((hs t).preimage (measurable_fst.add measurable_snd))
  have hg_bdd : ∀ t x y, 0 ≤ g t x y ∧ g t x y ≤ 1 := fun t x y ↦ by
    dsimp only [g]; by_cases h : x + y ∈ s t <;> simp [h]
  have hind_eq : (addVec ⁻¹' Set.pi Set.univ s).indicator
      (1 : ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ) = fun q ↦ ∏ t : Fin m, g t (q.1 t) (q.2 t) := by
    ext q; by_cases hq : ∀ t : Fin m, q.1 t + q.2 t ∈ s t
    · rw [Set.indicator_of_mem (by simpa [addVec, Set.mem_pi] using hq)]
      exact (Finset.prod_eq_one fun t _ ↦ Set.indicator_of_mem (hq t) _).symm
    · rw [Set.indicator_of_notMem (by simpa [addVec, Set.mem_pi] using hq)]
      push Not at hq; obtain ⟨t₀, ht₀⟩ := hq
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)).symm
  let pair : Fin m → ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ × ℝ := fun t q ↦ (q.1 t, q.2 t)
  have hpair : ∀ t, Measurable (pair t) := fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  have hint_prod : Integrable
      (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∏ t : Fin m, g t (q.1 t) (q.2 t)) (ν₁.prod ν₂) := by
    refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ ↦
      ((hg_meas t).comp (hpair t)).aestronglyMeasurable) 1 (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun t _ ↦ (hg_bdd t _ _).1)]
    exact Finset.prod_le_one₀ (fun t _ ↦ (hg_bdd t _ _).1) (fun t _ ↦ (hg_bdd t _ _).2)
  rw [← integral_indicator_one (hpi.preimage hadd), hind_eq, integral_prod _ hint_prod]
  dsimp only [ν₁, ν₂]
  have h_inner : ∀ x : Fin m → ℝ,
      (∫ y : Fin m → ℝ, ∏ t : Fin m, g t (x t) (y t) ∂Measure.pi fun _ ↦ gaussianReal 0 v₂) =
        ∏ t : Fin m, ∫ y : ℝ, g t (x t) y ∂gaussianReal 0 v₂ :=
    fun x ↦ integral_fintype_prod_eq_prod (fun t y ↦ g t (x t) y)
  simp_rw [h_inner]
  rw [integral_fintype_prod_eq_prod
    (fun (t : Fin m) (x : ℝ) ↦ ∫ y : ℝ, g t x y ∂(gaussianReal 0 v₂))]
  have hconv : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (Prod.fst + Prod.snd) =
      gaussianReal 0 (v₁ + v₂) := by
    have h := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀
      (μ := gaussianReal 0 v₁) (ν := gaussianReal 0 v₂) aemeasurable_id aemeasurable_id)
      measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
    rw [show ((fun ω : ℝ × ℝ ↦ id ω.1) + fun ω ↦ id ω.2) = Prod.fst + Prod.snd by
      ext x; rfl] at h
    simpa only [zero_add] using h
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hint_t : Integrable (fun p : ℝ × ℝ ↦ g t p.1 p.2)
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) :=
    Integrable.of_bound (hg_meas t).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hg_bdd t _ _).1]; exact (hg_bdd t _ _).2)
  have hpre_t : (fun p : ℝ × ℝ ↦ g t p.1 p.2) =
      ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' s t).indicator (1 : ℝ × ℝ → ℝ) := by
    ext p; dsimp only [g]; by_cases hp : p.1 + p.2 ∈ s t <;> simp [hp]
  rw [← integral_prod _ hint_t, hpre_t,
    integral_indicator_one ((hs t).preimage (measurable_fst.add measurable_snd)),
    ← map_measureReal_apply (measurable_fst.add measurable_snd) (hs t), hconv]

private lemma measurable_disturbed_output_pair
    {Ω : Type*} [MeasurableSpace Ω] (m M : ℕ) (P : ℝ) (i : Fin M)
    {E : Ω → (Fin m → ℝ)} (hE : Measurable E) {Z : Fin m → Ω → ℝ} (hZ : ∀ t, Measurable (Z t)) :
    Measurable (fun p : (Fin M → (Fin m → ℝ)) × Ω ↦
      fun t : Fin m ↦ clipBlockWord m P (p.1 i) t + E p.2 t + Z t p.2) :=
  Measurable.of_eval fun t ↦
    (((measurable_pi_apply t).comp ((measurable_clipBlockWord m P).comp
      ((measurable_pi_apply i).comp measurable_fst))).add
        ((measurable_pi_apply t).comp (hE.comp measurable_snd))).add
          ((hZ t).comp measurable_snd)

private lemma prob_prod_false_alarm_le
    (m M : ℕ) [NeZero M] (P : ℝ) {P' : ℝ≥0} (hP'0 : 0 < P') {τ : ℝ} (hτ : 0 < τ) (R : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {E : Ω → (Fin m → ℝ)} (hE : Measurable E)
    {Z' : Fin m → Ω → ℝ} (hZ'_meas : ∀ t, Measurable (Z' t)) {i j : Fin M} (hji : j ≠ i) :
    ((gaussianCodebookMeasure m M P').prod P_Ω).real
      {p : (Fin M → (Fin m → ℝ)) × Ω |
        (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (p.1 j)
          (fun t ↦ clipBlockWord m P (p.1 i) t + E p.2 t + Z' t p.2)} ≤
      Real.exp (-(m : ℝ) * R) := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hji.symm
  let ν_m : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 P')
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M' + 1) ↦ Fin m → ℝ) j).symm
  have hmp_prod : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl Ω))
      ((ν_m.prod (gaussianCodebookMeasure m M' P')).prod P_Ω)
      ((gaussianCodebookMeasure m (M' + 1) P').prod P_Ω) :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (M' + 1) ↦ ν_m) j).symm).prod
      (MeasurePreserving.id P_Ω)
  let assoc : ((Fin m → ℝ) × (Fin M' → (Fin m → ℝ))) × Ω ≃ᵐ
      (Fin m → ℝ) × (Fin M' → (Fin m → ℝ)) × Ω := MeasurableEquiv.prodAssoc
  have hmp_assoc : MeasurePreserving assoc
      ((ν_m.prod (gaussianCodebookMeasure m M' P')).prod P_Ω)
      (ν_m.prod ((gaussianCodebookMeasure m M' P').prod P_Ω)) :=
    measurePreserving_prodAssoc ν_m (gaussianCodebookMeasure m M' P') P_Ω
  let μ_outer : Measure ((Fin M' → (Fin m → ℝ)) × Ω) := (gaussianCodebookMeasure m M' P').prod P_Ω
  let y₀ : (Fin M' → (Fin m → ℝ)) × Ω → (Fin m → ℝ) :=
    fun q t ↦ clipBlockWord m P (q.1 i₀) t + E q.2 t + Z' t q.2
  let A : Set ((Fin m → ℝ) × ((Fin M' → (Fin m → ℝ)) × Ω)) :=
    {r | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ r.1 (y₀ r.2)}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const
    (measurable_gaussianThresholdScore_comp m P' τ measurable_fst
      ((measurable_disturbed_output_pair m M' P i₀ hE hZ'_meas).comp measurable_snd))
  have hFA_meas : MeasurableSet
      {p : (Fin (M' + 1) → (Fin m → ℝ)) × Ω |
        (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (p.1 j)
          (fun t ↦ clipBlockWord m P (p.1 i) t + E p.2 t + Z' t p.2)} :=
    measurableSet_le measurable_const (measurable_gaussianThresholdScore_comp m P' τ
      ((measurable_pi_apply j).comp measurable_fst)
      (measurable_disturbed_output_pair m (M' + 1) P i hE hZ'_meas))
  have hpre_eq : (e.prodCongr (MeasurableEquiv.refl Ω)) ⁻¹'
        {p : (Fin (M' + 1) → (Fin m → ℝ)) × Ω |
          (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (p.1 j)
            (fun t ↦ clipBlockWord m P (p.1 i) t + E p.2 t + Z' t p.2)} = assoc ⁻¹' A := by
    ext ⟨⟨c_j, C_rest⟩, ω⟩; simp only [assoc, A, Set.mem_preimage, Set.mem_ofPred_eq]
    change ((m : ℝ) * R ≤ gaussianThresholdScore m P' τ (e (c_j, C_rest) j)
      (fun t ↦ clipBlockWord m P (e (c_j, C_rest) i) t + E ω t + Z' t ω)) ↔ _
    have he_j : e (c_j, C_rest) j = c_j := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_i : e (c_j, C_rest) i = C_rest i₀ := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, ← hi₀]
    rw [he_j, he_i]; rfl
  rw [← hmp_prod.measureReal_preimage hFA_meas.nullMeasurableSet, hpre_eq,
    hmp_assoc.measureReal_preimage hA_meas.nullMeasurableSet]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [Measure.prod_apply_symm hA_meas]
  calc (∫⁻ q, ν_m ((Prod.mk · q) ⁻¹' A) ∂μ_outer)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(m : ℝ) * R)) ∂μ_outer := lintegral_mono fun q ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν_m _)]
        exact ENNReal.ofReal_le_ofReal (prob_gaussianThresholdScore_pi_ge_le m hP'0 hτ R (y₀ q))
    _ = ENNReal.ofReal (Real.exp (-(m : ℝ) * R)) := by simp

/-- Finite-blocklength upper bound on the expected decoding error probability of
`gaussianThresholdDecode` over `gaussianCodebookMeasure m M P'`. -/
theorem integral_disturbed_awgn_error_le
    (m M : ℕ) [NeZero M] (hm : 0 < m) {P : ℝ} {P' : ℝ≥0} (hP'0 : 0 < P') (hP'P : (P' : ℝ) < P)
    {v : ℝ≥0} {τ R δ ηy ηz : ℝ}
    (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hηy : 0 < ηy) (hηz : 0 < ηz)
    (hmargin : R ≤ Real.log (1 + (P' : ℝ) / τ) / 2 +
      ((1 - δ) * ((P' : ℝ) + v - ηy) - δ * (1 - δ)) / (2 * ((P' : ℝ) + τ)) -
      ((1 + δ) * ((v : ℝ) + ηz) + δ * (1 + δ)) / (2 * τ))
    {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    (Z : Fin m → Ω → ℝ) (hZ_indep : iIndepFun Z P_Ω)
    (hZ_law : ∀ t : Fin m, HasLaw (Z t) (gaussianReal 0 v) P_Ω)
    (E : Ω → (Fin m → ℝ)) (hE : Measurable E) (i : Fin M) :
    (∫ C, P_Ω.real {ω | gaussianThresholdDecode m M P' τ R C
        (fun t ↦ clipBlockWord m P (C i) t + E ω t + Z t ω) ≠ i}
      ∂(gaussianCodebookMeasure m M P')) ≤ 2 * (P' : ℝ) ^ 2 / ((m : ℝ) * (P - P') ^ 2) +
        P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E ω t) ^ 2} +
        2 * (v : ℝ) ^ 2 / ((m : ℝ) * ηz ^ 2) + 2 * ((P' : ℝ) + v) ^ 2 / ((m : ℝ) * ηy ^ 2) +
        ((M - 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * R) := by
  let Z' : Fin m → Ω → ℝ := fun t ↦ (hZ_law t).aemeasurable.mk (Z t)
  have hZ'_meas : ∀ t, Measurable (Z' t) := fun t ↦ (hZ_law t).aemeasurable.measurable_mk
  have hZ'_ae : ∀ t, Z t =ᵐ[P_Ω] Z' t := fun t ↦ (hZ_law t).aemeasurable.ae_eq_mk
  have hZ'_indep : iIndepFun Z' P_Ω := hZ_indep.congr hZ'_ae
  have hZ'_law : ∀ t, HasLaw (Z' t) (gaussianReal 0 v) P_Ω :=
    fun t ↦ (hZ_law t).congr (hZ'_ae t).symm
  rw [show (∫ C, P_Ω.real {ω | gaussianThresholdDecode m M P' τ R C
        (fun t ↦ clipBlockWord m P (C i) t + E ω t + Z t ω) ≠ i}
        ∂(gaussianCodebookMeasure m M P')) =
      (∫ C, P_Ω.real {ω | gaussianThresholdDecode m M P' τ R C
        (fun t ↦ clipBlockWord m P (C i) t + E ω t + Z' t ω) ≠ i}
        ∂(gaussianCodebookMeasure m M P')) from
    integral_congr_ae (ae_of_all _ fun C ↦ measureReal_congr (by
      filter_upwards [ae_all_iff.mpr hZ'_ae] with ω hω; simp [hω]))]
  let μ_code := gaussianCodebookMeasure m M P'
  let μ := μ_code.prod P_Ω
  let Y' : (Fin M → (Fin m → ℝ)) → Ω → (Fin m → ℝ) :=
    fun C ω t ↦ clipBlockWord m P (C i) t + E ω t + Z' t ω
  let ℰ : Set ((Fin M → (Fin m → ℝ)) × Ω) :=
    {p | gaussianThresholdDecode m M P' τ R p.1 (Y' p.1 p.2) ≠ i}
  have hℰ_meas : MeasurableSet ℰ := (measurableSet_singleton i).compl.preimage
    (measurable_gaussianThresholdDecode_comp m M P' τ R measurable_fst
      (measurable_disturbed_output_pair m M P i hE hZ'_meas))
  rw [show (∫ C, P_Ω.real {ω | gaussianThresholdDecode m M P' τ R C (Y' C ω) ≠ i} ∂μ_code) =
      μ.real ℰ by
    change (∫ C, (P_Ω (Prod.mk C ⁻¹' ℰ)).toReal ∂μ_code) = (μ ℰ).toReal
    rw [integral_toReal (measurable_measure_prodMk_left hℰ_meas).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top P_Ω _), ← Measure.prod_apply hℰ_meas]]
  let E_clip : Set ((Fin M → (Fin m → ℝ)) × Ω) := {p | (m : ℝ) * P < ∑ t : Fin m, (p.1 i t) ^ 2}
  let E_dist : Set ((Fin M → (Fin m → ℝ)) × Ω) :=
    {p | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E p.2 t) ^ 2}
  let E_noise : Set ((Fin M → (Fin m → ℝ)) × Ω) :=
    {p | (m : ℝ) * ((v : ℝ) + ηz) < ∑ t : Fin m, (Z' t p.2) ^ 2}
  let E_joint : Set ((Fin M → (Fin m → ℝ)) × Ω) :=
    {p | ∑ t : Fin m, (p.1 i t + Z' t p.2) ^ 2 < (m : ℝ) * ((P' : ℝ) + v - ηy)}
  let E_FA : Fin M → Set ((Fin M → (Fin m → ℝ)) × Ω) :=
    fun j ↦ {p | (m : ℝ) * R ≤ gaussianThresholdScore m P' τ (p.1 j) (Y' p.1 p.2)}
  have hsub : ℰ ⊆ E_clip ∪ E_dist ∪ E_noise ∪ E_joint ∪ ⋃ j ∈ Finset.univ.erase i, E_FA j := by
    intro ⟨C, ω⟩ hmem; by_contra hnot
    simp only [ℰ, E_clip, E_dist, E_noise, E_joint, E_FA, Set.mem_union, Set.mem_iUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq, not_or, not_exists, not_lt,
      not_le] at hmem hnot
    rcases hnot with ⟨⟨⟨⟨hc, he⟩, hz⟩, hcz⟩, hfa⟩
    have hY_eq : Y' C ω = fun t ↦ C i t + E ω t + Z' t ω := by
      ext t; simp [Y', clipBlockWord_of_le hc]
    exact hmem (gaussianThresholdDecode_eq_of_unique (by
      rw [hY_eq]
      exact (mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg m)).trans
        (gaussianThresholdScore_ge_of_bounds m (NNReal.coe_pos.mpr hP'0) hτ hδ0 hδ1 hcz hz he))
      hfa)
  have hunion_bound : μ.real ℰ ≤ μ.real E_clip + μ.real E_dist + μ.real E_noise + μ.real E_joint +
      ∑ j ∈ Finset.univ.erase i, μ.real (E_FA j) := by
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    linarith [measureReal_union_le (μ := μ)
      (E_clip ∪ E_dist ∪ E_noise ∪ E_joint) (⋃ j ∈ Finset.univ.erase i, E_FA j),
      measureReal_union_le (μ := μ) (E_clip ∪ E_dist ∪ E_noise) E_joint,
      measureReal_union_le (μ := μ) (E_clip ∪ E_dist) E_noise,
      measureReal_union_le (μ := μ) E_clip E_dist,
      measureReal_biUnion_finset_le (μ := μ) (Finset.univ.erase i) E_FA]
  let ν_m : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 P')
  have hcode_mp : MeasurePreserving (fun p : (Fin M → (Fin m → ℝ)) × Ω ↦ p.1 i) μ ν_m :=
    (measurePreserving_eval (fun _ : Fin M ↦ ν_m) i).comp measurePreserving_fst
  have hGcode_law : ∀ t : Fin m,
      HasLaw (fun p : (Fin M → (Fin m → ℝ)) × Ω ↦ p.1 i t) (gaussianReal 0 P') μ := fun t ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P') t).comp
      hcode_mp).hasLaw
  have hclip_le : μ.real E_clip ≤ 2 * (P' : ℝ) ^ 2 / ((m : ℝ) * (P - P') ^ 2) := by
    simpa [E_clip, add_sub_cancel] using prob_sum_sq_gaussianReal_gt_le hm P' _
      ((iIndepFun_iff_hasLaw_pi_pi hGcode_law).2 hcode_mp.hasLaw) hGcode_law (sub_pos.mpr hP'P)
  have hdist_eq : μ.real E_dist = P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E ω t) ^ 2} :=
    measurePreserving_snd.measureReal_preimage (measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun t _ ↦
        ((measurable_pi_apply t).comp hE).pow_const 2)).nullMeasurableSet
  have hGnoise_law : ∀ t : Fin m,
      HasLaw (fun p : (Fin M → (Fin m → ℝ)) × Ω ↦ Z' t p.2) (gaussianReal 0 v) μ :=
    fun t ↦ (hZ'_law t).fun_comp measurePreserving_snd.hasLaw
  have hnoise_le : μ.real E_noise ≤ 2 * (v : ℝ) ^ 2 / ((m : ℝ) * ηz ^ 2) :=
    prob_sum_sq_gaussianReal_gt_le hm v _ ((iIndepFun_iff_hasLaw_pi_pi hGnoise_law).2
      ((hZ'_indep.hasLaw_pi hZ'_law).fun_comp measurePreserving_snd.hasLaw)) hGnoise_law hηz
  have hcode_law : ∀ t : Fin m,
      HasLaw (fun C : Fin M → (Fin m → ℝ) ↦ C i t) (gaussianReal 0 P') μ_code := fun t ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 P') t).comp
      (measurePreserving_eval (fun _ : Fin M ↦ ν_m) i)).hasLaw
  have hjoint_pair := iIndepFun_prod_add (μ₁ := μ_code) (μ₂ := P_Ω) P' v
    (fun t ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))
    ((iIndepFun_iff_hasLaw_pi_pi hcode_law).2
      (measurePreserving_eval (fun _ : Fin M ↦ ν_m) i).hasLaw)
    hcode_law hZ'_meas hZ'_indep hZ'_law
  have hjoint_le : μ.real E_joint ≤ 2 * ((P' : ℝ) + v) ^ 2 / ((m : ℝ) * ηy ^ 2) := by
    simpa [E_joint, NNReal.coe_add] using
      prob_sum_sq_gaussianReal_lt_le hm (P' + v) _ hjoint_pair.1 hjoint_pair.2 hηy
  have hFA_le : ∀ j ∈ Finset.univ.erase i, μ.real (E_FA j) ≤ Real.exp (-(m : ℝ) * R) :=
    fun j hj ↦ prob_prod_false_alarm_le m M P hP'0 hτ R hE hZ'_meas (Finset.ne_of_mem_erase hj)
  have hsum_FA : (∑ j ∈ Finset.univ.erase i, μ.real (E_FA j)) ≤
      ((M - 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * R) := by
    have hsum1 := Finset.sum_le_sum hFA_le
    rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum1
  linarith

private def gaussianCodeSize (R : ℝ) (m : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.exp ((m : ℝ) * R - Real.sqrt m)))

private lemma gaussianCodeSize_ge_one (R : ℝ) (m : ℕ) : 1 ≤ gaussianCodeSize R m :=
  le_max_left 1 _

private lemma gaussianCodeSize_sub_one_mul_le (R : ℝ) (m : ℕ) :
    ((gaussianCodeSize R m - 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * R) ≤ Real.exp (-Real.sqrt m) := by
  dsimp only [gaussianCodeSize]
  rcases max_cases 1 (Nat.floor (Real.exp ((m : ℝ) * R - Real.sqrt m))) with
    ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; simp [(Real.exp_pos _).le]
  · rw [hmax]
    have hsub : ((Nat.floor (Real.exp ((m : ℝ) * R - Real.sqrt m)) - 1 : ℕ) : ℝ) ≤
        Real.exp ((m : ℝ) * R - Real.sqrt m) :=
      (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le (Real.exp_pos _).le)
    calc ((Nat.floor (Real.exp ((m : ℝ) * R - Real.sqrt m)) - 1 : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * R)
        ≤ Real.exp ((m : ℝ) * R - Real.sqrt m) * Real.exp (-(m : ℝ) * R) :=
          mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
      _ = Real.exp (-Real.sqrt m) := by rw [← Real.exp_add]; ring_nf

private lemma tendsto_log_gaussianCodeSize_div {R : ℝ} (hR0 : 0 ≤ R) :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (gaussianCodeSize R m) / (m : ℝ))
      Filter.atTop (𝓝 R) := by
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · have hM1 : ∀ m : ℕ, gaussianCodeSize 0 m = 1 := fun m ↦ by
      dsimp only [gaussianCodeSize]
      have hfl : Nat.floor (Real.exp ((m : ℝ) * 0 - Real.sqrt m)) < 2 :=
        (Nat.floor_lt (Real.exp_pos _).le).mpr
          ((Real.exp_le_one_iff.mpr (by simp [Real.sqrt_nonneg])).trans_lt (by norm_num))
      omega
    simp only [hM1, Nat.cast_one, Real.log_one, zero_div]; exact tendsto_const_nhds
  · have hsq : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt m / (m : ℝ)) Filter.atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ Real.sqrt m / (m : ℝ)) = fun m : ℕ ↦ (Real.sqrt m)⁻¹ := by
        ext m; rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          rw [show Real.sqrt m / (m : ℝ) = Real.sqrt m / (Real.sqrt m * Real.sqrt m) by
            rw [Real.mul_self_sqrt hm_pos.le]]
          exact div_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hm_pos) _
      rw [heq]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ht_sub : Filter.Tendsto (fun m : ℕ ↦ R - Real.sqrt m / (m : ℝ)) Filter.atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.sub hsq
    have ht_low : Filter.Tendsto
        (fun m : ℕ ↦ R - Real.sqrt m / (m : ℝ) - Real.log 2 / (m : ℝ)) Filter.atTop (𝓝 R) := by
      simpa [div_eq_mul_inv] using ht_sub.sub ((tendsto_const_nhds (x := Real.log 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    let N : ℕ := max 1 (Nat.ceil (4 / R ^ 2) + Nat.ceil (2 / R))
    have hM_floor : ∀ m ≥ N,
        gaussianCodeSize R m = Nat.floor (Real.exp ((m : ℝ) * R - Real.sqrt m)) ∧
          2 ≤ Real.exp ((m : ℝ) * R - Real.sqrt m) := fun m hm ↦ by
      have hm_ge1 : 4 / R ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) ((le_max_right _ _).trans hm)))
      have hm_ge2 : 2 / R ≤ (m : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (Nat.le_add_left _ _) ((le_max_right _ _).trans hm)))
      have hsqrt_le : Real.sqrt m ≤ (m : ℝ) * R / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h4 : 4 ≤ (m : ℝ) * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR_pos)).mp hm_ge1; nlinarith
      have hexp_ge2 : 2 ≤ Real.exp ((m : ℝ) * R - Real.sqrt m) := by
        have h2R : 2 ≤ (m : ℝ) * R := (div_le_iff₀ hR_pos).mp hm_ge2
        exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by linarith))
      exact ⟨max_eq_right (Nat.le_floor (by simpa using one_le_two.trans hexp_ge2)), hexp_ge2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_sub ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with m hm
      obtain ⟨hMx, hexp_ge2⟩ := hM_floor m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hm)
      set x : ℝ := Real.exp ((m : ℝ) * R - Real.sqrt m)
      have hlog_le := Real.log_le_log (by positivity) (show x / 2 ≤ (gaussianCodeSize R m : ℝ) by
        rw [hMx]; linarith [Nat.sub_one_lt_floor x])
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hlog_le
      rw [le_div_iff₀ hm_pos, show (R - Real.sqrt m / (m : ℝ) - Real.log 2 / (m : ℝ)) * (m : ℝ) =
        (m : ℝ) * R - Real.sqrt m - Real.log 2 by field_simp [hm_pos.ne']]
      linarith
    · filter_upwards [eventually_ge_atTop N] with m hm
      obtain ⟨hMx, _⟩ := hM_floor m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hm)
      have hM_le : (gaussianCodeSize R m : ℝ) ≤ Real.exp ((m : ℝ) * R - Real.sqrt m) := by
        rw [hMx]; exact Nat.floor_le (Real.exp_pos _).le
      have hlog_le : Real.log (gaussianCodeSize R m) ≤ (m : ℝ) * R - Real.sqrt m := by
        simpa [Real.log_exp] using
          Real.log_le_log (Nat.cast_pos.mpr (gaussianCodeSize_ge_one R m)) hM_le
      rw [div_le_iff₀ hm_pos, show (R - Real.sqrt m / (m : ℝ)) * (m : ℝ) =
        (m : ℝ) * R - Real.sqrt m by field_simp [hm_pos.ne']]
      linarith

private lemma disturbed_margin_holds {P' v : ℝ≥0} (hP'0 : 0 < (P' : ℝ)) (hv_pos : 0 < (v : ℝ))
    {R Δ : ℝ} (hΔ_eq : Δ = Real.log (1 + (P' : ℝ) / v) / 2 - R) (hΔ : 0 < Δ) :
    let δ : ℝ := min (1 / 2) (Δ / (3 * (1 + 3 / (2 * (v : ℝ)))))
    let ηy : ℝ := 2 * (v : ℝ) * (Δ / 3)
    let ηz : ℝ := (v : ℝ) * (Δ / 3)
    R ≤ Real.log (1 + (P' : ℝ) / (v : ℝ)) / 2 +
      ((1 - δ) * ((P' : ℝ) + v - ηy) - δ * (1 - δ)) / (2 * ((P' : ℝ) + v)) -
      ((1 + δ) * ((v : ℝ) + ηz) + δ * (1 + δ)) / (2 * (v : ℝ)) := by
  intro δ ηy ηz
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηy0 : 0 ≤ ηy := by positivity
  have hηz0 : 0 ≤ ηz := by positivity
  have hterm_y : ((1 - δ) * ηy + δ * (1 - δ)) / (2 * ((P' : ℝ) + v)) ≤ (ηy + δ) / (2 * (v : ℝ)) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hterm_z : ((1 + δ) * ηz + δ * (1 + δ)) / (2 * (v : ℝ)) ≤ (ηz + δ) / (v : ℝ) :=
    (div_le_div_of_nonneg_right (by nlinarith : (1 + δ) * ηz + δ * (1 + δ) ≤ 2 * (ηz + δ))
      (by positivity)).trans_eq (by field_simp [hv_pos.ne'])
  have h13v : 0 < 1 + 3 / (2 * (v : ℝ)) := by positivity
  have hδ_mul : δ * (1 + 3 / (2 * (v : ℝ))) ≤ Δ / 3 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h13v.le).trans_eq (by field_simp [h13v.ne'])
  have hηy_div : ηy / (2 * (v : ℝ)) = Δ / 3 := by dsimp only [ηy]; field_simp [hv_pos.ne']
  have hηz_div : ηz / (v : ℝ) = Δ / 3 := by dsimp only [ηz]; field_simp [hv_pos.ne']
  have hsplit : ((1 - δ) * ((P' : ℝ) + v - ηy) - δ * (1 - δ)) / (2 * ((P' : ℝ) + v)) -
      ((1 + δ) * ((v : ℝ) + ηz) + δ * (1 + δ)) / (2 * (v : ℝ)) =
      -(δ + ((1 - δ) * ηy + δ * (1 - δ)) / (2 * ((P' : ℝ) + v)) +
        ((1 + δ) * ηz + δ * (1 + δ)) / (2 * (v : ℝ))) := by
    field_simp [(add_pos hP'0 hv_pos).ne', hv_pos.ne']; ring
  have herr_sum : δ + (ηy + δ) / (2 * (v : ℝ)) + (ηz + δ) / (v : ℝ) =
      δ * (1 + 3 / (2 * (v : ℝ))) + ηy / (2 * (v : ℝ)) + ηz / (v : ℝ) := by
    field_simp [hv_pos.ne']; ring
  linarith

/-- **Direct coding theorem for the disturbed AWGN channel**: for `P > 0`, `v > 0`, and rate
$0 \le R < C_{\mathrm{nat}}(P / v)$, there exist $P' \in (0, P)$, $\delta > 0$, $\tau > 0$, and
$M(m) \ge 1$ with $\frac{1}{m}\log M(m) \to R$ whose expected decoding error tends to `0` under
any i.i.d.\ $\mathcal{N}(0, v)$ noise and disturbances obeying
$\mathbb{P}[\sum_{t=0}^{m-1} E_{m,t}^2 > m \delta^2] \to 0$. -/
theorem tendsto_integral_disturbed_awgn_error_zero
    {P : ℝ} (hP : 0 < P) {v : ℝ≥0} (hv : 0 < v)
    {R : ℝ} (hR0 : 0 ≤ R) (hRC : R < gaussianCapacityNats (P / v)) :
    ∃ (P' : ℝ≥0) (δ τ : ℝ) (M : ℕ → ℕ),
      0 < (P' : ℝ) ∧ (P' : ℝ) < P ∧ 0 < δ ∧ 0 < τ ∧ (∀ m, 1 ≤ M m) ∧
      Filter.Tendsto (fun m : ℕ ↦ Real.log (M m) / (m : ℝ)) Filter.atTop (𝓝 R) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
        (Z : ∀ m : ℕ, Fin m → Ω → ℝ),
        (∀ m, iIndepFun (Z m) P_Ω) → (∀ m t, HasLaw (Z m t) (gaussianReal 0 v) P_Ω) →
        ∀ (E : ∀ m : ℕ, Ω → (Fin m → ℝ)), (∀ m, Measurable (E m)) →
        Filter.Tendsto
          (fun m : ℕ ↦ P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E m ω t) ^ 2})
          Filter.atTop (𝓝 0) →
        ∀ [∀ m, NeZero (M m)] (i : ∀ m : ℕ, Fin (M m)),
        Filter.Tendsto (fun m : ℕ ↦ ∫ C, P_Ω.real
          {ω | gaussianThresholdDecode m (M m) P' τ R C
            (fun t ↦ clipBlockWord m P (C (i m)) t + E m ω t + Z m t ω) ≠ i m}
          ∂(gaussianCodebookMeasure m (M m) P')) Filter.atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  let P₀ : ℝ := (v : ℝ) * (Real.exp (2 * R) - 1)
  have hP₀_nonneg : 0 ≤ P₀ :=
    mul_nonneg hv_pos.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg zero_le_two hR0)))
  have hP₀_lt : P₀ < P := by
    rw [gaussianCapacityNats_def] at hRC
    have hexp : Real.exp (2 * R) < 1 + P / (v : ℝ) := by
      simpa [Real.exp_log (by positivity : 0 < 1 + P / (v : ℝ))] using
        Real.exp_lt_exp.mpr (by linarith : 2 * R < Real.log (1 + P / (v : ℝ)))
    have hmul := mul_lt_mul_of_pos_left hexp hv_pos
    rw [mul_add, mul_one, mul_div_cancel₀ _ hv_pos.ne'] at hmul
    change (v : ℝ) * (Real.exp (2 * R) - 1) < P; linarith
  let P' : ℝ≥0 := ⟨(P₀ + P) / 2, by positivity⟩
  have hP'0 : 0 < (P' : ℝ) := by change 0 < (P₀ + P) / 2; linarith
  have hP'P : (P' : ℝ) < P := by change (P₀ + P) / 2 < P; linarith
  have hP₀_lt_P' : P₀ < (P' : ℝ) := by change P₀ < (P₀ + P) / 2; linarith
  have hR_cap : R < Real.log (1 + (P' : ℝ) / v) / 2 := by
    have hdiv : P₀ / (v : ℝ) < (P' : ℝ) / (v : ℝ) := div_lt_div_of_pos_right hP₀_lt_P' hv_pos
    dsimp only [P₀] at hdiv; rw [mul_div_cancel_left₀ _ hv_pos.ne'] at hdiv
    have hlog : 2 * R < Real.log (1 + (P' : ℝ) / (v : ℝ)) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)
    linarith
  set Δ : ℝ := Real.log (1 + (P' : ℝ) / v) / 2 - R
  have hΔ : 0 < Δ := sub_pos.mpr hR_cap
  let δ : ℝ := min (1 / 2) (Δ / (3 * (1 + 3 / (2 * (v : ℝ)))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let ηy : ℝ := 2 * (v : ℝ) * (Δ / 3); let ηz : ℝ := (v : ℝ) * (Δ / 3)
  have hηy : 0 < ηy := by positivity
  have hηz : 0 < ηz := by positivity
  refine ⟨P', δ, (v : ℝ), gaussianCodeSize R, hP'0, hP'P, hδ0, hv_pos,
    gaussianCodeSize_ge_one R, tendsto_log_gaussianCodeSize_div hR0, ?_⟩
  intro Ω _ P_Ω _ Z hZ_indep hZ_law E hE_meas hE_tendsto _ i
  have hmargin := disturbed_margin_holds hP'0 hv_pos rfl hΔ
  let bound : ℕ → ℝ := fun m ↦ 2 * (P' : ℝ) ^ 2 / ((m : ℝ) * (P - P') ^ 2) +
    P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E m ω t) ^ 2} +
    2 * (v : ℝ) ^ 2 / ((m : ℝ) * ηz ^ 2) +
    2 * ((P' : ℝ) + v) ^ 2 / ((m : ℝ) * ηy ^ 2) + Real.exp (-Real.sqrt m)
  have hbound_tendsto : Filter.Tendsto bound Filter.atTop (𝓝 0) := by
    have h_inv : ∀ c : ℝ, Filter.Tendsto (fun m : ℕ ↦ c / (m : ℝ)) Filter.atTop (𝓝 0) :=
      fun c ↦ by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have ht1 : Filter.Tendsto
        (fun m : ℕ ↦ 2 * (P' : ℝ) ^ 2 / ((m : ℝ) * (P - P') ^ 2)) Filter.atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div_swap] using h_inv (2 * (P' : ℝ) ^ 2 / (P - P') ^ 2)
    have ht3 : Filter.Tendsto
        (fun m : ℕ ↦ 2 * (v : ℝ) ^ 2 / ((m : ℝ) * ηz ^ 2)) Filter.atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div_swap] using h_inv (2 * (v : ℝ) ^ 2 / ηz ^ 2)
    have ht4 : Filter.Tendsto
        (fun m : ℕ ↦ 2 * ((P' : ℝ) + v) ^ 2 / ((m : ℝ) * ηy ^ 2)) Filter.atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div_swap] using h_inv (2 * ((P' : ℝ) + v) ^ 2 / ηy ^ 2)
    have ht5 : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-Real.sqrt m)) Filter.atTop (𝓝 0) := by
      simp_rw [Real.exp_neg]
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [bound] using (((ht1.add hE_tendsto).add ht3).add ht4).add ht5
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
    ?_ hbound_tendsto
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hle := integral_disturbed_awgn_error_le m (gaussianCodeSize R m) hm1
    (NNReal.coe_pos.mp hP'0) hP'P hv_pos hδ0 hδ1 hηy hηz hmargin
    (Z m) (hZ_indep m) (hZ_law m) (E m) (hE_meas m) (i m)
  linarith [gaussianCodeSize_sub_one_mul_le R m]

/-- **Asymptotic average block error theorem for `gaussianThresholdBlockCode`** over deterministic
disturbances satisfying `SatisfiesBlockPower m (δ ^ 2) (e m)`. -/
theorem tendsto_integral_disturbed_awgn_avg_error_zero
    {P : ℝ} (hP : 0 < P) {v : ℝ≥0} (hv : 0 < v)
    {R : ℝ} (hR0 : 0 ≤ R) (hRC : R < gaussianCapacityNats (P / v)) :
    ∃ (P' : ℝ≥0) (δ τ : ℝ) (M : ℕ → ℕ),
      0 < (P' : ℝ) ∧ (P' : ℝ) < P ∧ 0 < δ ∧ 0 < τ ∧ (∀ m, 1 ≤ M m) ∧
      Filter.Tendsto (fun m : ℕ ↦ Real.log (M m) / (m : ℝ)) Filter.atTop (𝓝 R) ∧
      ∀ (e : ∀ m : ℕ, Fin m → ℝ), (∀ m, SatisfiesBlockPower m (δ ^ 2) (e m)) →
        ∀ [∀ m, NeZero (M m)],
        Filter.Tendsto (fun m : ℕ ↦ ∫ C, disturbedAvgBlockError (GaussianChannel.unitGain v)
          (gaussianThresholdBlockCode m (M m) hP.le P' τ R C) (e m)
          ∂(gaussianCodebookMeasure m (M m) P')) Filter.atTop (𝓝 0) := by
  obtain ⟨P', δ, τ, M, hP'0, hP'P, hδ, hτ, hM, hR_tendsto, herr⟩ :=
    tendsto_integral_disturbed_awgn_error_zero hP hv hR0 hRC
  refine ⟨P', δ, τ, M, hP'0, hP'P, hδ, hτ, hM, hR_tendsto, fun e he _ ↦ ?_⟩
  let Ω := ℕ → ℝ
  let P_Ω : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)
  let Z : ∀ m : ℕ, Fin m → Ω → ℝ := fun _ t ω ↦ ω t.val
  have hZ_meas : ∀ m t, Measurable (Z m t) := fun _ t ↦ measurable_pi_apply t.val
  have hZ_indep : ∀ m, iIndepFun (Z m) P_Ω := fun _ ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 v)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)).precomp Fin.val_injective
  have hZ_law : ∀ m t, HasLaw (Z m t) (gaussianReal 0 v) P_Ω := fun _ t ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 v) t.val).hasLaw
  let E : ∀ m : ℕ, Ω → (Fin m → ℝ) := fun m _ ↦ e m
  have hE_meas : ∀ m, Measurable (E m) := fun _ ↦ measurable_const
  have hE_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E m ω t) ^ 2})
      Filter.atTop (𝓝 0) := by
    have hzero : ∀ m : ℕ, P_Ω.real {ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E m ω t) ^ 2} = 0 :=
      fun m ↦ by
        rw [show {ω : Ω | (m : ℝ) * δ ^ 2 < ∑ t : Fin m, (E m ω t) ^ 2} = ∅ by
          ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (satisfiesBlockPower_def _ _ _).mp (he m), measureReal_empty]
    simp only [hzero]; exact tendsto_const_nhds
  let errProb : ∀ m : ℕ, Fin (M m) → ℝ := fun m j ↦
    ∫ C, P_Ω.real {ω | gaussianThresholdDecode m (M m) P' τ R C
      (fun t ↦ clipBlockWord m P (C j) t + E m ω t + Z m t ω) ≠ j}
      ∂(gaussianCodebookMeasure m (M m) P')
  have hcw_eq : ∀ (m : ℕ) (C : Fin (M m) → (Fin m → ℝ)) (j : Fin (M m)),
      disturbedCodeWordError (GaussianChannel.unitGain v)
        (gaussianThresholdBlockCode m (M m) hP.le P' τ R C) (e m) j =
      P_Ω.real {ω | gaussianThresholdDecode m (M m) P' τ R C
        (fun t ↦ clipBlockWord m P (C j) t + E m ω t + Z m t ω) ≠ j} := by
    intro m C j
    rw [disturbedCodeWordError_def, GaussianChannel.disturbedBlockMeasure_def,
      gaussianThresholdBlockCode_encode, gaussianThresholdBlockCode_decode]
    let Y_map : Ω → (Fin m → ℝ) := fun ω t ↦ clipBlockWord m P (C j) t + e m t + ω t.val
    have hY_indep : iIndepFun (fun t ω ↦ Y_map ω t) P_Ω :=
      (hZ_indep m).comp (fun t x ↦ clipBlockWord m P (C j) t + e m t + x) (fun _ ↦ by fun_prop)
    have hY_law : ∀ t : Fin m, HasLaw (fun ω ↦ Y_map ω t)
        (gaussianReal ((GaussianChannel.unitGain v).gain *
          clipBlockWord m P (C j) t + e m t) (GaussianChannel.unitGain v).noiseVar) P_Ω := by
      intro t; rw [GaussianChannel.unitGain_gain, one_mul, GaussianChannel.unitGain_noiseVar]
      simpa [Y_map, Z, zero_add] using
        gaussianReal_const_add (hZ_law m t) (clipBlockWord m P (C j) t + e m t)
    exact ((hY_indep.hasLaw_pi hY_law).measureReal_eq ((measurableSet_singleton j).compl.preimage
      (measurable_gaussianThresholdDecode m (M m) P' τ R C))).symm
  have havg_eq : ∀ m : ℕ, (∫ C, disturbedAvgBlockError (GaussianChannel.unitGain v)
        (gaussianThresholdBlockCode m (M m) hP.le P' τ R C) (e m)
        ∂(gaussianCodebookMeasure m (M m) P')) =
      (∑ j : Fin (M m), errProb m j) / (M m : ℝ) := by
    intro m; dsimp only [errProb]; simp_rw [disturbedAvgBlockError_def, hcw_eq]
    rw [integral_div, integral_finsetSum Finset.univ fun j _ ↦ ?_]
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ ?_)
    · have hmeas_all : MeasurableSet {p : (Fin (M m) → (Fin m → ℝ)) × Ω |
          gaussianThresholdDecode m (M m) P' τ R p.1
            (fun t ↦ clipBlockWord m P (p.1 j) t + E m p.2 t + Z m t p.2) ≠ j} :=
        (measurableSet_singleton j).compl.preimage (measurable_gaussianThresholdDecode_comp m
          (M m) P' τ R measurable_fst
          (measurable_disturbed_output_pair m (M m) P j (hE_meas m) (hZ_meas m)))
      exact (measurable_measure_prodMk_left hmeas_all).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have herr_m : ∀ m : ℕ, ∃ j₀ : Fin (M m),
      (∫ C, disturbedAvgBlockError (GaussianChannel.unitGain v)
        (gaussianThresholdBlockCode m (M m) hP.le P' τ R C) (e m)
        ∂(gaussianCodebookMeasure m (M m) P')) ≤ errProb m j₀ := by
    intro m; rw [havg_eq m]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (errProb m) Finset.univ_nonempty
    refine ⟨j₀, ?_⟩; rw [div_le_iff₀ (Nat.cast_pos.mpr (hM m))]
    exact (Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)).trans_eq (by simp [mul_comm])
  choose j_max hj_max using herr_m
  exact squeeze_zero (fun m ↦ integral_nonneg fun C ↦ disturbedAvgBlockError_nonneg _ _ _)
    hj_max (herr Z hZ_indep hZ_law E hE_meas hE_tendsto j_max)

end DisturbedAWGN

end PaperLib.InformationTheory

end
