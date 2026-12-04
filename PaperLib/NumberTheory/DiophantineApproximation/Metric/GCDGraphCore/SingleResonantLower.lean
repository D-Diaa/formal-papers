module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.CRTCount

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Probability.BorelCantelli.FatouSet

/-!
# Single-Denominator Paley–Zygmund Lower Bound

This module establishes the uniform single-denominator Paley–Zygmund lower bound
`volume_coprimeResonantSet_inter_Ico_ge` for coprime resonant sets on $[0, 1)$, proving
$\mathrm{vol}(\mathcal{A}^{\mathrm{cop}}(\psi, q) \cap [0, 1)) \ge
\frac{1}{25}\min(1, \mu_\psi(q))$ for all $q \ge 1$ and $0 \le \psi(q) \le q/4$.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with single-`q` resonant measure lower bounds.

## Main results

- `GCDGraphCore.volume_coprimeResonantSet_inter_Ico_ge`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

private lemma integral_finset_sum_real {ι : Type*} (μ : Measure ℝ)
    (T : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ T, Integrable (F i) μ) :
    ∫ x, (∑ i ∈ T, F i x) ∂μ = ∑ i ∈ T, ∫ x, F i x ∂μ := by
  classical
  have hint_sub : ∀ S : Finset ι, (∀ j ∈ S, Integrable (F j) μ) →
      Integrable (fun x ↦ ∑ j ∈ S, F j x) μ := by
    intro S hS
    induction S using Finset.induction with
    | empty => simp
    | @insert j S hj ihS =>
      simp only [Finset.sum_insert hj]
      exact (hS j (Finset.mem_insert_self j S)).add
        (ihS fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
  induction T using Finset.induction with
  | empty => simp
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hF i (Finset.mem_insert_self i T))
        (hint_sub T fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

/-- Single-`q` Paley–Zygmund lower bound for the coprime resonant set on `[0, 1)`. -/
theorem volume_coprimeResonantSet_inter_Ico_ge {ψ : ℕ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hψ0 : 0 ≤ ψ q) (hψ : ψ q ≤ (q : ℝ) / 4) :
    ENNReal.ofReal ((1 / 25 : ℝ) * min 1 (duffinWeight ψ q)) ≤
      volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1) := by
  classical
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htot_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  have htotR : (0 : ℝ) < Nat.totient q := Nat.cast_pos.mpr htot_pos
  let t : ℝ := min (ψ q) ((q : ℝ) / (Nat.totient q : ℝ))
  have ht0 : 0 ≤ t := le_min hψ0 (by positivity)
  have ht_le_ψ : t ≤ ψ q := min_le_left _ _
  have ht_le_q4 : t ≤ (q : ℝ) / 4 := ht_le_ψ.trans hψ
  let ψ' : ℕ → ℝ := fun n ↦ if n = q then t else 0
  have hdw' : duffinWeight ψ' q = min 1 (duffinWeight ψ q) := by
    simp only [duffinWeight_eq, ψ', ↓reduceIte, t]
    rcases le_total (ψ q) ((q : ℝ) / (Nat.totient q : ℝ)) with h | h
    · have h1 : (Nat.totient q : ℝ) * ψ q / (q : ℝ) ≤ 1 := by
        rw [div_le_one hqR]
        exact (mul_le_mul_of_nonneg_left h htotR.le).trans_eq (by field_simp)
      rw [min_eq_left h, min_eq_right h1]
    · have h1 : 1 ≤ (Nat.totient q : ℝ) * ψ q / (q : ℝ) := by
        rw [le_div_iff₀ hqR, one_mul]
        exact (by field_simp :
          (q : ℝ) = (Nat.totient q : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left h htotR.le)
      rw [min_eq_right h, min_eq_left h1]
      field_simp
  have hsub_res : TauCeti.coprimeResonantSet ψ' q ⊆ TauCeti.coprimeResonantSet ψ q := by
    intro x hx
    obtain ⟨hq', a, ha_cop, ha_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx
    refine TauCeti.mem_coprimeResonantSet.mpr ⟨hq', a, ha_cop, ha_le.trans ?_⟩
    simpa [ψ'] using ht_le_ψ
  have hvol_mono : volume (TauCeti.coprimeResonantSet ψ' q ∩ Set.Ico 0 1) ≤
      volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1) :=
    measure_mono (Set.inter_subset_inter_left _ hsub_res)
  refine le_trans ?_ hvol_mono
  rw [← hdw']
  rcases le_or_gt t (1 / 2 : ℝ) with ht_half | ht_gt
  · rw [volume_coprimeResonantSet_inter_Ico_eq hq (by simpa [ψ'] using ht0)
      (by simpa [ψ'] using ht_half)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdw_nn : 0 ≤ duffinWeight ψ' q := by
      rw [duffinWeight_eq]; simp only [ψ', ↓reduceIte]; positivity
    linarith
  · have hq3 : 3 ≤ q := by
      have : (2 : ℝ) < (q : ℝ) := by linarith
      exact_mod_cast (by
        by_contra hlt
        have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast (by omega : q ≤ 2)
        linarith)
    have hdw'_pos : 0 < duffinWeight ψ' q := by
      rw [duffinWeight_eq]; simp only [ψ', ↓reduceIte]; positivity
    have hdw'_le1 : duffinWeight ψ' q ≤ 1 := by
      rw [hdw']; exact min_le_left _ _
    let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
    have hR_card : R.card = Nat.totient q := by
      simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    let B : ℕ → Set ℝ := fun r ↦ Metric.closedBall ((r : ℝ) / (q : ℝ)) (t / (q : ℝ))
    let U : ℕ → Set ℝ := fun r ↦
      Set.Ico (0 : ℝ) 1 ∩ ⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' B r
    have hU_meas : ∀ r : ℕ, MeasurableSet (U r) := fun r ↦
      measurableSet_Ico.inter (MeasurableSet.iUnion fun _ ↦
        measurableSet_closedBall.preimage (measurable_id.sub_const _))
    have hU_sub : (⋃ r ∈ R, U r) ⊆ TauCeti.coprimeResonantSet ψ' q ∩ Set.Ico 0 1 := by
      intro x hx
      obtain ⟨r, hr, hx_ico, hx_u⟩ := mem_iUnion₂.mp hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_u
      rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hxk
      refine ⟨TauCeti.mem_coprimeResonantSet.mpr ⟨hq, (r : ℤ) + k * (q : ℤ), ?_, ?_⟩, hx_ico⟩
      · have hr_cop : IsCoprime (r : ℤ) (q : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hr).2
        exact IsCoprime.add_mul_right_left_iff.mpr hr_cop
      · have hle : |(q : ℝ) * x - ((r : ℤ) + k * (q : ℤ))| ≤ t := by
          have heq : (q : ℝ) * x - ((r : ℤ) + k * (q : ℤ)) =
              (q : ℝ) * ((x - (k : ℝ)) - (r : ℝ) / (q : ℝ)) := by
            push_cast; field_simp [hqR.ne']; ring
          rw [heq, abs_mul, abs_of_pos hqR]
          calc (q : ℝ) * |x - (k : ℝ) - (r : ℝ) / (q : ℝ)|
              ≤ (q : ℝ) * (t / (q : ℝ)) := mul_le_mul_of_nonneg_left hxk hqR.le
            _ = t := by field_simp [hqR.ne']
        simpa [ψ'] using hle
    have hU_vol : ∀ r ∈ R, volume (U r) = ENNReal.ofReal (2 * t / (q : ℝ)) := fun r _ ↦ by
      let I : ℤ → Set ℝ := fun k ↦ Set.Ico (-(k : ℝ)) (1 - (k : ℝ))
      have hU_eq : U r = ⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B r ∩ I k) := by
        ext x
        simp only [U, I, mem_inter_iff, mem_iUnion, mem_preimage, mem_Ico]
        constructor
        · rintro ⟨⟨hx0, hx1⟩, k, hxk⟩
          exact ⟨k, hxk, by linarith, by linarith⟩
        · rintro ⟨k, hxk, hk0, hk1⟩
          exact ⟨⟨by linarith, by linarith⟩, k, hxk⟩
      have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (B r ∩ I k₁) (B r ∩ I k₂)) := by
        intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
        rw [Set.mem_Ico] at hy1 hy2
        rcases lt_or_gt_of_ne hne with h | h
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
          linarith [hy1.2, hy2.1]
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
          linarith [hy1.1, hy2.2]
      have hdisj_pre : Pairwise (fun k₁ k₂ : ℤ ↦
          Disjoint ((fun x : ℝ ↦ x - (k₁ : ℝ)) ⁻¹' (B r ∩ I k₁))
            ((fun x : ℝ ↦ x - (k₂ : ℝ)) ⁻¹' (B r ∩ I k₂))) := by
        intro k₁ k₂ hne
        rw [Set.disjoint_iff]
        rintro x ⟨hx1, hx2⟩
        rw [mem_preimage, mem_inter_iff, Metric.mem_closedBall, Real.dist_eq] at hx1 hx2
        have hk_dist : |(k₂ : ℝ) - (k₁ : ℝ)| ≤ 2 * (t / (q : ℝ)) := by
          have heq : (k₂ : ℝ) - (k₁ : ℝ) =
              ((x - (k₁ : ℝ)) - (r : ℝ) / (q : ℝ)) -
                ((x - (k₂ : ℝ)) - (r : ℝ) / (q : ℝ)) := by ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith [hx1.1, hx2.1])
        have htq : 2 * (t / (q : ℝ)) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hqR]; linarith [ht_le_q4]
        have hk1 : |(k₂ : ℝ) - (k₁ : ℝ)| < 1 := by linarith
        rcases lt_or_gt_of_ne hne with h | h
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)] at hk1; linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)] at hk1; linarith
      have hmeas_pre : ∀ k : ℤ, MeasurableSet
          ((fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B r ∩ I k)) := fun _ ↦
        (measurableSet_closedBall.inter measurableSet_Ico).preimage (measurable_id.sub_const _)
      have hmeas_BI : ∀ k : ℤ, MeasurableSet (B r ∩ I k) := fun _ ↦
        measurableSet_closedBall.inter measurableSet_Ico
      calc volume (U r)
          = ∑' k : ℤ, volume ((fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B r ∩ I k)) := by
            rw [hU_eq]; exact measure_iUnion hdisj_pre hmeas_pre
        _ = ∑' k : ℤ, volume (B r ∩ I k) := by
            congr 1; funext k
            simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-(k : ℝ)) (B r ∩ I k)
        _ = volume (⋃ k : ℤ, B r ∩ I k) := (measure_iUnion hdisj hmeas_BI).symm
        _ = volume (B r) := by
            congr 1
            ext y
            simp only [mem_iUnion, mem_inter_iff, I, mem_Ico]
            constructor
            · rintro ⟨_, hy, _⟩; exact hy
            · intro hy
              refine ⟨⌈-y⌉, hy, ?_, ?_⟩
              · have := Int.le_ceil (-y)
                linarith
              · have := Int.ceil_lt_add_one (-y)
                linarith
        _ = ENNReal.ofReal (2 * t / (q : ℝ)) := by
            rw [Real.volume_closedBall]
            congr 1; ring
    let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    let Z : ℝ → ℝ := fun x ↦ ∑ r ∈ R, (U r).indicator 1 x
    have hZ_meas : Measurable Z :=
      Finset.measurable_sum R fun r _ ↦ measurable_const.indicator (hU_meas r)
    have hZ_nn : 0 ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun x ↦
      Finset.sum_nonneg fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hZ_le : ∀ x, Z x ≤ (R.card : ℝ) := fun x ↦ by
      calc Z x ≤ ∑ _r ∈ R, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ by by_cases hx : x ∈ U r <;> simp [hx]
        _ = (R.card : ℝ) := by simp
    have hZ_int : Integrable Z μ :=
      Integrable.of_bound hZ_meas.aestronglyMeasurable (R.card : ℝ)
        (Filter.Eventually.of_forall fun x ↦ by
          have hnn : 0 ≤ Z x := Finset.sum_nonneg fun r _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
          rw [Real.norm_of_nonneg hnn]
          exact hZ_le x)
    have hZ2_int : Integrable (fun x ↦ Z x ^ 2) μ :=
      Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable ((R.card : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hnn : 0 ≤ Z x := Finset.sum_nonneg fun r _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
          exact pow_le_pow_left₀ hnn (hZ_le x) 2)
    have hZ_integral : ∫ x, Z x ∂μ = 2 * duffinWeight ψ' q := by
      have hint_r : ∀ r ∈ R, Integrable ((U r).indicator (1 : ℝ → ℝ)) μ := fun r _ ↦
        Integrable.of_bound (measurable_const.indicator (hU_meas r)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ U r <;> simp [hx])
      calc ∫ x, Z x ∂μ
          = ∑ r ∈ R, ∫ x, (U r).indicator (1 : ℝ → ℝ) x ∂μ := by
            simp only [Z]
            exact integral_finset_sum_real μ R (fun r ↦ (U r).indicator (1 : ℝ → ℝ)) hint_r
        _ = ∑ r ∈ R, μ.real (U r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [integral_indicator_one (hU_meas r)]
        _ = ∑ r ∈ R, (2 * t / (q : ℝ)) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hU_sub_Ico : U r ⊆ Set.Ico 0 1 := Set.inter_subset_left
            rw [measureReal_def, Measure.restrict_apply (hU_meas r),
              Set.inter_eq_self_of_subset_left hU_sub_Ico, hU_vol r hr,
              ENNReal.toReal_ofReal (by positivity)]
        _ = (R.card : ℝ) * (2 * t / (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * duffinWeight ψ' q := by
            rw [hR_card, duffinWeight_eq]; simp only [ψ', ↓reduceIte]; ring
    have hZ_pos : 0 < ∫ x, Z x ∂μ := by rw [hZ_integral]; positivity
    have hZ2_integral_eq :
        ∫ x, Z x ^ 2 ∂μ = ∑ r₁ ∈ R, ∑ r₂ ∈ R, μ.real (U r₁ ∩ U r₂) := by
      have hsq_eq : ∀ x, Z x ^ 2 =
          ∑ p ∈ R ×ˢ R, (U p.1 ∩ U p.2).indicator (1 : ℝ → ℝ) x := fun x ↦ by
        simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h1 : x ∈ U p.1 <;> by_cases h2 : x ∈ U p.2 <;> simp [h1, h2]
      simp_rw [hsq_eq]
      have hint_pair : ∀ p ∈ R ×ˢ R, Integrable ((U p.1 ∩ U p.2).indicator (1 : ℝ → ℝ)) μ :=
        fun p _ ↦ Integrable.of_bound
          (measurable_const.indicator ((hU_meas p.1).inter (hU_meas p.2))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ U p.1 ∩ U p.2 <;> simp [hx])
      rw [integral_finset_sum_real μ (R ×ˢ R)
        (fun p : ℕ × ℕ ↦ (U p.1 ∩ U p.2).indicator (1 : ℝ → ℝ)) hint_pair]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_indicator_one ((hU_meas p.1).inter (hU_meas p.2))]
    have hZ2_le : ∫ x, Z x ^ 2 ∂μ ≤ 50 * duffinWeight ψ' q := by
      rw [hZ2_integral_eq]
      let diag := (R ×ˢ R).filter (fun p ↦ p.1 = p.2)
      let off := (R ×ˢ R).filter (fun p ↦ p.1 ≠ p.2)
      have hsplit : (∑ r₁ ∈ R, ∑ r₂ ∈ R, μ.real (U r₁ ∩ U r₂)) =
          (∑ p ∈ diag, μ.real (U p.1 ∩ U p.2)) + (∑ p ∈ off, μ.real (U p.1 ∩ U p.2)) := by
        rw [← Finset.sum_product']
        exact (Finset.sum_filter_add_sum_filter_not (R ×ˢ R) (fun p ↦ p.1 = p.2)
          (fun p ↦ μ.real (U p.1 ∩ U p.2))).symm
      have hdiag : ∑ p ∈ diag, μ.real (U p.1 ∩ U p.2) = 2 * duffinWeight ψ' q := by
        have hsub_diag : diag = R.image (fun r ↦ (r, r)) := by
          ext ⟨r₁, r₂⟩
          simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨r₁, h1, rfl, rfl⟩
          · rintro ⟨r, hr, rfl, rfl⟩; exact ⟨⟨hr, hr⟩, rfl⟩
        rw [hsub_diag, Finset.sum_image (fun r₁ _ r₂ _ h ↦ (Prod.mk.inj h).1)]
        calc ∑ r ∈ R, μ.real (U r ∩ U r)
            = ∑ r ∈ R, (2 * t / (q : ℝ)) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Set.inter_self, measureReal_def, Measure.restrict_apply (hU_meas r),
                Set.inter_eq_self_of_subset_left Set.inter_subset_left, hU_vol r hr,
                ENNReal.toReal_ofReal (by positivity)]
          _ = (R.card : ℝ) * (2 * t / (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 2 * duffinWeight ψ' q := by
              rw [hR_card, duffinWeight_eq]; simp only [ψ', ↓reduceIte]; ring
      let N : ℕ := Nat.floor (2 * t)
      let shifts : ℕ → Finset ℤ := fun M ↦
        {(M : ℤ), -(M : ℤ), (M : ℤ) - (q : ℤ), -(M : ℤ) + (q : ℤ)}
      have hoff_sub : off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty) ⊆
          (Finset.Icc 1 N).biUnion fun M ↦ (shifts M).biUnion fun M' ↦
            (Finset.range q ×ˢ Finset.range q).filter (fun ab ↦
              Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 q ∧
                (ab.1 : ℤ) - (ab.2 : ℤ) = M') := by
        rintro ⟨r₁, r₂⟩ hp
        obtain ⟨hp_off, x, hx1, hx2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_RR, hr_ne⟩ := Finset.mem_filter.mp hp_off
        obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hp_RR
        obtain ⟨⟨_hx0, _hx1_lt⟩, hx_u1⟩ := hx1
        obtain ⟨_, hx_u2⟩ := hx2
        obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp hx_u1
        obtain ⟨k₂, hxk₂⟩ := mem_iUnion.mp hx_u2
        rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hxk₁ hxk₂
        let m : ℤ := ((r₁ : ℤ) + k₁ * (q : ℤ)) - ((r₂ : ℤ) + k₂ * (q : ℤ))
        have hm_abs_le : (|(m : ℝ)| : ℝ) ≤ 2 * t := by
          have hm_eq : (m : ℝ) = (q : ℝ) * (((r₁ : ℝ) / (q : ℝ) - (x - (k₁ : ℝ))) -
              ((r₂ : ℝ) / (q : ℝ) - (x - (k₂ : ℝ)))) := by
            push_cast [m]; field_simp [hqR.ne']; ring
          rw [hm_eq, abs_mul, abs_of_pos hqR]
          have htri : |((r₁ : ℝ) / (q : ℝ) - (x - (k₁ : ℝ))) -
              ((r₂ : ℝ) / (q : ℝ) - (x - (k₂ : ℝ)))| ≤ 2 * t / (q : ℝ) := by
            have heq' : ((r₁ : ℝ) / (q : ℝ) - (x - (k₁ : ℝ))) -
                ((r₂ : ℝ) / (q : ℝ) - (x - (k₂ : ℝ))) =
                (x - (k₂ : ℝ) - (r₂ : ℝ) / (q : ℝ)) -
                  (x - (k₁ : ℝ) - (r₁ : ℝ) / (q : ℝ)) := by ring
            rw [heq']
            calc _ ≤ |x - (k₂ : ℝ) - (r₂ : ℝ) / (q : ℝ)| +
                  |x - (k₁ : ℝ) - (r₁ : ℝ) / (q : ℝ)| := abs_sub _ _
              _ ≤ t / (q : ℝ) + t / (q : ℝ) := add_le_add hxk₂ hxk₁
              _ = 2 * t / (q : ℝ) := by ring
          calc (q : ℝ) * _ ≤ (q : ℝ) * (2 * t / (q : ℝ)) := mul_le_mul_of_nonneg_left htri hqR.le
            _ = 2 * t := by field_simp [hqR.ne']
        have hm_ne : m ≠ 0 := by
          intro hm0
          have hdiff_div : ((q : ℤ)) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
            ⟨k₂ - k₁, by linarith [show m = 0 from hm0]⟩
          have hr₁_lt : r₁ < q := (Finset.mem_filter.mp hr₁).1 |> Finset.mem_range.mp
          have hr₂_lt : r₂ < q := (Finset.mem_filter.mp hr₂).1 |> Finset.mem_range.mp
          have : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by
            rcases hdiff_div with ⟨d, hd⟩
            have : d = 0 := by
              by_contra hd0
              rcases lt_or_gt_of_ne hd0 with h | h
              · have : d ≤ -1 := by omega
                nlinarith
              · have : 1 ≤ d := by omega
                nlinarith
            subst this; linarith
          exact hr_ne (by omega)
        have hm_nat_abs_le : m.natAbs ≤ N := by
          refine Nat.le_floor ?_
          have hcast' : (m.natAbs : ℝ) = |(m : ℝ)| := by
            rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
            exact congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs m).symm
          linarith
        have hm_nat_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm_ne
        have hr₁_lt : r₁ < q := (Finset.mem_filter.mp hr₁).1 |> Finset.mem_range.mp
        have hr₂_lt : r₂ < q := (Finset.mem_filter.mp hr₂).1 |> Finset.mem_range.mp
        have hdiff_shift : (r₁ : ℤ) - (r₂ : ℤ) ∈ shifts m.natAbs := by
          have hk_eq : (r₁ : ℤ) - (r₂ : ℤ) = m + (k₂ - k₁) * (q : ℤ) := by
            simp only [m]; ring
          have hm_half : (m.natAbs : ℝ) ≤ (q : ℝ) / 2 := by
            have hcast' : (m.natAbs : ℝ) = |(m : ℝ)| := by
              rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
              exact congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs m).symm
            linarith
          have hm2q : 2 * m.natAbs ≤ q := by
            have : (2 * (m.natAbs : ℝ)) ≤ (q : ℝ) := by linarith
            exact_mod_cast this
          have hk_bounds : -1 ≤ k₂ - k₁ ∧ k₂ - k₁ ≤ 1 := by
            have hm_bnd : -(q : ℤ) ≤ m ∧ m ≤ q := by omega
            constructor <;> nlinarith
          have hk_tri : k₂ - k₁ = -1 ∨ k₂ - k₁ = 0 ∨ k₂ - k₁ = 1 := by omega
          rcases le_or_gt 0 m with hm_nn | hm_neg
          · have hm_eq_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nn
            rcases hk_tri with hkm1 | hk0 | hk1
            · rw [hk_eq, hkm1, ← hm_eq_nat]
              simp [shifts, sub_eq_add_neg]
            · rw [hk_eq, hk0, zero_mul, add_zero, ← hm_eq_nat]
              simp [shifts]
            · have : (r₁ : ℤ) - (r₂ : ℤ) = m + (q : ℤ) := by rw [hk_eq, hk1, one_mul]
              omega
          · have hm_eq_nat : -(m.natAbs : ℤ) = m := by omega
            rcases hk_tri with hkm1 | hk0 | hk1
            · have : (r₁ : ℤ) - (r₂ : ℤ) = m - (q : ℤ) := by
                rw [hk_eq, hkm1]; ring
              omega
            · rw [hk_eq, hk0, zero_mul, add_zero, ← hm_eq_nat]
              simp [shifts]
            · rw [hk_eq, hk1, ← hm_eq_nat]
              simp [shifts]
        refine Finset.mem_biUnion.mpr ⟨m.natAbs, Finset.mem_Icc.mpr ⟨hm_nat_pos, hm_nat_abs_le⟩,
          Finset.mem_biUnion.mpr ⟨(r₁ : ℤ) - (r₂ : ℤ), hdiff_shift,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr₁).1,
              (Finset.mem_filter.mp hr₂).1⟩, (Finset.mem_filter.mp hr₁).2,
              (Finset.mem_filter.mp hr₂).2, rfl⟩⟩⟩
      have hoff_sum_le : ∑ p ∈ off, μ.real (U p.1 ∩ U p.2) ≤
          ∑ p ∈ off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty), (2 * t / (q : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not off (fun p ↦ (U p.1 ∩ U p.2).Nonempty)]
        have hzero : ∑ p ∈ off.filter (fun p ↦ ¬ (U p.1 ∩ U p.2).Nonempty),
            μ.real (U p.1 ∩ U p.2) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hne : U p.1 ∩ U p.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp
            (Finset.mem_filter.mp hp).2
          simp [hne]
        rw [hzero, add_zero]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_off := (Finset.mem_filter.mp hp).1
        have hp1 : p.1 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
        calc μ.real (U p.1 ∩ U p.2)
            ≤ μ.real (U p.1) := measureReal_mono Set.inter_subset_left
          _ = 2 * t / (q : ℝ) := by
              rw [measureReal_def, Measure.restrict_apply (hU_meas p.1),
                Set.inter_eq_self_of_subset_left Set.inter_subset_left, hU_vol p.1 hp1,
                ENNReal.toReal_ofReal (by positivity)]
      have hoff_card_le :
          ((off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty)).card : ℝ) ≤
            4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
              (Real.exp 1 * (2 * t)) := by
        have h1 : ((off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty)).card : ℝ) ≤
            ∑ M ∈ Finset.Icc 1 N, ∑ M' ∈ shifts M,
              (((Finset.range q ×ˢ Finset.range q).filter (fun ab ↦
                Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 q ∧
                  (ab.1 : ℤ) - (ab.2 : ℤ) = M')).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hoff_sub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun M _ ↦ Finset.card_biUnion_le))
        have h2 : ∀ M ∈ Finset.Icc 1 N, ∀ M' ∈ shifts M,
            (((Finset.range q ×ˢ Finset.range q).filter (fun ab ↦
              Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 q ∧
                (ab.1 : ℤ) - (ab.2 : ℤ) = M')).card : ℝ) ≤
              ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
                ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
          intro M _hM M' hM'
          have hcrt := card_crt_global_le hq hq M'
          dsimp only at hcrt
          have hgq : Nat.gcd q q = q := Nat.gcd_self q
          have hqq : q / q = 1 := Nat.div_self hq
          rw [hgq, hqq] at hcrt
          simp only [mul_one, isCoprime_one_right, Nat.cast_one, ↓reduceIte,
            Nat.primeFactors_one, Finset.prod_empty] at hcrt
          refine hcrt.trans_eq ?_
          have hfilt_eq :
              (q.primeFactors \ ∅).filter (fun p : ℕ ↦ (p : ℤ) ∣ M') =
                (Nat.gcd M q).primeFactors := by
            ext p
            simp only [Finset.sdiff_empty, Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
            constructor
            · rintro ⟨⟨hp_pr, hpq, _⟩, hpM'⟩
              have hpM : (p : ℤ) ∣ (M : ℤ) := by
                simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hM'
                rcases hM' with rfl | rfl | rfl | rfl
                · exact hpM'
                · exact dvd_neg.mp hpM'
                · have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
                  simpa using dvd_add hpM' hpqZ
                · have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
                  have : (p : ℤ) ∣ -(M : ℤ) := by simpa using dvd_sub hpM' hpqZ
                  exact dvd_neg.mp this
              exact ⟨hp_pr, Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpM) hpq,
                Nat.gcd_ne_zero_right (by omega : q ≠ 0)⟩
            · rintro ⟨hp_pr, hpg, _⟩
              have hpM : p ∣ M := hpg.trans (Nat.gcd_dvd_left M q)
              have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right M q)
              have hpM' : (p : ℤ) ∣ M' := by
                have hpMZ : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
                have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
                simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hM'
                rcases hM' with rfl | rfl | rfl | rfl
                · exact hpMZ
                · exact dvd_neg.mpr hpMZ
                · exact dvd_sub hpMZ hpqZ
                · exact dvd_add (dvd_neg.mpr hpMZ) hpqZ
              exact ⟨⟨hp_pr, hpq, (by omega : q ≠ 0)⟩, hpM'⟩
          rw [hfilt_eq]
          ring
        have h3 : ∑ M ∈ Finset.Icc 1 N, ∑ M' ∈ shifts M,
              (((Finset.range q ×ˢ Finset.range q).filter (fun ab ↦
                Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 q ∧
                  (ab.1 : ℤ) - (ab.2 : ℤ) = M')).card : ℝ) ≤
            4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
              ∑ M ∈ Finset.Icc 1 N, ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
          calc _ ≤ ∑ M ∈ Finset.Icc 1 N, ∑ _M' ∈ shifts M,
                  (((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
                    ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1)) :=
                Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun M' hM' ↦ h2 M hM M' hM'
            _ ≤ ∑ M ∈ Finset.Icc 1 N, 4 *
                  (((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
                    ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1)) := by
                refine Finset.sum_le_sum fun M _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                have hsh_card : ((shifts M).card : ℝ) ≤ 4 := by
                  have h4a := Finset.card_insert_le (M : ℤ) {-(M : ℤ), (M : ℤ) - q, -(M : ℤ) + q}
                  have h4b := Finset.card_insert_le (-(M : ℤ)) {(M : ℤ) - q, -(M : ℤ) + q}
                  have h4c := Finset.card_insert_le ((M : ℤ) - q) {-(M : ℤ) + q}
                  have h4d : ({-(M : ℤ) + q} : Finset ℤ).card = 1 := Finset.card_singleton _
                  have h4 : (shifts M).card ≤ 4 := by dsimp only [shifts]; omega
                  exact_mod_cast h4
                exact mul_le_mul_of_nonneg_right hsh_card (by
                  refine mul_nonneg (mul_nonneg (sq_nonneg _) hqR.le)
                    (Finset.prod_nonneg fun p hp ↦ ?_)
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
                    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
                  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                  positivity)
            _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        have hN_le : (N : ℝ) ≤ 2 * t := Nat.floor_le (by positivity)
        have hsum_Icc := sum_Icc_prod_one_sub_inv_le q N hq
        calc ((off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty)).card : ℝ)
            ≤ 4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) *
                ∑ M ∈ Finset.Icc 1 N,
                  ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
              h1.trans h3
          _ ≤ 4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) * (Real.exp 1 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_Icc (by positivity)
          _ ≤ 4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) * (Real.exp 1 * (2 * t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hN_le (Real.exp_pos 1).le) (by positivity)
      have hoff_le : ∑ p ∈ off, μ.real (U p.1 ∩ U p.2) ≤ 48 * duffinWeight ψ' q := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hsum_const :
            ∑ _p ∈ off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty), (2 * t / (q : ℝ)) =
              ((off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty)).card : ℝ) * (2 * t / (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        calc ∑ p ∈ off, μ.real (U p.1 ∩ U p.2)
            ≤ ((off.filter (fun p ↦ (U p.1 ∩ U p.2).Nonempty)).card : ℝ) * (2 * t / (q : ℝ)) :=
              hoff_sum_le.trans_eq hsum_const
          _ ≤ (4 * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 2 * (q : ℝ) * (Real.exp 1 * (2 * t))) *
                (2 * t / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right hoff_card_le (by positivity)
          _ = 16 * Real.exp 1 * (duffinWeight ψ' q) ^ 2 := by
              rw [duffinWeight_eq]; simp only [ψ', ↓reduceIte]; field_simp [hqR.ne']; ring
          _ ≤ 16 * 3 * (duffinWeight ψ' q) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [he3]) (sq_nonneg _)
          _ = 48 * (duffinWeight ψ' q * duffinWeight ψ' q) := by ring
          _ ≤ 48 * (duffinWeight ψ' q * 1) := by gcongr
          _ = 48 * duffinWeight ψ' q := by ring
      rw [hsplit, hdiag]
      linarith
    have hpz := ProbabilityTheory.paley_zygmund_gt_of_integral_pos
      hZ_meas hZ_nn hZ_int hZ2_int le_rfl zero_le_one hZ_pos
    simp only [sub_zero, one_pow, one_mul, zero_mul] at hpz
    have hset_sub : {x | 0 < Z x} ∩ Set.Ico (0 : ℝ) 1 ⊆
        TauCeti.coprimeResonantSet ψ' q ∩ Set.Ico 0 1 := by
      rintro x ⟨hxZ, _hx_ico⟩
      change 0 < Z x at hxZ
      have hex : ∃ r ∈ R, (U r).indicator (1 : ℝ → ℝ) x ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have : Z x = 0 := Finset.sum_eq_zero hnone
        linarith
      obtain ⟨r, hr, hrx⟩ := hex
      have hxr : x ∈ U r := by
        by_contra hxnr
        exact hrx (Set.indicator_of_notMem hxnr _)
      exact hU_sub (Set.mem_biUnion hr hxr)
    have hvol_ge :
        (1 / 25 : ℝ) * duffinWeight ψ' q ≤
          (volume (TauCeti.coprimeResonantSet ψ' q ∩ Set.Ico 0 1)).toReal := by
      calc (1 / 25 : ℝ) * duffinWeight ψ' q
          ≤ (2 * duffinWeight ψ' q) ^ 2 / (50 * duffinWeight ψ' q) := by
            have : (2 * duffinWeight ψ' q) ^ 2 / (50 * duffinWeight ψ' q) =
                (2 / 25 : ℝ) * duffinWeight ψ' q := by
              field_simp [hdw'_pos.ne']; ring
            linarith
        _ ≤ (∫ x, Z x ∂μ) ^ 2 / (∫ x, Z x ^ 2 ∂μ) := by
            rw [hZ_integral]
            have hZ2_pos : 0 < ∫ x, Z x ^ 2 ∂μ := by
              by_contra hle
              push Not at hle
              have h0 : ∫ x, Z x ^ 2 ∂μ = 0 :=
                le_antisymm hle (integral_nonneg fun x ↦ sq_nonneg _)
              have : ∫ x, Z x ∂μ = 0 := by
                have hae : (fun x ↦ Z x ^ 2) =ᵐ[μ] 0 :=
                  (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hZ2_int).mp h0
                have hZ0 : Z =ᵐ[μ] 0 := hae.mono fun x hx ↦ sq_eq_zero_iff.mp hx
                exact integral_eq_zero_of_ae hZ0
              linarith
            exact div_le_div_of_nonneg_left (sq_nonneg _) hZ2_pos hZ2_le
        _ ≤ μ.real {x | 0 < Z x} := hpz
        _ = (volume ({x | 0 < Z x} ∩ Set.Ico (0 : ℝ) 1)).toReal := by
            rw [measureReal_def, Measure.restrict_apply (measurableSet_lt measurable_const hZ_meas)]
        _ ≤ (volume (TauCeti.coprimeResonantSet ψ' q ∩ Set.Ico 0 1)).toReal := by
            refine ENNReal.toReal_mono (measure_mono Set.inter_subset_right |>.trans_lt
              (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top) |>.ne)
              (measure_mono hset_sub)
    refine ENNReal.ofReal_le_of_le_toReal hvol_ge

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
