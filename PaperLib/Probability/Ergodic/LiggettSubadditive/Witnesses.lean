module

public import PaperLib.Probability.Ergodic.LiggettSubadditive.Ergodic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Nontrivial Witnesses and Sharpness Counterexamples for Liggett's Ergodic Theorems

Concrete separation witnesses and sharpness counterexamples for
`PaperLib.ProbabilityTheory.IsLiggettSuperadditive` and
`PaperLib.ProbabilityTheory.IsLiggettSubadditive`:

- `PaperLib.ProbabilityTheory.partialSumCoord`: additive coordinate partial-sum array on
  `ℕ → ℝ`, satisfying `PaperLib.ProbabilityTheory.IsLiggettSuperadditive` under any i.i.d. law
  with integrable negative part
  (`PaperLib.ProbabilityTheory.isLiggettSuperadditive_partialSumCoord`), with exact asymptotic
  slope `PaperLib.ProbabilityTheory.superadditiveGamma_partialSumCoord`.
- `PaperLib.ProbabilityTheory.exists_isLiggettSuperadditive_finite`: symmetric Bernoulli partial
  sums achieving finite positive slope `1 / 2`.
- `PaperLib.ProbabilityTheory.exists_isLiggettSuperadditive_top`: heavy-tailed dyadic i.i.d.
  partial sums achieving infinite slope `⊤`.
- `PaperLib.ProbabilityTheory.exists_isLiggettSubadditive_bot`: negated heavy-tailed dyadic
  i.i.d. partial sums satisfying `PaperLib.ProbabilityTheory.IsLiggettSubadditive` with infinite
  slope `⊥`.
- `PaperLib.ProbabilityTheory.exists_not_isLiggettSuperadditive`: non-tautology witness on any
  nonzero measure space.
- `PaperLib.ProbabilityTheory.exists_superadditiveGamma_eq_bot`: sharpness counterexample showing
  that dropping one-step negative-part integrability allows `superadditiveGamma = ⊥`.

## Main declarations

- `PaperLib.ProbabilityTheory.partialSumCoord`, `PaperLib.ProbabilityTheory.partialSumCoord_def`,
  `PaperLib.ProbabilityTheory.partialSumCoord_self`,
  `PaperLib.ProbabilityTheory.isLiggettSuperadditive_partialSumCoord`,
  `PaperLib.ProbabilityTheory.superadditiveGamma_partialSumCoord`
- `PaperLib.ProbabilityTheory.exists_isLiggettSuperadditive_finite`,
  `PaperLib.ProbabilityTheory.exists_isLiggettSuperadditive_top`,
  `PaperLib.ProbabilityTheory.exists_isLiggettSubadditive_bot`,
  `PaperLib.ProbabilityTheory.exists_not_isLiggettSuperadditive`,
  `PaperLib.ProbabilityTheory.exists_superadditiveGamma_eq_bot`

## References

- T. M. Liggett, *An Improved Subadditive Ergodic Theorem*, Ann. Probab. 13 (1985), 1279-1285,
  `doi:10.1214/aop/1176992811`.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985,
  `doi:10.1007/978-1-4613-8542-4`.
- J. F. C. Kingman, *Subadditive Ergodic Theory*, Ann. Probab. 1 (1973), 883-899,
  `doi:10.1214/aop/1176996798`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

open Filter Finset Function MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Additive partial-sum array `X m n x = ∑ i ∈ Ico m n, x i` on sequence space `ℕ → ℝ`. -/
def partialSumCoord (m n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Ico m n, x i

lemma partialSumCoord_def (m n : ℕ) (x : ℕ → ℝ) :
    partialSumCoord m n x = ∑ i ∈ Ico m n, x i := by
  rw [partialSumCoord]

@[simp, grind =] lemma partialSumCoord_self (m : ℕ) (x : ℕ → ℝ) : partialSumCoord m m x = 0 := by
  simp [partialSumCoord]

private lemma identDistrib_eval_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    IdentDistrib (fun x : ℕ → ℝ ↦ x i) id (Measure.infinitePi (fun _ : ℕ ↦ ν)) ν :=
  ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).map_eq.trans Measure.map_id.symm⟩

private lemma iIndepFun_disjoint_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    {e : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on e)) :
    iIndepFun (fun n ω ↦ ∑ i ∈ e n, X i ω) P := by
  classical
  have := hX.isProbabilityMeasure
  let bSigma (T : Finset ℕ) : MeasurableSpace Ω :=
    ⨆ n ∈ T, ⨆ i ∈ e n, MeasurableSpace.comap (X i) inferInstance
  have hsum_meas : ∀ n, Measurable[bSigma {n}] (fun ω ↦ ∑ i ∈ e n, X i ω) := fun n ↦
    Finset.measurable_sum (e n) fun i hi ↦ Measurable.of_comap_le <|
      le_iSup₂_of_le n (Finset.mem_singleton_self n)
        (le_iSup₂ (f := fun i (_ : i ∈ e n) ↦ MeasurableSpace.comap (X i) inferInstance) i hi)
  have h_indep_split : ∀ (a : ℕ) (T : Finset ℕ), a ∉ T →
      Indep (bSigma {a}) (bSigma T) P := fun a T ha ↦ by
    have hdisj_set : Disjoint (↑(e a) : Set ℕ) (⋃ n ∈ T, (e n : Set ℕ)) := by
      rw [Set.disjoint_iUnion₂_right]
      intro n hn
      exact Finset.disjoint_coe.mpr (hdisj (fun h ↦ ha (h ▸ hn)))
    have h_ind := indep_iSup_of_disjoint (fun i ↦ (hXm i).comap_le) hX.iIndep hdisj_set
    have h_eq_a : bSigma {a} =
        ⨆ i ∈ (↑(e a) : Set ℕ), MeasurableSpace.comap (X i) inferInstance := by
      simp [bSigma]
    have h_le_T : bSigma T ≤
        ⨆ i ∈ (⋃ n ∈ T, (e n : Set ℕ)), MeasurableSpace.comap (X i) inferInstance := by
      refine iSup₂_le fun n hn ↦ iSup₂_le fun i hi ↦ ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ ⋃ n ∈ T, (e n : Set ℕ)) ↦
        MeasurableSpace.comap (X i) inferInstance) i (Set.mem_biUnion hn hi)
    exact indep_of_indep_of_le (h_eq_a ▸ h_ind) le_rfl h_le_T
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hA : MeasurableSet[bSigma {a}] ((fun ω ↦ ∑ i ∈ e a, X i ω) ⁻¹' B a) :=
      (hsum_meas a) (hB a (Finset.mem_insert_self a T))
    have hT : MeasurableSet[bSigma T]
        (⋂ n ∈ T, (fun ω ↦ ∑ i ∈ e n, X i ω) ⁻¹' B n) :=
      Finset.measurableSet_biInter T fun n hn ↦ by
        have h_mono : bSigma {n} ≤ bSigma T := iSup₂_le fun m hm ↦ by
          rw [Finset.mem_singleton.mp hm]
          exact le_iSup₂ (f := fun m (_ : m ∈ T) ↦
            ⨆ i ∈ e m, MeasurableSpace.comap (X i) inferInstance) n hn
        exact h_mono _ ((hsum_meas n) (hB n (Finset.mem_insert_of_mem hn)))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (Indep_iff _ _ _).1 (h_indep_split a T ha) _ _ hA hT,
      ih fun n hn ↦ hB n (Finset.mem_insert_of_mem hn)]

/-- On `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ ν))` for any probability measure `ν` on `ℝ` with
integrable negative part, `partialSumCoord` satisfies `IsLiggettSuperadditive`. -/
theorem isLiggettSuperadditive_partialSumCoord (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hneg : Integrable (fun u : ℝ ↦ max (-u) 0) ν) :
    IsLiggettSuperadditive (Measure.infinitePi (fun _ : ℕ ↦ ν)) partialSumCoord := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hmeas : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (partialSumCoord m n) := fun _ _ _ ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hsup : ∀ᵐ x ∂P, IsZeroSuperadditiveArray (fun m n ↦ partialSumCoord m n x) :=
    Eventually.of_forall fun x ↦ isZeroSuperadditiveArray_iff.mpr
      ⟨partialSumCoord_self 0 x, fun m n hmn ↦ (sum_Ico_consecutive x (Nat.zero_le m) hmn).le⟩
  have hstat : ∀ m : ℕ, IdentDistrib (fun x (k : ℕ) ↦ partialSumCoord m (m + k) x)
      (fun x (k : ℕ) ↦ partialSumCoord (m + 1) (m + k + 1) x) P P := fun m ↦ by
    let Ψ : (ℕ → ℝ) → ℕ → ℝ := fun y k ↦ ∑ j ∈ range k, y j
    have hΨ : Measurable Ψ :=
      measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have h_pres : MeasurePreserving (TauCeti.Probability.shift ℝ) P P :=
      ⟨TauCeti.Probability.measurable_shift,
        Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩
    have h_eq : ∀ j, (fun x k ↦ partialSumCoord j (j + k) x) =
        Ψ ∘ ((TauCeti.Probability.shift ℝ)^[j]) := fun j ↦ by
      ext x k
      simp only [Function.comp_apply, Ψ, partialSumCoord_def,
        TauCeti.Probability.shift_iterate_apply]
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun i _ ↦ congrArg x (by omega)
    have h_s : (fun x k ↦ partialSumCoord (m + 1) (m + k + 1) x) =
        Ψ ∘ ((TauCeti.Probability.shift ℝ)^[m + 1]) := by
      rw [← h_eq (m + 1)]; ext x k; congr 1; omega
    refine ⟨(measurable_pi_iff.mpr fun k ↦ hmeas (Nat.le_add_right m k)).aemeasurable,
      (measurable_pi_iff.mpr fun k ↦ hmeas (by omega)).aemeasurable, ?_⟩
    rw [h_eq m, h_s, ← Measure.map_map hΨ (TauCeti.Probability.measurable_shift_iterate m),
      ← Measure.map_map hΨ (TauCeti.Probability.measurable_shift_iterate (m + 1)),
      (h_pres.iterate m).map_eq, (h_pres.iterate (m + 1)).map_eq]
  have hindep : ∀ ⦃k : ℕ⦄, 1 ≤ k →
      iIndepFun (fun n (x : ℕ → ℝ) ↦ partialSumCoord (n * k) ((n + 1) * k) x) P := fun {k} _ ↦ by
    let e : ℕ → Finset ℕ := fun n ↦ Ico (n * k) ((n + 1) * k)
    have h_disj : Pairwise (Disjoint on e) := fun m n hmn ↦ by
      rw [Function.onFun, Finset.disjoint_iff_ne]
      intro a ha b hb
      rw [Finset.mem_Ico] at ha hb
      rcases lt_or_gt_of_ne hmn with h | h
      · have : (m + 1) * k ≤ n * k := Nat.mul_le_mul_right k h; omega
      · have : (n + 1) * k ≤ m * k := Nat.mul_le_mul_right k h; omega
    have h_coord : iIndepFun (fun i (x : ℕ → ℝ) ↦ x i) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
    exact iIndepFun_disjoint_finset_sum h_coord (fun i ↦ measurable_pi_apply i) h_disj
  refine ⟨hmeas, hsup, fun {k} hk ↦ ?_, hstat, ?_⟩
  · refine isErgodicProcess_of_iIndepFun_identDistrib (hindep hk) fun n ↦ ?_
    have h_id := (identDistrib_increments_zero_of_stat hstat (n * k)).comp (measurable_pi_apply k)
    change IdentDistrib (partialSumCoord (n * k) ((n + 1) * k))
      (partialSumCoord (0 * k) ((0 + 1) * k)) P P
    rw [show (n + 1) * k = n * k + k by ring, zero_mul, zero_add, one_mul]
    exact h_id
  · convert (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).integrable_comp_of_integrable
      hneg using 1
    ext x; simp [partialSumCoord_def]

/-- For i.i.d. coordinates with law `ν` (`Integrable (fun u ↦ max (-u) 0) ν`), the asymptotic
slope of `partialSumCoord` equals `erealIntegral ν id`. -/
theorem superadditiveGamma_partialSumCoord (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hneg : Integrable (fun u : ℝ ↦ max (-u) 0) ν) :
    superadditiveGamma (Measure.infinitePi (fun _ : ℕ ↦ ν)) partialSumCoord =
      erealIntegral ν id := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hneg_nu : negExpectation ν id < ⊤ := negExpectation_lt_top_of_integrable_negPart hneg
  have h_add : ∀ n, erealIntegral P (partialSumCoord 0 (n + 1)) =
      erealIntegral P (partialSumCoord 0 n) + erealIntegral ν id := fun n ↦ by
    have h_sp : partialSumCoord 0 (n + 1) = partialSumCoord 0 n + fun x : ℕ → ℝ ↦ x n := by
      ext x; simp [partialSumCoord_def, Nat.Ico_zero_eq_range, sum_range_succ]
    have hm : Measurable (partialSumCoord 0 n) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    rw [h_sp, erealIntegral_add hm.aemeasurable (measurable_pi_apply n).aemeasurable
      ((isLiggettSuperadditive_partialSumCoord ν hneg).negExpectation_zero_lt_top n)
      (by
        rw [negExpectation_eq_of_identDistrib (identDistrib_eval_infinitePi ν n)]
        exact hneg_nu),
      erealIntegral_eq_of_identDistrib (identDistrib_eval_infinitePi ν n)]
  have h0 : erealIntegral P (partialSumCoord 0 0) = 0 := by
    rw [show partialSumCoord 0 0 = 0 from funext fun _ ↦ partialSumCoord_self 0 _,
      erealIntegral_zero]
  have h_term : ∀ n : {n : ℕ // 1 ≤ n},
      erealIntegral P (partialSumCoord 0 n.1) / (n.1 : EReal) = erealIntegral ν id := by
    rintro ⟨n, hn⟩; by_cases htop : erealIntegral ν id = ⊤
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      have h_top : erealIntegral P (partialSumCoord 0 (m + 1)) = ⊤ := by
        rw [h_add m, htop]
        exact EReal.add_top_of_ne_bot (erealIntegral_ne_bot_of_negExpectation_lt_top
          ((isLiggettSuperadditive_partialSumCoord ν hneg).negExpectation_zero_lt_top m))
      change erealIntegral P (partialSumCoord 0 (m + 1)) / ((m + 1 : ℕ) : EReal) = _
      have hn_pos : (0 : EReal) < ((m + 1 : ℕ) : EReal) := by exact_mod_cast hn
      rw [h_top, EReal.top_div_of_pos_ne_top hn_pos (EReal.coe_ne_top _), htop]
    · let r : ℝ := (erealIntegral ν id).toReal
      have hr : erealIntegral ν id = (r : EReal) :=
        (EReal.coe_toReal htop (erealIntegral_ne_bot_of_negExpectation_lt_top hneg_nu)).symm
      have h_mul : ∀ m : ℕ, erealIntegral P (partialSumCoord 0 m) =
          (((m : ℝ) * r : ℝ) : EReal) := fun m ↦ by
        induction m with
        | zero => simp [h0]
        | succ m ih => rw [h_add m, ih, hr, ← EReal.coe_add]; congr 1; push_cast; ring
      rw [h_mul n, hr, show (((n : ℝ) * r : ℝ) : EReal) / (n : EReal) =
          ((((n : ℝ) * r) / (n : ℝ) : ℝ) : EReal) by rw [EReal.coe_div]; rfl,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [superadditiveGamma_def]
  change (⨆ n : {n : ℕ // 1 ≤ n}, erealIntegral P (partialSumCoord 0 n.1) / (n.1 : EReal)) = _
  simp_rw [h_term]; have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩; exact ciSup_const

private noncomputable def dyadicPosLaw : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ (k + 1))

private lemma isProbabilityMeasure_dyadicPosLaw : IsProbabilityMeasure dyadicPosLaw := by
  refine ⟨?_⟩; rw [dyadicPosLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, pow_succ', ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
      rw [← ENNReal.inv_two_add_inv_two,
        ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr (by norm_num))],
    ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_top.mpr (by norm_num))]

private lemma posExpectation_dyadicPosLaw : posExpectation dyadicPosLaw id = ⊤ := by
  rw [posExpectation_def, dyadicPosLaw, lintegral_sum_measure]
  have h_term (k : ℕ) : ∫⁻ x, ENNReal.ofReal x ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
      Measure.dirac ((2 : ℝ) ^ (k + 1))) = 1 := by
    rw [lintegral_smul_measure, lintegral_dirac' _ ENNReal.measurable_ofReal, smul_eq_mul,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  simp_rw [id_eq, h_term]; exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

private lemma negExpectation_dyadicPosLaw : negExpectation dyadicPosLaw id = 0 := by
  rw [negExpectation_def, dyadicPosLaw, lintegral_sum_measure]
  have h_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal (-x)) :=
    ENNReal.measurable_ofReal.comp measurable_neg
  have h_term (k : ℕ) : ∫⁻ x, ENNReal.ofReal (-x) ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
      Measure.dirac ((2 : ℝ) ^ (k + 1))) = 0 := by
    have h_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
    rw [lintegral_smul_measure, lintegral_dirac' _ h_m, smul_eq_mul,
      ENNReal.ofReal_of_nonpos (by linarith), mul_zero]
  simp_rw [id_eq, h_term]; simp

/-- **Nontrivial finite-slope witness**: symmetric Bernoulli partial sums on `(ℕ → ℝ)` satisfy
`IsLiggettSuperadditive` with `superadditiveGamma = 1 / 2` and
`superadditiveGammaReal = 1 / 2`. -/
theorem exists_isLiggettSuperadditive_finite :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ),
      IsLiggettSuperadditive μ partialSumCoord ∧
        superadditiveGamma μ partialSumCoord = ((1 / 2 : ℝ) : EReal) ∧
        superadditiveGammaReal μ partialSumCoord = 1 / 2 := by
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have h_dir (a : ℝ) : Integrable (id : ℝ → ℝ) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
    (integrable_dirac (f := (id : ℝ → ℝ)) (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by norm_num))
  have h_neg : Integrable (fun u : ℝ ↦ max (-u) 0) ν :=
    ((h_dir 0).add_measure (h_dir 1)).neg.sup (integrable_zero _ _ _)
  have h_eq : erealIntegral ν id = ((1 / 2 : ℝ) : EReal) := by
    rw [erealIntegral_eq_integral_of_integrable ((h_dir 0).add_measure (h_dir 1))]
    congr 1; rw [integral_add_measure (h_dir 0) (h_dir 1), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; norm_num [ENNReal.toReal_inv]
  refine ⟨Measure.infinitePi (fun _ : ℕ ↦ ν), inferInstance,
    isLiggettSuperadditive_partialSumCoord ν h_neg, ?_, ?_⟩
  · rw [superadditiveGamma_partialSumCoord ν h_neg, h_eq]
  · rw [superadditiveGammaReal_def, superadditiveGamma_partialSumCoord ν h_neg, h_eq]; simp

/-- **Nontrivial infinite-slope witness (`γ = ⊤`)**: heavy-tailed dyadic i.i.d. partial sums
satisfy `IsLiggettSuperadditive` with `superadditiveGamma = ⊤`. -/
theorem exists_isLiggettSuperadditive_top :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ),
      IsLiggettSuperadditive μ partialSumCoord ∧ superadditiveGamma μ partialSumCoord = ⊤ := by
  have : IsProbabilityMeasure dyadicPosLaw := isProbabilityMeasure_dyadicPosLaw
  have hneg : Integrable (fun u : ℝ ↦ max (-u) 0) dyadicPosLaw := by
    refine ⟨(measurable_id.neg.max measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun u : ℝ ↦ max (-u) 0)
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    have h0 := negExpectation_eq_lintegral_negPart dyadicPosLaw id
    simp only [id_eq, negExpectation_dyadicPosLaw] at h0; rw [← h0]; exact ENNReal.zero_lt_top
  refine ⟨Measure.infinitePi (fun _ : ℕ ↦ dyadicPosLaw), inferInstance,
    isLiggettSuperadditive_partialSumCoord dyadicPosLaw hneg, ?_⟩
  rw [superadditiveGamma_partialSumCoord dyadicPosLaw hneg]
  exact erealIntegral_eq_top_of_pos_eq_top posExpectation_dyadicPosLaw
    (by rw [negExpectation_dyadicPosLaw]; exact ENNReal.zero_lt_top)

/-- **Nontrivial subadditive `⊥` witness**: negated heavy-tailed dyadic partial sums satisfy
`IsLiggettSubadditive` with `subadditiveGamma = ⊥`. -/
theorem exists_isLiggettSubadditive_bot :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ),
      IsLiggettSubadditive μ (-partialSumCoord) ∧
        subadditiveGamma μ (-partialSumCoord) = ⊥ := by
  obtain ⟨μ, hprob, hsup, htop⟩ := exists_isLiggettSuperadditive_top
  have hguard : ∀ n : ℕ, 1 ≤ n →
      posExpectation μ (partialSumCoord 0 n) < ⊤ ∨
        negExpectation μ (partialSumCoord 0 n) < ⊤ :=
    fun n _ ↦ Or.inr (hsup.negExpectation_zero_lt_top n)
  exact ⟨μ, hprob, isLiggettSubadditive_neg_iff.mpr hsup, by
    rw [subadditiveGamma_neg hguard, htop, EReal.neg_top]⟩

/-- **Non-tautology witness**: on any nonzero measure space `(Ω, μ)`, the constant array `1`
fails `IsLiggettSuperadditive`. -/
theorem exists_not_isLiggettSuperadditive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NeZero μ] : ∃ X : ℕ → ℕ → Ω → ℝ, ¬ IsLiggettSuperadditive μ X := by
  refine ⟨fun _ _ _ ↦ 1, fun h ↦ ?_⟩
  have h0 : ∀ᵐ _ω ∂μ, (1 : ℝ) = 0 := h.ae_superadditive.mono fun _ hω ↦ hω.1
  simp only [one_ne_zero, eventually_false_iff_eq_bot, ae_eq_bot] at h0; exact NeZero.ne μ h0

/-- **Sharpness witness for `integrable_negPart`**: dropping one-step negative-part integrability
allows an i.i.d. partial-sum process whose `superadditiveGamma` equals `⊥`. -/
theorem exists_superadditiveGamma_eq_bot :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ),
      superadditiveGamma μ partialSumCoord = ⊥ := by
  have : IsProbabilityMeasure dyadicPosLaw := isProbabilityMeasure_dyadicPosLaw
  let ν : Measure ℝ := Measure.map Neg.neg dyadicPosLaw
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have h_neg_top : negExpectation ν id = ⊤ := by
    have h_id : IdentDistrib (-id : ℝ → ℝ) id dyadicPosLaw ν :=
      ⟨measurable_neg.aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
    rw [← negExpectation_eq_of_identDistrib h_id, negExpectation_neg]
    exact posExpectation_dyadicPosLaw
  have h_ae_nonpos_ν : ∀ᵐ u ∂ν, u ≤ 0 := by
    change ∀ᵐ u ∂Measure.map Neg.neg dyadicPosLaw, id u ≤ 0
    rw [ae_map_iff measurable_neg.aemeasurable (measurableSet_le measurable_id measurable_const),
      ae_iff, show {x : ℝ | ¬ id (-x) ≤ 0} = Set.Iio 0 by ext; simp,
      dyadicPosLaw, Measure.sum_apply _ measurableSet_Iio]
    simp [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem]
  have h_ae_nonpos : ∀ᵐ x ∂P, ∀ i : ℕ, x i ≤ 0 := ae_all_iff.mpr fun i ↦ by
    have h_null := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i)
      |>.quasiMeasurePreserving.preimage_null
        (show ν {u : ℝ | ¬ u ≤ 0} = 0 from by rwa [← ae_iff])
    rwa [ae_iff]
  refine ⟨P, inferInstance, ?_⟩
  rw [superadditiveGamma_def, iSup_eq_bot]; rintro ⟨n, hn⟩
  have h_le : partialSumCoord 0 n ≤ᵐ[P] fun x : ℕ → ℝ ↦ x 0 := h_ae_nonpos.mono fun x hx ↦ by
    have h_sp : ∑ i ∈ Ico 0 n, x i = x 0 + ∑ i ∈ Ico 1 n, x i := by
      rw [← sum_Ico_consecutive x (Nat.zero_le 1) hn, Nat.Ico_succ_singleton, sum_singleton]
    change partialSumCoord 0 n x ≤ x 0; rw [partialSumCoord_def, h_sp]
    linarith [sum_nonpos (s := Ico 1 n) fun i _ ↦ hx i]
  have h_pos_0 : posExpectation P (partialSumCoord 0 n) = 0 := le_antisymm
    ((posExpectation_mono_ae (h_ae_nonpos.mono fun _ hx ↦ sum_nonpos fun i _ ↦ hx i)).trans_eq
      posExpectation_zero) bot_le
  have h_neg_n : negExpectation P (partialSumCoord 0 n) = ⊤ := top_unique <| by
    have h_anti := negExpectation_anti_ae h_le
    rwa [negExpectation_eq_of_identDistrib (identDistrib_eval_infinitePi ν 0),
      h_neg_top] at h_anti
  rw [erealIntegral_eq_bot_of_neg_eq_top (by rw [h_pos_0]; exact ENNReal.zero_lt_top) h_neg_n]
  exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.coe_ne_top n)

end PaperLib.ProbabilityTheory
