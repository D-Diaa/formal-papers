module

public import PaperLib.Probability.LevyProcess.LevySupport.LargeJumpTail

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Isolated-Jump Non-Temperedness and Running-Supremum Lower Bounds

This module establishes the second Borel–Cantelli isolated-jump criterion for almost-sure failure of
temperedness (`∉ 𝓢'`) and polynomial running-supremum divergence for canonical pure-jump real Lévy
processes:

1. **Isolated large-jump intervals**: when `∑_n ν.real {|x| > (n + 1)^m} = ∞` for every `m : ℕ`,
   almost surely under `canonicalPureJumpLaw ν` there exist infinitely many unit intervals
   `(n, n + 1]` containing a single isolated large jump of size `> (n + 1)^m` in
   `(n + 1/4, n + 3/4)` and no other jumps of size `≥ 1`, forcing `largeJumpProcess ν t ω` to have
   constant sign and magnitude `> (1/2) (n + 1)^m` throughout `[n, n + 1/4]` or
   `[n + 3/4, n + 1]`.
2. **Running-supremum polynomial lower bound and non-temperedness**:
   * `PaperLib.ProbabilityTheory.ae_frequently_rpow_mul_abs_largeJumpProcess_gt`: for every
     `η > 0`, almost surely `lim sup_{t → ∞} t ^ (-1 / η) * |largeJumpProcess ν t| = ∞`.
   * `PaperLib.ProbabilityTheory.ae_not_isTemperedDistribution_largeJumpProcess_of_not_summable`:
     almost surely the half-line distribution of `largeJumpProcess ν` is not tempered (`∉ 𝓢'`).
   * When `ν` is also symmetric, the half-line distribution of `canonicalPureJumpProcess ν` is
     almost surely not tempered:
`PaperLib.ProbabilityTheory.ae_not_isTemperedDistribution_canonicalPureJumpProcess_of_not_summable`.

## Main results

* `PaperLib.ProbabilityTheory.ae_frequently_rpow_mul_abs_largeJumpProcess_gt`,
  `PaperLib.ProbabilityTheory.ae_not_isTemperedDistribution_largeJumpProcess_of_not_summable`, and
`PaperLib.ProbabilityTheory.ae_not_isTemperedDistribution_canonicalPureJumpProcess_of_not_summable`.

## References

* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
* W. E. Pruitt, *The growth of random walks and Lévy processes*,
  Ann. Probab. **9** (1981), 948–956, DOI: `10.1214/aop/1176994266`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped Distributions ENNReal NNReal ProbabilityTheory Real

namespace PaperLib.ProbabilityTheory
/-! ### Isolated-jump non-temperedness and running-supremum lower bounds -/

section IsolatedJumpNonTempered

private lemma ennreal_tsum_ofReal_eq_top_of_not_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hnsum : ¬ Summable f) :
    (∑' n : ℕ, ENNReal.ofReal (f n)) = ∞ := by
  by_contra hne
  have hsum_fin : Summable (fun n : ℕ ↦ (ENNReal.ofReal (f n)).toReal) :=
    ENNReal.summable_toReal hne
  apply hnsum
  refine hsum_fin.congr fun n ↦ ENNReal.toReal_ofReal (hf n)

private lemma ae_frequently_isolated_jump_interval {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hdiv : ∀ m : ℕ, ¬ Summable (fun n : ℕ ↦ ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν, ∀ m : ℕ,
      ∃ᶠ n : ℕ in atTop,
        ((∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 4),
            (1 / 2) * ((n : ℝ) + 1) ^ m < largeJumpProcess ν t ω) ∨
          (∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 4),
            largeJumpProcess ν t ω < -((1 / 2) * ((n : ℝ) + 1) ^ m)) ∨
          (∀ t ∈ Icc ((n : ℝ) + 3 / 4) ((n : ℝ) + 1),
            (1 / 2) * ((n : ℝ) + 1) ^ m < largeJumpProcess ν t ω) ∨
          (∀ t ∈ Icc ((n : ℝ) + 3 / 4) ((n : ℝ) + 1),
            largeJumpProcess ν t ω < -((1 / 2) * ((n : ℝ) + 1) ^ m))) := by
  let _ := hν.sigmaFinite
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  let P := canonicalPureJumpLaw ν
  have hprm := isPRM_canonicalPureJumpLaw hν
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let J_big (n m : ℕ) : Set (ℝ × ℝ) :=
    Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4) ×ˢ {x : ℝ | ((n : ℝ) + 1) ^ m < |x|}
  let J_all (n : ℕ) : Set (ℝ × ℝ) :=
    Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ {x : ℝ | 1 ≤ |x|}
  let J_rest (n m : ℕ) : Set (ℝ × ℝ) := J_all n \ J_big n m
  have hJ_big_m (n m : ℕ) : MeasurableSet (J_big n m) :=
    measurableSet_Ioo.prod (measurableSet_lt measurable_const continuous_abs.measurable)
  have hJ_all_m (n : ℕ) : MeasurableSet (J_all n) :=
    measurableSet_Ioc.prod (measurableSet_le measurable_const continuous_abs.measurable)
  have hJ_rest_m (n m : ℕ) : MeasurableSet (J_rest n m) := (hJ_all_m n).diff (hJ_big_m n m)
  have hJ_sub (n m : ℕ) : J_big n m ⊆ J_all n := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ m :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hn1.trans hx.le
  have hΛ_big (n m : ℕ) : Λ (J_big n m) =
      ENNReal.ofReal (1 / 2) * ν {x : ℝ | ((n : ℝ) + 1) ^ m < |x|} := by
    have hvol : volume.restrict (Ioi (0 : ℝ)) (Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4)) =
        ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (fun t ht ↦ by
          have h1 : (n : ℝ) + (1 / 4 : ℝ) < t := ht.1
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hq : (0 : ℝ) < 1 / 4 := by norm_num
          change (0 : ℝ) < t
          linarith),
        Real.volume_Ioo]
      congr 1; ring
    simp only [Λ, J_big, Measure.prod_prod, hvol]
  have hΛ_all (n : ℕ) : Λ (J_all n) = ν {x : ℝ | 1 ≤ |x|} := by
    simp [Λ, J_all, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg n))),
      Real.volume_Ioc]
  have hΛ_all_fin (n : ℕ) : Λ (J_all n) < ∞ := by
    rw [hΛ_all]; simpa [Real.norm_eq_abs] using hν.measure_norm_ge_lt_top one_pos
  have hΛ_big_fin (n m : ℕ) : Λ (J_big n m) < ∞ :=
    (measure_mono (hJ_sub n m)).trans_lt (hΛ_all_fin n)
  have hΛ_rest_fin (n m : ℕ) : Λ (J_rest n m) < ∞ :=
    (measure_mono sdiff_subset).trans_lt (hΛ_all_fin n)
  let E (n m : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {ω | ω (J_big n m) = 1 ∧ ω (J_rest n m) = 0}
  have hEm (n m : ℕ) : MeasurableSet (E n m) :=
    (MeasurableSet.preimage (measurableSet_singleton 1)
        (Measure.measurable_coe (hJ_big_m n m))).inter
      (MeasurableSet.preimage (measurableSet_singleton 0)
        (Measure.measurable_coe (hJ_rest_m n m)))
  have hE_indep (m : ℕ) : iIndepSet (fun n ↦ E n m) P := by
    let strip (n : ℕ) : Set (ℝ × ℝ) := Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ univ
    have hstrip_m (n : ℕ) : MeasurableSet (strip n) := measurableSet_Ioc.prod MeasurableSet.univ
    have hstrip_disj : Pairwise (Disjoint on strip) := by
      intro i j hij
      wlog hlt : i < j generalizing i j with H
      · exact (H hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun t h1 h2 ↦ ?_))
      have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [h1.2, h2.1]
    let φ (n : ℕ) (ξ : Measure (ℝ × ℝ)) : ℝ :=
      ({μ : Measure (ℝ × ℝ) | μ (J_big n m) = 1 ∧ μ (J_rest n m) = 0}).indicator (fun _ ↦ (1 : ℝ)) ξ
    have hφm (n : ℕ) : Measurable (φ n) := measurable_const.indicator (hEm n m)
    have hind_fn := (hprm.iIndepFun_restrict hstrip_m hstrip_disj).comp φ hφm
    have hgen_le (n : ℕ) : MeasurableSpace.generateFrom {E n m} ≤
        MeasurableSpace.comap (φ n ∘ fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (strip n))
          inferInstance := by
      refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      rw [mem_singleton_iff] at hs; subst hs
      refine ⟨{1}, measurableSet_singleton 1, ?_⟩
      ext ω
      have hbig_eq : (ω.restrict (strip n)) (J_big n m) = ω (J_big n m) := by
        rw [Measure.restrict_apply (hJ_big_m n m), inter_eq_left.mpr ((hJ_sub n m).trans
          (Set.prod_mono Subset.rfl fun _ _ ↦ mem_univ _))]
      have hrest_eq : (ω.restrict (strip n)) (J_rest n m) = ω (J_rest n m) := by
        rw [Measure.restrict_apply (hJ_rest_m n m), inter_eq_left.mpr (sdiff_subset.trans
          (Set.prod_mono Subset.rfl fun _ _ ↦ mem_univ _))]
      simp [E, φ, hbig_eq, hrest_eq]
    rw [iIndepSet_iff]
    intro s' f hf
    exact (iIndepFun_iff _ _ P).mp hind_fn s' fun i hi ↦ hgen_le i _ (hf i hi)
  have hE_prob (n m : ℕ) :
      P (E n m) = ENNReal.ofReal ((Real.exp (-ν.real {x : ℝ | 1 ≤ |x|}) / 2) *
        ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|}) := by
    let A : Fin 2 → Set (ℝ × ℝ) := ![J_big n m, J_rest n m]
    have hAm : ∀ i : Fin 2, MeasurableSet (A i) := fun i ↦ by
      fin_cases i <;> simp [A, hJ_big_m, hJ_rest_m]
    have hAdisj : Pairwise (Disjoint on A) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hij
    have hlaw := hprm.hasLaw_eval_pi hAm hAdisj
    have hset_eq : E n m = (fun ω (i : Fin 2) ↦ ω (A i)) ⁻¹' ({![1, 0]} : Set (Fin 2 → ℝ≥0∞)) := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [A, h1, h2]
      · intro h
        exact ⟨by simpa [A] using congrFun h 0, by simpa [A] using congrFun h 1⟩
    have hsingleton_m : MeasurableSet ({![1, 0]} : Set (Fin 2 → ℝ≥0∞)) :=
      MeasurableSet.singleton _
    rw [hset_eq, ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe (hAm i))
      hsingleton_m]
    change (Measure.map (fun ω (i : Fin 2) ↦ (id ω) (A i)) P) {![1, 0]} = _
    rw [hlaw.map_eq]
    have hfin0 : Λ (A 0) ≠ ∞ := (hΛ_big_fin n m).ne
    have hfin1 : Λ (A 1) ≠ ∞ := (hΛ_rest_fin n m).ne
    have hpi_eq : ({![1, 0]} : Set (Fin 2 → ℝ≥0∞)) =
        Set.univ.pi ![({(1 : ℝ≥0∞)} : Set ℝ≥0∞), ({(0 : ℝ≥0∞)} : Set ℝ≥0∞)] := by
      ext v
      simp only [mem_singleton_iff, Set.mem_pi]
      refine ⟨fun h i _ ↦ ?_, fun h ↦ ?_⟩
      · fin_cases i <;> simp [h]
      · have h0 : v 0 ∈ ({(1 : ℝ≥0∞)} : Set ℝ≥0∞) := h 0 (mem_univ 0)
        have h1 : v 1 ∈ ({(0 : ℝ≥0∞)} : Set ℝ≥0∞) := h 1 (mem_univ 1)
        simp only [mem_singleton_iff] at h0 h1
        ext i; fin_cases i <;> simp [h0, h1]
    rw [hpi_eq, Measure.pi_pi]
    simp only [Λ, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hfin0, hfin1, ↓reduceIte,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(1 : ℝ≥0∞)}) = {(1 : ℕ)} by ext k; simp,
      show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}) = {(0 : ℕ)} by ext k; simp,
      poissonMeasure, Measure.sum_apply _ (measurableSet_singleton _), smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul, indicator_singleton,
      Pi.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]
    let lam : ℝ := ν.real {x : ℝ | 1 ≤ |x|}
    let p : ℝ := ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|}
    have hr0 : (((volume.restrict (Ioi (0 : ℝ))).prod ν (A 0)).toNNReal : ℝ) = (1 / 2) * p := by
      change ((Λ (A 0)).toNNReal : ℝ) = (1 / 2) * p
      dsimp only [A, Matrix.cons_val_zero, p]
      rw [ENNReal.coe_toNNReal_eq_toReal, hΛ_big, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (by norm_num), Measure.real]
    have hr1 :
        (((volume.restrict (Ioi (0 : ℝ))).prod ν (A 1)).toNNReal : ℝ) = lam - (1 / 2) * p := by
      change ((Λ (A 1)).toNNReal : ℝ) = lam - (1 / 2) * p
      dsimp only [A, Matrix.cons_val_one, Matrix.cons_val_fin_one, lam, p]
      have hun : J_all n = J_big n m ∪ J_rest n m := (union_sdiff_cancel (hJ_sub n m)).symm
      have hdisj : Disjoint (J_big n m) (J_rest n m) := disjoint_sdiff_self_right
      have hadd := measure_union (μ := Λ) hdisj (hJ_rest_m n m)
      rw [← hun] at hadd
      have hadd_r := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (hΛ_big_fin n m).ne (hΛ_rest_fin n m).ne,
        hΛ_all, hΛ_big, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hadd_r
      rw [ENNReal.coe_toNNReal_eq_toReal]
      change (Λ (J_rest n m)).toReal = _
      dsimp [Measure.real] at hadd_r ⊢
      linarith
    rw [hr0, hr1, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, pow_one, pow_zero,
      div_one, div_one, mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc Real.exp (-((1 / 2) * p)) * ((1 / 2) * p) * Real.exp (-(lam - (1 / 2) * p))
        = (Real.exp (-((1 / 2) * p)) * Real.exp (-(lam - (1 / 2) * p))) * ((1 / 2) * p) := by ring
      _ = Real.exp (-lam) * ((1 / 2) * p) := by rw [← Real.exp_add]; congr 2; ring
      _ = (Real.exp (-lam) / 2) * p := by ring
  have hfreq_E : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, ω ∈ E n m := by
    rw [ae_all_iff]; intro m
    have hsum_top : (∑' n : ℕ, P (E n m)) = ∞ := by
      simp_rw [hE_prob]
      refine ennreal_tsum_ofReal_eq_top_of_not_summable
        (fun n ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg) fun hsumm ↦ hdiv m ?_
      have hc_pos : 0 < Real.exp (-ν.real {x : ℝ | 1 ≤ |x|}) / 2 := by positivity
      refine (hsumm.mul_left (Real.exp (-ν.real {x : ℝ | 1 ≤ |x|}) / 2)⁻¹).congr fun n ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    have hlim1 := ProbabilityTheory.measure_limsup_eq_one (fun n ↦ hEm n m) (hE_indep m) hsum_top
    have hlim_meas : MeasurableSet (limsup (fun n ↦ E n m) atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
        MeasurableSet.iUnion fun _ ↦ hEm n m
    rw [← prob_compl_eq_zero_iff hlim_meas] at hlim1
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ᶠ n in atTop, ω ∈ E n m} = (limsup (fun n ↦ E n m) atTop)ᶜ := by
      ext ω; simp [mem_limsup_iff_frequently_mem]
    rw [hcompl]
    exact hlim1
  let A_pos (n m : ℕ) : Set (ℝ × ℝ) := J_big n m ∩ (univ ×ˢ Ici 1)
  let A_neg (n m : ℕ) : Set (ℝ × ℝ) := J_big n m ∩ (univ ×ˢ Iic (-1))
  have hApos_m (n m : ℕ) : MeasurableSet (A_pos n m) :=
    (hJ_big_m n m).inter (MeasurableSet.univ.prod measurableSet_Ici)
  have hAneg_m (n m : ℕ) : MeasurableSet (A_neg n m) :=
    (hJ_big_m n m).inter (MeasurableSet.univ.prod measurableSet_Iic)
  filter_upwards [ae_largeJump_Ioc_sub_rep hν, hfreq_E,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      (hprm.ae_exists_eq_natCast (hApos_m n m)
        ((measure_mono inter_subset_left).trans_lt (hΛ_big_fin n m))).and
      (hprm.ae_exists_eq_natCast (hAneg_m n m)
        ((measure_mono inter_subset_left).trans_lt (hΛ_big_fin n m)))]
    with ω ⟨_, hrep⟩ hfreq hnat m
  refine (hfreq m).mono fun n hEn ↦ ?_
  have hsplit_big : J_big n m = A_pos n m ∪ A_neg n m := by
    ext ⟨t, x⟩
    simp only [A_pos, A_neg, J_big, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq, mem_univ,
      mem_Ici, mem_Iic, true_and, mem_union]
    constructor
    · rintro ⟨ht, hx⟩
      have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ m :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rcases le_abs.mp (hn1.trans hx.le) with h1 | h2
      · exact Or.inl ⟨⟨ht, hx⟩, h1⟩
      · exact Or.inr ⟨⟨ht, hx⟩, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_pn : Disjoint (A_pos n m) (A_neg n m) :=
    disjoint_left.mpr fun p hp1 hp2 ↦ by
      linarith [show (1 : ℝ) ≤ p.2 from hp1.2.2, show p.2 ≤ (-1 : ℝ) from hp2.2.2]
  have hconst_left : ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 4),
      largeJumpProcess ν t ω = largeJumpProcess ν n ω := by
    intro t ht
    have h1 := hrep (Nat.cast_nonneg n) ht.1
    have hsub1 : Ioc (n : ℝ) t ×ˢ Ici 1 ⊆ J_rest n m := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      refine ⟨⟨⟨hs.1, hs.2.trans (by linarith [ht.2])⟩,
        le_abs.mpr (Or.inl hx)⟩, fun hbig ↦ ?_⟩
      linarith [hs.2, ht.2, hbig.1.1]
    have hsub2 : Ioc (n : ℝ) t ×ˢ Iic (-1) ⊆ J_rest n m := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hx' : x ≤ -1 := hx
      refine ⟨⟨⟨hs.1, hs.2.trans (by linarith [ht.2])⟩,
        show (1 : ℝ) ≤ |x| from le_abs.mpr (Or.inr (by linarith))⟩, fun hbig ↦ ?_⟩
      linarith [hs.2, ht.2, hbig.1.1]
    have h0_pos : ω (Ioc (n : ℝ) t ×ˢ Ici 1) = 0 := measure_mono_null hsub1 hEn.2
    have h0_neg : ω (Ioc (n : ℝ) t ×ˢ Iic (-1)) = 0 := measure_mono_null hsub2 hEn.2
    have hp_eq : posLargeJumpProcess ν t ω = posLargeJumpProcess ν n ω := by
      have h := h1.1
      rw [Measure.restrict_eq_zero.mpr h0_pos, lintegral_zero_measure, ENNReal.toReal_zero] at h
      linarith
    have hn_eq : negLargeJumpProcess ν t ω = negLargeJumpProcess ν n ω := by
      have h := h1.2
      rw [Measure.restrict_eq_zero.mpr h0_neg, lintegral_zero_measure, ENNReal.toReal_zero] at h
      linarith
    simp [largeJumpProcess_def, hp_eq, hn_eq]
  have hconst_right : ∀ t ∈ Icc ((n : ℝ) + 3 / 4) ((n : ℝ) + 1),
      largeJumpProcess ν t ω = largeJumpProcess ν ((n : ℝ) + 1) ω := by
    intro t ht
    have h1 := hrep (show 0 ≤ t by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]) ht.2
    have hsub1 : Ioc t ((n : ℝ) + 1) ×ˢ Ici 1 ⊆ J_rest n m := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      refine ⟨⟨⟨by linarith [ht.1, hs.1, Nat.cast_nonneg (α := ℝ) n], hs.2⟩,
        le_abs.mpr (Or.inl hx)⟩, fun hbig ↦ ?_⟩
      linarith [hs.1, ht.1, hbig.1.2]
    have hsub2 : Ioc t ((n : ℝ) + 1) ×ˢ Iic (-1) ⊆ J_rest n m := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hx' : x ≤ -1 := hx
      refine ⟨⟨⟨by linarith [ht.1, hs.1, Nat.cast_nonneg (α := ℝ) n], hs.2⟩,
        show (1 : ℝ) ≤ |x| from le_abs.mpr (Or.inr (by linarith))⟩, fun hbig ↦ ?_⟩
      linarith [hs.1, ht.1, hbig.1.2]
    have h0_pos : ω (Ioc t ((n : ℝ) + 1) ×ˢ Ici 1) = 0 := measure_mono_null hsub1 hEn.2
    have h0_neg : ω (Ioc t ((n : ℝ) + 1) ×ˢ Iic (-1)) = 0 := measure_mono_null hsub2 hEn.2
    have hp_eq : posLargeJumpProcess ν ((n : ℝ) + 1) ω = posLargeJumpProcess ν t ω := by
      have h := h1.1
      rw [Measure.restrict_eq_zero.mpr h0_pos, lintegral_zero_measure, ENNReal.toReal_zero] at h
      linarith
    have hn_eq : negLargeJumpProcess ν ((n : ℝ) + 1) ω = negLargeJumpProcess ν t ω := by
      have h := h1.2
      rw [Measure.restrict_eq_zero.mpr h0_neg, lintegral_zero_measure, ENNReal.toReal_zero] at h
      linarith
    simp [largeJumpProcess_def, hp_eq, hn_eq]
  have hjump_gt : ((n : ℝ) + 1) ^ m <
      |largeJumpProcess ν ((n : ℝ) + 1) ω - largeJumpProcess ν n ω| := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hnat n m
    dsimp only [id_eq] at ha hb
    have hab1 : a + b = 1 := by
      have h := measure_union (μ := ω) hdisj_pn (hAneg_m n m)
      rw [← hsplit_big, hEn.1, ha, hb] at h
      exact_mod_cast h.symm
    have h1 := hrep (t := (n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith)
    have hsub_pos_rest : (Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Ici 1) \ A_pos n m ⊆ J_rest n m := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨⟨hp1.1, le_abs.mpr (Or.inl hp1.2)⟩, fun hbig ↦ hp2 ⟨hbig, trivial, hp1.2⟩⟩
    have hsub_neg_rest : (Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Iic (-1)) \ A_neg n m ⊆ J_rest n m := by
      rintro p ⟨hp1, hp2⟩
      have hp1' : p.2 ≤ -1 := hp1.2
      exact ⟨⟨hp1.1, show (1 : ℝ) ≤ |p.2| from le_abs.mpr (Or.inr (by linarith))⟩,
        fun hbig ↦ hp2 ⟨hbig, trivial, hp1.2⟩⟩
    have hApos_sub : A_pos n m ⊆ Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Ici 1 :=
      fun p hp ↦ ⟨(hJ_sub n m hp.1).1, hp.2.2⟩
    have hAneg_sub : A_neg n m ⊆ Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Iic (-1) :=
      fun p hp ↦ ⟨(hJ_sub n m hp.1).1, hp.2.2⟩
    have hpos_int : ∫⁻ p in Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω =
        ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω := by
      have hun : Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Ici 1 =
          A_pos n m ∪ ((Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Ici 1) \ A_pos n m) :=
        (union_sdiff_cancel hApos_sub).symm
      rw [hun, lintegral_union ((measurableSet_Ioc.prod measurableSet_Ici).diff (hApos_m n m))
        disjoint_sdiff_self_right,
        Measure.restrict_eq_zero.mpr (measure_mono_null hsub_pos_rest hEn.2),
        lintegral_zero_measure, add_zero]
    have hneg_int : ∫⁻ p in Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω =
        ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω := by
      have hun : Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Iic (-1) =
          A_neg n m ∪ ((Ioc (n : ℝ) ((n : ℝ) + 1) ×ˢ Iic (-1)) \ A_neg n m) :=
        (union_sdiff_cancel hAneg_sub).symm
      rw [hun, lintegral_union ((measurableSet_Ioc.prod measurableSet_Iic).diff (hAneg_m n m))
        disjoint_sdiff_self_right,
        Measure.restrict_eq_zero.mpr (measure_mono_null hsub_neg_rest hEn.2),
        lintegral_zero_measure, add_zero]
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.cast_one] at ha; rw [Nat.cast_zero] at hb
      have hneg_diff : negLargeJumpProcess ν ((n : ℝ) + 1) ω - negLargeJumpProcess ν n ω = 0 := by
        rw [h1.2, hneg_int, Measure.restrict_eq_zero.mpr hb, lintegral_zero_measure,
          ENNReal.toReal_zero]
      have hpos_gt : ((n : ℝ) + 1) ^ m <
          posLargeJumpProcess ν ((n : ℝ) + 1) ω - posLargeJumpProcess ν n ω := by
        rw [h1.1, hpos_int]
        let c : ℝ := ((n : ℝ) + 1) ^ m
        have hc : 0 ≤ c := by positivity
        have hge : ENNReal.ofReal c ≤ ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω := by
          calc ENNReal.ofReal c = ENNReal.ofReal c * ω (A_pos n m) := by rw [ha, mul_one]
            _ = ∫⁻ _ in A_pos n m, ENNReal.ofReal c ∂ω := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω :=
                setLIntegral_mono' (hApos_m n m) fun p hp ↦
                  ENNReal.ofReal_le_ofReal (le_of_lt (by
                    simpa [abs_of_pos (zero_lt_one.trans_le hp.2.2)] using hp.1.2))
        have hstrict : ENNReal.ofReal c < ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω := by
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          have hzero : ∫⁻ p in A_pos n m, (ENNReal.ofReal p.2 - ENNReal.ofReal c) ∂ω = 0 := by
            rw [lintegral_sub' (by fun_prop)
              (by rw [setLIntegral_const, ha, mul_one]; exact ENNReal.ofReal_ne_top)
              (ae_restrict_of_forall_mem (hApos_m n m) fun p hp ↦
                ENNReal.ofReal_le_ofReal (le_of_lt (by
                  simpa [abs_of_pos (zero_lt_one.trans_le hp.2.2)] using hp.1.2))),
              ← heq, setLIntegral_const, ha, mul_one, tsub_self]
          have hae0 := (lintegral_eq_zero_iff' (by fun_prop)).mp hzero
          have hfalse : ∀ᵐ p ∂ω.restrict (A_pos n m), False := by
            filter_upwards [hae0, ae_restrict_mem (hApos_m n m)] with p hp hp_mem
            have hle : ENNReal.ofReal p.2 ≤ ENNReal.ofReal c := tsub_eq_zero_iff_le.mp hp
            have hp_gt : c < p.2 := by
              simpa [c, abs_of_pos (zero_lt_one.trans_le hp_mem.2.2)] using hp_mem.1.2
            exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hc).mp hle) hp_gt
          have hnull_A : ω (A_pos n m) = 0 := by
            rw [← Measure.restrict_apply_univ]
            simpa using ae_iff.mp hfalse
          rw [ha] at hnull_A
          exact one_ne_zero hnull_A
        have hfin_int : ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω ≠ ∞ := by
          have hsub_all : A_pos n m ⊆ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|} := by
            rintro ⟨t, x⟩ ⟨htx, _, hx1⟩
            have h1' := hJ_sub n m htx
            refine ⟨⟨(Nat.cast_nonneg (α := ℝ) n).trans_lt h1'.1.1, ?_⟩, h1'.2⟩
            push_cast; exact h1'.1.2
          have hle_all : ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω ≤
              ∫⁻ p in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|},
                ENNReal.ofReal |p.2| ∂ω := by
            calc ∫⁻ p in A_pos n m, ENNReal.ofReal p.2 ∂ω
                = ∫⁻ p in A_pos n m, ENNReal.ofReal |p.2| ∂ω :=
                    setLIntegral_congr_fun (hApos_m n m) fun p hp ↦ by
                      rw [abs_of_nonneg (zero_le_one.trans hp.2.2)]
              _ ≤ ∫⁻ p in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|},
                    ENNReal.ofReal |p.2| ∂ω := lintegral_mono_set hsub_all
          exact (hle_all.trans_lt (by rename_i hfin; exact hfin (n + 1))).ne
        have hlt_toReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin_int).mpr hstrict
        rwa [ENNReal.toReal_ofReal hc] at hlt_toReal
      have hdiff_eq : largeJumpProcess ν ((n : ℝ) + 1) ω - largeJumpProcess ν n ω =
          posLargeJumpProcess ν ((n : ℝ) + 1) ω - posLargeJumpProcess ν n ω := by
        simp [largeJumpProcess_def]
        linarith
      rw [hdiff_eq]
      exact hpos_gt.trans_le (le_abs_self _)
    · rw [Nat.cast_zero] at ha; rw [Nat.cast_one] at hb
      have hpos_diff : posLargeJumpProcess ν ((n : ℝ) + 1) ω - posLargeJumpProcess ν n ω = 0 := by
        rw [h1.1, hpos_int, Measure.restrict_eq_zero.mpr ha, lintegral_zero_measure,
          ENNReal.toReal_zero]
      have hneg_gt : ((n : ℝ) + 1) ^ m <
          negLargeJumpProcess ν ((n : ℝ) + 1) ω - negLargeJumpProcess ν n ω := by
        rw [h1.2, hneg_int]
        let c : ℝ := ((n : ℝ) + 1) ^ m
        have hc : 0 ≤ c := by positivity
        have hge : ENNReal.ofReal c ≤ ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω := by
          calc ENNReal.ofReal c = ENNReal.ofReal c * ω (A_neg n m) := by rw [hb, mul_one]
            _ = ∫⁻ _ in A_neg n m, ENNReal.ofReal c ∂ω := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω :=
                setLIntegral_mono' (hAneg_m n m) fun p hp ↦
                  ENNReal.ofReal_le_ofReal (le_of_lt (by
                    have hneg_p : p.2 ≤ -1 := hp.2.2
                    simpa [abs_of_nonpos (by linarith : p.2 ≤ 0)] using hp.1.2))
        have hstrict : ENNReal.ofReal c < ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω := by
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          have hzero : ∫⁻ p in A_neg n m, (ENNReal.ofReal (-p.2) - ENNReal.ofReal c) ∂ω = 0 := by
            rw [lintegral_sub' (by fun_prop)
              (by rw [setLIntegral_const, hb, mul_one]; exact ENNReal.ofReal_ne_top)
              (ae_restrict_of_forall_mem (hAneg_m n m) fun p hp ↦
                ENNReal.ofReal_le_ofReal (le_of_lt (by
                  have hneg_p : p.2 ≤ -1 := hp.2.2
                  simpa [abs_of_nonpos (by linarith : p.2 ≤ 0)] using hp.1.2))),
              ← heq, setLIntegral_const, hb, mul_one, tsub_self]
          have hae0 := (lintegral_eq_zero_iff' (by fun_prop)).mp hzero
          have hfalse : ∀ᵐ p ∂ω.restrict (A_neg n m), False := by
            filter_upwards [hae0, ae_restrict_mem (hAneg_m n m)] with p hp hp_mem
            have hle : ENNReal.ofReal (-p.2) ≤ ENNReal.ofReal c := tsub_eq_zero_iff_le.mp hp
            have hneg_p : p.2 ≤ -1 := hp_mem.2.2
            have hp_gt : c < -p.2 := by
              simpa [c, abs_of_nonpos (by linarith : p.2 ≤ 0)] using hp_mem.1.2
            exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hc).mp hle) hp_gt
          have hnull_A : ω (A_neg n m) = 0 := by
            rw [← Measure.restrict_apply_univ]
            simpa using ae_iff.mp hfalse
          rw [hb] at hnull_A
          exact one_ne_zero hnull_A
        have hfin_int : ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω ≠ ∞ := by
          have hsub_all : A_neg n m ⊆ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|} := by
            rintro ⟨t, x⟩ ⟨htx, _, hx1⟩
            have h1' := hJ_sub n m htx
            refine ⟨⟨(Nat.cast_nonneg (α := ℝ) n).trans_lt h1'.1.1, ?_⟩, h1'.2⟩
            push_cast; exact h1'.1.2
          have hle_all : ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω ≤
              ∫⁻ p in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|},
                ENNReal.ofReal |p.2| ∂ω := by
            calc ∫⁻ p in A_neg n m, ENNReal.ofReal (-p.2) ∂ω
                = ∫⁻ p in A_neg n m, ENNReal.ofReal |p.2| ∂ω :=
                    setLIntegral_congr_fun (hAneg_m n m) fun p hp ↦ by
                      have hneg_p : p.2 ≤ -1 := hp.2.2
                      rw [abs_of_nonpos (by linarith)]
              _ ≤ ∫⁻ p in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|},
                    ENNReal.ofReal |p.2| ∂ω := lintegral_mono_set hsub_all
          exact (hle_all.trans_lt (by rename_i hfin; exact hfin (n + 1))).ne
        have hlt_toReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin_int).mpr hstrict
        rwa [ENNReal.toReal_ofReal hc] at hlt_toReal
      have hdiff_eq : -(largeJumpProcess ν ((n : ℝ) + 1) ω - largeJumpProcess ν n ω) =
          negLargeJumpProcess ν ((n : ℝ) + 1) ω - negLargeJumpProcess ν n ω := by
        simp [largeJumpProcess_def]
        linarith
      rw [← abs_neg, hdiff_eq]
      exact hneg_gt.trans_le (le_abs_self _)
  have htri : |largeJumpProcess ν ((n : ℝ) + 1) ω - largeJumpProcess ν n ω| ≤
      |largeJumpProcess ν ((n : ℝ) + 1) ω| + |largeJumpProcess ν n ω| := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rcases lt_or_ge ((1 / 2) * ((n : ℝ) + 1) ^ m) |largeJumpProcess ν n ω| with hleft | hleft
  · rcases lt_abs.mp hleft with hpos | hneg
    · exact Or.inl fun t ht ↦ by rw [hconst_left t ht]; exact hpos
    · exact Or.inr (Or.inl fun t ht ↦ by rw [hconst_left t ht]; linarith)
  · have hright : (1 / 2) * ((n : ℝ) + 1) ^ m < |largeJumpProcess ν ((n : ℝ) + 1) ω| := by
      linarith
    rcases lt_abs.mp hright with hpos | hneg
    · exact Or.inr (Or.inr (Or.inl fun t ht ↦ by rw [hconst_right t ht]; exact hpos))
    · exact Or.inr (Or.inr (Or.inr fun t ht ↦ by rw [hconst_right t ht]; linarith))

/-- **Running-supremum polynomial lower bound**: when `∑_n ν.real {|x| > (n + 1)^m} = ∞` for every
`m : ℕ`, for every `η > 0`, almost surely
`lim sup_{t → ∞} t ^ (-1 / η) * |largeJumpProcess ν t| = ∞`. -/
theorem ae_frequently_rpow_mul_abs_largeJumpProcess_gt {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hdiv : ∀ m : ℕ, ¬ Summable (fun n : ℕ ↦ ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|}))
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ∀ M > 0, ∀ T > 0, ∃ t ≥ T, M < t ^ (-1 / η) * |largeJumpProcess ν t ω| := by
  let m : ℕ := ⌈1 / η⌉₊ + 1
  have hm_ge : 1 / η + 1 ≤ (m : ℝ) := by
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [m]; push_cast; linarith
  filter_upwards [ae_frequently_isolated_jump_interval hν hdiv] with ω hω M hM T hT
  have hev : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ) ∧ 2 * M < (n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop (⌈T⌉₊ + ⌈2 * M⌉₊ + 1)] with n hn
    have hT_le : T ≤ (n : ℝ) :=
      (Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ n))
    have hM_lt : 2 * M < (n : ℝ) + 1 := by
      have h1 : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * M⌉₊ : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : ⌈2 * M⌉₊ < n + 1)
      linarith
    exact ⟨hT_le, hM_lt⟩
  obtain ⟨n, hcase, hTn, hMn⟩ := ((hω m).and_eventually hev).exists
  have ht_exists : ∃ t : ℝ, T ≤ t ∧ 0 < t ∧ t ≤ (n : ℝ) + 1 ∧
      (1 / 2) * ((n : ℝ) + 1) ^ m < |largeJumpProcess ν t ω| := by
    rcases hcase with hLpos | hLneg | hRpos | hRneg
    · refine ⟨(n : ℝ) + 1 / 4, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n],
        by linarith, (hLpos ((n : ℝ) + 1 / 4) ⟨by linarith, le_rfl⟩).trans_le (le_abs_self _)⟩
    · refine ⟨(n : ℝ) + 1 / 4, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n],
        by linarith, ?_⟩
      have hval := hLneg ((n : ℝ) + 1 / 4) ⟨by linarith, le_rfl⟩
      exact (show (1 / 2) * ((n : ℝ) + 1) ^ m <
        -largeJumpProcess ν ((n : ℝ) + 1 / 4) ω by linarith).trans_le (neg_le_abs _)
    · refine ⟨(n : ℝ) + 1, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n],
        le_rfl, (hRpos ((n : ℝ) + 1) ⟨by linarith, le_rfl⟩).trans_le (le_abs_self _)⟩
    · refine ⟨(n : ℝ) + 1, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n],
        le_rfl, ?_⟩
      have hval := hRneg ((n : ℝ) + 1) ⟨by linarith, le_rfl⟩
      exact (show (1 / 2) * ((n : ℝ) + 1) ^ m <
        -largeJumpProcess ν ((n : ℝ) + 1) ω by linarith).trans_le (neg_le_abs _)
  obtain ⟨t, hTt, ht_pos, htn1, hjump⟩ := ht_exists
  refine ⟨t, hTt, ?_⟩
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow_le : ((n : ℝ) + 1) ^ (-1 / η) ≤ t ^ (-1 / η) :=
    Real.rpow_le_rpow_of_nonpos ht_pos htn1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hη.le)
  have hprod : ((n : ℝ) + 1) ^ (-1 / η) * (((n : ℝ) + 1) ^ m) =
      ((n : ℝ) + 1) ^ ((m : ℝ) - 1 / η) := by
    rw [← Real.rpow_natCast ((n : ℝ) + 1) m, ← Real.rpow_add hn1_pos]
    congr 1; ring
  have hpow1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((m : ℝ) - 1 / η) := by
    calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((n : ℝ) + 1) ^ ((m : ℝ) - 1 / η) :=
          Real.rpow_le_rpow_of_exponent_le hn1_ge1 (by linarith)
  calc M < (1 / 2) * ((n : ℝ) + 1) := by linarith
    _ ≤ (1 / 2) * ((n : ℝ) + 1) ^ ((m : ℝ) - 1 / η) := by gcongr
    _ = ((n : ℝ) + 1) ^ (-1 / η) * ((1 / 2) * ((n : ℝ) + 1) ^ m) := by
          rw [← hprod]; ring
    _ ≤ t ^ (-1 / η) * ((1 / 2) * ((n : ℝ) + 1) ^ m) :=
          mul_le_mul_of_nonneg_right hrpow_le (by positivity)
    _ < t ^ (-1 / η) * |largeJumpProcess ν t ω| :=
          mul_lt_mul_of_pos_left hjump (Real.rpow_pos_of_pos ht_pos _)

private def shiftedQuarterBump (a : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  ⟨fun x ↦ ρ (x - a), ρ.contDiff.comp (contDiff_id.sub contDiff_const),
    HasCompactSupport.intro (K := Icc (a - 1 / 8) (a + 1 / 8)) isCompact_Icc fun x hx ↦ by
      refine ρ.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      change (1 / 8 : ℝ) ≤ |x - a|
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _),
    fun _ _ ↦ trivial⟩

private lemma shiftedQuarterBump_props (a : ℝ) :
    (∀ x : ℝ, 0 ≤ shiftedQuarterBump a x) ∧
      (∀ x ∈ Icc (a - 1 / 16) (a + 1 / 16), shiftedQuarterBump a x = 1) ∧
      tsupport (shiftedQuarterBump a : ℝ → ℝ) ⊆ Icc (a - 1 / 8) (a + 1 / 8) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  refine ⟨fun x ↦ ρ.nonneg, fun x hx ↦ ρ.one_of_mem_closedBall ?_, ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -(1 / 16 : ℝ) ≤ x - a ∧ x - a ≤ 1 / 16
    constructor <;> linarith [hx.1, hx.2]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hxnot; apply hx; refine ρ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    change (1 / 8 : ℝ) ≤ |x - a|
    rw [mem_Icc, not_and_or, not_le, not_le] at hxnot
    rcases hxnot with hlt | hgt
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)

private lemma cadlagHalfLineDistribution_shiftedQuarterBump_ge_of_le {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {a L : ℝ} (ha : 1 / 8 ≤ a) (hL : 0 ≤ L)
    (hf_low : ∀ x ∈ Icc (a - 1 / 8) (a + 1 / 8), L ≤ f x) :
    (1 / 8 : ℝ) * L ≤ cadlagHalfLineDistribution f (shiftedQuarterBump a) := by
  rw [cadlagHalfLineDistribution_apply hf, ← MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hint_loc : IntegrableOn (fun x : ℝ ↦ if 0 ≤ x then f x else 0)
      (Icc (a - 1 / 8) (a + 1 / 8)) volume :=
    (locallyIntegrable_zero_ite_of_isCadlag hf).integrableOn_isCompact isCompact_Icc
  have hint_on : IntegrableOn (fun x : ℝ ↦ f x * shiftedQuarterBump a x)
      (Icc (a - 1 / 8) (a + 1 / 8)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (if 0 ≤ x then f x else 0) • (shiftedQuarterBump a x))
        (Icc (a - 1 / 8) (a + 1 / 8)) volume :=
      hint_loc.smul_continuousOn (shiftedQuarterBump a).continuous.continuousOn isCompact_Icc
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    have hx0 : 0 ≤ x := by
      have ha' := ha
      have hx' := hx.1
      norm_num at ha' hx'
      linarith
    simp only [hx0, ↓reduceIte, smul_eq_mul]
  have hsub_ici : Icc (a - 1 / 8) (a + 1 / 8) ⊆ Ici (0 : ℝ) := fun x hx ↦ by
    have ha' := ha
    have hx' : a - 1 / 8 ≤ x := hx.1
    change 0 ≤ x
    linarith
  have hsub_inner : Icc (a - 1 / 16) (a + 1 / 16) ⊆ Icc (a - 1 / 8) (a + 1 / 8) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hint_Ici : IntegrableOn (fun x : ℝ ↦ f x * shiftedQuarterBump a x) (Ici (0 : ℝ)) volume := by
    refine (hint_on.integrable_indicator measurableSet_Icc).integrableOn.congr_fun
      (fun x _ ↦ ?_) measurableSet_Ici
    by_cases hx : x ∈ Icc (a - 1 / 8) (a + 1 / 8)
    · rw [Set.indicator_of_mem hx]
    · have hzero : shiftedQuarterBump a x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((shiftedQuarterBump_props a).2.2 hm)
      rw [Set.indicator_of_notMem hx, hzero, mul_zero]
  have hnonneg_Ici : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ f x * shiftedQuarterBump a x := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ Icc (a - 1 / 8) (a + 1 / 8)
    · exact mul_nonneg (hL.trans (hf_low x hx)) ((shiftedQuarterBump_props a).1 x)
    · have hzero : shiftedQuarterBump a x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((shiftedQuarterBump_props a).2.2 hm)
      simp only [hzero, mul_zero, le_rfl]
  have h1 : (1 / 8 : ℝ) * L = ∫ _ in Icc (a - 1 / 16) (a + 1 / 16), L := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have h2 : ∫ _ in Icc (a - 1 / 16) (a + 1 / 16), L ≤
      ∫ x in Icc (a - 1 / 16) (a + 1 / 16), f x * shiftedQuarterBump a x := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hint_on.mono_set hsub_inner) measurableSet_Icc fun x hx ↦ ?_
    rw [(shiftedQuarterBump_props a).2.1 x hx, mul_one]
    exact hf_low x (hsub_inner hx)
  have h3 : ∫ x in Icc (a - 1 / 16) (a + 1 / 16), f x * shiftedQuarterBump a x ≤
      ∫ x in Ici (0 : ℝ), f x * shiftedQuarterBump a x :=
    setIntegral_mono_set hint_Ici hnonneg_Ici (Eventually.of_forall (hsub_inner.trans hsub_ici))
  exact h1.trans_le (h2.trans h3)

private lemma abs_cadlagHalfLineDistribution_shiftedQuarterBump_ge {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {a L : ℝ} (ha : 1 / 8 ≤ a) (hL : 0 ≤ L)
    (hf_low : (∀ x ∈ Icc (a - 1 / 8) (a + 1 / 8), L ≤ f x) ∨
      (∀ x ∈ Icc (a - 1 / 8) (a + 1 / 8), f x ≤ -L)) :
    (1 / 8 : ℝ) * L ≤ |cadlagHalfLineDistribution f (shiftedQuarterBump a)| := by
  rcases hf_low with hpos | hneg
  · exact (cadlagHalfLineDistribution_shiftedQuarterBump_ge_of_le hf ha hL hpos).trans
      (le_abs_self _)
  · have hneg_cadlag : IsCadlag (fun t : ℝ≥0 ↦ (-f) (t : ℝ)) :=
      ⟨fun t ↦ continuous_neg.continuousWithinAt.comp (hf.isRightContinuous t) (mapsTo_univ _ _),
        fun t ↦ let ⟨l, hl⟩ := hf.tendsto_nhdsLT t
        ⟨-l, continuous_neg.continuousAt.tendsto.comp hl⟩⟩
    have h1 := cadlagHalfLineDistribution_shiftedQuarterBump_ge_of_le hneg_cadlag ha hL
      (fun x hx ↦ by simp only [Pi.neg_apply]; linarith [hneg x hx])
    have hneg_eq : cadlagHalfLineDistribution (-f) (shiftedQuarterBump a) =
        -(cadlagHalfLineDistribution f (shiftedQuarterBump a)) := by
      rw [show (-f : ℝ → ℝ) = (-1 : ℝ) • f by ext x; simp, cadlagHalfLineDistribution_smul]
      simp
    rw [hneg_eq] at h1
    exact h1.trans (neg_le_abs _)

/-- **Almost-sure non-temperedness of `largeJumpProcess`**: when `∑_n ν.real {|x| > (n + 1)^m} = ∞`
for every `m : ℕ`, almost surely under `canonicalPureJumpLaw ν` the half-line distribution of
`largeJumpProcess ν` is not tempered (`∉ 𝓢'`). -/
theorem ae_not_isTemperedDistribution_largeJumpProcess_of_not_summable {ν : Measure ℝ}
    (hν : IsLevyMeasure ν)
    (hdiv : ∀ m : ℕ, ¬ Summable (fun n : ℕ ↦ ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ¬ IsTemperedDistribution (cadlagHalfLineDistribution (fun t ↦ largeJumpProcess ν t ω)) := by
  filter_upwards [ae_frequently_isolated_jump_interval hν hdiv] with ω hω htemp
  obtain ⟨s, C, hC0, hbound⟩ :=
    (isTemperedDistribution_iff_seminorm_bound _).mp htemp
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let nMax : ℕ := s.sup Prod.snd
  let kMax : ℕ := s.sup Prod.fst
  choose B hB0 hB using fun j : ℕ ↦ ρ.hasCompactSupport.exists_bound_iteratedFDeriv ρ.contDiff j
  let Bmax : ℝ := ∑ j ∈ Finset.Iic nMax, B j
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB0 j
  have hsem_le {n : ℕ} {a : ℝ} (ha0 : (n : ℝ) ≤ a - 1 / 8) (ha1 : a + 1 / 8 ≤ (n : ℝ) + 1) :
      s.sup (schwartzSeminormFamily ℝ ℝ ℝ)
        (TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedQuarterBump a)) ≤
        ((n : ℝ) + 1) ^ kMax * Bmax := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k, j⟩ hkj ↦ ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    refine SchwartzMap.seminorm_le_bound ℝ k j _ (by positivity) fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hcomp : iteratedFDeriv ℝ j
        (fun y : ℝ ↦ (TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedQuarterBump a)) y) x =
        iteratedFDeriv ℝ j (ρ : ℝ → ℝ) (x - a) := by
      have heq :
          (⇑(TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedQuarterBump a)) : ℝ → ℝ) =
            fun y ↦ ρ (y - a) := rfl
      rw [heq, iteratedFDeriv_comp_sub]
    rw [hcomp]
    by_cases hx : x ∈ Icc (a - 1 / 8) (a + 1 / 8)
    · have hxk : |x| ^ k ≤ ((n : ℝ) + 1) ^ kMax :=
        (pow_le_pow_left₀ (abs_nonneg x)
          (abs_le.mpr ⟨by linarith [hx.1, ha0, Nat.cast_nonneg (α := ℝ) n],
            by linarith [hx.2, ha1]⟩) k).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (Finset.le_sup (f := Prod.fst) hkj))
      have hBj : ‖iteratedFDeriv ℝ j (ρ : ℝ → ℝ) (x - a)‖ ≤ Bmax :=
        (hB j j le_rfl _).trans (Finset.single_le_sum (fun i _ ↦ hB0 i)
          (Finset.mem_Iic.mpr (Finset.le_sup (f := Prod.snd) hkj)))
      exact mul_le_mul hxk hBj (norm_nonneg _) (by positivity)
    · have hzero : iteratedFDeriv ℝ j (ρ : ℝ → ℝ) (x - a) = 0 := by
        rw [← hcomp]
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
        have hfun :
            (fun y : ℝ ↦
              (TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedQuarterBump a)) y) =
            (shiftedQuarterBump a : ℝ → ℝ) := rfl
        rw [hfun] at hmem
        exact (shiftedQuarterBump_props a).2.2 (tsupport_iteratedFDeriv_subset j hmem)
      rw [hzero, norm_zero, mul_zero]; positivity
  let m : ℕ := kMax + 1
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 16 * C * Bmax < (n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop (1 + ⌈16 * C * Bmax⌉₊ + 1)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hgt : 16 * C * Bmax < (n : ℝ) + 1 := by
      have h1 : 16 * C * Bmax ≤ (⌈16 * C * Bmax⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈16 * C * Bmax⌉₊ : ℝ) < (n : ℝ) + 1 := by
        exact_mod_cast (by omega : ⌈16 * C * Bmax⌉₊ < n + 1)
      linarith
    exact ⟨hn1, hgt⟩
  obtain ⟨n, hcase, hn1, hbig⟩ := ((hω m).and_eventually hev).exists
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlower : (1 / 16 : ℝ) * ((n : ℝ) + 1) ^ m ≤
      C * (((n : ℝ) + 1) ^ kMax * Bmax) := by
    rcases hcase with hLpos | hLneg | hRpos | hRneg
    · let a : ℝ := (n : ℝ) + 1 / 8
      have h1 := abs_cadlagHalfLineDistribution_shiftedQuarterBump_ge
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω) (a := a)
        (L := (1 / 2) * ((n : ℝ) + 1) ^ m) (by dsimp [a]; linarith) (by positivity)
        (Or.inl fun x hx ↦ (hLpos x ⟨by dsimp [a] at hx; linarith [hx.1],
          by dsimp [a] at hx; linarith [hx.2]⟩).le)
      have h2 := (hbound (shiftedQuarterBump a)).trans
        (mul_le_mul_of_nonneg_left
          (hsem_le (n := n) (by dsimp [a]; linarith) (by dsimp [a]; linarith)) hC0)
      linarith
    · let a : ℝ := (n : ℝ) + 1 / 8
      have h1 := abs_cadlagHalfLineDistribution_shiftedQuarterBump_ge
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω) (a := a)
        (L := (1 / 2) * ((n : ℝ) + 1) ^ m) (by dsimp [a]; linarith) (by positivity)
        (Or.inr fun x hx ↦ (hLneg x ⟨by dsimp [a] at hx; linarith [hx.1],
          by dsimp [a] at hx; linarith [hx.2]⟩).le)
      have h2 := (hbound (shiftedQuarterBump a)).trans
        (mul_le_mul_of_nonneg_left
          (hsem_le (n := n) (by dsimp [a]; linarith) (by dsimp [a]; linarith)) hC0)
      linarith
    · let a : ℝ := (n : ℝ) + 7 / 8
      have h1 := abs_cadlagHalfLineDistribution_shiftedQuarterBump_ge
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω) (a := a)
        (L := (1 / 2) * ((n : ℝ) + 1) ^ m) (by dsimp [a]; linarith) (by positivity)
        (Or.inl fun x hx ↦ (hRpos x ⟨by dsimp [a] at hx; linarith [hx.1],
          by dsimp [a] at hx; linarith [hx.2]⟩).le)
      have h2 := (hbound (shiftedQuarterBump a)).trans
        (mul_le_mul_of_nonneg_left
          (hsem_le (n := n) (by dsimp [a]; linarith) (by dsimp [a]; linarith)) hC0)
      linarith
    · let a : ℝ := (n : ℝ) + 7 / 8
      have h1 := abs_cadlagHalfLineDistribution_shiftedQuarterBump_ge
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω) (a := a)
        (L := (1 / 2) * ((n : ℝ) + 1) ^ m) (by dsimp [a]; linarith) (by positivity)
        (Or.inr fun x hx ↦ (hRneg x ⟨by dsimp [a] at hx; linarith [hx.1],
          by dsimp [a] at hx; linarith [hx.2]⟩).le)
      have h2 := (hbound (shiftedQuarterBump a)).trans
        (mul_le_mul_of_nonneg_left
          (hsem_le (n := n) (by dsimp [a]; linarith) (by dsimp [a]; linarith)) hC0)
      linarith
  have hpow_pos : 0 < ((n : ℝ) + 1) ^ kMax := by positivity
  have hcontra : C * (((n : ℝ) + 1) ^ kMax * Bmax) < (1 / 16 : ℝ) * ((n : ℝ) + 1) ^ m := by
    dsimp [m]
    rw [pow_succ']
    calc C * (((n : ℝ) + 1) ^ kMax * Bmax)
        = ((1 / 16 : ℝ) * (16 * C * Bmax)) * ((n : ℝ) + 1) ^ kMax := by ring
      _ < ((1 / 16 : ℝ) * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ kMax := by nlinarith
      _ = (1 / 16 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ kMax) := by ring
  linarith

/-- **Almost-sure non-temperedness of `canonicalPureJumpProcess`**: when `ν` is a symmetric real
Lévy measure satisfying `∑_n ν.real {|x| > (n + 1)^m} = ∞` for every `m : ℕ`, almost surely under
`canonicalPureJumpLaw ν` the half-line distribution of `canonicalPureJumpProcess ν` is not
tempered. -/
theorem ae_not_isTemperedDistribution_canonicalPureJumpProcess_of_not_summable {ν : Measure ℝ}
    (hν : IsLevyMeasure ν) (hsymm : ν.map Neg.neg = ν)
    (hdiv : ∀ m : ℕ, ¬ Summable (fun n : ℕ ↦ ν.real {x : ℝ | ((n : ℝ) + 1) ^ m < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ¬ IsTemperedDistribution
        (cadlagHalfLineDistribution (fun t ↦ canonicalPureJumpProcess ν t ω)) := by
  filter_upwards [ae_isTemperedDistribution_symmSmallJumpProcess hν hsymm,
    ae_not_isTemperedDistribution_largeJumpProcess_of_not_summable hν hdiv] with ω hsm hlg htot
  have hsum_dist : cadlagHalfLineDistribution (fun t ↦ canonicalPureJumpProcess ν t ω) =
      cadlagHalfLineDistribution (fun t ↦ symmSmallJumpProcess ν t ω) +
        cadlagHalfLineDistribution (fun t ↦ largeJumpProcess ν t ω) := by
    simpa [canonicalPureJumpProcess_def, Pi.add_def] using
      cadlagHalfLineDistribution_add ((isLevyProcess_symmSmallJumpProcess hν).isCadlag ω)
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω)
  rw [hsum_dist] at htot
  exact hlg (by simpa using htot.sub hsm)

end IsolatedJumpNonTempered

end PaperLib.ProbabilityTheory
