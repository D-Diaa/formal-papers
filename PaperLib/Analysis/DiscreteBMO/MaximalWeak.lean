module

public import PaperLib.Analysis.DiscreteBMO.Maximal

/-!
# Dyadic Level Sets, Sharp Weak-Type `(1, 1)`, and `3 I_j` Distribution Bounds

Calderón–Zygmund level-set decompositions of `{m | ENNReal.ofReal t < M_d a(m)}`, sharp weak-type
`(1, 1)` bounds with constant `1` for the dyadic discrete maximal operators `M_d^{(1)}` and
`M_d^{(0)}` (with sharpness counterexamples), and `3 I_j` distribution comparisons between
`M'`/`M` and `M_d`.

## Main declarations

* Calderón–Zygmund level sets and sharp weak-type `(1, 1)` bounds:
  `MeasureTheory.setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion`,
  `MeasureTheory.setOf_lt_discreteDyadicMaximalENorm_eq_biUnion`,
  `MeasureTheory.discreteDyadicMaximalPos_weak_one_one`,
  `MeasureTheory.discreteDyadicMaximal_weak_one_one`,
  `MeasureTheory.discreteDyadicMaximal_weak_one_one_sharp`,
  `MeasureTheory.discreteDyadicMaximalPos_weak_one_one_sharp`.
* Distribution comparisons via `3 I_j` coverings:
  `MeasureTheory.encard_lt_discreteUncenteredMaximalENorm_le`,
  `MeasureTheory.count_lt_discreteUncenteredMaximalENorm_le`,
  `MeasureTheory.encard_lt_discreteCenteredPosMaximalENorm_le`,
  `MeasureTheory.count_lt_discreteCenteredPosMaximalENorm_le`,
  `MeasureTheory.finite_lt_discreteUncenteredMaximalENorm`,
  `MeasureTheory.finite_lt_discreteCenteredPosMaximalENorm`.
-/

public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

private lemma ofReal_lt_discreteDyadicMaximalPosENorm_iff_exists {a : ℤ → ℝ} {m : ℤ} {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m ↔ ∃ N : ℕ, 1 ≤ N ∧ ∃ j : ℤ,
      m ∈ discreteDyadicInterval N j ∧ t < discreteFracAvg 0 a (discreteDyadicInterval N j) := by
  rw [ofReal_lt_discreteDyadicMaximalPosENorm_iff ht]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, Nat.succ_pos N, discreteDyadicIndex (N + 1) m,
    mem_discreteDyadicInterval_self (N + 1) m, hN⟩, ?_⟩
  rintro ⟨N, hN, j, hm, hlt⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm] at hlt; exact ⟨k, hlt⟩

private lemma ofReal_lt_discreteDyadicMaximalENorm_iff_exists {a : ℤ → ℝ} {m : ℤ} {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalENorm a m ↔ ∃ N : ℕ, ∃ j : ℤ,
      m ∈ discreteDyadicInterval N j ∧ t < discreteFracAvg 0 a (discreteDyadicInterval N j) := by
  rw [ofReal_lt_discreteDyadicMaximalENorm_iff ht]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, discreteDyadicIndex N m, mem_discreteDyadicInterval_self N m, hN⟩, ?_⟩
  rintro ⟨N, j, hm, hlt⟩
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm] at hlt; exact ⟨N, hlt⟩

/-! ### 1. Dyadic Level Sets and Sharp Weak-Type `(1, 1)` Bounds -/

private lemma exists_mem_discreteCZIntervals_of_finite {Nmin : ℕ} {a : ℤ → ℝ} {t : ℝ}
    {E : Set ℤ} (hEfin : E.Finite)
    (hsub_E : ∀ N l, Nmin ≤ N → t < discreteFracAvg 0 a (discreteDyadicInterval N l) →
      (discreteDyadicInterval N l : Set ℤ) ⊆ E) {N : ℕ} (hNmin : Nmin ≤ N) {j : ℤ}
    (hlt : t < discreteFracAvg 0 a (discreteDyadicInterval N j)) :
    ∃ q ∈ discreteCZIntervals Nmin a 0 t,
      N ≤ q.1 ∧ discreteDyadicInterval N j ⊆ discreteDyadicInterval q.1 q.2 := by
  obtain ⟨k, hk⟩ := discreteDyadicInterval_nonempty N j
  have hk_idx := mem_discreteDyadicInterval_iff_index_eq.mp hk
  let S : Set ℕ :=
    {M | N ≤ M ∧ t < discreteFracAvg 0 a (discreteDyadicInterval M (discreteDyadicIndex M k))}
  have hSbdd : BddAbove S := ⟨hEfin.toFinset.card, fun M hM ↦ Nat.lt_two_pow_self.le.trans (by
    simpa only [card_discreteDyadicInterval] using Finset.card_le_card fun x hx ↦
      hEfin.mem_toFinset.mpr (hsub_E M _ (hNmin.trans hM.1) hM.2 hx))⟩
  let Nstar := sSup S
  have hNstar_mem : Nstar ∈ S := Nat.sSup_mem ⟨N, ⟨le_rfl, hk_idx.symm ▸ hlt⟩⟩ hSbdd
  refine ⟨(Nstar, discreteDyadicIndex Nstar k), ?_, hNstar_mem.1, ?_⟩
  · rw [mem_discreteCZIntervals]
    refine ⟨hNmin.trans hNstar_mem.1, hNstar_mem.2, fun N' j' _ hsub ↦ ?_⟩
    rw [← mem_discreteDyadicInterval_iff_index_eq.mp
      (hsub (mem_discreteDyadicInterval_self Nstar k))]
    by_contra hgt; push Not at hgt
    have := le_csSup hSbdd ⟨hNstar_mem.1.trans (Nat.lt_of_not_ge (fun h ↦ by omega)).le, hgt⟩
    omega
  · rcases discreteDyadicInterval_nested_or_disjoint N Nstar j (discreteDyadicIndex Nstar k) with
      hsub | hsup | hdisj
    · exact hsub
    · have hcard := Finset.card_le_card hsup
      rw [card_discreteDyadicInterval, card_discreteDyadicInterval] at hcard
      rw [← le_antisymm hNstar_mem.1 ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard),
        hk_idx]
    · exact absurd (mem_discreteDyadicInterval_self Nstar k) (Finset.disjoint_left.mp hdisj hk)

private lemma finite_discreteCZIntervals_of_finite_biUnion {Nmin : ℕ} {a : ℤ → ℝ} {t : ℝ}
    (hfin : (⋃ q ∈ discreteCZIntervals Nmin a 0 t,
      (discreteDyadicInterval q.1 q.2 : Set ℤ)).Finite) :
    (discreteCZIntervals Nmin a 0 t).Finite := by
  let φ : ℕ × ℤ → ℤ := fun q ↦ q.2 * (2 ^ q.1 : ℤ)
  have hmem : ∀ q : ℕ × ℤ, φ q ∈ discreteDyadicInterval q.1 q.2 := fun q ↦ by
    rw [mem_discreteDyadicInterval]; have h2 : (0 : ℤ) < (2 ^ q.1 : ℤ) := by positivity
    exact ⟨by nlinarith, le_rfl⟩
  have hinj : Set.InjOn φ (discreteCZIntervals Nmin a 0 t) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (pairwiseDisjoint_discreteCZIntervals Nmin a 0 t hq₁ hq₂ hne)
      (hmem q₁) (heq ▸ hmem q₂)
  exact (hfin.subset (by rintro _ ⟨q, hq, rfl⟩; exact Set.mem_biUnion hq (hmem q))).of_finite_image
    hinj

private lemma setOf_lt_dyadic_eq_biUnion_of {Nmin : ℕ} {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} {a : ℤ → ℝ}
    {t : ℝ} (ht : 0 < t)
    (hfrom : ∀ m, ENNReal.ofReal t < M a m → ∃ N, Nmin ≤ N ∧ ∃ j,
      m ∈ discreteDyadicInterval N j ∧ t < discreteFracAvg 0 a (discreteDyadicInterval N j))
    (hto : ∀ N j m, Nmin ≤ N → m ∈ discreteDyadicInterval N j →
      ENNReal.ofReal (discreteFracAvg 0 a (discreteDyadicInterval N j)) ≤ M a m)
    (hcz : ∀ N j, Nmin ≤ N → t < discreteFracAvg 0 a (discreteDyadicInterval N j) →
      ∃ q ∈ discreteCZIntervals Nmin a 0 t,
        discreteDyadicInterval N j ⊆ discreteDyadicInterval q.1 q.2) :
    {m : ℤ | ENNReal.ofReal t < M a m} =
      ⋃ q ∈ discreteCZIntervals Nmin a 0 t, (discreteDyadicInterval q.1 q.2 : Set ℤ) := by
  ext m; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  refine ⟨fun hm ↦ ?_, fun ⟨q, hq, hmq⟩ ↦ ?_⟩
  · obtain ⟨N, hN, j, hmj, hlt⟩ := hfrom m hm
    obtain ⟨q, hq, hsub⟩ := hcz N j hN hlt; exact ⟨q, hq, hsub hmj⟩
  · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr
      (lt_discreteFracAvg_of_mem_discreteCZIntervals hq)).trans_le
      (hto q.1 q.2 m (le_scale_of_mem_discreteCZIntervals hq) hmq)

private lemma setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion_of_finite {a : ℤ → ℝ} {t : ℝ}
    (ht : 0 < t) (hfin : {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m}.Finite) :
    {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m} =
      ⋃ q ∈ discreteCZIntervals 1 a 0 t, (discreteDyadicInterval q.1 q.2 : Set ℤ) :=
  setOf_lt_dyadic_eq_biUnion_of ht
    (fun _ hm ↦ (ofReal_lt_discreteDyadicMaximalPosENorm_iff_exists ht.le).mp hm)
    (fun _ _ _ hN hm ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a hN hm)
    (fun N j hN hlt ↦ by
      obtain ⟨q, hq, _, hsub⟩ := exists_mem_discreteCZIntervals_of_finite hfin
        (fun _ _ hN' hlt' _ hm' ↦ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hlt').trans_le
          (ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a hN' hm')) hN hlt
      exact ⟨q, hq, hsub⟩)

/-- Calderón–Zygmund decomposition of `{m | ENNReal.ofReal t < M_d^{(1)} a(m)}` (`a ∈ ℓ^p`). -/
theorem setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion {a : ℤ → ℝ} {p t : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m} =
      ⋃ q ∈ discreteCZIntervals 1 a 0 t, (discreteDyadicInterval q.1 q.2 : Set ℤ) :=
  setOf_lt_dyadic_eq_biUnion_of ht
    (fun _ hm ↦ (ofReal_lt_discreteDyadicMaximalPosENorm_iff_exists ht.le).mp hm)
    (fun _ _ _ hN hm ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a hN hm)
    (fun _ _ hN hlt ↦ by
      obtain ⟨q, hq, _, hsub⟩ := exists_mem_discreteCZIntervals_of_lt_discreteFracAvg
        (α := 0) hp zero_lt_one (one_div_nonneg.mpr (zero_le_one.trans hp)) ha ht hN hlt
      exact ⟨q, hq, hsub⟩)

/-- Finiteness of the superlevel set `{m | ENNReal.ofReal t < M_d^{(1)} a(m)}` for `a ∈ ℓ^p`. -/
theorem finite_lt_discreteDyadicMaximalPosENorm {a : ℤ → ℝ} {p t : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m}.Finite := by
  rw [setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion hp ha ht]
  exact finite_biUnion_discreteCZIntervals 1 (α := 0) hp
    (one_div_nonneg.mpr (zero_le_one.trans hp)) ha ht

/-- Calderón–Zygmund decomposition of `{m | ENNReal.ofReal t < M_d^{(0)} a(m)}` (`a ∈ ℓ^p`). -/
theorem setOf_lt_discreteDyadicMaximalENorm_eq_biUnion {a : ℤ → ℝ} {p t : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm a m} =
      ⋃ q ∈ discreteCZIntervals 0 a 0 t, (discreteDyadicInterval q.1 q.2 : Set ℤ) :=
  setOf_lt_dyadic_eq_biUnion_of ht
    (fun _ hm ↦ by
      obtain ⟨N, j, hmj, hlt⟩ := (ofReal_lt_discreteDyadicMaximalENorm_iff_exists ht.le).mp hm
      exact ⟨N, Nat.zero_le N, j, hmj, hlt⟩)
    (fun N _ _ _ hm ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalENorm a N hm)
    (fun N _ _ hlt ↦ by
      obtain ⟨q, hq, _, hsub⟩ := exists_mem_discreteCZIntervals_of_lt_discreteFracAvg
        (α := 0) hp zero_lt_one (one_div_nonneg.mpr (zero_le_one.trans hp)) ha ht
        (Nat.zero_le N) hlt
      exact ⟨q, hq, hsub⟩)

/-- Finiteness of the superlevel set `{m | ENNReal.ofReal t < M_d^{(0)} a(m)}` for `a ∈ ℓ^p`. -/
theorem finite_lt_discreteDyadicMaximalENorm {a : ℤ → ℝ} {p t : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm a m}.Finite := by
  rw [setOf_lt_discreteDyadicMaximalENorm_eq_biUnion hp ha ht]
  exact finite_biUnion_discreteCZIntervals 0 (α := 0) hp
    (one_div_nonneg.mpr (zero_le_one.trans hp)) ha ht

private lemma dyadic_weak_one_one_of {Nmin : ℕ} {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} {a : ℤ → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hdecomp : Memℓp a (ENNReal.ofReal 1) → {m : ℤ | ENNReal.ofReal t < M a m} =
      ⋃ q ∈ discreteCZIntervals Nmin a 0 t, (discreteDyadicInterval q.1 q.2 : Set ℤ)) :
    ENNReal.ofReal t * Measure.count {m : ℤ | ENNReal.ofReal t < M a m} ≤
      ∑' k : ℤ, ENNReal.ofReal |a k| := by
  by_cases htop : ∑' k : ℤ, ENNReal.ofReal |a k| = ⊤
  · rw [htop]; exact le_top
  · have ha : Memℓp a (ENNReal.ofReal 1) := by
      refine memℓp_gen' (C := (∑' k : ℤ, ENNReal.ofReal |a k|).toReal) fun s ↦ ?_
      have hsum : ENNReal.ofReal (∑ k ∈ s, ‖a k‖ ^ (ENNReal.ofReal 1).toReal) =
          ∑ k ∈ s, ENNReal.ofReal |a k| := by
        simp [Real.norm_eq_abs, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (by rw [hsum, ENNReal.ofReal_toReal htop]; exact sum_le_tsum s)
    let F := (finite_discreteCZIntervals Nmin (α := 0) (p := 1) le_rfl (by norm_num) ha ht).toFinset
    have hE_fin : {m : ℤ | ENNReal.ofReal t < M a m} =
        (F.biUnion (fun q ↦ discreteDyadicInterval q.1 q.2) : Set ℤ) := by
      rw [hdecomp ha]; ext m; simp [F]
    have hpw : (F : Set (ℕ × ℤ)).PairwiseDisjoint (fun q ↦ discreteDyadicInterval q.1 q.2) :=
      (pairwiseDisjoint_discreteCZIntervals Nmin a 0 t).subset (fun q hq ↦ by simpa [F] using hq)
    have hreal : t * ((F.biUnion fun q ↦ discreteDyadicInterval q.1 q.2).card : ℝ) ≤
        ∑ k ∈ F.biUnion fun q ↦ discreteDyadicInterval q.1 q.2, |a k| := by
      rw [Finset.card_biUnion hpw, Finset.sum_biUnion hpw, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hqcz : q ∈ discreteCZIntervals Nmin a 0 t := by simpa [F] using hq
      have havg := lt_discreteFracAvg_of_mem_discreteCZIntervals hqcz
      rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty q.1 q.2),
        lt_div_iff₀ (Nat.cast_pos.mpr (discreteDyadicInterval_nonempty q.1 q.2).card_pos)] at havg
      exact havg.le
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ abs_nonneg _), ← Measure.count_apply_finset (F.biUnion _), ← hE_fin] at hof
    exact hof.trans (sum_le_tsum _)

/-- Sharp weak-type `(1, 1)` inequality for `discreteDyadicMaximalPosENorm` with constant `1`. -/
theorem discreteDyadicMaximalPos_weak_one_one (a : ℤ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        Measure.count {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m} ≤
      ∑' k : ℤ, ENNReal.ofReal |a k| :=
  dyadic_weak_one_one_of ht fun ha ↦ setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion le_rfl ha ht

/-- Sharp weak-type `(1, 1)` inequality for `discreteDyadicMaximalENorm` with constant `1`. -/
theorem discreteDyadicMaximal_weak_one_one (a : ℤ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * Measure.count {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm a m} ≤
      ∑' k : ℤ, ENNReal.ofReal |a k| :=
  dyadic_weak_one_one_of ht fun ha ↦ setOf_lt_discreteDyadicMaximalENorm_eq_biUnion le_rfl ha ht

private lemma not_weak_one_one_lt_one {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} (a : ℤ → ℝ) {s : Finset ℤ}
    (hs_pos : 0 < s.card) (hsum : ∑' k : ℤ, ENNReal.ofReal |a k| = (s.card : ℝ≥0∞))
    (hmem : ∀ t : ℝ, 0 < t → t < 1 → (s : Set ℤ) ⊆ {m : ℤ | ENNReal.ofReal t < M a m})
    {C : ℝ} (hC : C < 1)
    (hbound : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * Measure.count {m : ℤ | ENNReal.ofReal t < M a m} ≤
      ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal |a k|) : False := by
  let t : ℝ := max (1 / 2) ((C + 1) / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcount : (s.card : ℝ≥0∞) ≤ Measure.count {m : ℤ | ENNReal.ofReal t < M a m} := by
    have hmeas := measure_mono (μ := (Measure.count : Measure ℤ))
      (hmem t ht0 (max_lt (by norm_num) (by linarith)))
    rwa [Measure.count_apply_finset] at hmeas
  have hle' := (ENNReal.mul_le_mul_iff_left (Nat.cast_ne_zero.mpr hs_pos.ne')
    (ENNReal.natCast_ne_top s.card)).mp
    ((mul_le_mul' le_rfl hcount).trans ((hbound t ht0).trans_eq (by rw [hsum])))
  have hCt : C < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  by_cases hC0 : 0 ≤ C
  · exact hCt.not_ge ((ENNReal.ofReal_le_ofReal_iff hC0).mp hle')
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hC0)] at hle'
    exact (ENNReal.ofReal_pos.mpr ht0).not_ge hle'

/-- Sharpness of constant `1` in `discreteDyadicMaximal_weak_one_one`. -/
theorem discreteDyadicMaximal_weak_one_one_sharp :
    ¬ ∃ C < (1 : ℝ), ∀ (a : ℤ → ℝ) (t : ℝ), 0 < t →
      ENNReal.ofReal t * Measure.count {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm a m} ≤
        ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal |a k| := by
  rintro ⟨C, hC, hbound⟩; let a : ℤ → ℝ := Pi.single 0 1
  refine not_weak_one_one_lt_one (M := discreteDyadicMaximalENorm) a (s := {0}) (by decide)
    (by rw [tsum_eq_single (0 : ℤ) (fun k hk ↦ by simp [a, Pi.single_eq_of_ne hk])]; simp [a])
    (fun t ht0 ht1 m hm ↦ ?_) hC (fun t ht0 ↦ hbound a t ht0)
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm; subst hm
  have h1 : ENNReal.ofReal t < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr ht1
  exact h1.trans_le (by simpa [a] using ofReal_abs_le_discreteDyadicMaximalENorm a 0)

/-- Sharpness of constant `1` in `discreteDyadicMaximalPos_weak_one_one`. -/
theorem discreteDyadicMaximalPos_weak_one_one_sharp :
    ¬ ∃ C < (1 : ℝ), ∀ (a : ℤ → ℝ) (t : ℝ), 0 < t →
      ENNReal.ofReal t *
          Measure.count {m : ℤ | ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m} ≤
        ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal |a k| := by
  rintro ⟨C, hC, hbound⟩; let a : ℤ → ℝ := Pi.single 1 1 + Pi.single 2 1
  have hI11 : discreteDyadicInterval 1 1 = ({1, 2} : Finset ℤ) := by
    ext k; simp only [mem_discreteDyadicInterval, Finset.mem_insert, Finset.mem_singleton]; omega
  have havg11 : discreteFracAvg 0 a (discreteDyadicInterval 1 1) = 1 := by
    rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty 1 1), hI11]; norm_num [a]
  refine not_weak_one_one_lt_one (M := discreteDyadicMaximalPosENorm) a (s := {1, 2}) (by decide)
    (by rw [tsum_eq_sum (s := ({1, 2} : Finset ℤ)) fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [a, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]]; norm_num [a])
    (fun t ht0 ht1 m hm ↦ ?_) hC (fun t ht0 ↦ hbound a t ht0)
  have hmI : m ∈ discreteDyadicInterval 1 1 := by rw [hI11]; simpa using hm
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr (havg11 ▸ ht1)).trans_le
    (havg11 ▸ ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a le_rfl hmI)

/-! ### 2. Distribution Comparisons via `3 I_j` Coverings -/

private lemma encard_lt_discreteUncenteredMaximalENorm_le_of_finite {a : ℤ → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hfin : {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.Finite) :
    {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m}.Finite ∧
      {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m}.encard ≤
        3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.encard := by
  have hE_eq := setOf_lt_discreteDyadicMaximalPosENorm_eq_biUnion_of_finite hlam hfin
  have hFfin := finite_discreteCZIntervals_of_finite_biUnion (hE_eq ▸ hfin)
  let F := hFfin.toFinset
  have hE_finset : {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m} =
      (F.biUnion (fun q ↦ discreteDyadicInterval q.1 q.2) : Set ℤ) := by
    rw [hE_eq]; ext m; simp [F]
  have hpw : (F : Set (ℕ × ℤ)).PairwiseDisjoint (fun q ↦ discreteDyadicInterval q.1 q.2) :=
    (pairwiseDisjoint_discreteCZIntervals 1 a 0 lam).subset (fun q hq ↦ by simpa [F] using hq)
  have hcov : {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m} ⊆
      (F.biUnion (fun q ↦ discreteDyadicSymmDilate 2 q.1 q.2) : Set ℤ) := by
    intro m hm; by_contra hm_not
    refine (not_le_of_gt hm) (discreteUncenteredMaximalENorm_le fun J hJ hmJ ↦
      ENNReal.ofReal_le_ofReal ?_)
    rcases isDiscreteInterval_iff.mp hJ with ⟨u, v, huv, rfl⟩
    set N := Nat.clog 2 ((Finset.Icc u v).card + 1)
    have hN1 : 1 ≤ N := Nat.clog_pos (by norm_num) (by have := hJ.card_pos; omega)
    have hcard_lt : (Finset.Icc u v).card < 2 ^ N :=
      Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)
    have hcard_ge : 2 ^ (N - 1) ≤ (Finset.Icc u v).card :=
      Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self 2 (by have := hJ.card_pos; omega))
    obtain ⟨hJcov, hJdil⟩ := discreteInterval_subset_adjacent_dyadic huv hcard_lt
    have hsum_bad : ∀ j : ℤ, m ∈ discreteDyadicSymmDilate 2 N j →
        ∑ k ∈ discreteDyadicInterval N j, |a k| ≤ lam * (2 ^ N : ℝ) := fun j hmj ↦ by
      have havg : discreteFracAvg 0 a (discreteDyadicInterval N j) ≤ lam := by
        by_contra hlt; push Not at hlt
        obtain ⟨q, hq, hNq, hqsub⟩ := exists_mem_discreteCZIntervals_of_finite hfin
          (fun _ _ hN' hlt' _ hm' ↦ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).mpr
            hlt').trans_le (ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a hN' hm'))
          hN1 hlt
        exact hm_not (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hFfin.mem_toFinset.mpr hq,
          discreteDyadicInterval_subset_symmDilate_of_subset hNq hqsub hmj⟩))
      rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty N j),
        card_discreteDyadicInterval] at havg
      exact (div_le_iff₀ (by positivity)).mp (by exact_mod_cast havg)
    set j₁ := discreteDyadicIndex N u
    have hsumJ : ∑ k ∈ Finset.Icc u v, |a k| ≤ 2 * lam * (2 ^ N : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hJcov (f := fun k ↦ |a k|)
        fun _ _ _ ↦ abs_nonneg _
      have hunion : ∑ k ∈ discreteDyadicInterval N j₁ ∪ discreteDyadicInterval N (j₁ + 1), |a k| ≤
          ∑ k ∈ discreteDyadicInterval N j₁, |a k| +
            ∑ k ∈ discreteDyadicInterval N (j₁ + 1), |a k| := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ ↦ abs_nonneg _)
      linarith [hsub, hunion, hsum_bad j₁ (hJdil m hmJ).1, hsum_bad (j₁ + 1) (hJdil m hmJ).2]
    have h2N : (2 ^ N : ℝ) ≤ 2 * ((Finset.Icc u v).card : ℝ) := by
      exact_mod_cast (show 2 ^ N ≤ 2 * (Finset.Icc u v).card by
        calc 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN1]
          _ ≤ 2 * (Finset.Icc u v).card := Nat.mul_le_mul_left 2 hcard_ge)
    rw [discreteFracAvg_zero_alpha a hJ.nonempty, div_le_iff₀ (Nat.cast_pos.mpr hJ.card_pos)]
    linarith [mul_le_mul_of_nonneg_left h2N (show 0 ≤ 2 * lam by positivity)]
  refine ⟨(Finset.finite_toSet _).subset hcov, ?_⟩
  have hcard_le : (F.biUnion fun q ↦ discreteDyadicSymmDilate 2 q.1 q.2).card ≤
      3 * (F.biUnion fun q ↦ discreteDyadicInterval q.1 q.2).card :=
    Finset.card_biUnion_le.trans_eq (by
      rw [Finset.card_biUnion hpw, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [card_discreteDyadicSymmDilate (by norm_num : 1 ≤ 2), card_discreteDyadicInterval])
  calc {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m}.encard
      ≤ ((F.biUnion fun q ↦ discreteDyadicSymmDilate 2 q.1 q.2 : Set ℤ)).encard :=
        Set.encard_le_encard hcov
    _ ≤ 3 * ((F.biUnion fun q ↦ discreteDyadicInterval q.1 q.2).card : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard_le
    _ = 3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, ← hE_finset]

private lemma pos_discreteDyadicMaximalPosENorm_of_mem {a : ℤ → ℝ} (N : ℕ) (j : ℤ) {m k₀ : ℤ}
    (hk₀ : a k₀ ≠ 0) (hm : m ∈ discreteDyadicInterval (N + 1) j)
    (hk : k₀ ∈ discreteDyadicInterval (N + 1) j) : 0 < discreteDyadicMaximalPosENorm a m := by
  have hpos : 0 < discreteFracAvg 0 a (discreteDyadicInterval (N + 1) j) := by
    rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty (N + 1) j)]
    exact div_pos ((abs_pos.mpr hk₀).trans_le (Finset.single_le_sum (f := fun k ↦ |a k|)
      (fun _ _ ↦ abs_nonneg _) hk))
      (Nat.cast_pos.mpr (discreteDyadicInterval_nonempty (N + 1) j).card_pos)
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    (ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a (Nat.succ_pos N) hm)

private lemma infinite_pos_discreteDyadicMaximalPosENorm_of_ne_zero {a : ℤ → ℝ} (ha : a ≠ 0) :
    {m : ℤ | 0 < discreteDyadicMaximalPosENorm a m}.Infinite := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, a k₀ ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  have hpow_gt : ∀ n : ℕ, (n : ℤ) < (2 ^ (n + 1) : ℤ) := fun n ↦ by
    exact_mod_cast Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n))
  rcases le_or_gt k₀ 0 with hk0_le | hk0_pos
  · refine (Set.infinite_of_injective_forall_mem (s := {m : ℤ | m ≤ 0}) (f := fun n : ℕ ↦ -(n : ℤ))
        (fun _ _ h ↦ by simp only [neg_inj, Nat.cast_inj] at h; exact h)
        (fun n ↦ show -(n : ℤ) ≤ 0 by omega)).mono ?_
    intro m (hm : m ≤ 0)
    let N := max (-m).toNat (-k₀).toNat; have hpow := hpow_gt N
    have h1 : ((-m).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_left (-m).toNat (-k₀).toNat
    have h2 : ((-k₀).toNat : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast le_max_right (-m).toNat (-k₀).toNat
    exact pos_discreteDyadicMaximalPosENorm_of_mem N 0 hk₀
      (mem_discreteDyadicInterval.mpr ⟨by omega, by linarith⟩)
      (mem_discreteDyadicInterval.mpr ⟨by omega, by linarith⟩)
  · refine (Set.infinite_of_injective_forall_mem (s := {m : ℤ | 1 ≤ m})
        (f := fun n : ℕ ↦ (n : ℤ) + 1)
        (fun _ _ h ↦ by simp only [add_left_inj, Nat.cast_inj] at h; exact h)
        (fun n ↦ show (1 : ℤ) ≤ (n : ℤ) + 1 by omega)).mono ?_
    intro m (hm : 1 ≤ m)
    let N := max m.toNat k₀.toNat; have hpow := hpow_gt N
    have h1 : (m.toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_left m.toNat k₀.toNat
    have h2 : (k₀.toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_right m.toNat k₀.toNat
    exact pos_discreteDyadicMaximalPosENorm_of_mem N 1 hk₀
      (mem_discreteDyadicInterval.mpr ⟨by linarith, by simp only [one_mul]; omega⟩)
      (mem_discreteDyadicInterval.mpr ⟨by linarith, by simp only [one_mul]; omega⟩)

private lemma encard_lt_mono {F G : ℤ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) (hFG : ∀ m, F m ≤ G m) :
    {m : ℤ | ENNReal.ofReal b < F m}.encard ≤ {m : ℤ | ENNReal.ofReal a < G m}.encard :=
  Set.encard_le_encard fun m hm ↦ ((ENNReal.ofReal_le_ofReal hab).trans_lt hm).trans_le (hFG m)

private lemma count_lt_of_encard {S T : Set ℤ} (h : S.encard ≤ 3 * T.encard) :
    Measure.count S ≤ 3 * Measure.count T := by
  rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  simpa using ENat.toENNReal_mono h

/-- Distribution comparison (`encard`) between `M` and `M_d^{(1)}` via `3 I_j` coverings. -/
theorem encard_lt_discreteUncenteredMaximalENorm_le (a : ℤ → ℝ) (lam : ℝ) :
    {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m}.encard ≤
      3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.encard := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos hlam]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [(infinite_pos_discreteDyadicMaximalPosENorm_of_ne_zero ha).encard_eq]; simp
  · by_cases hfin : {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.Finite
    · exact (encard_lt_discreteUncenteredMaximalENorm_le_of_finite hlam hfin).2
    · have hinf : {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.Infinite := hfin
      rw [hinf.encard_eq]; simp

theorem encard_lt_discreteUncenteredMaximalENorm_le_dyadic (a : ℤ → ℝ) (lam : ℝ) :
    {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m}.encard ≤
      3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a m}.encard :=
  (encard_lt_discreteUncenteredMaximalENorm_le a lam).trans (mul_le_mul_right
    (encard_lt_mono le_rfl (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a)) 3)

theorem count_lt_discreteUncenteredMaximalENorm_le (a : ℤ → ℝ) (lam : ℝ) :
    Measure.count {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m} ≤
      3 * Measure.count {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m} :=
  count_lt_of_encard (encard_lt_discreteUncenteredMaximalENorm_le a lam)

theorem count_lt_discreteUncenteredMaximalENorm_le_dyadic (a : ℤ → ℝ) (lam : ℝ) :
    Measure.count {m : ℤ | ENNReal.ofReal (4 * lam) < discreteUncenteredMaximalENorm a m} ≤
      3 * Measure.count {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a m} :=
  count_lt_of_encard (encard_lt_discreteUncenteredMaximalENorm_le_dyadic a lam)

theorem encard_lt_discreteCenteredPosMaximalENorm_le (a : ℤ → ℝ) (lam : ℝ) :
    {m : ℤ | ENNReal.ofReal (4 * lam) < discreteCenteredPosMaximalENorm a m}.encard ≤
      3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m}.encard :=
  (encard_lt_mono le_rfl
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a)).trans
    (encard_lt_discreteUncenteredMaximalENorm_le a lam)

theorem encard_lt_discreteCenteredPosMaximalENorm_le_dyadic (a : ℤ → ℝ) (lam : ℝ) :
    {m : ℤ | ENNReal.ofReal (4 * lam) < discreteCenteredPosMaximalENorm a m}.encard ≤
      3 * {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a m}.encard :=
  (encard_lt_mono le_rfl
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a)).trans
    (encard_lt_discreteUncenteredMaximalENorm_le_dyadic a lam)

theorem count_lt_discreteCenteredPosMaximalENorm_le (a : ℤ → ℝ) (lam : ℝ) :
    Measure.count {m : ℤ | ENNReal.ofReal (4 * lam) < discreteCenteredPosMaximalENorm a m} ≤
      3 * Measure.count {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalPosENorm a m} :=
  count_lt_of_encard (encard_lt_discreteCenteredPosMaximalENorm_le a lam)

theorem count_lt_discreteCenteredPosMaximalENorm_le_dyadic (a : ℤ → ℝ) (lam : ℝ) :
    Measure.count {m : ℤ | ENNReal.ofReal (4 * lam) < discreteCenteredPosMaximalENorm a m} ≤
      3 * Measure.count {m : ℤ | ENNReal.ofReal lam < discreteDyadicMaximalENorm a m} :=
  count_lt_of_encard (encard_lt_discreteCenteredPosMaximalENorm_le_dyadic a lam)

theorem finite_lt_discreteUncenteredMaximalENorm {a : ℤ → ℝ} {p lam : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (hlam : 0 < lam) :
    {m : ℤ | ENNReal.ofReal lam < discreteUncenteredMaximalENorm a m}.Finite := by
  rw [show lam = 4 * (lam / 4) by ring]
  exact (encard_lt_discreteUncenteredMaximalENorm_le_of_finite (by positivity)
    (finite_lt_discreteDyadicMaximalPosENorm hp ha (by positivity))).1

theorem finite_lt_discreteCenteredPosMaximalENorm {a : ℤ → ℝ} {p lam : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (hlam : 0 < lam) :
    {m : ℤ | ENNReal.ofReal lam < discreteCenteredPosMaximalENorm a m}.Finite :=
  (finite_lt_discreteUncenteredMaximalENorm hp ha hlam).subset fun m hm ↦
    hm.trans_le (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a m)


end MeasureTheory
