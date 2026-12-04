module

public import PaperLib.NumberTheory.Equidistribution.PairCorrelation

/-!
# Constant and Linear Diophantine Obstructions to Poissonian Pair Correlation

This module establishes unconditional negative benchmarks (under standard Lean axioms) for pair
correlation modulo one and the metric Poissonian property:

- General obstruction criteria: frequent excess of `Real.pairCorrelationCount` above `2 * s` at a
  single nonnegative scale refutes `Real.HasPoissonianPairCorrelation`, and Lebesgue-a.e. failure of
  dilated sequences refutes `Real.IsMetricPoissonian`.
- Constant sequences `n ↦ c` have maximal pair count `N * (N - 1)` for all `s ≥ 0` and therefore
  fail both `Real.HasPoissonianPairCorrelation` and `Real.IsMetricPoissonian`.
- Every linear Kronecker sequence `n ↦ α * n` (`α ∈ ℝ`) fails `Real.HasPoissonianPairCorrelation`
  across the exhaustive trichotomy of resonant/rational, badly approximable, and well-approximable
  non-resonant slopes.
- Consequently, the identity sequence `n ↦ (n : ℝ)` fails `Real.IsMetricPoissonian`.

## Main results

- `PaperLib.Real.not_hasPoissonianPairCorrelation_of_frequently_le`: frequent excess above `2 * s`
  at a nonnegative scale refutes `Real.HasPoissonianPairCorrelation`.
- `PaperLib.Real.not_isMetricPoissonian_of_ae_not`: almost-everywhere failure of dilated sequences
  refutes `Real.IsMetricPoissonian`.
- `PaperLib.Real.pairCorrelationPairs_const`, `PaperLib.Real.card_pairCorrelationPairs_const`,
  `PaperLib.Real.pairCorrelationCount_const`,
  `PaperLib.Real.not_hasPoissonianPairCorrelation_const`,
  `PaperLib.Real.not_isMetricPoissonian_const`: constant sequence pair counts and obstructions.
- `PaperLib.Real.not_hasPoissonianPairCorrelation_mul_natCast`,
  `PaperLib.Real.not_hasPoissonianPairCorrelation_natCast_mul`,
  `PaperLib.Real.not_isMetricPoissonian_natCast`: linear Kronecker obstructions to Poissonian pair
  correlation and the metric Poissonian property.

## References

- G. Larcher and W. Stockinger, *Some negative results related to Poissonian pair correlation
  problems*, Discrete Mathematics 343 (2019), no. 2, 111656,
  doi:10.1016/j.disc.2019.111656.
- A. Hinrichs, L. Kaltenböck, G. Larcher, W. Stockinger, and M. Ullrich, *On a multi-dimensional
  Poissonian pair correlation concept and uniform distribution*, Monatshefte für Mathematik 190
  (2019), no. 2, 333–352, doi:10.1007/s00605-019-01267-9.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics, Springer, 1997, doi:10.1007/bfb0093404.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.

## Tags

equidistribution, pair correlation, metric Poissonian, Diophantine approximation, Kronecker sequence
-/

public section

open Real

namespace PaperLib.Real

/-! ### General obstruction criteria -/

/-- If at some nonnegative scale `s ≥ 0` there is a threshold `M > 2 * s` such that
`Real.pairCorrelationCount a N s ≥ M` for arbitrarily large `N`, then `a` fails to have Poissonian
pair correlation. -/
theorem not_hasPoissonianPairCorrelation_of_frequently_le {a : ℕ → ℝ} {s M : ℝ}
    (hs : 0 ≤ s) (hM : 2 * s < M)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop, M ≤ pairCorrelationCount a N s) :
    ¬ HasPoissonianPairCorrelation a := by
  intro hppc
  have hev : ∀ᶠ N : ℕ in Filter.atTop, pairCorrelationCount a N s < M :=
    (tendsto_order.mp ((hasPoissonianPairCorrelation_iff a).mp hppc s hs)).2 M hM
  obtain ⟨N, hlt, hle⟩ := (hev.and_frequently hfreq).exists
  linarith

/-- If the dilated sequence `n ↦ α * a n` fails to have Poissonian pair correlation for
Lebesgue-almost every `α : ℝ`, then `a` is not metric Poissonian. -/
theorem not_isMetricPoissonian_of_ae_not {a : ℕ → ℝ}
    (h : ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      ¬ HasPoissonianPairCorrelation (fun n ↦ α * a n)) :
    ¬ IsMetricPoissonian a := by
  intro hm
  have hfalse : ∀ᵐ _ : ℝ ∂MeasureTheory.volume, False :=
    (((isMetricPoissonian_iff a).mp hm).and h).mono fun _ ⟨hpos, hneg⟩ ↦ hneg hpos
  have huniv : MeasureTheory.volume (Set.univ : Set ℝ) = 0 := by
    simpa only [MeasureTheory.ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  exact ENNReal.top_ne_zero (volume_univ.symm.trans huniv)

private lemma card_Icc_one_offDiag (N : ℕ) :
    (Finset.Icc 1 N).offDiag.card = N * (N - 1) := by
  rw [Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_sub_left_distrib,
    Nat.mul_one]

private lemma one_le_pairCorrelationCount_of_le_card {a : ℕ → ℝ} {N : ℕ} {s : ℝ}
    (hN : 1 ≤ N) (hcard : N ≤ (pairCorrelationPairs a N s).card) :
    (1 : ℝ) ≤ pairCorrelationCount a N s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_of_mul_le_mul_left ?_ hN_pos
  rw [mul_one, mul_pairCorrelationCount a hN s]
  exact_mod_cast hcard

/-! ### Constant sequence obstructions -/

/-- For a constant sequence `n ↦ c` and any nonnegative scale `s ≥ 0`, every off-diagonal pair in
`{1, …, N}²` belongs to `Real.pairCorrelationPairs`. -/
theorem pairCorrelationPairs_const (c : ℝ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    pairCorrelationPairs (fun _ ↦ c) N s = (Finset.Icc 1 N).offDiag := by
  ext ⟨m, n⟩
  simp only [mem_pairCorrelationPairs, Finset.mem_offDiag, Finset.mem_Icc, sub_self, distInt_zero]
  have hdiv : 0 ≤ s / (N : ℝ) := div_nonneg hs (Nat.cast_nonneg N)
  tauto

/-- For a constant sequence `n ↦ c` and `s ≥ 0`, the unnormalized pair count equals
`N * (N - 1)`. -/
theorem card_pairCorrelationPairs_const (c : ℝ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (pairCorrelationPairs (fun _ ↦ c) N s).card = N * (N - 1) := by
  rw [pairCorrelationPairs_const c N hs, card_Icc_one_offDiag]

/-- For a constant sequence `n ↦ c`, `1 ≤ N`, and `s ≥ 0`, `Real.pairCorrelationCount` equals
`N - 1`. -/
theorem pairCorrelationCount_const (c : ℝ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    pairCorrelationCount (fun _ ↦ c) N s = (N : ℝ) - 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hN0
  rw [mul_pairCorrelationCount (fun _ ↦ c) hN s, card_pairCorrelationPairs_const c N hs,
    Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]

/-- No constant sequence `n ↦ c` has Poissonian pair correlation. -/
theorem not_hasPoissonianPairCorrelation_const (c : ℝ) :
    ¬ HasPoissonianPairCorrelation (fun _ ↦ c) := by
  refine not_hasPoissonianPairCorrelation_of_frequently_le (s := 0) (M := 1) le_rfl (by norm_num) ?_
  rw [Filter.frequently_atTop]
  intro N₀
  refine ⟨max N₀ 2, le_max_left _ _, ?_⟩
  have hN2 : 2 ≤ max N₀ 2 := le_max_right _ _
  rw [pairCorrelationCount_const c (by omega) le_rfl]
  have hN2R : (2 : ℝ) ≤ ((max N₀ 2 : ℕ) : ℝ) := by exact_mod_cast hN2
  linarith

/-- No constant sequence `n ↦ c` is metric Poissonian. -/
theorem not_isMetricPoissonian_const (c : ℝ) :
    ¬ IsMetricPoissonian (fun _ ↦ c) :=
  not_isMetricPoissonian_of_ae_not <|
    Filter.Eventually.of_forall fun α ↦ not_hasPoissonianPairCorrelation_const (α * c)

-- Non-tautology witnesses: sequences failing Poissonian pair correlation and metric Poissonianity.
example : ∃ a : ℕ → ℝ, ¬ HasPoissonianPairCorrelation a :=
  ⟨fun _ ↦ 0, not_hasPoissonianPairCorrelation_const 0⟩

example : ∃ a : ℕ → ℝ, ¬ IsMetricPoissonian a :=
  ⟨fun _ ↦ 0, not_isMetricPoissonian_const 0⟩

/-! ### Linear Kronecker obstructions -/

private lemma not_hasPPC_mul_natCast_of_resonant {α : ℝ} {h₀ : ℕ}
    (hh₀ : 1 ≤ h₀) (hres : distInt (α * (h₀ : ℝ)) = 0) :
    ¬ HasPoissonianPairCorrelation (fun n : ℕ ↦ α * (n : ℝ)) := by
  obtain ⟨z, hz⟩ := distInt_eq_zero_iff.mp hres
  -- Step 1: every off-diagonal pair in `{1, …, K}²` maps into `{1, …, K * h₀}²` with zero spacing.
  have hquad : ∀ K : ℕ,
      K * (K - 1) ≤ (pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (K * h₀) 0).card := by
    intro K
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 * h₀, p.2 * h₀)
    have hf_inj : Function.Injective f := fun p₁ p₂ hp ↦
      Prod.ext (Nat.mul_right_cancel (by omega) (Prod.mk.inj hp).1)
        (Nat.mul_right_cancel (by omega) (Prod.mk.inj hp).2)
    have hsub : ((Finset.Icc 1 K).offDiag).map ⟨f, hf_inj⟩ ⊆
        pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (K * h₀) 0 := by
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_Icc] at huv
      rcases huv with ⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩, huv_ne⟩
      simp only [Function.Embedding.coeFn_mk, f, mem_pairCorrelationPairs]
      refine ⟨hu1.trans (Nat.le_mul_of_pos_right u hh₀), Nat.mul_le_mul_right h₀ huK,
        hv1.trans (Nat.le_mul_of_pos_right v hh₀), Nat.mul_le_mul_right h₀ hvK,
        fun heq ↦ huv_ne (Nat.mul_right_cancel (by omega) heq), ?_⟩
      have hdiff : α * ((v * h₀ : ℕ) : ℝ) - α * ((u * h₀ : ℕ) : ℝ) =
          (((v : ℤ) - (u : ℤ)) * z : ℤ) := by
        push_cast
        linear_combination ((v : ℝ) - (u : ℝ)) * hz
      rw [hdiff, distInt_intCast, zero_div]
    calc K * (K - 1)
        = (Finset.Icc 1 K).offDiag.card := (card_Icc_one_offDiag K).symm
      _ = (((Finset.Icc 1 K).offDiag).map ⟨f, hf_inj⟩).card :=
            (Finset.card_map ⟨f, hf_inj⟩).symm
      _ ≤ (pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (K * h₀) 0).card :=
            Finset.card_le_card hsub
  -- Step 2: along `N = K * h₀` with `K ≥ max N₀ (h₀ + 1)`, the normalized count is at least `1`.
  refine not_hasPoissonianPairCorrelation_of_frequently_le (s := 0) (M := 1) le_rfl (by norm_num) ?_
  rw [Filter.frequently_atTop]
  intro N₀
  let K := max N₀ (h₀ + 1)
  have hKN₀ : N₀ ≤ K * h₀ :=
    (le_max_left N₀ (h₀ + 1)).trans (Nat.le_mul_of_pos_right K hh₀)
  have hKh₀_ge : 1 ≤ K * h₀ := by
    have : h₀ + 1 ≤ K := le_max_right N₀ (h₀ + 1)
    nlinarith
  have hcard : K * h₀ ≤ (pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (K * h₀) 0).card := by
    have h1 : K * h₀ ≤ K * (K - 1) := by
      refine Nat.mul_le_mul_left K ?_
      have : h₀ + 1 ≤ K := le_max_right N₀ (h₀ + 1)
      omega
    exact h1.trans (hquad K)
  exact ⟨K * h₀, hKN₀, one_le_pairCorrelationCount_of_le_card hKh₀_ge hcard⟩

private lemma not_hasPPC_mul_natCast_of_badly_approx {α c : ℝ}
    (hc : 0 < c) (hbad : ∀ h : ℕ, 1 ≤ h → c / (h : ℝ) ≤ distInt (α * (h : ℝ))) :
    ¬ HasPoissonianPairCorrelation (fun n : ℕ ↦ α * (n : ℝ)) := by
  intro hppc
  -- Step 1: at scale `s = c / 2`, no off-diagonal pair satisfies the spacing bound.
  have hempty : ∀ N : ℕ, pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) N (c / 2) = ∅ := by
    intro N
    ext ⟨m, n⟩
    simp only [mem_pairCorrelationPairs, Finset.notMem_empty, iff_false]
    rintro ⟨hm1, hmN, hn1, hnN, hmn, hdist⟩
    have hex : ∃ h : ℕ, 1 ≤ h ∧ h < N ∧
        distInt (α * (n : ℝ) - α * (m : ℝ)) = distInt (α * (h : ℝ)) := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · refine ⟨n - m, by omega, by omega, ?_⟩
        congr 1
        rw [Nat.cast_sub hlt.le]
        ring
      · refine ⟨m - n, by omega, by omega, ?_⟩
        rw [distInt_sub_comm]
        congr 1
        rw [Nat.cast_sub hgt.le]
        ring
    obtain ⟨h, hh1, hhN, heq⟩ := hex
    rw [heq] at hdist
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhN_lt : (h : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hhN
    have hN_pos : (0 : ℝ) < (N : ℝ) := hh_pos.trans hhN_lt
    have h1 : (c / 2) / (N : ℝ) < c / (N : ℝ) := div_lt_div_of_pos_right (by linarith) hN_pos
    have h2 : c / (N : ℝ) < c / (h : ℝ) := div_lt_div_of_pos_left hc hh_pos hhN_lt
    linarith [hbad h hh1]
  -- Step 2: the identically zero count cannot converge to `2 * (c / 2) = c > 0`.
  have hzero : ∀ N : ℕ, pairCorrelationCount (fun n : ℕ ↦ α * (n : ℝ)) N (c / 2) = 0 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact pairCorrelationCount_zero_left _ _
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul := mul_pairCorrelationCount (fun n : ℕ ↦ α * (n : ℝ)) hN (c / 2)
      rw [hempty N, Finset.card_empty, Nat.cast_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hN0
  have hlim := (hasPoissonianPairCorrelation_iff _).mp hppc (c / 2) (by positivity)
  simp only [hzero] at hlim
  have heq : (0 : ℝ) = 2 * (c / 2) := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

private lemma exists_large_distInt_lt_of_well_approx {α : ℝ}
    (hnz : ∀ h : ℕ, 1 ≤ h → distInt (α * (h : ℝ)) ≠ 0)
    (hwell : ∀ c : ℝ, 0 < c → ∃ h : ℕ, 1 ≤ h ∧ distInt (α * (h : ℝ)) < c / (h : ℝ))
    (M : ℕ) :
    ∃ h : ℕ, M ≤ h ∧ 1 ≤ h ∧ distInt (α * (h : ℝ)) < 1 / (8 * (h : ℝ)) := by
  let T : Finset ℝ :=
    insert (1 / 8 : ℝ) ((Finset.Icc 1 M).image fun r : ℕ ↦ (r : ℝ) * distInt (α * (r : ℝ)))
  have hT_ne : T.Nonempty := Finset.insert_nonempty _ _
  let c : ℝ := T.min' hT_ne
  have hc_pos : 0 < c := by
    have hc_mem : c ∈ T := Finset.min'_mem T hT_ne
    rcases Finset.mem_insert.mp hc_mem with hc18 | hr
    · rw [hc18]; positivity
    · rcases Finset.mem_image.mp hr with ⟨r, hrM, hcr⟩
      rw [Finset.mem_Icc] at hrM
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_pos : 0 < distInt (α * (r : ℝ)) :=
        lt_of_le_of_ne (distInt_nonneg _) (hnz r hrM.1).symm
      rw [← hcr]
      positivity
  obtain ⟨h, hh1, hlt⟩ := hwell c hc_pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMh : M < h := by
    by_contra! hhM
    have hmem : (h : ℝ) * distInt (α * (h : ℝ)) ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hh1, hhM⟩))
    have hle : c ≤ (h : ℝ) * distInt (α * (h : ℝ)) := Finset.min'_le T _ hmem
    have hlt' : (h : ℝ) * distInt (α * (h : ℝ)) < c := (lt_div_iff₀' hh_pos).mp hlt
    linarith
  have hc_le : c ≤ 1 / 8 := Finset.min'_le T _ (Finset.mem_insert_self _ _)
  refine ⟨h, hMh.le, hh1, hlt.trans_le ?_⟩
  calc c / (h : ℝ) ≤ (1 / 8) / (h : ℝ) := div_le_div_of_nonneg_right hc_le hh_pos.le
    _ = 1 / (8 * (h : ℝ)) := by ring

private lemma one_le_pairCorrelationCount_two_mul_of_distInt_lt {α : ℝ} {h : ℕ}
    (hh1 : 1 ≤ h) (hlt : distInt (α * (h : ℝ)) < 1 / (8 * (h : ℝ))) :
    (1 : ℝ) ≤ pairCorrelationCount (fun n : ℕ ↦ α * (n : ℝ)) (2 * h) (1 / 4) := by
  have he₁_inj : Function.Injective (fun m : ℕ ↦ (m, m + h)) :=
    fun _ _ hm ↦ (Prod.mk.inj hm).1
  have he₂_inj : Function.Injective (fun m : ℕ ↦ (m + h, m)) :=
    fun _ _ hm ↦ (Prod.mk.inj hm).2
  let A₁ : Finset (ℕ × ℕ) := (Finset.Icc 1 h).map ⟨fun m ↦ (m, m + h), he₁_inj⟩
  let A₂ : Finset (ℕ × ℕ) := (Finset.Icc 1 h).map ⟨fun m ↦ (m + h, m), he₂_inj⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨m₁, -, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨m₂, -, hm⟩
    simp only [Function.Embedding.coeFn_mk] at hm
    have h1 := (Prod.mk.inj hm).1
    have h2 := (Prod.mk.inj hm).2
    omega
  have hA₁_sub : A₁ ⊆ pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (2 * h) (1 / 4) := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    simp only [Function.Embedding.coeFn_mk, mem_pairCorrelationPairs]
    refine ⟨hm.1, by omega, by omega, by omega, by omega, ?_⟩
    have hdiff : α * ((m + h : ℕ) : ℝ) - α * (m : ℝ) = α * (h : ℝ) := by push_cast; ring
    have hrhs : (1 / 4 : ℝ) / ((2 * h : ℕ) : ℝ) = 1 / (8 * (h : ℝ)) := by push_cast; ring
    rw [hdiff, hrhs]
    exact hlt.le
  have hA₂_sub : A₂ ⊆ pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (2 * h) (1 / 4) := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩
    simp only [Function.Embedding.coeFn_mk]
    exact mk_swap_mem_pairCorrelationPairs.mpr
      (hA₁_sub (Finset.mem_map_of_mem ⟨fun k ↦ (k, k + h), he₁_inj⟩ hm))
  have hcard_le : 2 * h ≤
      (pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (2 * h) (1 / 4)).card := by
    calc 2 * h = h + h := Nat.two_mul h
      _ = A₁.card + A₂.card := by simp [A₁, A₂]
      _ = (A₁ ∪ A₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (pairCorrelationPairs (fun n : ℕ ↦ α * (n : ℝ)) (2 * h) (1 / 4)).card :=
          Finset.card_le_card (Finset.union_subset hA₁_sub hA₂_sub)
  exact one_le_pairCorrelationCount_of_le_card (by omega) hcard_le

private lemma not_hasPPC_mul_natCast_of_well_approx {α : ℝ}
    (hnz : ∀ h : ℕ, 1 ≤ h → distInt (α * (h : ℝ)) ≠ 0)
    (hwell : ∀ c : ℝ, 0 < c → ∃ h : ℕ, 1 ≤ h ∧ distInt (α * (h : ℝ)) < c / (h : ℝ)) :
    ¬ HasPoissonianPairCorrelation (fun n : ℕ ↦ α * (n : ℝ)) := by
  refine not_hasPoissonianPairCorrelation_of_frequently_le (s := 1 / 4) (M := 1)
    (by norm_num) (by norm_num) ?_
  rw [Filter.frequently_atTop]
  intro N₀
  obtain ⟨h, hhN₀, hh1, hlt⟩ := exists_large_distInt_lt_of_well_approx hnz hwell N₀
  exact ⟨2 * h, by omega, one_le_pairCorrelationCount_two_mul_of_distInt_lt hh1 hlt⟩

/-- For every real slope `α : ℝ`, the linear sequence `n ↦ α * n` fails to have Poissonian pair
correlation. -/
theorem not_hasPoissonianPairCorrelation_mul_natCast (α : ℝ) :
    ¬ HasPoissonianPairCorrelation (fun n : ℕ ↦ α * (n : ℝ)) := by
  by_cases hres : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ distInt (α * (h₀ : ℝ)) = 0
  · obtain ⟨h₀, hh₀, h0⟩ := hres
    exact not_hasPPC_mul_natCast_of_resonant hh₀ h0
  · push Not at hres
    by_cases hbad : ∃ c : ℝ, 0 < c ∧ ∀ h : ℕ, 1 ≤ h → c / (h : ℝ) ≤ distInt (α * (h : ℝ))
    · obtain ⟨c, hc, hbad⟩ := hbad
      exact not_hasPPC_mul_natCast_of_badly_approx hc hbad
    · push Not at hbad
      exact not_hasPPC_mul_natCast_of_well_approx hres hbad

/-- For every real slope `α : ℝ`, the linear sequence `n ↦ n * α` fails to have Poissonian pair
correlation. -/
theorem not_hasPoissonianPairCorrelation_natCast_mul (α : ℝ) :
    ¬ HasPoissonianPairCorrelation (fun n : ℕ ↦ (n : ℝ) * α) := by
  simpa only [mul_comm _ α] using not_hasPoissonianPairCorrelation_mul_natCast α

/-- The identity sequence `n ↦ (n : ℝ)` is not metric Poissonian. -/
theorem not_isMetricPoissonian_natCast :
    ¬ IsMetricPoissonian (fun n : ℕ ↦ (n : ℝ)) :=
  not_isMetricPoissonian_of_ae_not <|
    Filter.Eventually.of_forall not_hasPoissonianPairCorrelation_mul_natCast

end PaperLib.Real
