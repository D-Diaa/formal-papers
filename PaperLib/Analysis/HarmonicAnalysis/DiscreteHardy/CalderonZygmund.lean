module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.MolecularBound

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Calderón–Zygmund Continuity on Discrete Hardy Spaces $H^p(\mathbb{Z}^N)$

This module formalizes discrete Calderón–Zygmund kernels and operators on $\ell^2(\mathbb{Z}^N)$
and proves the Coifman–Weiss / Boza–Carro molecular continuity theorem on discrete atomic Hardy
spaces $H^p(\mathbb{Z}^N)$ for $\frac{N}{N + \gamma} < p \le 1$.

## Main definitions

* `PaperLib.DiscreteHardy.IsDiscreteCalderonZygmundKernel`: standard discrete Calderón–Zygmund
  size and $\gamma$-Hölder smoothness bounds on a kernel
  `K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ`.
* `PaperLib.DiscreteHardy.IsDiscreteCZOperator`: predicate on an $\ell^2(\mathbb{Z}^N)$-bounded
  operator `T : lp (fun _ : Fin N → ℤ => ℝ) 2 →L[ℝ] lp (fun _ : Fin N → ℤ => ℝ) 2` asserting
  off-diagonal kernel representation and discrete $T^* 1 = 0$ cancellation.
* `PaperLib.DiscreteHardy.DiscreteCZOperator`: bundled discrete Calderón–Zygmund operator.

## Main results

* `PaperLib.DiscreteHardy.discreteCZOperator_memDiscreteAtomicHardy_of_atom`: every discrete
  $(p, q, 0)$-atom (`2 ≤ q`, `N / (N + γ) < p ≤ 1`) is mapped into a discrete $(p, 2, 0)$-molecule
  with uniform `eDiscreteHardyPNorm` bound, hence into
  `MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0`.
* `PaperLib.DiscreteHardy.discreteCZOperator_eDiscreteHardyPNorm_le`: quantitative boundedness of
  a discrete Calderón–Zygmund operator on `MemDiscreteAtomicHardy p q 0`.
* `PaperLib.DiscreteHardy.discreteCZOperator_memDiscreteAtomicHardy`: a discrete
  Calderón–Zygmund operator maps `MemDiscreteAtomicHardy p q 0` into
  `MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0`.
* `PaperLib.DiscreteHardy.discreteCZOperator_mem_lp_one`: image functions lie in $\ell^1$ with
  zero total sum.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Mathematica **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on $\mathbb{Z}^N$*, Proceedings of the Royal Society of
  Edinburgh Section A **132** (2002), 25–43.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bulletin of
  the American Mathematical Society **83** (1977), 569–645.
-/

open MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace PaperLib.DiscreteHardy

public section

/-- A kernel `K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ` is a discrete Calderón–Zygmund kernel of
smoothness order `γ ∈ (0, 1]` and constant `C ≥ 0` if it satisfies the standard size bound
`|K m k| ≤ C / |m - k|_∞^N` (`m ≠ k`) and Hölder smoothness bound
`|K m k - K m k₀| ≤ C * |k - k₀|_∞^γ / |m - k₀|_∞^(N + γ)` whenever
`2 * |k - k₀|_∞ ≤ |m - k₀|_∞`. -/
structure IsDiscreteCalderonZygmundKernel {N : ℕ}
    (K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) (γ C : ℝ) : Prop where
  dim_pos : 0 < N
  gamma_pos : 0 < γ
  gamma_le_one : γ ≤ 1
  C_nonneg : 0 ≤ C
  size_bound : ∀ m k : Fin N → ℤ, m ≠ k →
    |K m k| ≤ C / (ellInfDist m k : ℝ) ^ N
  smooth_bound : ∀ m k k₀ : Fin N → ℤ,
    0 < ellInfDist m k₀ → 2 * ellInfDist k k₀ ≤ ellInfDist m k₀ →
    |K m k - K m k₀| ≤
      C * ((ellInfDist k k₀ : ℝ) ^ γ) / ((ellInfDist m k₀ : ℝ) ^ ((N : ℝ) + γ))

/-- Predicate asserting that an $\ell^2(\mathbb{Z}^N)$-bounded linear operator `T` is a discrete
Calderón–Zygmund operator associated with the kernel `K` (off-diagonal kernel representation and
$T^* 1 = 0$ cancellation on unit dipoles `δ_{k₁} - δ_{k₂}`). -/
structure IsDiscreteCZOperator {N : ℕ} (K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) (γ C_K : ℝ)
    (T : lp (fun _ : Fin N → ℤ => ℝ) 2 →L[ℝ] lp (fun _ : Fin N → ℤ => ℝ) 2) : Prop where
  kernel_valid : IsDiscreteCalderonZygmundKernel K γ C_K
  kernel_repr : ∀ m k : Fin N → ℤ, m ≠ k → T (lp.single 2 k (1 : ℝ)) m = K m k
  cancel_zero : ∀ k₁ k₂ : Fin N → ℤ,
    ∑' m : Fin N → ℤ,
      (T (lp.single 2 k₁ (1 : ℝ) - lp.single 2 k₂ (1 : ℝ)) : (Fin N → ℤ) → ℝ) m = 0

/-- A bundled discrete Calderón–Zygmund operator on $\ell^2(\mathbb{Z}^N)$ with kernel `K`,
smoothness order `γ ∈ (0, 1]`, and kernel constant `C_K`. -/
@[ext]
structure DiscreteCZOperator (N : ℕ) (K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) (γ C_K : ℝ) where
  /-- Underlying $\ell^2(\mathbb{Z}^N)$-bounded linear operator. -/
  toCLM : lp (fun _ : Fin N → ℤ => ℝ) 2 →L[ℝ] lp (fun _ : Fin N → ℤ => ℝ) 2
  /-- Proof that `toCLM` satisfies the discrete Calderón–Zygmund kernel and cancellation laws. -/
  isCZ : IsDiscreteCZOperator K γ C_K toCLM

instance {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ} :
    CoeFun (DiscreteCZOperator N K γ C_K)
      (fun _ => lp (fun _ : Fin N → ℤ => ℝ) 2 → lp (fun _ : Fin N → ℤ => ℝ) 2) where
  coe T := T.toCLM

/-! ### Membership in $\ell^2(\mathbb{Z}^N)$ for discrete Hardy functions -/

private lemma memℓp_two_of_summable_abs {N : ℕ} {f : (Fin N → ℤ) → ℝ}
    (hf : Summable fun k => |f k|) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have ht0 : Filter.Tendsto (fun k => |f k|) Filter.cofinite (𝓝 0) :=
    hf.tendsto_cofinite_zero
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |f k| ≤ M := by
    have hev : ∀ᶠ k in Filter.cofinite, |f k| < 1 := ht0.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_cofinite] at hev
    let s : Finset (Fin N → ℤ) := hev.toFinset
    refine ⟨max 1 (∑ k ∈ s, |f k|), le_max_of_le_left zero_le_one, fun k => ?_⟩
    by_cases hk : k ∈ s
    · exact (Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) hk).trans
        (le_max_right _ _)
    · have hk_lt : |f k| < 1 := by simpa [s] using hk
      exact hk_lt.le.trans (le_max_left _ _)
  rcases hbdd with ⟨M, _, hM⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hf.mul_left M)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
  rw [← sq_abs, abs_abs, sq]
  exact mul_le_mul_of_nonneg_right (hM k) (abs_nonneg _)

/-- Every function in `MemDiscreteAtomicHardy p q s` (`0 < p ≤ 1`) belongs to `ℓ²(ℤᴺ)`. -/
lemma MemDiscreteAtomicHardy.memℓp_two {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy p q s f) :
    Memℓp f 2 := by
  obtain ⟨_, _, hdec⟩ := hf
  exact memℓp_two_of_summable_abs hdec.summable_abs

/-- Every discrete Hardy atom belongs to `ℓ²(ℤᴺ)`. -/
lemma IsDiscreteHardyAtomOn.memℓp_two {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (ha : IsDiscreteHardyAtomOn p q s Q a) :
    Memℓp a 2 := by
  obtain ⟨_, _, hdec⟩ := MemDiscreteAtomicHardy.of_atom ⟨Q, ha⟩
  exact memℓp_two_of_summable_abs hdec.summable_abs

/-! ### Off-diagonal representation and finite-support $\ell^2$ bounds for atoms -/

private lemma lp_of_finite_support_eq_sum {N : ℕ} {S : Finset (Fin N → ℤ)}
    {a : (Fin N → ℤ) → ℝ} (ha_supp : ∀ k ∉ S, a k = 0) (ha2 : Memℓp a 2) :
    (⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2) =
      ∑ k ∈ S, a k • lp.single 2 k (1 : ℝ) := by
  ext m
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply]
  by_cases hm : m ∈ S
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro hnot; exact absurd hm hnot
  · rw [ha_supp m hm, Finset.sum_eq_zero]
    intro k hkS
    have hkm : k ≠ m := fun h => hm (h ▸ hkS)
    simp [hkm]

private lemma cz_apply_atom_eq_sum {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) {S : Finset (Fin N → ℤ)}
    {a : (Fin N → ℤ) → ℝ} (ha_supp : ∀ k ∉ S, a k = 0) (ha2 : Memℓp a 2)
    {m : Fin N → ℤ} (hm : m ∉ S) :
    T ⟨a, ha2⟩ m = ∑ k ∈ S, a k * K m k := by
  rw [lp_of_finite_support_eq_sum ha_supp ha2, map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hkS => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hmk : m ≠ k := fun h => hm (h ▸ hkS)
  rw [T.isCZ.kernel_repr m k hmk]

private lemma cube_center_dist_le {N : ℕ} (Q : DiscreteCube N) {k : Fin N → ℤ}
    (hk : k ∈ Q.toFinset) :
    ellInfDist k (Q.corner + fun _ => ((Q.side / 2 : ℕ) : ℤ)) ≤ Q.side := by
  rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_iff] at hk
  rw [ellInfDist_eq_sup]
  refine Finset.sup_le fun i _ => ?_
  have h1 := (hk i).1
  have h2 := (hk i).2
  have hhalf : (Q.side / 2 : ℕ) ≤ Q.side := Nat.div_le_self _ _
  simp only [Pi.add_apply]
  omega

private lemma ellInfDist_pos_of_ne {N : ℕ} {m k : Fin N → ℤ} (hmk : m ≠ k) :
    0 < ellInfDist m k := by
  by_contra h0
  have hzero : ellInfDist m k = 0 := Nat.eq_zero_of_le_zero (not_lt.1 h0)
  apply hmk
  ext i
  have hi : (m i - k i).natAbs ≤ ellInfDist m k := natAbs_le_ellInfNorm (m - k) i
  rw [hzero] at hi
  have := Nat.eq_zero_of_le_zero hi
  omega

private lemma atom_l2_norm_le {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (ha : IsDiscreteHardyAtomOn p q s Q a) (hq2 : ENNReal.ofReal 2 ≤ q)
    (ha2 : Memℓp a 2) :
    ‖(⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)‖ ≤
      (Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p) := by
  have hp : 0 < p := ha.admissible.1
  have hq : 1 ≤ q := ha.admissible.2.2.1
  have hsupp : ∀ k ∉ Q.toFinset, a k = 0 := fun k hk => ha.eq_zero_of_notMem hk
  have h2_le_q : (2 : ℝ≥0∞) ≤ q := by simpa using hq2
  have heLp2 : eLpNorm a 2 Measure.count ≤
      ENNReal.ofReal ((Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) := by
    let μQ : Measure (Fin N → ℤ) := Measure.count.restrict Q.toFinset
    have hcount_eq : ∀ r : ℝ≥0∞, r ≠ 0 → eLpNorm a r Measure.count = eLpNorm a r μQ := by
      intro r hr0
      rcases eq_or_ne r ∞ with rfl | hrtop
      · rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
        · refine le_antisymm ?_
            (eLpNormEssSup_mono_measure a
              (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
          refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun k => ?_)
          by_cases hk : k ∈ Q.toFinset
          · have hae := ae_le_eLpNormEssSup (f := a) (μ := μQ)
            by_contra hlt
            push Not at hlt
            have hnull : μQ {y | ¬‖a y‖ₑ ≤ eLpNormEssSup a μQ} = 0 := hae
            have hk_pos : (0 : ℝ≥0∞) < μQ {k} := by
              simp [μQ, Measure.restrict_apply, hk]
            exact hk_pos.ne' (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt)) hnull)
          · simp [hsupp k hk]
        · exact (measurable_of_countable a).aestronglyMeasurable
        · exact (measurable_of_countable a).aestronglyMeasurable
      · rw [eLpNorm_count_eq_ofReal_finset hr0 hrtop hsupp]
        have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
        rw [eLpNorm_eq_eLpNorm' hr0 hrtop (measurable_of_countable a).aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm]
        have hint : ∫⁻ k, ‖a k‖ₑ ^ r.toReal ∂μQ =
            ENNReal.ofReal (∑ k ∈ Q.toFinset, |a k| ^ r.toReal) := by
          change ∫⁻ k in (Q.toFinset : Set (Fin N → ℤ)), ‖a k‖ₑ ^ r.toReal ∂Measure.count = _
          rw [← lintegral_indicator Q.toFinset.measurableSet, lintegral_count]
          rw [tsum_eq_sum (s := Q.toFinset) (fun k hk => by simp [Set.indicator_of_notMem hk])]
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Set.indicator_of_mem hk, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
        rw [hint, ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := a) (μ := μQ) h2_le_q
      (measurable_of_countable a).aestronglyMeasurable
    have hμQ_univ : μQ Set.univ = (Q.card : ℝ≥0∞) := by
      simp [μQ, Measure.restrict_apply, DiscreteCube.card_eq_finset_card]
    rw [hcount_eq 2 (by norm_num)]
    have heLpQ : eLpNorm a q μQ ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) := by
      rw [← hcount_eq q (zero_lt_one.trans_le hq).ne']
      exact ha.2.2.1
    calc eLpNorm a 2 μQ
        ≤ eLpNorm a q μQ * μQ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) := hholder
      _ ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) *
            (Q.card : ℝ≥0∞) ^ (1 / (2 : ℝ) - 1 / q.toReal) := by
          gcongr; simp [hμQ_univ]
      _ = ENNReal.ofReal ((Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) := by
          have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hcard_pos,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hcard_pos]
          congr 2; simp only [one_div]; ring
  have hl2_eq : ‖(⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)‖ =
      (eLpNorm a 2 Measure.count).toReal := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : ∑' k, ‖a k‖ ^ (2 : ℝ≥0∞).toReal = ∑ k ∈ Q.toFinset, |a k| ^ (2 : ℝ) := by
      rw [tsum_eq_sum (s := Q.toFinset) (fun k hk => by simp [hsupp k hk])]
      refine Finset.sum_congr rfl fun k _ => by simp [Real.norm_eq_abs]
    rw [hsum, eLpNorm_count_eq_ofReal_finset (by norm_num) (by norm_num) hsupp,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _) _)]
    simp
  rw [hl2_eq]
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp2
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hcard_pos.le _)] at this

private lemma atom_l1_sum_le {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (ha : IsDiscreteHardyAtomOn p q s Q a) :
    ∑ k ∈ Q.toFinset, |a k| ≤ (Q.card : ℝ) ^ (1 - 1 / p) := by
  have h1 : (∑ k ∈ Q.toFinset, |a k|) ≤ (Q.card : ℝ) ^ (1 - 1 / p) := by
    have hq := ha.admissible.2.2.1
    have hp := ha.admissible.1
    have hsupp : ∀ k ∉ Q.toFinset, a k = 0 := fun k hk => ha.eq_zero_of_notMem hk
    rcases eq_or_ne q ∞ with rfl | hqtop
    · have htop : ∀ k ∈ Q.toFinset, |a k| ≤ (Q.card : ℝ) ^ (-1 / p) := by
        have hq_norm : eLpNorm a ∞ Measure.count ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (-1 / p)) := by
          simpa [neg_div] using ha.2.2.1
        exact (eLpNorm_top_count_le_iff (Q := Q) hsupp (by positivity)).1 hq_norm
      calc ∑ k ∈ Q.toFinset, |a k|
          ≤ ∑ _k ∈ Q.toFinset, (Q.card : ℝ) ^ (-1 / p) := Finset.sum_le_sum htop
        _ = (Q.card : ℝ) * (Q.card : ℝ) ^ (-1 / p) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ = (Q.card : ℝ) ^ (1 - 1 / p) := by
            have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
            nth_rw 1 [← Real.rpow_one (Q.card : ℝ)]
            rw [← Real.rpow_add hc, sub_eq_add_neg, neg_div]
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
      have h1_le_q : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
      have heLq : (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal) ≤
          (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
        have h := ha.2.2.1
        rw [eLpNorm_count_eq_ofReal_finset (zero_lt_one.trans_le hq).ne' hqtop hsupp] at h
        have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _) _),
          ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at ht
      rcases eq_or_lt_of_le h1_le_q with hq1 | hq1
      · simpa [← hq1, one_div] using heLq
      · have hconj : q.toReal.HolderConjugate (q.toReal / (q.toReal - 1)) :=
          Real.holderConjugate_iff.2 ⟨hq1, by field_simp [(sub_pos.2 hq1).ne']; ring⟩
        have hsum_hold := Real.inner_le_Lp_mul_Lq Q.toFinset (fun k => |a k|) (fun _ => (1 : ℝ))
          hconj
        have hright : (∑ _k ∈ Q.toFinset, |(1 : ℝ)| ^ (q.toReal / (q.toReal - 1))) ^
            (1 / (q.toReal / (q.toReal - 1))) = (Q.card : ℝ) ^ (1 - 1 / q.toReal) := by
          simp only [abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one,
            DiscreteCube.card_eq_finset_card]
          congr 1
          rw [one_div, inv_div, sub_div, div_self hq_pos.ne', one_div]
        have hhold : ∑ k ∈ Q.toFinset, |a k| ≤
            (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal) *
              (Q.card : ℝ) ^ (1 - 1 / q.toReal) := by
          simpa [abs_abs, hright, DiscreteCube.card_eq_finset_card, sub_div,
            div_self hq_pos.ne'] using hsum_hold
        have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
        calc ∑ k ∈ Q.toFinset, |a k|
            ≤ (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal) *
                (Q.card : ℝ) ^ (1 - 1 / q.toReal) := hhold
          _ ≤ (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) * (Q.card : ℝ) ^ (1 - 1 / q.toReal) :=
              mul_le_mul_of_nonneg_right heLq (by positivity)
          _ = (Q.card : ℝ) ^ (1 - 1 / p) := by
              rw [← Real.rpow_add hc]; congr 1; simp only [one_div]; ring
  exact h1

/-! ### Dyadic shell summation and $T^* 1 = 0$ cancellation -/

private lemma card_centered_cube_le {N : ℕ} (k₀ : Fin N → ℤ) {R : ℕ} (hR : 1 ≤ R) :
    ((DiscreteCube.centered k₀ R).card : ℝ) ≤ (3 * (R : ℝ)) ^ N := by
  rw [DiscreteCube.card_eq_side_pow, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
  change ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ)
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast; linarith

private lemma sum_shell_rpow_le {N : ℕ} (_hN : 0 < N) (k₀ : Fin N → ℤ)
    {α : ℝ} (hα : α < -(N : ℝ)) {r₀ : ℕ} (hr₀ : 0 < r₀) (F : Finset (Fin N → ℤ)) :
    ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₀), (ellInfDist m k₀ : ℝ) ^ α ≤
      ((6 : ℝ) ^ N * (1 - (2 : ℝ) ^ ((N : ℝ) + α))⁻¹) * (r₀ : ℝ) ^ ((N : ℝ) + α) := by
  set base : ℝ := (2 : ℝ) ^ ((N : ℝ) + α)
  have hNα_neg : (N : ℝ) + α < 0 := by linarith
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos two_pos _
  have hbase_lt_one : base < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hNα_neg
  let F' := F.filter (fun m => r₀ ≤ ellInfDist m k₀)
  let M : ℕ := F'.sup (fun m => ellInfDist m k₀) + 1
  let J : ℕ := M + 1
  let shell : ℕ → Finset (Fin N → ℤ) := fun j =>
    (DiscreteCube.centered k₀ (2 ^ (j + 1) * r₀)).toFinset.filter
      (fun m => 2 ^ j * r₀ ≤ ellInfDist m k₀ ∧ ellInfDist m k₀ < 2 ^ (j + 1) * r₀)
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) shell := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := (Finset.mem_filter.1 hm₁).2
    have h2 := (Finset.mem_filter.1 hm₂).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 ^ (j₁ + 1) * r₀ ≤ 2 ^ j₂ * r₀ := Nat.mul_le_mul_right r₀ hp
      omega
    · have hp : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 ^ (j₂ + 1) * r₀ ≤ 2 ^ j₁ * r₀ := Nat.mul_le_mul_right r₀ hp
      omega
  have hcover : F' ⊆ (Finset.range J).biUnion shell := by
    intro m hm
    have hm_ge : r₀ ≤ ellInfDist m k₀ := (Finset.mem_filter.1 hm).2
    have hm_lt_M : ellInfDist m k₀ < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m => ellInfDist m k₀) hm)
    let j : ℕ := Nat.log 2 (ellInfDist m k₀ / r₀)
    have hq_pos : 0 < ellInfDist m k₀ / r₀ := Nat.div_pos hm_ge hr₀
    have hj_lo : 2 ^ j ≤ ellInfDist m k₀ / r₀ := Nat.pow_log_le_self 2 hq_pos.ne'
    have hj_hi : ellInfDist m k₀ / r₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hmul_lo : 2 ^ j * r₀ ≤ ellInfDist m k₀ := (Nat.le_div_iff_mul_le hr₀).1 hj_lo
    have hmul_hi : ellInfDist m k₀ < 2 ^ (j + 1) * r₀ := (Nat.div_lt_iff_lt_mul hr₀).1 hj_hi
    have hj_lt_J : j < J := by
      have hpow_le : j < 2 ^ j := Nat.lt_pow_self one_lt_two
      have h1 : 2 ^ j ≤ 2 ^ j * r₀ := Nat.le_mul_of_pos_right _ hr₀
      omega
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj_lt_J, ?_⟩
    rw [Finset.mem_filter, DiscreteCube.mem_toFinset, DiscreteCube.mem_centered_iff]
    exact ⟨hmul_hi.le, hmul_lo, hmul_hi⟩
  calc ∑ m ∈ F', (ellInfDist m k₀ : ℝ) ^ α
      ≤ ∑ m ∈ (Finset.range J).biUnion shell, (ellInfDist m k₀ : ℝ) ^ α :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range J, ∑ m ∈ shell j, (ellInfDist m k₀ : ℝ) ^ α :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ Finset.range J, ((6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α) * base ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hterm : ∀ m ∈ shell j, (ellInfDist m k₀ : ℝ) ^ α ≤ ((2 ^ j * r₀ : ℕ) : ℝ) ^ α :=
          fun m hm => by
            have hm_ge : (2 ^ j * r₀ : ℕ) ≤ ellInfDist m k₀ := (Finset.mem_filter.1 hm).2.1
            have hm_pos : (0 : ℝ) < ((2 ^ j * r₀ : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) j) hr₀
            exact Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_ge) (by linarith)
        calc ∑ m ∈ shell j, (ellInfDist m k₀ : ℝ) ^ α
            ≤ ∑ _m ∈ shell j, ((2 ^ j * r₀ : ℕ) : ℝ) ^ α := Finset.sum_le_sum hterm
          _ ≤ ((DiscreteCube.centered k₀ (2 ^ (j + 1) * r₀)).card : ℝ) *
                ((2 ^ j * r₀ : ℕ) : ℝ) ^ α := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Finset.card_filter_le _ _
          _ ≤ (3 * ((2 ^ (j + 1) * r₀ : ℕ) : ℝ)) ^ N * ((2 ^ j * r₀ : ℕ) : ℝ) ^ α := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact card_centered_cube_le k₀ (Nat.mul_pos (pow_pos (by norm_num) _) hr₀)
          _ = (6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α) * base ^ j := by
              have hr₀_pos : (0 : ℝ) < r₀ := Nat.cast_pos.2 hr₀
              have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
              push_cast
              rw [show (3 * (2 ^ (j + 1) * (r₀ : ℝ))) ^ N =
                  (6 : ℝ) ^ N * ((2 : ℝ) ^ j * r₀) ^ (N : ℝ) by
                rw [show 3 * (2 ^ (j + 1) * (r₀ : ℝ)) = 6 * ((2 : ℝ) ^ j * r₀) by
                    rw [pow_succ']; ring,
                  mul_pow, Real.rpow_natCast]]
              rw [Real.mul_rpow h2j_pos.le hr₀_pos.le, Real.mul_rpow h2j_pos.le hr₀_pos.le]
              have hbasej : base ^ j = (2 : ℝ) ^ ((j : ℝ) * ((N : ℝ) + α)) := by
                dsimp [base]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
              have hrpow_eq : ((2 : ℝ) ^ j) ^ (N : ℝ) * ((2 : ℝ) ^ j) ^ α =
                  (2 : ℝ) ^ ((j : ℝ) * ((N : ℝ) + α)) := by
                rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul two_pos.le,
                  ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
                congr 1; ring
              rw [hbasej, ← hrpow_eq]
              have hsplit_r : (r₀ : ℝ) ^ (N : ℝ) * (r₀ : ℝ) ^ α = (r₀ : ℝ) ^ ((N : ℝ) + α) :=
                (Real.rpow_add hr₀_pos _ _).symm
              calc (6 : ℝ) ^ N * (((2 : ℝ) ^ j) ^ (N : ℝ) * (r₀ : ℝ) ^ (N : ℝ)) *
                    (((2 : ℝ) ^ j) ^ α * (r₀ : ℝ) ^ α)
                  = (6 : ℝ) ^ N * ((r₀ : ℝ) ^ (N : ℝ) * (r₀ : ℝ) ^ α) *
                      (((2 : ℝ) ^ j) ^ (N : ℝ) * ((2 : ℝ) ^ j) ^ α) := by ring
                _ = (6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α) *
                      ((2 : ℝ) ^ j) ^ (N : ℝ) * ((2 : ℝ) ^ j) ^ α := by rw [hsplit_r]; ring
                _ = (6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α) *
                      (((2 : ℝ) ^ j) ^ (N : ℝ) * ((2 : ℝ) ^ j) ^ α) := by ring
    _ = ((6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α)) * ∑ j ∈ Finset.range J, base ^ j := by
        rw [Finset.mul_sum]
    _ ≤ ((6 : ℝ) ^ N * (r₀ : ℝ) ^ ((N : ℝ) + α)) * (1 - base)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((summable_geometric_of_lt_one hbase_pos.le hbase_lt_one).sum_le_tsum
          (Finset.range J) (fun _ _ => by positivity)).trans_eq
          (tsum_geometric_of_lt_one hbase_pos.le hbase_lt_one)
    _ = ((6 : ℝ) ^ N * (1 - base)⁻¹) * (r₀ : ℝ) ^ ((N : ℝ) + α) := by ring

private lemma summable_cz_dipole {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) (k₁ k₂ : Fin N → ℤ) :
    Summable fun m : Fin N → ℤ =>
      |(T (lp.single 2 k₁ (1 : ℝ) - lp.single 2 k₂ (1 : ℝ)) : (Fin N → ℤ) → ℝ) m| := by
  have hN : 0 < N := T.isCZ.kernel_valid.dim_pos
  have hγ : 0 < γ := T.isCZ.kernel_valid.gamma_pos
  let r₀ : ℕ := max 1 (2 * ellInfDist k₁ k₂ + 1)
  have hr₀ : 0 < r₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_geo : ℝ := (6 : ℝ) ^ N * (1 - (2 : ℝ) ^ ((N : ℝ) + -((N : ℝ) + γ)))⁻¹
  have hgeo := fun F : Finset (Fin N → ℤ) =>
    sum_shell_rpow_le hN k₂ (α := -((N : ℝ) + γ)) (by linarith) hr₀ F
  let S₀ := (DiscreteCube.centered k₂ r₀).toFinset
  let d : (Fin N → ℤ) → ℝ :=
    (T (lp.single 2 k₁ (1 : ℝ) - lp.single 2 k₂ (1 : ℝ)) : (Fin N → ℤ) → ℝ)
  let B : ℝ := (∑ m ∈ S₀, |d m|) +
    (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) * (C_geo * (r₀ : ℝ) ^ ((N : ℝ) - ((N : ℝ) + γ)))
  refine summable_of_sum_le (c := B) (fun _ => abs_nonneg _) fun F => ?_
  have hsplit : ∑ m ∈ F, |d m| ≤
      ∑ m ∈ F.filter (fun m => ellInfDist m k₂ < r₀), |d m| +
        ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂), |d m| := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun m => ellInfDist m k₂ < r₀)]
    simp only [not_lt]
    exact le_rfl
  have h1 : ∑ m ∈ F.filter (fun m => ellInfDist m k₂ < r₀), |d m| ≤ ∑ m ∈ S₀, |d m| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => abs_nonneg _)
    rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_centered_iff]
    exact (Finset.mem_filter.1 hm).2.le
  have h2 : ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂), |d m| ≤
      (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) * (C_geo * (r₀ : ℝ) ^ ((N : ℝ) - ((N : ℝ) + γ))) := by
    have hpt : ∀ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂),
        |d m| ≤ (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) *
          (ellInfDist m k₂ : ℝ) ^ (-((N : ℝ) + γ)) := fun m hm => by
      have hm_ge : r₀ ≤ ellInfDist m k₂ := (Finset.mem_filter.1 hm).2
      have hm_dist_pos : 0 < ellInfDist m k₂ := lt_of_lt_of_le hr₀ hm_ge
      have hm_2d : 2 * ellInfDist k₁ k₂ ≤ ellInfDist m k₂ := by
        have := le_max_right 1 (2 * ellInfDist k₁ k₂ + 1)
        omega
      have hmk₂ : m ≠ k₂ := fun h => by subst h; simp at hm_dist_pos
      have hmk₁ : m ≠ k₁ := fun h => by
        subst h
        have htr := ellInfDist_triangle m k₂ m
        rw [ellInfDist_self, ellInfDist_comm k₂ m] at htr
        have := le_max_right 1 (2 * ellInfDist m k₂ + 1)
        omega
      have hd_eq : d m = K m k₁ - K m k₂ := by
        dsimp [d]
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, T.isCZ.kernel_repr m k₁ hmk₁,
          T.isCZ.kernel_repr m k₂ hmk₂]
      rw [hd_eq]
      calc |K m k₁ - K m k₂|
          ≤ C_K * ((ellInfDist k₁ k₂ : ℝ) ^ γ) / ((ellInfDist m k₂ : ℝ) ^ ((N : ℝ) + γ)) :=
            T.isCZ.kernel_valid.smooth_bound m k₁ k₂ hm_dist_pos hm_2d
        _ = (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) * (ellInfDist m k₂ : ℝ) ^ (-((N : ℝ) + γ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _), mul_assoc]
    calc ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂), |d m|
        ≤ ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂),
            (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) * (ellInfDist m k₂ : ℝ) ^ (-((N : ℝ) + γ)) :=
          Finset.sum_le_sum hpt
      _ = (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) *
            ∑ m ∈ F.filter (fun m => r₀ ≤ ellInfDist m k₂),
              (ellInfDist m k₂ : ℝ) ^ (-((N : ℝ) + γ)) := by rw [Finset.mul_sum]
      _ ≤ (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) *
            (C_geo * (r₀ : ℝ) ^ ((N : ℝ) + -((N : ℝ) + γ))) :=
          mul_le_mul_of_nonneg_left (hgeo F)
            (mul_nonneg T.isCZ.kernel_valid.C_nonneg (by positivity))
      _ = (C_K * (ellInfDist k₁ k₂ : ℝ) ^ γ) * (C_geo * (r₀ : ℝ) ^ ((N : ℝ) - ((N : ℝ) + γ))) := by
          ring_nf
  exact hsplit.trans (add_le_add h1 h2)

private lemma cz_atom_summable_and_tsum_zero {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    {γ C_K : ℝ} (T : DiscreteCZOperator N K γ C_K) {p : ℝ} {q : ℝ≥0∞} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (ha : IsDiscreteHardyAtomOn p q 0 Q a) (ha2 : Memℓp a 2) :
    Summable (fun m => |(T ⟨a, ha2⟩ : (Fin N → ℤ) → ℝ) m|) ∧
      ∑' m : Fin N → ℤ, (T ⟨a, ha2⟩ : (Fin N → ℤ) → ℝ) m = 0 := by
  obtain ⟨k_base, _⟩ := Q.nonempty
  have hsum0 : ∑ k ∈ Q.toFinset, a k = 0 := by
    simpa [discretePolyEval_one] using ha.moment_eq_zero (by simp : (1 : MvPolynomial (Fin N) ℝ) ∈
      polyDegreeLE N 0)
  have hsupp : ∀ k ∉ Q.toFinset, a k = 0 := fun k hk => ha.eq_zero_of_notMem hk
  have hlp_eq : (⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2) =
      ∑ k ∈ Q.toFinset, a k • (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) := by
    rw [lp_of_finite_support_eq_sum hsupp ha2]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
  have hT_eq : (T ⟨a, ha2⟩ : (Fin N → ℤ) → ℝ) =
      fun m => ∑ k ∈ Q.toFinset, a k *
        (T (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) : (Fin N → ℤ) → ℝ) m := by
    ext m
    rw [hlp_eq, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hsumm_term : ∀ k ∈ Q.toFinset, Summable fun m =>
      |a k * (T (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) : (Fin N → ℤ) → ℝ) m| := by
    intro k _
    simp_rw [abs_mul]
    exact (summable_cz_dipole T k k_base).mul_left |a k|
  have hsumm_abs : Summable fun m => |(T ⟨a, ha2⟩ : (Fin N → ℤ) → ℝ) m| := by
    rw [hT_eq]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun m => Finset.abs_sum_le_sum_abs _ _) ?_
    exact summable_sum hsumm_term
  refine ⟨hsumm_abs, ?_⟩
  rw [hT_eq]
  have hsumm_noabs : ∀ k ∈ Q.toFinset, Summable fun m =>
      a k * (T (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) : (Fin N → ℤ) → ℝ) m :=
    fun k hk => (hsumm_term k hk).of_abs
  have htsum_swap : (∑' m : Fin N → ℤ, ∑ k ∈ Q.toFinset, a k *
      (T (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) : (Fin N → ℤ) → ℝ) m) =
      ∑ k ∈ Q.toFinset, ∑' m : Fin N → ℤ, a k *
        (T (lp.single 2 k (1 : ℝ) - lp.single 2 k_base (1 : ℝ)) : (Fin N → ℤ) → ℝ) m :=
    Summable.tsum_finsetSum hsumm_noabs
  rw [htsum_swap]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [tsum_mul_left, T.isCZ.cancel_zero k k_base, mul_zero]

/-! ### Atom-to-molecule continuity and $H^p(\mathbb{Z}^N)$ boundedness -/

private lemma admissible_two_zero_of_gt {N : ℕ} (hN : 0 < N) {γ p : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) :
    IsAdmissibleAtomParams N p (ENNReal.ofReal 2) 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hden_pos : 0 < (N : ℝ) + γ := by linarith
  have hp_pos : 0 < p := lt_trans (div_pos hN_pos hden_pos) hp_gt
  refine ⟨hp_pos, hp1, by norm_num, ?_, ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (lt_of_le_of_lt hp1 (by norm_num))
  · have h_lt : (N : ℝ) * (1 / p - 1) < 1 := by
      have hN1_le : (N : ℝ) / ((N : ℝ) + 1) ≤ (N : ℝ) / ((N : ℝ) + γ) :=
        div_le_div_of_nonneg_left hN_pos.le hden_pos (by linarith)
      have hp_gt1 : (N : ℝ) / ((N : ℝ) + 1) < p := lt_of_le_of_lt hN1_le hp_gt
      have h_inv : 1 / p < ((N : ℝ) + 1) / (N : ℝ) := by
        rw [one_div_lt hp_pos (div_pos (by linarith) hN_pos), one_div_div]
        exact hp_gt1
      calc (N : ℝ) * (1 / p - 1) < (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - 1) := by gcongr
        _ = 1 := by field_simp [hN_pos.ne']; ring
    rw [criticalMomentOrder_eq_zero_of_lt_one h_lt]

private lemma eval_eq_zero_of_polyDegreeLE_zero {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ polyDegreeLE N 0) (k : Fin N → ℤ) :
    discretePolyEval P k = MvPolynomial.eval 0 P := by
  rw [mem_polyDegreeLE_iff, Nat.le_zero] at hP
  rw [discretePolyEval_apply, MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_sum : d.sum (fun _ n => n) = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.le_totalDegree hd).trans_eq hP)
  have hd0 : d = 0 := by
    ext i
    by_contra hi
    have hi_pos : 0 < d i := Nat.pos_of_ne_zero hi
    have hle : d i ≤ d.sum (fun _ n => n) := by
      change d i ≤ ∑ j ∈ d.support, d j
      exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
    omega
  subst hd0
  simp

private lemma lp_norm_sq_eq_tsum {N : ℕ} (u : lp (fun _ : Fin N → ℤ => ℝ) 2) :
    (Summable fun m => |u m| ^ (2 : ℝ)) ∧
      ∑' m : Fin N → ℤ, |u m| ^ (2 : ℝ) = ‖u‖ ^ 2 := by
  have hsum : Summable fun m => |u m| ^ (2 : ℝ) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using (lp.memℓp u).summable (by norm_num)
  refine ⟨hsum, ?_⟩
  have hnorm : ‖u‖ = (∑' m : Fin N → ℤ, |u m| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  rw [hnorm, ← Real.rpow_natCast ((∑' m : Fin N → ℤ, |u m| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (tsum_nonneg fun _ => by positivity)]
  norm_num

private lemma exists_cz_atom_molecule_bound {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    {γ C_K : ℝ} (T : DiscreteCZOperator N K γ C_K) {p : ℝ}
    (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) :
    ∃ (b M : ℝ), 1 / p - 1 / 2 + (0 : ℝ) / N < b ∧ 0 < M ∧
      ∀ {q : ℝ≥0∞} {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ},
        ENNReal.ofReal 2 ≤ q → (ha : IsDiscreteHardyAtomOn p q 0 Q a) →
          IsDiscreteHardyMoleculeAt p 2 0 b (2 * (Q.side : ℝ))
            (Q.corner + fun _ => ((Q.side / 2 : ℕ) : ℤ))
            (M⁻¹ • (T ⟨a, ha.memℓp_two⟩ : (Fin N → ℤ) → ℝ)) := by
  have hN : 0 < N := T.isCZ.kernel_valid.dim_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hγ_pos : 0 < γ := T.isCZ.kernel_valid.gamma_pos
  have hγ1 : γ ≤ 1 := T.isCZ.kernel_valid.gamma_le_one
  have hCK0 : 0 ≤ C_K := T.isCZ.kernel_valid.C_nonneg
  have hadm2 : IsAdmissibleAtomParams N p (ENNReal.ofReal 2) 0 :=
    admissible_two_zero_of_gt hN hγ_pos.le hγ1 hp_gt hp1
  have hp_pos : 0 < p := hadm2.1
  have hb_gap : 1 / p - 1 / 2 < 1 / 2 + γ / (N : ℝ) := by
    have h1 : 1 / p < ((N : ℝ) + γ) / (N : ℝ) := by
      rw [one_div_lt hp_pos (div_pos (by linarith) hN_pos), one_div_div]
      exact hp_gt
    have h2 : ((N : ℝ) + γ) / (N : ℝ) = 1 + γ / (N : ℝ) := by field_simp [hN_pos.ne']
    linarith
  let b : ℝ := ((1 / p - 1 / 2) + (1 / 2 + γ / (N : ℝ))) / 2
  have hb_lo : 1 / p - 1 / 2 + (0 : ℝ) / N < b := by
    dsimp [b]; rw [zero_div, add_zero]; linarith
  have hb_hi : b < 1 / 2 + γ / (N : ℝ) := by dsimp [b]; linarith
  have hb_pos : 0 < b := by
    have h1 : (1 / 2 : ℝ) ≤ 1 / p - 1 / 2 := by
      have : 1 ≤ 1 / p := one_le_one_div hp_pos hp1
      linarith
    have h2 : (0 : ℝ) ≤ γ / (N : ℝ) := by positivity
    dsimp [b]; linarith
  let α : ℝ := 2 * (N : ℝ) * b - 2 * ((N : ℝ) + γ)
  have hα_lt : α < -(N : ℝ) := by
    dsimp [α]
    have hmul : 2 * (N : ℝ) * b < 2 * (N : ℝ) * (1 / 2 + γ / (N : ℝ)) := by gcongr
    have hsimp : 2 * (N : ℝ) * (1 / 2 + γ / (N : ℝ)) = (N : ℝ) + 2 * γ := by
      field_simp [hN_pos.ne']
    linarith
  let C_geo : ℝ := (6 : ℝ) ^ N * (1 - (2 : ℝ) ^ ((N : ℝ) + α))⁻¹
  have hC_geo_pos : 0 < C_geo := by
    have hbase_lt : (2 : ℝ) ^ ((N : ℝ) + α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact mul_pos (by positivity) (inv_pos.2 (sub_pos.2 hbase_lt))
  let C_in : ℝ := (2 : ℝ) ^ (2 * (N : ℝ) * b) * ‖T.toCLM‖ ^ 2 *
    (2 : ℝ) ^ (-(N : ℝ) * (1 - 2 / p))
  let C_out : ℝ := C_K ^ 2 * C_geo *
    (2 : ℝ) ^ (2 * (N : ℝ) * b - 2 * γ - 2 * (N : ℝ) * (1 - 1 / p))
  let C_sq : ℝ := max 1 (C_in + C_out)
  have hC_sq_pos : 0 < C_sq := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℝ := Real.sqrt C_sq
  have hM_pos : 0 < M := Real.sqrt_pos.2 hC_sq_pos
  have hM_sq : M ^ 2 = C_sq := Real.sq_sqrt hC_sq_pos.le
  refine ⟨b, M, hb_lo, hM_pos, fun {q Q a} hq2 ha => ?_⟩
  let k₀ : Fin N → ℤ := Q.corner + fun _ => ((Q.side / 2 : ℕ) : ℤ)
  let R : ℝ := 2 * (Q.side : ℝ)
  have hside_pos : 0 < Q.side := Q.side_pos
  have hside1 : 1 ≤ Q.side := hside_pos
  have hR_ge_two : 2 ≤ R := by
    dsimp [R]
    have : (1 : ℝ) ≤ Q.side := by exact_mod_cast hside1
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have ha2 : Memℓp a 2 := IsDiscreteHardyAtomOn.memℓp_two ha
  let Ta : (Fin N → ℤ) → ℝ := (T ⟨a, ha2⟩ : (Fin N → ℤ) → ℝ)
  let u : (Fin N → ℤ) → ℝ := M⁻¹ • Ta
  have hweighted_fin : ∀ F : Finset (Fin N → ℤ),
      ∑ m ∈ F, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) ≤
        C_sq * R ^ ((N : ℝ) * (1 - 2 / p)) := by
    intro F
    let Fin_in := F.filter (fun m => ellInfDist m k₀ < 2 * Q.side)
    let F_out := F.filter (fun m => 2 * Q.side ≤ ellInfDist m k₀)
    have hsplit : ∑ m ∈ F, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) =
        ∑ m ∈ Fin_in, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) +
        ∑ m ∈ F_out, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun m => ellInfDist m k₀ < 2 * Q.side)]
      simp only [not_lt]
      rfl
    have hin : ∑ m ∈ Fin_in, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) ≤
        C_in * R ^ ((N : ℝ) * (1 - 2 / p)) := by
      have hterm : ∀ m ∈ Fin_in,
          ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) ≤
            (2 : ℝ) ^ (2 * (N : ℝ) * b) * |Ta m| ^ (2 : ℝ) := fun m hm => by
        have hm_lt : (ellInfDist m k₀ : ℝ) < R := by
          dsimp [R]; exact_mod_cast (Finset.mem_filter.1 hm).2
        have hw1 : 1 + (ellInfDist m k₀ : ℝ) / R ≤ 2 := by
          have : (ellInfDist m k₀ : ℝ) / R ≤ 1 := (div_le_one hR_pos).2 hm_lt.le
          linarith
        have hw_rpow : (1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) ≤
            (2 : ℝ) ^ ((N : ℝ) * b) :=
          Real.rpow_le_rpow (by positivity) hw1 (mul_nonneg hN_pos.le hb_pos.le)
        rw [Real.rpow_two, Real.rpow_two, mul_pow]
        calc ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b)) ^ 2 * |Ta m| ^ 2
            ≤ ((2 : ℝ) ^ ((N : ℝ) * b)) ^ 2 * |Ta m| ^ 2 := by
              gcongr
          _ = (2 : ℝ) ^ (2 * (N : ℝ) * b) * |Ta m| ^ 2 := by
              congr 1
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) * b)) 2,
                ← Real.rpow_mul two_pos.le]
              congr 1; ring
      obtain ⟨hsumm_Ta2, htsum_Ta2⟩ := lp_norm_sq_eq_tsum (T ⟨a, ha2⟩)
      have hfin_Ta2 : ∑ m ∈ Fin_in, |Ta m| ^ (2 : ℝ) ≤ ‖T ⟨a, ha2⟩‖ ^ 2 :=
        (hsumm_Ta2.sum_le_tsum Fin_in (fun _ _ => by positivity)).trans_eq htsum_Ta2
      have hTnorm : ‖T ⟨a, ha2⟩‖ ≤ ‖T.toCLM‖ * ‖(⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)‖ :=
        T.toCLM.le_opNorm _
      have hal2 : ‖(⟨a, ha2⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)‖ ≤
          (Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p) := atom_l2_norm_le ha hq2 ha2
      have hsq_bound : ‖T ⟨a, ha2⟩‖ ^ 2 ≤ ‖T.toCLM‖ ^ 2 * (Q.card : ℝ) ^ (1 - 2 / p) := by
        have hc_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
        calc ‖T ⟨a, ha2⟩‖ ^ 2
            ≤ (‖T.toCLM‖ * (Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) ^ 2 := by
              gcongr
              exact hTnorm.trans (mul_le_mul_of_nonneg_left hal2 (norm_nonneg _))
          _ = ‖T.toCLM‖ ^ 2 * ((Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) ^ 2 := by ring
          _ = ‖T.toCLM‖ ^ 2 * (Q.card : ℝ) ^ (1 - 2 / p) := by
              congr 1
              rw [← Real.rpow_natCast ((Q.card : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) 2,
                ← Real.rpow_mul hc_pos.le]
              congr 1; ring
      have hcard_R : (Q.card : ℝ) ^ (1 - 2 / p) =
          (2 : ℝ) ^ (-(N : ℝ) * (1 - 2 / p)) * R ^ ((N : ℝ) * (1 - 2 / p)) := by
        have hside_r : (0 : ℝ) < Q.side := Nat.cast_pos.2 hside_pos
        rw [DiscreteCube.card_eq_side_pow, Nat.cast_pow, ← Real.rpow_natCast (Q.side : ℝ) N,
          ← Real.rpow_mul hside_r.le]
        have hR_eq : (Q.side : ℝ) = R / 2 := by dsimp [R]; ring
        rw [hR_eq, div_eq_mul_inv, Real.mul_rpow hR_pos.le (by positivity),
          Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
        ring_nf
      calc ∑ m ∈ Fin_in, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ)
          ≤ ∑ m ∈ Fin_in, (2 : ℝ) ^ (2 * (N : ℝ) * b) * |Ta m| ^ (2 : ℝ) := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ (2 * (N : ℝ) * b) * ∑ m ∈ Fin_in, |Ta m| ^ (2 : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (2 * (N : ℝ) * b) * (‖T.toCLM‖ ^ 2 * (Q.card : ℝ) ^ (1 - 2 / p)) := by
            gcongr; exact hfin_Ta2.trans hsq_bound
        _ = C_in * R ^ ((N : ℝ) * (1 - 2 / p)) := by
            rw [hcard_R]; dsimp [C_in]; ring
    have hout : ∑ m ∈ F_out, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) ≤
        C_out * R ^ ((N : ℝ) * (1 - 2 / p)) := by
      have hsum0 : ∑ k ∈ Q.toFinset, a k = 0 := by
        simpa [discretePolyEval_one] using
          ha.moment_eq_zero (by simp : (1 : MvPolynomial (Fin N) ℝ) ∈ polyDegreeLE N 0)
      have hsupp : ∀ k ∉ Q.toFinset, a k = 0 := fun k hk => ha.eq_zero_of_notMem hk
      have hal1 : ∑ k ∈ Q.toFinset, |a k| ≤ (Q.card : ℝ) ^ (1 - 1 / p) := atom_l1_sum_le ha
      have hpt : ∀ m ∈ F_out,
          ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) ≤
            (2 / R) ^ (2 * (N : ℝ) * b) *
              (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
              (ellInfDist m k₀ : ℝ) ^ α := fun m hm => by
        have hm_ge : 2 * Q.side ≤ ellInfDist m k₀ := (Finset.mem_filter.1 hm).2
        have hm_not : m ∉ Q.toFinset := fun hmQ => by
          have hdist : ellInfDist m k₀ ≤ Q.side := cube_center_dist_le Q hmQ
          omega
        have hm_pos : 0 < ellInfDist m k₀ := by omega
        have hm_r_ge : R ≤ (ellInfDist m k₀ : ℝ) := by dsimp [R]; exact_mod_cast hm_ge
        have hTa_eq : Ta m = ∑ k ∈ Q.toFinset, a k * (K m k - K m k₀) := by
          dsimp [Ta]
          rw [cz_apply_atom_eq_sum T hsupp ha2 hm_not]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
        have hTa_abs : |Ta m| ≤ C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p) *
            (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ)) := by
          rw [hTa_eq]
          have hterm_k : ∀ k ∈ Q.toFinset, |a k * (K m k - K m k₀)| ≤
              |a k| * (C_K * (Q.side : ℝ) ^ γ * (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) := by
            intro k hkQ
            have hkk₀ : ellInfDist k k₀ ≤ Q.side := cube_center_dist_le Q hkQ
            have h2k : 2 * ellInfDist k k₀ ≤ ellInfDist m k₀ := by omega
            have hs := T.isCZ.kernel_valid.smooth_bound m k k₀ hm_pos h2k
            have hpow_k : (ellInfDist k k₀ : ℝ) ^ γ ≤ (Q.side : ℝ) ^ γ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkk₀) hγ_pos.le
            rw [abs_mul]
            rw [div_eq_mul_inv] at hs
            rw [Real.rpow_neg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left (hs.trans ?_) (abs_nonneg _)
            gcongr
          calc |∑ k ∈ Q.toFinset, a k * (K m k - K m k₀)|
              ≤ ∑ k ∈ Q.toFinset, |a k * (K m k - K m k₀)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Q.toFinset, |a k| * (C_K * (Q.side : ℝ) ^ γ *
                  (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) := Finset.sum_le_sum hterm_k
            _ = (∑ k ∈ Q.toFinset, |a k|) * (C_K * (Q.side : ℝ) ^ γ *
                  (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) := by rw [Finset.sum_mul]
            _ ≤ (Q.card : ℝ) ^ (1 - 1 / p) * (C_K * (Q.side : ℝ) ^ γ *
                  (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) := by
                gcongr
            _ = C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p) *
                  (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ)) := by ring
        have hw : (1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) ≤
            ((2 / R) * (ellInfDist m k₀ : ℝ)) ^ ((N : ℝ) * b) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (mul_nonneg hN_pos.le hb_pos.le)
          have h1_le : 1 ≤ (ellInfDist m k₀ : ℝ) / R := (one_le_div hR_pos).2 hm_r_ge
          calc 1 + (ellInfDist m k₀ : ℝ) / R ≤ (ellInfDist m k₀ : ℝ) / R +
                (ellInfDist m k₀ : ℝ) / R := by linarith
            _ = (2 / R) * (ellInfDist m k₀ : ℝ) := by ring
        have hd_pos : (0 : ℝ) < ellInfDist m k₀ := Nat.cast_pos.2 hm_pos
        rw [Real.rpow_two]
        calc ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ 2
            ≤ (((2 / R) * (ellInfDist m k₀ : ℝ)) ^ ((N : ℝ) * b) *
                (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p) *
                  (ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ)))) ^ 2 := by
              gcongr
          _ = (((2 / R) * (ellInfDist m k₀ : ℝ)) ^ ((N : ℝ) * b)) ^ 2 *
                (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
                ((ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) ^ 2 := by ring
          _ = (2 / R) ^ (2 * (N : ℝ) * b) *
                (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
                (ellInfDist m k₀ : ℝ) ^ α := by
              rw [Real.mul_rpow (by positivity) hd_pos.le, mul_pow]
              have h1 : (((2 / R) ^ ((N : ℝ) * b))) ^ 2 = (2 / R) ^ (2 * (N : ℝ) * b) := by
                rw [← Real.rpow_natCast ((2 / R) ^ ((N : ℝ) * b)) 2,
                  ← Real.rpow_mul (by positivity)]
                congr 1; ring
              have h2 : (((ellInfDist m k₀ : ℝ) ^ ((N : ℝ) * b))) ^ 2 *
                  (((ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ)))) ^ 2 =
                  (ellInfDist m k₀ : ℝ) ^ α := by
                rw [← Real.rpow_natCast ((ellInfDist m k₀ : ℝ) ^ ((N : ℝ) * b)) 2,
                  ← Real.rpow_mul hd_pos.le,
                  ← Real.rpow_natCast ((ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) 2,
                  ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
                congr 1; dsimp [α]; ring
              rw [h1]
              calc (2 / R) ^ (2 * (N : ℝ) * b) * (((ellInfDist m k₀ : ℝ) ^ ((N : ℝ) * b)) ^ 2) *
                    (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
                    ((ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) ^ 2
                  = (2 / R) ^ (2 * (N : ℝ) * b) *
                      (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
                      ((((ellInfDist m k₀ : ℝ) ^ ((N : ℝ) * b)) ^ 2) *
                        (((ellInfDist m k₀ : ℝ) ^ (-((N : ℝ) + γ))) ^ 2)) := by ring
                _ = (2 / R) ^ (2 * (N : ℝ) * b) *
                      (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
                      (ellInfDist m k₀ : ℝ) ^ α := by rw [h2]
      have hsum_shell := sum_shell_rpow_le hN k₀ hα_lt (r₀ := 2 * Q.side) (by omega) F
      have hgeo_out : ∑ m ∈ F_out, (ellInfDist m k₀ : ℝ) ^ α ≤
          C_geo * R ^ ((N : ℝ) + α) := by
        simpa [F_out, R, C_geo] using hsum_shell
      have hfactor_eq : (2 / R) ^ (2 * (N : ℝ) * b) *
          (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
          (C_geo * R ^ ((N : ℝ) + α)) = C_out * R ^ ((N : ℝ) * (1 - 2 / p)) := by
        have hside_r : (0 : ℝ) < Q.side := Nat.cast_pos.2 hside_pos
        have hR_eq : (Q.side : ℝ) = R / 2 := by dsimp [R]; ring
        have hcard_pow : (Q.card : ℝ) ^ (1 - 1 / p) = (Q.side : ℝ) ^ ((N : ℝ) * (1 - 1 / p)) := by
          rw [DiscreteCube.card_eq_side_pow, Nat.cast_pow, ← Real.rpow_natCast (Q.side : ℝ) N,
            ← Real.rpow_mul hside_r.le]
        rw [hcard_pow, mul_pow, mul_pow, hR_eq]
        have hdiv : ∀ e : ℝ, (R / 2) ^ e = R ^ e * (2 : ℝ) ^ (-e) := fun e => by
          rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by positivity),
            Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
        rw [div_eq_mul_inv, Real.mul_rpow two_pos.le (by positivity), Real.inv_rpow hR_pos.le,
          ← Real.rpow_neg hR_pos.le]
        rw [← Real.rpow_natCast ((R / 2) ^ γ) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((R / 2) ^ ((N : ℝ) * (1 - 1 / p))) 2,
          ← Real.rpow_mul (by positivity)]
        push_cast
        rw [hdiv (γ * 2), hdiv ((N : ℝ) * (1 - 1 / p) * 2)]
        have hR_combine : R ^ (-(2 * (N : ℝ) * b)) * R ^ (γ * 2) *
            R ^ ((N : ℝ) * (1 - 1 / p) * 2) * R ^ ((N : ℝ) + α) =
            R ^ ((N : ℝ) * (1 - 2 / p)) := by
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          congr 1; dsimp [α]; ring
        have h2_combine : (2 : ℝ) ^ (2 * (N : ℝ) * b) * (2 : ℝ) ^ (-(γ * 2)) *
            (2 : ℝ) ^ (-((N : ℝ) * (1 - 1 / p) * 2)) =
            (2 : ℝ) ^ (2 * (N : ℝ) * b - 2 * γ - 2 * (N : ℝ) * (1 - 1 / p)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; ring
        calc (2 ^ (2 * (N : ℝ) * b) * R ^ (-(2 * (N : ℝ) * b))) *
              (C_K ^ 2 * (R ^ (γ * 2) * (2 : ℝ) ^ (-(γ * 2))) *
                (R ^ ((N : ℝ) * (1 - 1 / p) * 2) * (2 : ℝ) ^ (-((N : ℝ) * (1 - 1 / p) * 2)))) *
              (C_geo * R ^ ((N : ℝ) + α))
            = (C_K ^ 2 * C_geo * ((2 : ℝ) ^ (2 * (N : ℝ) * b) * (2 : ℝ) ^ (-(γ * 2)) *
                (2 : ℝ) ^ (-((N : ℝ) * (1 - 1 / p) * 2)))) *
              (R ^ (-(2 * (N : ℝ) * b)) * R ^ (γ * 2) *
                R ^ ((N : ℝ) * (1 - 1 / p) * 2) * R ^ ((N : ℝ) + α)) := by ring
          _ = C_out * R ^ ((N : ℝ) * (1 - 2 / p)) := by
              rw [h2_combine, hR_combine]
      calc ∑ m ∈ F_out, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ)
          ≤ ∑ m ∈ F_out, (2 / R) ^ (2 * (N : ℝ) * b) *
              (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
              (ellInfDist m k₀ : ℝ) ^ α := Finset.sum_le_sum hpt
        _ = (2 / R) ^ (2 * (N : ℝ) * b) *
              (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
              ∑ m ∈ F_out, (ellInfDist m k₀ : ℝ) ^ α := by rw [← Finset.mul_sum]
        _ ≤ (2 / R) ^ (2 * (N : ℝ) * b) *
              (C_K * (Q.side : ℝ) ^ γ * (Q.card : ℝ) ^ (1 - 1 / p)) ^ 2 *
              (C_geo * R ^ ((N : ℝ) + α)) := by gcongr
        _ = C_out * R ^ ((N : ℝ) * (1 - 2 / p)) := hfactor_eq
    calc ∑ m ∈ F, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ)
        = ∑ m ∈ Fin_in, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) +
            ∑ m ∈ F_out,
              ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) := hsplit
      _ ≤ C_in * R ^ ((N : ℝ) * (1 - 2 / p)) + C_out * R ^ ((N : ℝ) * (1 - 2 / p)) :=
          add_le_add hin hout
      _ = (C_in + C_out) * R ^ ((N : ℝ) * (1 - 2 / p)) := by ring
      _ ≤ C_sq * R ^ ((N : ℝ) * (1 - 2 / p)) := by gcongr; exact le_max_right _ _
  have hu_weighted_fin : ∀ F : Finset (Fin N → ℤ),
      ∑ m ∈ F, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |u m|) ^ (2 : ℝ) ≤
        R ^ ((N : ℝ) * (1 - 2 / p)) := by
    intro F
    have hterm : ∀ m, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |u m|) ^ (2 : ℝ) =
        C_sq⁻¹ * ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ) := by
      intro m
      have hu_m : u m = M⁻¹ * Ta m := rfl
      rw [hu_m, abs_mul, abs_of_pos (inv_pos.2 hM_pos),
        Real.rpow_two, Real.rpow_two, mul_pow, mul_pow, inv_pow, hM_sq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc C_sq⁻¹ * ∑ m ∈ F, ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |Ta m|) ^ (2 : ℝ)
        ≤ C_sq⁻¹ * (C_sq * R ^ ((N : ℝ) * (1 - 2 / p))) := by
          gcongr; exact hweighted_fin F
      _ = R ^ ((N : ℝ) * (1 - 2 / p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC_sq_pos.ne', one_mul]
  have hu_weighted_summ : Summable fun m : Fin N → ℤ =>
      ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |u m|) ^ (2 : ℝ) :=
    summable_of_sum_le (c := R ^ ((N : ℝ) * (1 - 2 / p))) (fun _ => by positivity) hu_weighted_fin
  have hu_weighted_tsum : ∑' m : Fin N → ℤ,
      ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |u m|) ^ (2 : ℝ) ≤
        R ^ ((N : ℝ) * (1 - 2 / p)) :=
    hu_weighted_summ.tsum_le_of_sum_le hu_weighted_fin
  have hu_l2_le : ∀ m : Fin N → ℤ, |u m| ^ (2 : ℝ) ≤
      ((1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |u m|) ^ (2 : ℝ) := by
    intro m
    have hw1 : 1 ≤ (1 + (ellInfDist m k₀ : ℝ) / R) ^ ((N : ℝ) * b) :=
      Real.one_le_rpow (by linarith [div_nonneg (Nat.cast_nonneg (ellInfDist m k₀)) hR_pos.le])
        (mul_nonneg hN_pos.le hb_pos.le)
    gcongr
    exact le_mul_of_one_le_left (abs_nonneg _) hw1
  have hu_l2_summ : Summable fun m : Fin N → ℤ => |u m| ^ (2 : ℝ) :=
    hu_weighted_summ.of_nonneg_of_le (fun _ => by positivity) hu_l2_le
  have hu_l2_tsum : ∑' m : Fin N → ℤ, |u m| ^ (2 : ℝ) ≤ R ^ ((N : ℝ) * (1 - 2 / p)) :=
    (hu_l2_summ.tsum_le_tsum hu_l2_le hu_weighted_summ).trans hu_weighted_tsum
  obtain ⟨hTa_l1, hTa_tsum0⟩ := cz_atom_summable_and_tsum_zero T ha ha2
  have hu_mom : ∀ P ∈ polyDegreeLE N 0,
      (Summable fun m => |u m * discretePolyEval P m|) ∧
        ∑' m : Fin N → ℤ, u m * discretePolyEval P m = 0 := by
    intro P hP
    have hconst : ∀ m, discretePolyEval P m = MvPolynomial.eval 0 P :=
      fun m => eval_eq_zero_of_polyDegreeLE_zero hP m
    simp_rw [hconst, u, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · have h_eq : (fun m => |M⁻¹ * Ta m * MvPolynomial.eval 0 P|) =
          fun m => (M⁻¹ * |MvPolynomial.eval 0 P|) * |Ta m| := by
        ext m
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hM_pos)]
        ring
      rw [h_eq]
      exact hTa_l1.mul_left _
    · simp_rw [mul_comm (M⁻¹ * Ta _) _, ← mul_assoc]
      rw [tsum_mul_left, hTa_tsum0, mul_zero]
  exact ⟨hN, hadm2, by norm_num, hR1, by simpa using hb_lo, hu_l2_summ, hu_l2_tsum,
    hu_weighted_summ, hu_weighted_tsum, hu_mom⟩

private lemma discreteAtomicHardy_eNorm_eq_ofReal_pNorm {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {hadm : IsAdmissibleAtomParams N p q s} (u : DiscreteAtomicHardy N p q s hadm) :
    eDiscreteHardyPNorm p q s u.toFun = ENNReal.ofReal u.pNorm := by
  have h1 : edist u 0 = ENNReal.ofReal (dist u 0) := edist_dist u 0
  have h2 : dist u 0 = u.pNorm := by rw [DiscreteAtomicHardy.dist_eq_pNorm_sub, sub_zero]
  have h3 : edist u 0 = eDiscreteHardyPNorm p q s u.toFun := by
    change eDiscreteHardyPNorm p q s (u - 0).toFun = _
    rw [sub_zero]
  rw [← h3, h1, h2]

/-- Every discrete `(p, q, 0)`-atom (`2 ≤ q`, `N / (N + γ) < p ≤ 1`) is mapped by a discrete
Calderón–Zygmund operator `T` into `MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0` with a
uniform `eDiscreteHardyPNorm` bound. -/
theorem discreteCZOperator_memDiscreteAtomicHardy_of_atom
    {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) {p : ℝ}
    (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℝ≥0∞} {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ},
      ENNReal.ofReal 2 ≤ q → (ha : IsDiscreteHardyAtomOn p q 0 Q a) →
        MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0
          (T ⟨a, ha.memℓp_two⟩ : (Fin N → ℤ) → ℝ) ∧
        eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
          (T ⟨a, ha.memℓp_two⟩ : (Fin N → ℤ) → ℝ) ≤ ENNReal.ofReal C := by
  have hN : 0 < N := T.isCZ.kernel_valid.dim_pos
  have hadm2 : IsAdmissibleAtomParams N p (ENNReal.ofReal 2) 0 :=
    admissible_two_zero_of_gt hN T.isCZ.kernel_valid.gamma_pos.le
      T.isCZ.kernel_valid.gamma_le_one hp_gt hp1
  obtain ⟨b, M, hb_lo, hM_pos, hmol⟩ := exists_cz_atom_molecule_bound T hp_gt hp1
  have hb_lo' : 1 / p - 1 / 2 + ((0 : ℕ) : ℝ) / (N : ℝ) < b := by simpa using hb_lo
  obtain ⟨C_mol, hC_mol_pos, hbound⟩ :=
    exists_molecule_pNorm_bound N hN hadm2 (by norm_num : (1 : ℝ) < 2) hb_lo'
  refine ⟨M ^ p * C_mol, mul_pos (Real.rpow_pos_of_pos hM_pos p) hC_mol_pos, ?_⟩
  intro q Q a hq2 ha
  obtain ⟨hmem_mol, hnorm_mol⟩ := hbound (hmol hq2 ha)
  have hTa_eq : (T ⟨a, ha.memℓp_two⟩ : (Fin N → ℤ) → ℝ) =
      M • (M⁻¹ • (T ⟨a, ha.memℓp_two⟩ : (Fin N → ℤ) → ℝ)) := by
    ext m; simp [hM_pos.ne']
  rw [hTa_eq]
  refine ⟨hmem_mol.const_smul M, ?_⟩
  rw [eDiscreteHardyPNorm_const_smul hadm2 M, abs_of_pos hM_pos,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hM_pos p).le]
  exact mul_le_mul_of_nonneg_left hnorm_mol (by positivity)

/-- Quantitative boundedness of a discrete Calderón–Zygmund operator `T` from
`MemDiscreteAtomicHardy p q 0` to `MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0` for
`N / (N + γ) < p ≤ 1` and `2 ≤ q`. -/
theorem discreteCZOperator_eDiscreteHardyPNorm_le
    {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) {p : ℝ} {q : ℝ≥0∞}
    (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) (hq2 : ENNReal.ofReal 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin N → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy p q 0 f),
      MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0
        (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) ∧
      eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
        (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) ≤
          ENNReal.ofReal C * eDiscreteHardyPNorm p q 0 f := by
  have hN : 0 < N := T.isCZ.kernel_valid.dim_pos
  have hadm2 : IsAdmissibleAtomParams N p (ENNReal.ofReal 2) 0 :=
    admissible_two_zero_of_gt hN T.isCZ.kernel_valid.gamma_pos.le
      T.isCZ.kernel_valid.gamma_le_one hp_gt hp1
  have hp_pos : 0 < p := hadm2.1
  obtain ⟨C, hC_pos, hC_atom⟩ := discreteCZOperator_memDiscreteAtomicHardy_of_atom T hp_gt hp1
  refine ⟨C, hC_pos, fun {f} hf => ?_⟩
  have hdecomp : ∀ lam a, IsDiscreteAtomicDecomp p q 0 f lam a →
      MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0
        (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) ∧
        eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
          (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) ≤
          ENNReal.ofReal C * ENNReal.ofReal (∑' j, |lam j| ^ p) := by
    intro lam a hdec
    have ha_atom : ∀ j, ∃ Q : DiscreteCube N, IsDiscreteHardyAtomOn p q 0 Q (a j) :=
      fun j => hdec.2.1 j
    choose Q hQ using ha_atom
    let g : ℕ → DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2 := fun j =>
      ⟨(T ⟨a j, (hQ j).memℓp_two⟩ : (Fin N → ℤ) → ℝ), (hC_atom hq2 (hQ j)).1⟩
    have hg_norm : ∀ j, (g j).pNorm ≤ C := fun j => by
      have he_eq := discreteAtomicHardy_eNorm_eq_ofReal_pNorm (g j)
      have h_le : ENNReal.ofReal (g j).pNorm ≤ ENNReal.ofReal C :=
        he_eq ▸ (hC_atom hq2 (hQ j)).2
      exact (ENNReal.ofReal_le_ofReal_iff hC_pos.le).1 h_le
    have hlam_p_summ : Summable fun j => |lam j| ^ p := hdec.2.2.1
    let S : ℕ → DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2 :=
      fun n => ∑ j ∈ Finset.range n, lam j • g j
    have hsmul_pNorm : ∀ c (u : DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2),
        (c • u).pNorm = |c| ^ p * u.pNorm := fun c u => by
      rw [DiscreteAtomicHardy.pNorm_eq_quasiNorm_rpow, DiscreteAtomicHardy.quasiNorm_smul,
        Real.mul_rpow (abs_nonneg c) u.quasiNorm_nonneg,
        ← DiscreteAtomicHardy.pNorm_eq_quasiNorm_rpow]
    have hsum_pNorm : ∀ (s : Finset ℕ)
        (u : ℕ → DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2),
        (∑ j ∈ s, u j).pNorm ≤ ∑ j ∈ s, (u j).pNorm := by
      intro s u
      induction s using Finset.induction with
      | empty =>
          rw [Finset.sum_empty, (DiscreteAtomicHardy.pNorm_eq_zero_iff
            (0 : DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2)).2 rfl, Finset.sum_empty]
      | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact (DiscreteAtomicHardy.pNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have hS_cauchy : CauchySeq S := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htail : ∃ N₀ : ℕ, ∀ m n, N₀ ≤ m → m ≤ n →
          ∑ j ∈ Finset.Ico m n, |lam j| ^ p < ε / C := by
        have ht := hlam_p_summ.hasSum.tendsto_sum_nat
        obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (ε / C) (div_pos hε hC_pos)
        refine ⟨N₀, fun m n hm hmn => ?_⟩
        have hdist := hN₀ n (hm.trans hmn) m hm
        rw [Real.dist_eq, abs_of_nonneg] at hdist
        · have hsub : ∑ j ∈ Finset.range n, |lam j| ^ p - ∑ j ∈ Finset.range m, |lam j| ^ p =
              ∑ j ∈ Finset.Ico m n, |lam j| ^ p :=
            (Finset.sum_Ico_eq_sub _ hmn).symm
          rwa [hsub] at hdist
        · exact sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
            (fun _ _ _ => by positivity))
      obtain ⟨N₀, hN₀⟩ := htail
      refine ⟨N₀, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]
        exact this n hn m hm (le_of_not_ge hmn)
      rw [DiscreteAtomicHardy.dist_eq_pNorm_sub]
      have hdiff : S m - S n = -(∑ j ∈ Finset.Ico m n, lam j • g j) := by
        dsimp [S]
        rw [← Finset.sum_range_add_sum_Ico (fun j => lam j • g j) hmn]
        abel
      rw [hdiff, DiscreteAtomicHardy.pNorm_neg]
      calc (∑ j ∈ Finset.Ico m n, lam j • g j).pNorm
          ≤ ∑ j ∈ Finset.Ico m n, (lam j • g j).pNorm := hsum_pNorm _ _
        _ = ∑ j ∈ Finset.Ico m n, |lam j| ^ p * (g j).pNorm := by
            refine Finset.sum_congr rfl fun j _ => hsmul_pNorm _ _
        _ ≤ ∑ j ∈ Finset.Ico m n, |lam j| ^ p * C := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hg_norm j) (by positivity)
        _ = (∑ j ∈ Finset.Ico m n, |lam j| ^ p) * C := by rw [Finset.sum_mul]
        _ < (ε / C) * C := mul_lt_mul_of_pos_right (hN₀ m n hm hmn) hC_pos
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    obtain ⟨G, hG_tend⟩ := CompleteSpace.complete hS_cauchy
    have ha_lp_norm : ∀ j, ‖(⟨a j, (hQ j).memℓp_two⟩ :
        lp (fun _ : Fin N → ℤ => ℝ) 2)‖ ≤ 1 := fun j => by
      refine (atom_l2_norm_le (hQ j) hq2 (hQ j).memℓp_two).trans ?_
      have hc1 : (1 : ℝ) ≤ (Q j).card := by exact_mod_cast (Q j).card_pos
      have hexp : (1 / 2 : ℝ) - 1 / p ≤ 0 := by
        have : 1 ≤ 1 / p := one_le_one_div hp_pos hp1
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hc1 hexp
    have hlam_lp_summ : Summable fun j =>
        lam j • (⟨a j, (hQ j).memℓp_two⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2) := by
      refine Summable.of_norm_bounded hdec.summable_abs_lam fun j => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (ha_lp_norm j)
    have hFlp_eq : ∑' j, lam j • (⟨a j, (hQ j).memℓp_two⟩ :
        lp (fun _ : Fin N → ℤ => ℝ) 2) = ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ := by
      ext k
      have heval : Continuous fun u : lp (fun _ : Fin N → ℤ => ℝ) 2 => u k :=
        (lp.evalCLM (𝕜 := ℝ) (fun _ : Fin N → ℤ => ℝ) 2 k).continuous
      have ht_eval := (heval.continuousAt.tendsto.comp hlam_lp_summ.hasSum.tendsto_sum_nat)
      have ht_f : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, lam j * a j k)
          Filter.atTop (𝓝 (f k)) := by
        have hhas : HasSum (fun j => lam j * a j k) (f k) := by
          have hs := hdec.summable_abs_pointwise k
          rw [(hdec.2.2.2 k).2]
          exact hs.of_abs.hasSum
        exact hhas.tendsto_sum_nat
      have h_eq_fn : ∀ n : ℕ, (∑ j ∈ Finset.range n, lam j •
          (⟨a j, (hQ j).memℓp_two⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)) k =
          ∑ j ∈ Finset.range n, lam j * a j k := fun n => by
        rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have ht_eval' : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, lam j * a j k)
          Filter.atTop (𝓝 ((∑' j, lam j • (⟨a j, (hQ j).memℓp_two⟩ :
            lp (fun _ : Fin N → ℤ => ℝ) 2)) k)) := by
        convert ht_eval using 1
        ext n; exact (h_eq_fn n).symm
      exact tendsto_nhds_unique ht_eval' ht_f
    have hT_tend : Filter.Tendsto (fun n : ℕ =>
        T.toCLM (∑ j ∈ Finset.range n, lam j •
          (⟨a j, (hQ j).memℓp_two⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2)))
        Filter.atTop (𝓝 (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩)) := by
      have h1 := T.toCLM.continuous.continuousAt.tendsto.comp
        hlam_lp_summ.hasSum.tendsto_sum_nat
      rwa [hlam_lp_summ.hasSum.tsum_eq, hFlp_eq] at h1
    have hG_eq : G.toFun = (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) := by
      ext k
      have ht_G : Filter.Tendsto (fun n : ℕ => (S n).toFun k) Filter.atTop (𝓝 (G.toFun k)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have heps : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hG_tend (ε ^ p) heps
        refine ⟨N₁, fun n hn => ?_⟩
        have hdist_lt : dist (S n) G < ε ^ p := hN₁ n hn
        have hpow_le : |G.toFun k - (S n).toFun k| ^ p ≤ (G - S n).pNorm := by
          have hk_le : |G.toFun k - (S n).toFun k| ^ p ≤ ∑' m, |(G - S n).toFun m| ^ p := by
            have hsumm := (G - S n).mem.summable_abs_rpow
            exact hsumm.le_tsum k (fun _ _ => by positivity)
          exact hk_le.trans (G - S n).tsum_abs_rpow_le_pNorm
        have hlt_rpow : |G.toFun k - (S n).toFun k| ^ p < ε ^ p := by
          refine hpow_le.trans_lt ?_
          rwa [← DiscreteAtomicHardy.dist_eq_pNorm_sub, dist_comm]
        rw [Real.dist_eq, abs_sub_comm]
        exact (Real.rpow_lt_rpow_iff (abs_nonneg _) hε.le hp_pos).1 hlt_rpow
      have ht_T : Filter.Tendsto (fun n : ℕ => (S n).toFun k) Filter.atTop
          (𝓝 ((T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) k)) := by
        have heval : Continuous fun u : lp (fun _ : Fin N → ℤ => ℝ) 2 => u k :=
          (lp.evalCLM (𝕜 := ℝ) (fun _ : Fin N → ℤ => ℝ) 2 k).continuous
        have ht_ev := heval.continuousAt.tendsto.comp hT_tend
        have hSn_eq : ∀ n : ℕ, (S n).toFun k =
            (T.toCLM (∑ j ∈ Finset.range n, lam j •
              (⟨a j, (hQ j).memℓp_two⟩ : lp (fun _ : Fin N → ℤ => ℝ) 2))) k := by
          intro n
          have hcoe : ∀ (s : Finset ℕ),
              (∑ j ∈ s, lam j • g j : DiscreteAtomicHardy N p (ENNReal.ofReal 2) 0 hadm2).toFun k =
              ∑ j ∈ s, lam j * (g j).toFun k := by
            intro s
            induction s using Finset.induction with
            | empty => simp [DiscreteAtomicHardy.coe_zero]
            | @insert j s hj ih =>
                rw [Finset.sum_insert hj, DiscreteAtomicHardy.coe_add, Pi.add_apply,
                  DiscreteAtomicHardy.coe_smul, Pi.smul_apply, smul_eq_mul, ih,
                  Finset.sum_insert hj]
          rw [hcoe, map_sum, lp.coeFn_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        convert ht_ev using 1
        ext n; exact hSn_eq n
      exact tendsto_nhds_unique ht_G ht_T
    refine ⟨hG_eq ▸ G.mem, ?_⟩
    have hG_pNorm : G.pNorm ≤ C * ∑' j, |lam j| ^ p := by
      have ht_dist : Filter.Tendsto (fun n => dist (S n) 0) Filter.atTop (𝓝 (dist G 0)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hG_tend
      have hSn_bound : ∀ n, dist (S n) 0 ≤ C * ∑' j, |lam j| ^ p := fun n => by
        rw [DiscreteAtomicHardy.dist_eq_pNorm_sub, sub_zero]
        calc (S n).pNorm ≤ ∑ j ∈ Finset.range n, (lam j • g j).pNorm := hsum_pNorm _ _
          _ = ∑ j ∈ Finset.range n, |lam j| ^ p * (g j).pNorm :=
              Finset.sum_congr rfl fun j _ => hsmul_pNorm _ _
          _ ≤ ∑ j ∈ Finset.range n, |lam j| ^ p * C :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg_norm j) (by positivity)
          _ = C * ∑ j ∈ Finset.range n, |lam j| ^ p := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ C * ∑' j, |lam j| ^ p :=
              mul_le_mul_of_nonneg_left
                (hlam_p_summ.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)) hC_pos.le
      have h_lim := le_of_tendsto ht_dist (Filter.Eventually.of_forall hSn_bound)
      simpa [DiscreteAtomicHardy.dist_eq_pNorm_sub, sub_zero] using h_lim
    rw [← hG_eq, discreteAtomicHardy_eNorm_eq_ofReal_pNorm G, ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal hG_pNorm
  have hf_ex : ∃ lam a, IsDiscreteAtomicDecomp p q 0 f lam a := hf
  obtain ⟨lam₀, a₀, hdec₀⟩ := hf_ex
  have hmem := (hdecomp lam₀ a₀ hdec₀).1
  refine ⟨hmem, ?_⟩
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC_pos).ne'
  have hC_netop : ENNReal.ofReal C ≠ ∞ := ENNReal.ofReal_ne_top
  have h_inv_le : (ENNReal.ofReal C)⁻¹ *
      eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
        (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) ≤
      eDiscreteHardyPNorm p q 0 f := by
    refine le_eDiscreteHardyPNorm fun lam a hdec => ?_
    rw [ENNReal.inv_mul_le_iff hC_ne0 hC_netop]
    exact (hdecomp lam a hdec).2
  calc eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
        (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ)
      = ENNReal.ofReal C * ((ENNReal.ofReal C)⁻¹ *
          eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
            (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 hC_netop, one_mul]
    _ ≤ ENNReal.ofReal C * eDiscreteHardyPNorm p q 0 f :=
        mul_le_mul_of_nonneg_left h_inv_le (by positivity)

/-- A discrete Calderón–Zygmund operator `T` maps `MemDiscreteAtomicHardy p q 0` into
`MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0` whenever `N / (N + γ) < p ≤ 1` and `2 ≤ q`. -/
theorem discreteCZOperator_memDiscreteAtomicHardy
    {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) {p : ℝ} {q : ℝ≥0∞}
    (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) (hq2 : ENNReal.ofReal 2 ≤ q)
    {f : (Fin N → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy p q 0 f) :
    MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0
      (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) :=
  let ⟨_, _, h⟩ := discreteCZOperator_eDiscreteHardyPNorm_le T hp_gt hp1 hq2
  (h hf).1

/-- For `f ∈ MemDiscreteAtomicHardy p q 0` (`N / (N + γ) < p ≤ 1`, `2 ≤ q`), `T f` lies in
$\ell^1(\mathbb{Z}^N)$ with zero total sum. -/
theorem discreteCZOperator_mem_lp_one
    {N : ℕ} {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ} {γ C_K : ℝ}
    (T : DiscreteCZOperator N K γ C_K) {p : ℝ} {q : ℝ≥0∞}
    (hp_gt : (N : ℝ) / ((N : ℝ) + γ) < p) (hp1 : p ≤ 1) (hq2 : ENNReal.ofReal 2 ≤ q)
    {f : (Fin N → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy p q 0 f) :
    Summable (fun m => |(T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) m|) ∧
      ∑' m : Fin N → ℤ, (T ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ : (Fin N → ℤ) → ℝ) m = 0 := by
  obtain ⟨_, _, hdec⟩ := discreteCZOperator_memDiscreteAtomicHardy T hp_gt hp1 hq2 hf
  exact ⟨hdec.summable_abs, hdec.tsum_eq_zero⟩

end

end PaperLib.DiscreteHardy
