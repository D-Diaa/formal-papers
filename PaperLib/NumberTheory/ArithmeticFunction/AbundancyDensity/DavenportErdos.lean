module

public import PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.RoughSieve

import PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.SmoothRough

/-!
# Davenport–Erdős Existence and Continuity of the Abundancy Distribution

This module completes the proof of the Davenport–Erdős theorem (1933/1934) on the existence and
continuity of the asymptotic distribution function $D(u)$ of the reciprocal abundancy ratio
$n / \sigma_1(n)$ on top of
`PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.SmoothRough`:
* full-range first-moment Markov upper-density bound on `PaperLib.Nat.tailPrimePredSum`;
* existence of asymptotic natural densities for $\{n \ge 1 : c \le I(n)\}$ and vanishing
  asymptotic density of every level set $\{n \ge 1 : I(n) = c\}$;
* monotonicity and global continuity of `PaperLib.Nat.davenportAbundancyDist` on $\mathbb{R}$
  (and hence $[0, 1]$);
* asymptotic natural density $0$ of `Nat.Perfect` and common nontrivial density
  $D(1 / 2) \in (0, 1)$ of nondeficient and `Nat.Abundant` natural numbers.

## Main declarations

* Full-range tail Markov bound: `PaperLib.Nat.sum_Icc_tailPrimePredSum_le`,
  `PaperLib.Nat.upperNaturalDensity_tailPrimePredSum_ge_le`.
* Davenport–Erdős theorem & corollaries:
  `PaperLib.Nat.exists_hasAsymptoticDensity_abundancyIndex_ge`,
  `PaperLib.Nat.hasAsymptoticDensity_abundancyIndex_eq_zero`,
  `PaperLib.Nat.davenportAbundancyDist`, `PaperLib.Nat.davenportAbundancyDist_def`,
  `PaperLib.Nat.hasAsymptoticDensity_div_sigma_one_le`,
  `PaperLib.Nat.davenportAbundancyDist_eq_zero_of_nonpos`,
  `PaperLib.Nat.davenportAbundancyDist_eq_one_of_one_le`,
  `PaperLib.Nat.davenportAbundancyDist_zero`, `PaperLib.Nat.davenportAbundancyDist_one`,
  `PaperLib.Nat.monotone_davenportAbundancyDist`,
  `PaperLib.Nat.continuous_davenportAbundancyDist`,
  `PaperLib.Nat.hasAsymptoticDensity_perfect`,
  `PaperLib.Nat.hasAsymptoticDensity_two_mul_le_sigma_one`,
  `PaperLib.Nat.hasAsymptoticDensity_abundant`,
  `PaperLib.Nat.davenportAbundancyDist_half_pos`,
  `PaperLib.Nat.davenportAbundancyDist_half_lt_one`.

## References

* H. Davenport, *Über numeri abundantes*, Sitzungsber. Preuß. Akad. Wiss. Phys.-Math. Kl.
  (1933), 830–837.
* P. Erdős, *On the density of the abundant numbers*, J. London Math. Soc. 9 (1934), 278–282,
  `doi:10.1112/jlms/s1-9.4.278`.
* M. Deléglise, *Bounds for the density of abundant integers*, Experiment. Math. 7 (1998),
  137–143, `doi:10.1080/10586458.1998.10504363`.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, Cambridge University
  Press, 1988, `doi:10.1017/cbo9780511566004`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
-/

public section

open Filter Finset Set
open scoped ArithmeticFunction.sigma Topology

namespace PaperLib.Nat

open _root_.Nat PaperLib

/-! ### Part 1: Full-range Markov bound on `Nat.tailPrimePredSum` -/

section FullRangeMarkov

private lemma card_Icc_filter_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hsub : (Finset.Icc 1 N).filter (d ∣ ·) ⊆ (Finset.Icc 1 (N / d)).image (d * ·) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨k, rfl⟩⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hk1, hkN⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_div_iff_mul_le hd |>.mpr
      (by rwa [mul_comm])⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel]))

/-- Full-range first-moment bound on `Nat.tailPrimePredSum`: for every $y \in \mathbb{R}$ and
$x \ge 0$, $\sum_{1 \le n \le \lfloor x \rfloor_+} G_y(n) \le x \sum_{p > y} \frac{1}{p(p - 1)}$. -/
theorem sum_Icc_tailPrimePredSum_le (y x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Nat.tailPrimePredSum y n ≤
      x * ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  let Pset := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ))
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Nat.tailPrimePredSum y n =
      ∑ p ∈ Pset, if p ∣ n then (1 : ℝ) / ((p : ℝ) - 1) else 0 := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    rw [tailPrimePredSum_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Pset, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨hp, hd, _⟩, hyp⟩ ↦ ⟨⟨⟨(Nat.le_of_dvd hn1 hd).trans hnx, hp⟩, hyp⟩, hd⟩,
      fun ⟨⟨⟨_, hp⟩, hyp⟩, hd⟩ ↦ ⟨⟨hp, hd, by omega⟩, hyp⟩⟩
  have hswap : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Nat.tailPrimePredSum y n =
      ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) *
        (((Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  calc ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) * (((Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ)
      ≤ ∑ p ∈ Pset, x * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpr : p.Prime := prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ) ≤ x / (p : ℝ) := by
          have h1 : (((Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ) ≤ ((⌊x⌋₊ / p : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_Icc_filter_dvd_le ⌊x⌋₊ p hpr.pos)
          have h2 : ((⌊x⌋₊ / p : ℕ) : ℝ) * (p : ℝ) ≤ x :=
            (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ p :
              ((⌊x⌋₊ / p : ℕ) : ℝ) * (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
          exact h1.trans ((le_div_iff₀ hp_pos).mpr h2)
        calc ((1 : ℝ) / ((p : ℝ) - 1)) * (((Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ)
            ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * (x / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard (div_nonneg zero_le_one (by linarith))
          _ = x * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
              field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), hp_pos.ne']
    _ = x * ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := (Finset.mul_sum _ _ _).symm
    _ ≤ x * ∑' p : ℕ,
          if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
        refine mul_le_mul_of_nonneg_left ?_ hx
        have hcongr : ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
            ∑ p ∈ Pset, (if p.Prime ∧ y < (p : ℝ) then
              (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) :=
          Finset.sum_congr rfl fun p hp ↦ (ite_eq_left
            ⟨prime_of_mem_primesLE (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩).symm
        rw [hcongr]
        exact (summable_prime_gt_one_div_mul_pred y).sum_le_tsum Pset fun p _ ↦ by
          split_ifs with hp
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
            exact div_nonneg zero_le_one (by nlinarith)
          · exact le_rfl

/-- Full-range Markov upper-density bound on `Nat.tailPrimePredSum`: for $\delta > 0$,
$\overline{d}(\{n \ge 1 : \delta \le G_y(n)\}) \le
\frac{1}{\delta} \sum_{p > y} \frac{1}{p(p - 1)}$. -/
theorem upperNaturalDensity_tailPrimePredSum_ge_le (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} ≤
      (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then
        (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) / δ := by
  classical
  set η := ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n}
  refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
    (tendsto_const_nhds (x := η / δ)).isBoundedUnder_le
    (tendsto_const_nhds (x := η / δ)).limsup_eq.le ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : Dynamics.prefixCardIcc A N =
      ((Finset.Icc 1 N).filter (fun n ↦ δ ≤ Nat.tailPrimePredSum y n)).card := by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    exact congrArg Finset.card
      (Finset.filter_congr fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1, A])
  have hmarkov : δ * (Dynamics.prefixCardIcc A N : ℝ) ≤ (N : ℝ) * η := by
    rw [hcard]
    refine (Finset.mul_card_filter_ge_le_sum (Finset.Icc 1 N) (Nat.tailPrimePredSum y)
      (fun n _ ↦ tailPrimePredSum_nonneg y n) hδ).trans ?_
    simpa only [Nat.floor_natCast] using sum_Icc_tailPrimePredSum_le y (N : ℝ) hN_pos.le
  rw [div_le_div_iff₀ hN_pos hδ]
  linarith

end FullRangeMarkov

/-! ### Part 2: Davenport–Erdős existence, continuity, and arithmetic corollaries -/

section DavenportErdos

private lemma hasAsymptoticDensity_one_le :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n} 1 := by
  have hset : {n : ℕ | 1 ≤ n} = ({0} : Set ℕ)ᶜ := by ext n; simp [Nat.one_le_iff_ne_zero]
  rw [hset, show (1 : ℝ) = 1 - 0 by ring]
  exact (ProbabilityTheory.hasAsymptoticDensity_singleton 0).compl

private lemma abundancyIndex_Icc_subset_smoothPart_union_tail {y c₁ c₂ δ : ℝ} :
    {n : ℕ | 1 ≤ n ∧ c₁ ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ c₂} ⊆
      {n : ℕ | 1 ≤ n ∧ c₁ * Real.exp (-δ) ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
        ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂} ∪
      {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} := by
  intro n ⟨hn1, hc1n, hc2n⟩
  by_cases htail : δ ≤ Nat.tailPrimePredSum y n
  · exact Or.inr ⟨hn1, htail⟩
  · push Not at htail
    refine Or.inl ⟨hn1, ?_, (Rat.cast_le.mpr (smoothPart_abundancyIndex_le (by omega))).trans hc2n⟩
    have hr_pos : 0 < ((Nat.roughPart y n).abundancyIndex : ℝ) :=
      Rat.cast_pos.mpr (abundancyIndex_pos (roughPart_pos y n))
    have hr_le : ((Nat.roughPart y n).abundancyIndex : ℝ) ≤ Real.exp δ := by
      rw [← Real.exp_log hr_pos]
      exact Real.exp_le_exp.mpr ((log_roughPart_abundancyIndex_le n).trans htail.le)
    have hfac : (n.abundancyIndex : ℝ) =
        ((Nat.smoothPart y n).abundancyIndex : ℝ) * ((Nat.roughPart y n).abundancyIndex : ℝ) := by
      exact_mod_cast abundancyIndex_eq_smoothPart_mul_roughPart (y := y) (by omega)
    have hs_nn : 0 ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) :=
      Rat.cast_nonneg.mpr (abundancyIndex_nonneg _)
    have hmul : c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) * Real.exp δ :=
      hc1n.trans (hfac ▸ mul_le_mul_of_nonneg_left hr_le hs_nn)
    calc c₁ * Real.exp (-δ)
        ≤ (((Nat.smoothPart y n).abundancyIndex : ℝ) * Real.exp δ) * Real.exp (-δ) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-δ)).le
      _ = ((Nat.smoothPart y n).abundancyIndex : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exists_delta_upperNaturalDensity_abundancyIndex_Icc_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ → c₂ / c₁ < 1 + δ₀ →
      Dynamics.upperNaturalDensity
        {n : ℕ | 1 ≤ n ∧ c₁ ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ c₂} < ε := by
  obtain ⟨y₁, _, δ₁, hδ₁, hband⟩ := exists_cutoff_abundancy_smoothPart_Icc_lt (half_pos hε)
  set δ := Real.log (1 + δ₁ / 2) / 2
  have hδ_pos : 0 < δ := half_pos (Real.log_pos (by linarith))
  have hexp2δ : Real.exp (2 * δ) = 1 + δ₁ / 2 := by
    rw [show 2 * δ = Real.log (1 + δ₁ / 2) by ring, Real.exp_log (by linarith)]
  set δ₀ := Real.exp δ - 1
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ_pos)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (tendsto_tsum_prime_gt_one_div_mul_pred.eventually
    (gt_mem_nhds (mul_pos (half_pos hε) hδ_pos)))
  set y := max y₁ Y
  have hy_tail : (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) / δ < ε / 2 :=
    (div_lt_iff₀ hδ_pos).mpr (hY y (le_max_right y₁ Y))
  refine ⟨δ₀, hδ₀_pos, fun c₁ c₂ hc₁ hc₁₂ hc_rat ↦ ?_⟩
  have hc₁_exp_pos : 0 < c₁ * Real.exp (-δ) := mul_pos hc₁ (Real.exp_pos _)
  have hc₁_exp_le : c₁ * Real.exp (-δ) ≤ c₂ :=
    (mul_le_of_le_one_right hc₁.le (Real.exp_le_one_iff.mpr (by linarith))).trans hc₁₂
  have hc_exp_rat : c₂ / (c₁ * Real.exp (-δ)) < 1 + δ₁ := by
    have hrew : c₂ / (c₁ * Real.exp (-δ)) = (c₂ / c₁) * Real.exp δ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, Real.exp_neg, inv_inv]
    have h1 : 1 + δ₀ = Real.exp δ := by ring
    rw [hrew]
    calc (c₂ / c₁) * Real.exp δ
        < Real.exp δ * Real.exp δ := mul_lt_mul_of_pos_right (h1 ▸ hc_rat) (Real.exp_pos δ)
      _ = Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      _ = 1 + δ₁ / 2 := hexp2δ
      _ < 1 + δ₁ := by linarith
  have hsub := abundancyIndex_Icc_subset_smoothPart_union_tail (y := y) (c₁ := c₁) (c₂ := c₂)
    (δ := δ)
  have hband_lt := hband y (le_max_left y₁ Y) (c₁ * Real.exp (-δ)) c₂
    hc₁_exp_pos hc₁_exp_le hc_exp_rat
  rw [(hasAsymptoticDensity_abundancy_smoothPart_Icc y (c₁ * Real.exp (-δ))
    c₂).upperNaturalDensity_eq.symm] at hband_lt
  have htail_lt :
      Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} < ε / 2 :=
    (upperNaturalDensity_tailPrimePredSum_ge_le y hδ_pos).trans_lt hy_tail
  have hmono :
      Dynamics.upperNaturalDensity
        {n : ℕ | 1 ≤ n ∧ c₁ ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ c₂} ≤
      Dynamics.upperNaturalDensity
        {n : ℕ | 1 ≤ n ∧ c₁ * Real.exp (-δ) ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
          ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂} +
      Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} :=
    (Dynamics.upperNaturalDensity_mono hsub).trans (Dynamics.upperNaturalDensity_union_le _ _)
  linarith

/-- **Davenport–Erdős Tail Existence Theorem**: for every real threshold $c \in \mathbb{R}$, the
upper tail set $\{n \ge 1 : c \le I(n)\}$ possesses an asymptotic natural density. -/
theorem exists_hasAsymptoticDensity_abundancyIndex_ge (c : ℝ) :
    ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ c ≤ (n.abundancyIndex : ℝ)} d := by
  rcases le_or_gt c 1 with hc1 | hc1
  · refine ⟨1, ?_⟩
    have hset : {n : ℕ | 1 ≤ n ∧ c ≤ (n.abundancyIndex : ℝ)} = {n : ℕ | 1 ≤ n} := by
      ext n
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hn
      exact hc1.trans (by exact_mod_cast one_le_abundancyIndex (by omega))
    rw [hset]
    exact hasAsymptoticDensity_one_le
  · let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ c ≤ (n.abundancyIndex : ℝ)}
    rw [ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper]
    refine le_antisymm (ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity S) ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hc_pos : 0 < c := by linarith
    obtain ⟨y₁, _, δ₀, hδ₀, hband⟩ := exists_cutoff_abundancy_smoothPart_Icc_lt (half_pos hε)
    set δ := Real.log (1 + δ₀ / 2)
    have hδ_pos : 0 < δ := Real.log_pos (by linarith)
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (tendsto_tsum_prime_gt_one_div_mul_pred.eventually
      (gt_mem_nhds (mul_pos (half_pos hε) hδ_pos)))
    set y := max y₁ Y
    have hy_tail : (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then
        (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) / δ < ε / 2 :=
      (div_lt_iff₀ hδ_pos).mpr (hY y (le_max_right y₁ Y))
    let Alo : Set ℕ := {n : ℕ | 1 ≤ n ∧ c ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ)}
    let Ahi : Set ℕ := {n : ℕ | 1 ≤ n ∧
      c * Real.exp (-δ) ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ)}
    let Iband : Set ℕ := {n : ℕ | 1 ≤ n ∧
      c * Real.exp (-δ) ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
      ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c}
    have hAlo_ex : ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity Alo d := by
      have heq : Alo = {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈
          {s : ℕ | Nat.IsSmooth y s ∧ c ≤ (s.abundancyIndex : ℝ)}} := by
        ext n; simp only [Alo, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hn, hc⟩ ↦ ⟨hn, smoothPart_isSmooth y n, hc⟩, fun ⟨hn, _, hc⟩ ↦ ⟨hn, hc⟩⟩
      rw [heq]
      exact ⟨_, hasAsymptoticDensity_smoothPart_mem y _ fun _ hs ↦ hs.1⟩
    obtain ⟨dlo, hdlo⟩ := hAlo_ex
    have hdlo_le : dlo ≤ ProbabilityTheory.lowerAsymptoticDensity S :=
      hdlo.le_lowerAsymptoticDensity_of_subset fun n ⟨hn1, hcn⟩ ↦
        ⟨hn1, hcn.trans (Rat.cast_le.mpr (smoothPart_abundancyIndex_le (by omega)))⟩
    have hS_sub : S ⊆ Ahi ∪ {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} := by
      intro n ⟨hn1, hcn⟩
      by_cases htail : δ ≤ Nat.tailPrimePredSum y n
      · exact Or.inr ⟨hn1, htail⟩
      · push Not at htail
        refine Or.inl ⟨hn1, ?_⟩
        have hr_pos : 0 < ((Nat.roughPart y n).abundancyIndex : ℝ) :=
          Rat.cast_pos.mpr (abundancyIndex_pos (roughPart_pos y n))
        have hr_le : ((Nat.roughPart y n).abundancyIndex : ℝ) ≤ Real.exp δ := by
          rw [← Real.exp_log hr_pos]
          exact Real.exp_le_exp.mpr ((log_roughPart_abundancyIndex_le n).trans htail.le)
        have hfac : (n.abundancyIndex : ℝ) =
            ((Nat.smoothPart y n).abundancyIndex : ℝ) *
              ((Nat.roughPart y n).abundancyIndex : ℝ) := by
          exact_mod_cast abundancyIndex_eq_smoothPart_mul_roughPart (y := y) (by omega)
        have hmul : c ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) * Real.exp δ :=
          hcn.trans (hfac ▸ mul_le_mul_of_nonneg_left hr_le
            (Rat.cast_nonneg.mpr (abundancyIndex_nonneg _)))
        calc c * Real.exp (-δ)
            ≤ (((Nat.smoothPart y n).abundancyIndex : ℝ) * Real.exp δ) * Real.exp (-δ) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-δ)).le
          _ = ((Nat.smoothPart y n).abundancyIndex : ℝ) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hAhi_sub : Ahi ⊆ Alo ∪ Iband := fun n ⟨hn1, hlo⟩ ↦ by
      rcases le_total c ((Nat.smoothPart y n).abundancyIndex : ℝ) with hge | hle
      · exact Or.inl ⟨hn1, hge⟩
      · exact Or.inr ⟨hn1, hlo, hle⟩
    have hc_rat : c / (c * Real.exp (-δ)) < 1 + δ₀ := by
      rw [div_mul_eq_div_div, div_self hc_pos.ne', one_div, Real.exp_neg, inv_inv,
        Real.exp_log (by linarith)]
      linarith
    have hband_lt : Dynamics.upperNaturalDensity Iband < ε / 2 := by
      rw [(hasAsymptoticDensity_abundancy_smoothPart_Icc y (c * Real.exp (-δ))
        c).upperNaturalDensity_eq]
      exact hband y (le_max_left y₁ Y) (c * Real.exp (-δ)) c
        (mul_pos hc_pos (Real.exp_pos _))
        (mul_le_of_le_one_right hc_pos.le (Real.exp_le_one_iff.mpr (by linarith))) hc_rat
    have hAhi_lt : Dynamics.upperNaturalDensity Ahi < dlo + ε / 2 := by
      have h1 : Dynamics.upperNaturalDensity Ahi ≤
          Dynamics.upperNaturalDensity Alo + Dynamics.upperNaturalDensity Iband :=
        (Dynamics.upperNaturalDensity_mono hAhi_sub).trans
          (Dynamics.upperNaturalDensity_union_le _ _)
      rw [hdlo.upperNaturalDensity_eq] at h1
      linarith
    have hS_le : Dynamics.upperNaturalDensity S ≤
        Dynamics.upperNaturalDensity Ahi +
          Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} :=
      (Dynamics.upperNaturalDensity_mono hS_sub).trans
        (Dynamics.upperNaturalDensity_union_le _ _)
    have htail_ub :
        Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ δ ≤ Nat.tailPrimePredSum y n} < ε / 2 :=
      (upperNaturalDensity_tailPrimePredSum_ge_le y hδ_pos).trans_lt hy_tail
    linarith

/-- Every level set $\{n \ge 1 : I(n) = c\}$ of the abundancy index has asymptotic natural density
$0$. -/
theorem hasAsymptoticDensity_abundancyIndex_eq_zero (c : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = c} 0 := by
  rcases le_or_gt c 0 with hc | hc
  · have hemp : {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = c} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn heq
      linarith [show (0 : ℝ) < (n.abundancyIndex : ℝ) from
        Rat.cast_pos.mpr (abundancyIndex_pos hn)]
    rw [hemp]
    exact ProbabilityTheory.hasAsymptoticDensity_empty
  · refine ProbabilityTheory.hasAsymptoticDensity_zero_of_upper_eq_zero
      (le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg _))
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ₀, hδ₀, hlt⟩ := exists_delta_upperNaturalDensity_abundancyIndex_Icc_lt hε
    have hsub : {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = c} ⊆
        {n : ℕ | 1 ≤ n ∧ c ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ c} :=
      fun _ ⟨hn, heq⟩ ↦ ⟨hn, heq.symm.le, heq.le⟩
    exact (Dynamics.upperNaturalDensity_mono hsub).trans_lt
      (hlt c c hc le_rfl (by rw [div_self hc.ne']; linarith))

/-- **Davenport–Erdős Abundancy Distribution Function** $D(u)$, defined for $u \in \mathbb{R}$ as
the asymptotic natural density of $\{n \ge 1 : n / \sigma_1(n) \le u\}$. -/
noncomputable def davenportAbundancyDist (u : ℝ) : ℝ :=
  ProbabilityTheory.setAsymptoticDensity {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u}

/-- Definitional unfolding of `PaperLib.Nat.davenportAbundancyDist`. -/
theorem davenportAbundancyDist_def (u : ℝ) :
    Nat.davenportAbundancyDist u =
      ProbabilityTheory.setAsymptoticDensity {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} := by
  rfl

private lemma div_sigma_one_le_iff_abundancyIndex_ge {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    (n : ℝ) / (σ 1 n : ℝ) ≤ u ↔ 1 / u ≤ (n.abundancyIndex : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 n (by omega))
  have hab : (n.abundancyIndex : ℝ) = (σ 1 n : ℝ) / (n : ℝ) := by
    rw [abundancyIndex_eq_sigma_one_div]; push_cast; rfl
  rw [hab, div_le_iff₀ hσ_pos, div_le_div_iff₀ hu hn_pos, one_mul, mul_comm]

/-- For every $u \in \mathbb{R}$, $\{n \ge 1 : n / \sigma_1(n) \le u\}$ has exact asymptotic
natural density `Nat.davenportAbundancyDist u`. -/
theorem hasAsymptoticDensity_div_sigma_one_le (u : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u}
      (Nat.davenportAbundancyDist u) := by
  have hex : ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} d := by
    rcases le_or_gt u 0 with hu | hu
    · refine ⟨0, ?_⟩
      have hemp : {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hn hle
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) :=
          Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 n (by omega))
        linarith [_root_.div_pos hn_pos hσ_pos]
      rw [hemp]
      exact ProbabilityTheory.hasAsymptoticDensity_empty
    · have hset : {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} =
          {n : ℕ | 1 ≤ n ∧ 1 / u ≤ (n.abundancyIndex : ℝ)} := by
        ext n
        simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun hn ↦ div_sigma_one_le_iff_abundancyIndex_ge hn hu
      rw [hset]
      exact exists_hasAsymptoticDensity_abundancyIndex_ge (1 / u)
  obtain ⟨d, hd⟩ := hex
  rw [davenportAbundancyDist_def, hd.setAsymptoticDensity_eq]
  exact hd

/-- For $u \le 0$, `Nat.davenportAbundancyDist u = 0`. -/
theorem davenportAbundancyDist_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Nat.davenportAbundancyDist u = 0 := by
  have hemp : {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) :=
      Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 n (by omega))
    linarith [_root_.div_pos hn_pos hσ_pos]
  rw [davenportAbundancyDist_def, hemp]
  exact ProbabilityTheory.hasAsymptoticDensity_empty.setAsymptoticDensity_eq

/-- For $1 \le u$, `Nat.davenportAbundancyDist u = 1`. -/
theorem davenportAbundancyDist_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    Nat.davenportAbundancyDist u = 1 := by
  have hset : {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u} = {n : ℕ | 1 ≤ n} := by
    ext n
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hn
    have hσ_ge : n ≤ σ 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self n (by omega))
    have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_le_one hσ_pos).mpr (Nat.cast_le.mpr hσ_ge)).trans hu
  rw [davenportAbundancyDist_def, hset]
  exact hasAsymptoticDensity_one_le.setAsymptoticDensity_eq

/-- `Nat.davenportAbundancyDist 0 = 0`. -/
@[simp, grind =]
theorem davenportAbundancyDist_zero : Nat.davenportAbundancyDist 0 = 0 :=
  davenportAbundancyDist_eq_zero_of_nonpos le_rfl

/-- `Nat.davenportAbundancyDist 1 = 1`. -/
@[simp, grind =]
theorem davenportAbundancyDist_one : Nat.davenportAbundancyDist 1 = 1 :=
  davenportAbundancyDist_eq_one_of_one_le le_rfl

/-- `Nat.davenportAbundancyDist` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_davenportAbundancyDist : Monotone Nat.davenportAbundancyDist := by
  intro u₁ u₂ hu
  refine (hasAsymptoticDensity_div_sigma_one_le u₁).le_of_subset ?_
    (hasAsymptoticDensity_div_sigma_one_le u₂)
  exact fun _ h ↦ ⟨h.1, h.2.trans hu⟩

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hstrong : ∀ k : ℕ, 1 ≤ k →
        ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - (1 : ℝ) / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have _hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
            (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hsub : (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1) =
              (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
          rw [hsub]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    linarith [hstrong N hN1, show (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) by positivity]

private lemma sum_Icc_abundancyIndex_le_two_mul (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n.abundancyIndex : ℝ) ≤ 2 * (N : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N, (n.abundancyIndex : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [cast_abundancyIndex_eq_sum_one_div_divisors_real (by omega), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩,
      fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  calc ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (1 : ℝ) / (d : ℝ) else 0)
      = ∑ d ∈ Finset.Icc 1 N, ((1 : ℝ) / (d : ℝ)) *
          (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hcard : (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          have h1 : (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_Icc_filter_dvd_le N d hd1)
          have h2 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self N d
          exact h1.trans ((le_div_iff₀ hd_pos).mpr h2)
        calc ((1 : ℝ) / (d : ℝ)) * (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ)
            ≤ ((1 : ℝ) / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = (N : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two N) (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) := mul_comm _ _

private lemma davenportAbundancyDist_le_two_mul {u : ℝ} (hu : 0 < u) :
    Nat.davenportAbundancyDist u ≤ 2 * u := by
  classical
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ u}
  rw [(hasAsymptoticDensity_div_sigma_one_le u).upperNaturalDensity_eq.symm]
  refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
    (tendsto_const_nhds (x := 2 * u)).isBoundedUnder_le
    (tendsto_const_nhds (x := 2 * u)).limsup_eq.le ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : Dynamics.prefixCardIcc A N ≤
      ((Finset.Icc 1 N).filter (fun n ↦ 1 / u ≤ (n.abundancyIndex : ℝ))).card := by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    refine Finset.card_le_card fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hnI, _, hle⟩
    exact Finset.mem_filter.mpr ⟨hnI,
      (div_sigma_one_le_iff_abundancyIndex_ge (Finset.mem_Icc.mp hnI).1 hu).mp hle⟩
  have hmarkov : (1 / u) * (Dynamics.prefixCardIcc A N : ℝ) ≤ 2 * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans <|
      (Finset.mul_card_filter_ge_le_sum (Finset.Icc 1 N) (fun n ↦ (n.abundancyIndex : ℝ))
        (fun n _ ↦ Rat.cast_nonneg.mpr (abundancyIndex_nonneg n)) (one_div_pos.mpr hu)).trans
        (sum_Icc_abundancyIndex_le_two_mul N)
  rw [div_le_iff₀ hN_pos]
  have hmul := mul_le_mul_of_nonneg_left hmarkov hu.le
  rw [← mul_assoc, mul_one_div_cancel hu.ne', one_mul] at hmul
  linarith

/-- **Davenport–Erdős Continuity Theorem**: the distribution function `Nat.davenportAbundancyDist`
is continuous on all of $\mathbb{R}$. -/
theorem continuous_davenportAbundancyDist : Continuous Nat.davenportAbundancyDist := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨-u₀, neg_pos.mpr hu₀, fun {u} hu ↦ ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hu_le : u ≤ 0 := by linarith [(abs_lt.mp hu).2]
    rw [davenportAbundancyDist_eq_zero_of_nonpos hu_le,
      davenportAbundancyDist_eq_zero_of_nonpos hu₀.le, sub_zero, abs_zero]
    exact hε
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 3, by positivity, fun {u} hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hu
    rw [Real.dist_eq, davenportAbundancyDist_zero, sub_zero]
    rcases le_or_gt u 0 with hu_np | hu_pos
    · rw [davenportAbundancyDist_eq_zero_of_nonpos hu_np, abs_zero]; exact hε
    · have hnn : 0 ≤ Nat.davenportAbundancyDist u :=
        (hasAsymptoticDensity_div_sigma_one_le u).nonneg
      rw [abs_of_nonneg hnn]
      have hu_lt : u < ε / 3 := by rwa [abs_of_pos hu_pos] at hu
      linarith [davenportAbundancyDist_le_two_mul hu_pos]
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀, hband⟩ := exists_delta_upperNaturalDensity_abundancyIndex_Icc_lt hε
    set r := min (u₀ / 2) (u₀ * δ₀ / 4)
    have hr_pos : 0 < r := lt_min (half_pos hu₀) (by positivity)
    refine ⟨r, hr_pos, fun {u} hu ↦ ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hu_gt : u₀ / 2 < u := by linarith [(abs_lt.mp hu).1, min_le_left (u₀ / 2) (u₀ * δ₀ / 4)]
    set a := min u u₀
    set b := max u u₀
    have ha_ge : u₀ / 2 ≤ a := le_min hu_gt.le (half_le_self hu₀.le)
    have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hu₀) ha_ge
    have hab : a ≤ b := min_le_max
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have hba_lt : b - a < a * (δ₀ / 2) := by
      have hba_eq : b - a = |u - u₀| := by
        rw [show b = max u u₀ from rfl, show a = min u u₀ from rfl]
        rcases le_total u u₀ with hle | hge
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        · rw [max_eq_left hge, min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]
      calc b - a = |u - u₀| := hba_eq
        _ < r := hu
        _ ≤ u₀ * δ₀ / 4 := min_le_right _ _
        _ = (u₀ / 2) * (δ₀ / 2) := by ring
        _ ≤ a * (δ₀ / 2) := mul_le_mul_of_nonneg_right ha_ge (by positivity)
    have hrat_lt : (1 / a) / (1 / b) < 1 + δ₀ := by
      have hrew : (1 / a) / (1 / b) = 1 + (b - a) / a := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hdiv_lt : (b - a) / a < δ₀ / 2 := (div_lt_iff₀ ha_pos).mpr (by linarith)
      linarith
    have hdiff_le : Nat.davenportAbundancyDist b - Nat.davenportAbundancyDist a ≤
        Dynamics.upperNaturalDensity
          {n : ℕ | 1 ≤ n ∧ 1 / b ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ 1 / a} := by
      let Sa : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ a}
      let Sb : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ b}
      let Band : Set ℕ :=
        {n : ℕ | 1 ≤ n ∧ 1 / b ≤ (n.abundancyIndex : ℝ) ∧ (n.abundancyIndex : ℝ) ≤ 1 / a}
      have hsub : Sb ⊆ Sa ∪ Band := fun n ⟨hn1, hleb⟩ ↦ by
        rcases le_or_gt ((n : ℝ) / (σ 1 n : ℝ)) a with hlea | hgta
        · exact Or.inl ⟨hn1, hlea⟩
        · refine Or.inr ⟨hn1, (div_sigma_one_le_iff_abundancyIndex_ge hn1 hb_pos).mp hleb, ?_⟩
          by_contra! hgt_inv
          have hlea : (n : ℝ) / (σ 1 n : ℝ) ≤ a :=
            (div_sigma_one_le_iff_abundancyIndex_ge hn1 ha_pos).mpr hgt_inv.le
          linarith
      have hle := (Dynamics.upperNaturalDensity_mono hsub).trans
        (Dynamics.upperNaturalDensity_union_le Sa Band)
      rw [(hasAsymptoticDensity_div_sigma_one_le b).upperNaturalDensity_eq,
        (hasAsymptoticDensity_div_sigma_one_le a).upperNaturalDensity_eq] at hle
      linarith
    have habs_eq : |Nat.davenportAbundancyDist u - Nat.davenportAbundancyDist u₀| =
        Nat.davenportAbundancyDist b - Nat.davenportAbundancyDist a := by
      rcases le_total u u₀ with hle | hge
      · rw [show b = u₀ from max_eq_right hle, show a = u from min_eq_left hle,
          abs_of_nonpos (sub_nonpos.mpr (monotone_davenportAbundancyDist hle)), neg_sub]
      · rw [show b = u from max_eq_left hge, show a = u₀ from min_eq_right hge,
          abs_of_nonneg (sub_nonneg.mpr (monotone_davenportAbundancyDist hge))]
    rw [habs_eq]
    exact hdiff_le.trans_lt (hband (1 / b) (1 / a) (one_div_pos.mpr hb_pos)
      (one_div_le_one_div_of_le ha_pos hab) hrat_lt)

/-- The set of perfect numbers $\{n \in \mathbb{N} : n.\mathrm{Perfect}\}$ has asymptotic natural
density $0$. -/
theorem hasAsymptoticDensity_perfect :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | n.Perfect} 0 := by
  have hset : {n : ℕ | n.Perfect} = {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = 2} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hp ↦ ⟨hp.2, by exact_mod_cast hp.abundancyIndex_eq_two⟩, fun ⟨_, heq⟩ ↦ ?_⟩
    exact perfect_iff_abundancyIndex_eq_two.mpr (by exact_mod_cast heq)
  rw [hset]
  exact hasAsymptoticDensity_abundancyIndex_eq_zero 2

/-- The set of nondeficient positive integers $\{n \ge 1 : 2 n \le \sigma_1(n)\}$ has asymptotic
natural density `Nat.davenportAbundancyDist (1 / 2)`. -/
theorem hasAsymptoticDensity_two_mul_le_sigma_one :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ 2 * n ≤ σ 1 n}
      (Nat.davenportAbundancyDist (1 / 2)) := by
  have hset : {n : ℕ | 1 ≤ n ∧ 2 * n ≤ σ 1 n} =
      {n : ℕ | 1 ≤ n ∧ (n : ℝ) / (σ 1 n : ℝ) ≤ 1 / 2} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hn ↦ ?_
    have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) :=
      Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 n (by omega))
    rw [div_le_div_iff₀ hσ_pos zero_lt_two, one_mul, mul_comm (n : ℝ) 2]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact hasAsymptoticDensity_div_sigma_one_le (1 / 2)

/-- The set of abundant numbers `{n : ℕ | n.Abundant}` has asymptotic natural density
`Nat.davenportAbundancyDist (1 / 2)`. -/
theorem hasAsymptoticDensity_abundant :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | n.Abundant}
      (Nat.davenportAbundancyDist (1 / 2)) := by
  let ND : Set ℕ := {n : ℕ | 1 ≤ n ∧ 2 * n ≤ σ 1 n}
  let Pf : Set ℕ := {n : ℕ | n.Perfect}
  have hsub_ab : {n : ℕ | n.Abundant} ⊆ ND := fun n hn ↦ by
    have hsum := abundant_iff_sum_divisors.mp hn
    rw [← ArithmeticFunction.sigma_one_apply] at hsum
    exact ⟨hn.pos, hsum.le⟩
  have hsub_diff : ND \ Pf ⊆ {n : ℕ | n.Abundant} := fun n ⟨⟨hn1, hle⟩, hnp⟩ ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply]
    refine lt_of_le_of_ne hle fun heq ↦ hnp ?_
    exact (perfect_iff_sum_divisors_eq_two_mul hn1).mpr
      (by rw [← ArithmeticFunction.sigma_one_apply]; exact heq.symm)
  have hhi : Dynamics.upperNaturalDensity {n : ℕ | n.Abundant} ≤
      Nat.davenportAbundancyDist (1 / 2) :=
    (Dynamics.upperNaturalDensity_mono hsub_ab).trans_eq
      hasAsymptoticDensity_two_mul_le_sigma_one.upperNaturalDensity_eq
  have hlo : Nat.davenportAbundancyDist (1 / 2) ≤
      ProbabilityTheory.lowerAsymptoticDensity {n : ℕ | n.Abundant} := by
    have hsdiff := ProbabilityTheory.lowerAsymptoticDensity_sdiff_ge ND Pf
    rw [hasAsymptoticDensity_two_mul_le_sigma_one.lowerAsymptoticDensity_eq,
      hasAsymptoticDensity_perfect.upperNaturalDensity_eq, sub_zero] at hsdiff
    exact hsdiff.trans (ProbabilityTheory.lowerAsymptoticDensity_mono hsub_diff)
  have hlu := ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity {n : ℕ | n.Abundant}
  exact ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper.mpr
    ⟨le_antisymm (hlu.trans hhi) hlo, le_antisymm hhi (hlo.trans hlu)⟩

/-- `Nat.davenportAbundancyDist (1 / 2)` is strictly positive ($D(1 / 2) \ge 1 / 6 > 0$). -/
theorem davenportAbundancyDist_half_pos : 0 < Nat.davenportAbundancyDist (1 / 2) := by
  have h6 : (6 : ℕ).abundancyIndex = 2 := by
    rw [abundancyIndex_eq_sigma_one_div, show σ 1 6 = 12 by decide]; norm_num
  have hsub : (fun k ↦ 6 * k) '' {k : ℕ | 1 ≤ k} ⊆ {n : ℕ | 1 ≤ n ∧ 2 * n ≤ σ 1 n} := by
    rintro n ⟨k, hk, rfl⟩
    dsimp only [Set.mem_ofPred_eq] at hk
    have hn_pos : 0 < 6 * k := Nat.mul_pos (by decide) hk
    have hab : (2 : ℚ) ≤ (6 * k).abundancyIndex :=
      h6 ▸ abundancyIndex_le_of_dvd hn_pos.ne' (dvd_mul_right 6 k)
    rw [abundancyIndex_eq_sigma_one_div, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)] at hab
    exact ⟨hn_pos, by exact_mod_cast hab⟩
  have hm6 := PaperLib.ProbabilityTheory.HasAsymptoticDensity.image_mul (by decide : 0 < 6)
    hasAsymptoticDensity_one_le
  have hle := hm6.le_of_subset hsub hasAsymptoticDensity_two_mul_le_sigma_one
  linarith

/-- `Nat.davenportAbundancyDist (1 / 2)` is strictly less than $1$. -/
theorem davenportAbundancyDist_half_lt_one : Nat.davenportAbundancyDist (1 / 2) < 1 := by
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ 2 * n ≤ σ 1 n}
  let B : Set ℕ := {m : ℕ | 1 ≤ m ∧ Nat.Coprime m 6 ∧ (m.abundancyIndex : ℝ) < 1 + 1}
  have hB_pos : 0 < ProbabilityTheory.lowerAsymptoticDensity B :=
    exists_pos_lowerAsymptoticDensity_coprime_six_abundancy_lt zero_lt_one
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun n ⟨hn1, hle⟩ ⟨_, _, hlt⟩ ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hge : (2 : ℝ) ≤ (n.abundancyIndex : ℝ) := by
      rw [abundancyIndex_eq_sigma_one_div]; push_cast
      rw [le_div_iff₀ hn_pos]
      exact_mod_cast hle
    linarith
  have hsum := Dynamics.upperNaturalDensity_add_lowerAsymptoticDensity_le_of_hasAsymptoticDensity
    hdisj (Set.subset_univ _) ProbabilityTheory.hasAsymptoticDensity_univ
  rw [hasAsymptoticDensity_two_mul_le_sigma_one.upperNaturalDensity_eq] at hsum
  linarith

end DavenportErdos

end PaperLib.Nat
