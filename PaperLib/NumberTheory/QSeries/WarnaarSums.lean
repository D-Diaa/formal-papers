module

public import PaperLib.Analysis.QCalculus.QBinomial

import PaperLib.NumberTheory.QSeries.A2Bailey
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Warnaar's Multisum Transformation Lemmas

Warnaar's multisum transformation lemmas: finite algebraic form over arbitrary fields, the analytic
$M \to \infty$ limit on $\mathbb{C}$ for $\lVert q \rVert < 1$, and specializations to the positive
($\varepsilon = +1$) and negative ($\varepsilon = -1$) $\mathrm{A}_2$ Rogers--Ramanujan multisums
(valid at $q = 0$ as well).

## Main declarations

* `QSeries.WarnaarSums.sum_inv_qPochhammer_eq_mul_sum_qBinom`: one-variable finite algebraic
  $q$-sum transformation over any field `K`.
* `QSeries.WarnaarSums.one_sub_pow_succ_ne_zero`,
  `QSeries.WarnaarSums.exists_qPoch_qBinom_bounds`,
  `QSeries.WarnaarSums.finSnocEquiv`, `QSeries.WarnaarSums.summable_pi_fin_geom`: reusable analytic
  and `Fin`-tuple summability helpers on the open unit disk $\lVert q \rVert < 1$.
* `QSeries.WarnaarSums.hasSum_war_base`: $M \to \infty$ analytic base case on $\mathbb{C}$
  (`q ≠ 0`, `‖q‖ < 1`).
* `QSeries.WarnaarSums.prod_qBinom_eq_zero_of_not_antitone`: vanishing of $q$-binomial chains on
  non-antitone tuples.
* `QSeries.WarnaarSums.warLhsTerm`, `QSeries.WarnaarSums.warRhsTerm`,
  `QSeries.WarnaarSums.summable_warLhsTerm`, `QSeries.WarnaarSums.summable_warRhsTerm`,
  `QSeries.WarnaarSums.tsum_war_unified`: summands, summability, and unified multisum
  transformation on $\mathbb{C}$.
* `QSeries.WarnaarSums.warnaar_lemma_pos`, `QSeries.WarnaarSums.warnaar_lemma_neg_zero`,
  `QSeries.WarnaarSums.warnaar_lemma_neg`: positive- and negative-sign multisum transformations
  for all `‖q‖ < 1` (including `q = 0`), with concrete non-vacuity witnesses
  `QSeries.WarnaarSums.warnaar_lemma_neg_zero_witness_half` and
  `QSeries.WarnaarSums.warnaar_lemma_pos_witness_zero`.
-/

@[expose] public section

namespace QSeries.WarnaarSums

open QSeries.A2Bailey

/-! ### Finite algebraic identities over arbitrary fields -/

section FieldAlgebra

variable {K : Type*} [Field K]

/-- One-variable finite algebraic $q$-sum transformation: over any field `K` with `q ≠ 0` and
`1 - q ^ (n + 1) ≠ 0` for all `n : ℕ`, for every `M : ℕ` and `a b : ℤ` with `0 ≤ a + b`,
$\sum_{u=0}^M q^{u(u-a)} (q;q)_{M-u}^{-1} (q;q)_u^{-1} (q;q)_{u+b}^{-1}
= (q;q)_M^{-1} \sum_{m=0}^{a+b} q^{m(m-a)} \binom{a+b}{m}_q (q;q)_{M+m-a}^{-1}$,
with $(q;q)_n^{-1} := 0$ for $n < 0$. -/
theorem sum_inv_qPochhammer_eq_mul_sum_qBinom {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M : ℕ) (a b : ℤ) (hab : 0 ≤ a + b) :
    ∑ u ∈ Finset.range (M + 1),
      q ^ ((u : ℤ) * ((u : ℤ) - a)) * (TauCeti.qPochhammer q q (M - u))⁻¹ *
        (TauCeti.qPochhammer q q u)⁻¹ *
        (if 0 ≤ (u : ℤ) + b then (TauCeti.qPochhammer q q ((u : ℤ) + b).toNat)⁻¹ else 0) =
      (TauCeti.qPochhammer q q M)⁻¹ *
        ∑ m ∈ Finset.range ((a + b).toNat + 1),
          q ^ ((m : ℤ) * ((m : ℤ) - a)) * QAnalogue.qBinom q (a + b).toNat m *
            (if 0 ≤ (M : ℤ) + (m : ℤ) - a then
              (TauCeti.qPochhammer q q ((M : ℤ) + (m : ℤ) - a).toNat)⁻¹ else 0) := by
  set B : ℕ := (a + b).toNat
  symm; rw [Finset.mul_sum]
  have hrhs : ∀ m ∈ Finset.range (B + 1),
      (TauCeti.qPochhammer q q M)⁻¹ * (q ^ ((m : ℤ) * ((m : ℤ) - a)) * QAnalogue.qBinom q B m *
          (if 0 ≤ (M : ℤ) + (m : ℤ) - a then
            (TauCeti.qPochhammer q q ((M : ℤ) + (m : ℤ) - a).toNat)⁻¹ else 0)) =
      ∑ u ∈ Finset.range (M + 1),
        (q ^ ((u : ℤ) * ((u : ℤ) - a)) * invQPoch q ((M : ℤ) - u) * invQPoch q u) *
        (q ^ ((m : ℤ) * ((m : ℤ) + ((u : ℤ) - a))) * invQPoch q m * invQPoch q ((B : ℤ) - m) *
          invQPoch q ((m : ℤ) + ((u : ℤ) - a)) * TauCeti.qPochhammer q q B) := fun m _ ↦ by
    calc _ = (q ^ ((m : ℤ) * ((m : ℤ) - a)) * QAnalogue.qBinom q B m) *
          (invQPoch q M * invQPoch q ((M : ℤ) + ((m : ℤ) - a))) := by
          rw [invQPoch_natCast, invQPoch_def, add_sub_assoc]; ring
      _ = _ := by
        rw [← sum_invQPoch_three hq0 hq M ((m : ℤ) - a), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [qBinom_eq_qPochhammer_mul_invQPoch hq B m,
          show (u : ℤ) + ((m : ℤ) - a) = (m : ℤ) + ((u : ℤ) - a) by ring]
        have hqeq : q ^ ((m : ℤ) * ((m : ℤ) - a)) * q ^ ((u : ℤ) * ((m : ℤ) + ((u : ℤ) - a))) =
            q ^ ((u : ℤ) * ((u : ℤ) - a)) * q ^ ((m : ℤ) * ((m : ℤ) + ((u : ℤ) - a))) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
        linear_combination (invQPoch q ((M : ℤ) - u) * invQPoch q u * invQPoch q m *
          invQPoch q ((B : ℤ) - m) * invQPoch q ((m : ℤ) + ((u : ℤ) - a)) *
          TauCeti.qPochhammer q q B) * hqeq
  rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huM : u ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_invQPoch_three hq0 hq B ((u : ℤ) - a),
    show (B : ℤ) + ((u : ℤ) - a) = (u : ℤ) + b by dsimp [B]; omega,
    show (M : ℤ) - (u : ℤ) = ((M - u : ℕ) : ℤ) by omega, invQPoch_natCast, invQPoch_natCast,
    invQPoch_natCast, invQPoch_def, mul_right_comm (TauCeti.qPochhammer q q B)⁻¹,
    inv_mul_cancel₀ (qPochhammer_self_ne_zero hq B), one_mul]

end FieldAlgebra

/-! ### Analytic $M \to \infty$ base case on $\mathbb{C}$ -/

section AnalyticBase

/-- On the open unit disk `‖q‖ < 1`, every cyclotomic factor `1 - q ^ (n + 1)` is nonzero. -/
theorem one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Uniform positive upper bounds on `‖(q; q)_n⁻¹‖` and `‖qBinom q u v‖` for `‖q‖ < 1`. -/
theorem exists_qPoch_qBinom_bounds {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      (∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C) ∧
      (∀ u v : ℕ, ‖QAnalogue.qBinom q u v‖ ≤ B) := by
  have hlim := ((TauCeti.tendsto_qPochhammer hq q).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let C0 : ℝ := ‖(TauCeti.qPochhammerInf q q)⁻¹‖ + 1
  let C : ℝ := max C0 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖(TauCeti.qPochhammer q q n)⁻¹‖)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < C0) (le_max_left _ _)
  have hC : ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C := fun n ↦ by
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖(TauCeti.qPochhammer q q k)⁻¹‖)
        (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hball := hN n (by omega); rw [Real.dist_eq] at hball
      exact le_trans (by linarith [(abs_lt.mp hball).2] : ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C0)
        (le_max_left _ _)
  let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have hE_pos : 0 < E := Real.exp_pos _
  refine ⟨C, E * C * C, hC_pos, by positivity, hC, fun u v ↦ ?_⟩
  by_cases hvu : v ≤ u
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hvu, div_eq_mul_inv, mul_inv,
      norm_mul, norm_mul]
    exact (mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq u)
      (mul_le_mul (hC v) (hC (u - v)) (norm_nonneg _) hC_pos.le)
      (by positivity) hE_pos.le).trans_eq (by ring)
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hvu), norm_zero]; positivity

private lemma summable_norm_zpow_quad {q : ℂ} (hq : ‖q‖ < 1) (a : ℤ) :
    Summable fun m : ℕ ↦ ‖q ^ ((m : ℤ) * ((m : ℤ) - a))‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := Finset.range (a.natAbs + 1)) fun m hm ↦ ?_
    have : a.natAbs + 1 ≤ m := by simpa only [Finset.mem_range, not_lt] using hm
    rw [zero_zpow _ (mul_pos (by omega : (0 : ℤ) < m) (by omega)).ne', norm_zero]
  · refine summable_of_ratio_norm_eventually_le (r := ‖q‖) hq ?_
    filter_upwards [Filter.eventually_ge_atTop (a.natAbs + 1)] with m hm
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      show ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - a) =
        (m : ℤ) * ((m : ℤ) - a) + (2 * (m : ℤ) + 1 - a) by push_cast; ring,
      zpow_add₀ hq0, norm_mul]
    have hle : ‖q ^ (2 * (m : ℤ) + 1 - a)‖ ≤ ‖q‖ := by
      rw [norm_zpow, show 2 * (m : ℤ) + 1 - a = ((2 * (m : ℤ) + 1 - a).toNat : ℤ) by omega,
        zpow_natCast]
      exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The $M \to \infty$ analytic base case of Warnaar's transformation on $\mathbb{C}$: for `q ≠ 0`,
`‖q‖ < 1`, and `a b : ℤ` with `0 ≤ a + b`,
$\sum_{m=0}^\infty q^{m(m-a)} (q;q)_m^{-1} (q;q)_{m+b}^{-1}
= (q;q)_\infty^{-1} \sum_{r=0}^{a+b} q^{r(r-a)} \binom{a+b}{r}_q$. -/
theorem hasSum_war_base {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a b : ℤ) (hab : 0 ≤ a + b) :
    HasSum
      (fun m : ℕ ↦
        q ^ ((m : ℤ) * ((m : ℤ) - a)) * (TauCeti.qPochhammer q q m)⁻¹ *
          (if 0 ≤ (m : ℤ) + b then (TauCeti.qPochhammer q q ((m : ℤ) + b).toNat)⁻¹ else 0))
      ((TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ r ∈ Finset.range ((a + b).toNat + 1),
          q ^ ((r : ℤ) * ((r : ℤ) - a)) * QAnalogue.qBinom q (a + b).toNat r) := by
  obtain ⟨C, _, hC_pos, _, hC, _⟩ := exists_qPoch_qBinom_bounds hq
  let f : ℕ → ℂ := fun m ↦ q ^ ((m : ℤ) * ((m : ℤ) - a)) * (TauCeti.qPochhammer q q m)⁻¹ *
    (if 0 ≤ (m : ℤ) + b then (TauCeti.qPochhammer q q ((m : ℤ) + b).toNat)⁻¹ else 0)
  have hf_le : ∀ m : ℕ, ‖f m‖ ≤ C * C * ‖q ^ ((m : ℤ) * ((m : ℤ) - a))‖ := fun m ↦ by
    dsimp only [f]; rw [norm_mul, norm_mul]
    have : ‖if 0 ≤ (m : ℤ) + b then (TauCeti.qPochhammer q q ((m : ℤ) + b).toNat)⁻¹
        else 0‖ ≤ C := by split_ifs <;> [exact hC _; simp [hC_pos.le]]
    calc _ ≤ ‖q ^ ((m : ℤ) * ((m : ℤ) - a))‖ * C * C := by gcongr; exact hC m
      _ = _ := by ring
  let g : ℕ → ℕ → ℂ := fun M u ↦ if u ≤ M then f u * (TauCeti.qPochhammer q q (M - u))⁻¹ else 0
  have hPochInf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hInv_lim := (TauCeti.tendsto_qPochhammer hq q).inv₀ hPochInf_ne
  have htsum_lim := tendsto_tsum_of_dominated_convergence (f := g)
    (g := fun u ↦ f u * (TauCeti.qPochhammerInf q q)⁻¹)
    ((summable_norm_zpow_quad hq a).mul_left (C * C * C))
    (fun u ↦ (tendsto_const_nhds.mul (hInv_lim.comp (Filter.tendsto_sub_atTop_nat u))).congr'
      (by filter_upwards [Filter.eventually_ge_atTop u] with M hM; simp [g, hM]))
    (Filter.Eventually.of_forall fun M u ↦ by
      dsimp only [g]; split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (hf_le u) (hC (M - u)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [norm_zero]; positivity)
  have hrhs_lim : Filter.Tendsto (fun M : ℕ ↦ ∑' u : ℕ, g M u) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf q q)⁻¹ * ∑ r ∈ Finset.range ((a + b).toNat + 1),
        q ^ ((r : ℤ) * ((r : ℤ) - a)) * QAnalogue.qBinom q (a + b).toNat r *
          (TauCeti.qPochhammerInf q q)⁻¹)) := by
    simp_rw [show ∀ M : ℕ, (∑' u : ℕ, g M u) = (TauCeti.qPochhammer q q M)⁻¹ *
        ∑ r ∈ Finset.range ((a + b).toNat + 1), q ^ ((r : ℤ) * ((r : ℤ) - a)) *
          QAnalogue.qBinom q (a + b).toNat r * (if 0 ≤ (M : ℤ) + (r : ℤ) - a then
            (TauCeti.qPochhammer q q ((M : ℤ) + (r : ℤ) - a).toNat)⁻¹ else 0) from fun M ↦ by
      rw [tsum_eq_sum (s := Finset.range (M + 1)) fun u hu ↦ by
        simp [g, show ¬ u ≤ M by simpa [Finset.mem_range] using hu],
        ← sum_inv_qPochhammer_eq_mul_sum_qBinom hq0 (one_sub_pow_succ_ne_zero hq) M a b hab]
      exact Finset.sum_congr rfl fun u hu ↦ by
        simp only [g, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu), ↓reduceIte, f]; ring]
    refine hInv_lim.mul (tendsto_finsetSum _ fun r _ ↦ tendsto_const_nhds.mul ?_)
    refine (hInv_lim.comp ((Filter.tendsto_atTop_atTop
      (f := fun M : ℕ ↦ ((M : ℤ) + (r : ℤ) - a).toNat)).mpr
      fun K ↦ ⟨K + a.natAbs, fun M hM ↦ by omega⟩)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop a.natAbs] with M hM
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ (M : ℤ) + (r : ℤ) - a) h).symm
  have heq := tendsto_nhds_unique htsum_lim hrhs_lim
  rw [tsum_mul_right, ← Finset.sum_mul, ← mul_assoc] at heq
  exact (mul_right_cancel₀ (inv_ne_zero hPochInf_ne) heq) ▸
    (Summable.of_norm_bounded ((summable_norm_zpow_quad hq a).mul_left (C * C)) hf_le).hasSum

end AnalyticBase

/-! ### Vanishing of $q$-binomial chains on non-antitone tuples -/

section AntitoneChain

/-- In any commutative semiring `A`, $\prod_i \binom{m_i}{m_{i+1}}_q = 0$ if `m` is not antitone. -/
theorem prod_qBinom_eq_zero_of_not_antitone {A : Type*} [CommSemiring A] (q : A)
    {k : ℕ} {m : Fin (k + 1) → ℕ} (hm : ¬ Antitone m) :
    (∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ)) = 0 := by
  have hex : ∃ i : Fin k, m i.castSucc < m i.succ := by
    by_contra h; push Not at h; exact hm (Fin.antitone_iff_succ_le.mpr fun i ↦ h i)
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (QAnalogue.qBinom_eq_zero_of_lt q hi)

end AntitoneChain

/-! ### Unified Warnaar multisum transformation -/

section UnifiedMultisum

/-- Left-hand summand of Warnaar's unified multisum transformation: for antitone `m`,
$q^{\sum_i m_i(m_i - a_i)} (q;q)_{m_0}^{-1} (q;q)_{m_k + b}^{-1} \prod_i \binom{m_i}{m_{i+1}}_q$. -/
noncomputable def warLhsTerm (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (b : ℤ)
    (m : Fin (k + 1) → ℕ) : ℂ :=
  if Antitone m then
    q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i)) * (TauCeti.qPochhammer q q (m 0))⁻¹ *
      (if 0 ≤ (m (Fin.last k) : ℤ) + b then
        (TauCeti.qPochhammer q q ((m (Fin.last k) : ℤ) + b).toNat)⁻¹ else 0) *
      ∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ)
  else 0

/-- Explicit unfolding of `QSeries.WarnaarSums.warLhsTerm`. -/
theorem warLhsTerm_def (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (b : ℤ) (m : Fin (k + 1) → ℕ) :
    warLhsTerm q a b m =
      if Antitone m then
        q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i)) * (TauCeti.qPochhammer q q (m 0))⁻¹ *
          (if 0 ≤ (m (Fin.last k) : ℤ) + b then
            (TauCeti.qPochhammer q q ((m (Fin.last k) : ℤ) + b).toNat)⁻¹ else 0) *
          ∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ)
      else 0 := rfl

/-- `warLhsTerm` vanishes on non-antitone tuples. -/
@[simp, grind =]
theorem warLhsTerm_of_not_antitone (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (b : ℤ)
    {m : Fin (k + 1) → ℕ} (hm : ¬ Antitone m) : warLhsTerm q a b m = 0 := by
  simp [warLhsTerm_def, hm]

/-- `warLhsTerm` drops its `Antitone` guard because the $q$-binomial chain vanishes otherwise. -/
theorem warLhsTerm_eq_unrestricted (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (b : ℤ)
    (m : Fin (k + 1) → ℕ) :
    warLhsTerm q a b m =
      q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i)) * (TauCeti.qPochhammer q q (m 0))⁻¹ *
        (if 0 ≤ (m (Fin.last k) : ℤ) + b then
          (TauCeti.qPochhammer q q ((m (Fin.last k) : ℤ) + b).toNat)⁻¹ else 0) *
        ∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ) := by
  rw [warLhsTerm_def]; by_cases hm : Antitone m
  · simp [hm]
  · simp [hm, prod_qBinom_eq_zero_of_not_antitone q hm]

/-- Specialization of `warLhsTerm` at $k = 0$. -/
@[simp, grind =]
theorem warLhsTerm_zero (q : ℂ) (a : Fin 1 → ℤ) (b : ℤ) (m : Fin 1 → ℕ) :
    warLhsTerm q a b m =
      q ^ ((m 0 : ℤ) * ((m 0 : ℤ) - a 0)) * (TauCeti.qPochhammer q q (m 0))⁻¹ *
        (if 0 ≤ (m 0 : ℤ) + b then (TauCeti.qPochhammer q q ((m 0 : ℤ) + b).toNat)⁻¹ else 0) := by
  rw [warLhsTerm_eq_unrestricted]; simp [Fin.last]

/-- Right-hand summand of Warnaar's unified multisum transformation:
$q^{\sum_i m_i(m_i - a_i)} \binom{B}{m_k}_q \prod_i \binom{(a_i - a_{i+1})_+ + m_{i+1}}{m_i}_q$. -/
noncomputable def warRhsTerm (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (B : ℕ)
    (m : Fin (k + 1) → ℕ) : ℂ :=
  q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i)) * QAnalogue.qBinom q B (m (Fin.last k)) *
    ∏ i : Fin k, QAnalogue.qBinom q ((a i.castSucc - a i.succ).toNat + m i.succ) (m i.castSucc)

/-- Explicit unfolding of `QSeries.WarnaarSums.warRhsTerm`. -/
theorem warRhsTerm_def (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (B : ℕ) (m : Fin (k + 1) → ℕ) :
    warRhsTerm q a B m =
      q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i)) *
        QAnalogue.qBinom q B (m (Fin.last k)) *
        ∏ i : Fin k, QAnalogue.qBinom q ((a i.castSucc - a i.succ).toNat + m i.succ)
          (m i.castSucc) := rfl

/-- Specialization of `warRhsTerm` at $k = 0$. -/
@[simp, grind =]
theorem warRhsTerm_zero (q : ℂ) (a : Fin 1 → ℤ) (B : ℕ) (m : Fin 1 → ℕ) :
    warRhsTerm q a B m = q ^ ((m 0 : ℤ) * ((m 0 : ℤ) - a 0)) * QAnalogue.qBinom q B (m 0) := by
  simp [warRhsTerm_def, Fin.last]

/-- Finite-support bound for `warRhsTerm`: if `warRhsTerm q a B m ≠ 0`, then every entry $m_i$
is bounded by $B + \sum_{j : \mathrm{Fin}\, k} (a_j - a_{j+1})_+$. -/
theorem warRhsTerm_eq_zero_of_gt (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (B : ℕ)
    {m : Fin (k + 1) → ℕ}
    (hm : ∃ i : Fin (k + 1), B + ∑ j : Fin k, (a j.castSucc - a j.succ).toNat < m i) :
    warRhsTerm q a B m = 0 := by
  by_contra hne; rw [warRhsTerm_def] at hne
  have hlast : m (Fin.last k) ≤ B := not_lt.mp fun h ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul hne) (QAnalogue.qBinom_eq_zero_of_lt q h)
  have hstep : ∀ j : Fin k, m j.castSucc ≤ (a j.castSucc - a j.succ).toNat + m j.succ := fun j ↦
    not_lt.mp fun h ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) j (Finset.mem_univ j)
      (QAnalogue.qBinom_eq_zero_of_lt q h)
  have hbound : ∀ i : Fin (k + 1),
      m i ≤ B + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.val ≤ j.val),
        (a j.castSucc - a j.succ).toNat := fun i ↦ by
    induction hdiff : k - i.val generalizing i with
    | zero =>
      rw [show i = Fin.last k from Fin.ext (by simp [Fin.last]; omega)]
      exact hlast.trans (Nat.le_add_right _ _)
    | succ d ih =>
      let j0 : Fin k := ⟨i.val, by omega⟩
      have := ih j0.succ (by simp [j0]; omega)
      have hst : m i ≤ (a j0.castSucc - a j0.succ).toNat + m j0.succ := by
        simpa [show j0.castSucc = i from Fin.ext rfl] using hstep j0
      rw [show Finset.univ.filter (fun j : Fin k ↦ i.val ≤ j.val) =
          insert j0 (Finset.univ.filter (fun j : Fin k ↦ j0.succ.val ≤ j.val)) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, j0, Fin.ext_iff]; omega, Finset.sum_insert (by simp [j0])]
      omega
  obtain ⟨i, hi⟩ := hm; have := hbound i
  have := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter fun j : Fin k ↦ i.val ≤ j.val)
    (f := fun j : Fin k ↦ (a j.castSucc - a j.succ).toNat) fun _ ↦ Nat.zero_le _
  omega

/-- `warRhsTerm q a B` has finite support and is therefore summable for every `q : ℂ`. -/
theorem summable_warRhsTerm (q : ℂ) {k : ℕ} (a : Fin (k + 1) → ℤ) (B : ℕ) :
    Summable (warRhsTerm q a B) := by
  let N : ℕ := B + ∑ j : Fin k, (a j.castSucc - a j.succ).toNat
  refine summable_of_ne_finset_zero
    (s := Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (N + 1)) fun m hm ↦ ?_
  rw [Fintype.mem_piFinset] at hm; push Not at hm; obtain ⟨i, hi⟩ := hm
  exact warRhsTerm_eq_zero_of_gt q a B ⟨i, Nat.lt_of_succ_le (by simpa [Finset.mem_range] using hi)⟩

private lemma zpow_finset_sum {ι : Type*} {q : ℂ} (hq0 : q ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq0, ih]

/-- Equivalence splitting `Fin (n + 1) → ℕ` into `(Fin n → ℕ) × ℕ` via `Fin.init` and `Fin.snoc`.
-/
def finSnocEquiv (n : ℕ) : (Fin (n + 1) → ℕ) ≃ (Fin n → ℕ) × ℕ where
  toFun m := (Fin.init m, m (Fin.last n))
  invFun p := Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2
  left_inv m := Fin.snoc_init_self m
  right_inv p := by ext : 1 <;> simp

/-- Applying `finSnocEquiv n` returns `(Fin.init m, m (Fin.last n))`. -/
@[simp, grind =]
theorem finSnocEquiv_apply (n : ℕ) (m : Fin (n + 1) → ℕ) :
    finSnocEquiv n m = (Fin.init m, m (Fin.last n)) := rfl

/-- Applying `(finSnocEquiv n).symm` appends the last entry via `Fin.snoc`. -/
@[simp, grind =]
theorem finSnocEquiv_symm_apply (n : ℕ) (p : (Fin n → ℕ) × ℕ) :
    (finSnocEquiv n).symm p = Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 := rfl

private lemma summable_pi_fin_prod {n : ℕ} {f : Fin n → ℕ → ℝ}
    (hnn : ∀ i m, 0 ≤ f i m) (hf : ∀ i, Summable (f i)) :
    Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, f i (m i) := by
  induction n with
  | zero => exact .of_finite
  | succ n ih =>
    rw [← (finSnocEquiv n).symm.summable_iff]
    refine (summable_mul_of_summable_norm
        ((ih (fun i m ↦ hnn i.castSucc m) fun i ↦ hf i.castSucc).congr fun m ↦
          (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnn _ _)).symm)
        ((hf (Fin.last n)).congr fun u ↦ (Real.norm_of_nonneg (hnn _ u)).symm)).congr fun p ↦ ?_
    change (∏ i : Fin n, f i.castSucc (p.1 i)) * f (Fin.last n) p.2 =
      ∏ i : Fin (n + 1), f i (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 i)
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc])

/-- Multi-dimensional geometric series summability on `Fin d → ℕ` for `0 ≤ r < 1`. -/
theorem summable_pi_fin_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun m : Fin d → ℕ ↦ r ^ (∑ i : Fin d, m i) :=
  (summable_pi_fin_prod (f := fun _ k ↦ r ^ k) (fun _ k ↦ pow_nonneg hr0 k)
    (fun _ ↦ summable_geometric_of_lt_one hr0 hr1)).congr
    fun m ↦ (Finset.prod_pow_eq_pow_sum Finset.univ m r)

private lemma tsum_snoc_left {n : ℕ} {f : (Fin (n + 1) → ℕ) → ℂ} (hf : Summable f) :
    (∑' m : Fin (n + 1) → ℕ, f m) =
      ∑' m' : Fin n → ℕ, ∑' u : ℕ, f (Fin.snoc (α := fun _ ↦ ℕ) m' u) := by
  let e := (finSnocEquiv n).symm
  have hp : Summable fun p : (Fin n → ℕ) × ℕ ↦ f (e p) := hf.comp_injective e.injective
  rw [← e.tsum_eq f, hp.tsum_prod' fun m' ↦ hp.comp_injective (Prod.mk_right_injective m')]; rfl

/-- Absolute summability of `warLhsTerm q a b` for `‖q‖ < 1`. -/
theorem summable_norm_warLhsTerm {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ}
    (a : Fin (k + 1) → ℤ) (b : ℤ) :
    Summable fun m : Fin (k + 1) → ℕ ↦ ‖warLhsTerm q a b m‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    let A : ℕ := ∑ i : Fin (k + 1), (a i).natAbs
    refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin (k + 1) ↦
      Finset.range ((k + 1) * A ^ 2 + A + 2)) fun m hm ↦ ?_
    rw [Fintype.mem_piFinset] at hm; push Not at hm; obtain ⟨i0, hi0⟩ := hm
    have hgt : ((k + 1 : ℕ) : ℤ) * (A : ℤ) ^ 2 + (A : ℤ) + 1 < (m i0 : ℤ) := by
      have : (k + 1) * A ^ 2 + A + 2 ≤ m i0 := by simpa [Finset.mem_range] using hi0
      exact_mod_cast (by omega : (k + 1) * A ^ 2 + A + 1 < m i0)
    have hai : ∀ i, a i ≤ (A : ℤ) := fun i ↦ by
      have := Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ (a j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    have hge : ∀ i, -((A : ℤ) ^ 2) ≤ (m i : ℤ) * ((m i : ℤ) - a i) := fun i ↦ by
      have := hai i; nlinarith [sq_nonneg (2 * (m i : ℤ) - (A : ℤ)), Nat.cast_nonneg (α := ℤ) (m i)]
    have hpos : (0 : ℤ) < ∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - a i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h1 : -((k : ℤ) * (A : ℤ) ^ 2) ≤ ∑ i ∈ Finset.univ.erase i0,
          (m i : ℤ) * ((m i : ℤ) - a i) :=
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ i0)] :
          -((k : ℤ) * (A : ℤ) ^ 2) = ∑ _i ∈ Finset.univ.erase i0, -((A : ℤ) ^ 2)).trans_le
          (Finset.sum_le_sum fun i _ ↦ hge i)
      have := hai i0
      have : (1 : ℤ) ≤ (m i0 : ℤ) - a i0 := by nlinarith
      have : ((k + 1 : ℕ) : ℤ) * (A : ℤ) ^ 2 = (k : ℤ) * (A : ℤ) ^ 2 + (A : ℤ) ^ 2 := by
        push_cast; ring
      nlinarith
    rw [warLhsTerm_eq_unrestricted, zero_zpow _ hpos.ne']; simp
  · obtain ⟨C, B, hC_pos, hB_pos, hC, hbin⟩ := exists_qPoch_qBinom_bounds hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_pi_fin_prod (f := fun i u ↦ ‖q ^ ((u : ℤ) * ((u : ℤ) - a i))‖)
        (fun _ _ ↦ norm_nonneg _) fun i ↦ summable_norm_zpow_quad hq (a i)).mul_left
        (C * C * B ^ k))
    rw [warLhsTerm_def]; by_cases hm : Antitone m
    · simp only [hm, ↓reduceIte, norm_mul, norm_prod, zpow_finset_sum hq0]
      have hbnd : ‖if 0 ≤ (m (Fin.last k) : ℤ) + b then
          (TauCeti.qPochhammer q q ((m (Fin.last k) : ℤ) + b).toNat)⁻¹ else 0‖ ≤ C := by
        split_ifs <;> [exact hC _; simp [hC_pos.le]]
      have hP : 0 ≤ ∏ i : Fin (k + 1), ‖q ^ ((m i : ℤ) * ((m i : ℤ) - a i))‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hpb : (∏ i : Fin k, ‖QAnalogue.qBinom q (m i.castSucc) (m i.succ)‖) ≤ B ^ k :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hbin _ _)).trans_eq (by simp)
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hC (m 0)) hP) hbnd (norm_nonneg _)
        (mul_nonneg hP hC_pos.le)) hpb (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    · simp only [hm, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Summability of `warLhsTerm q a b` for `‖q‖ < 1`. -/
theorem summable_warLhsTerm {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ}
    (a : Fin (k + 1) → ℤ) (b : ℤ) : Summable (warLhsTerm q a b) :=
  (summable_norm_warLhsTerm hq a b).of_norm

private lemma tsum_snoc_warLhsTerm_eq_sum {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℕ}
    (a : Fin (k + 2) → ℤ) (b : ℤ) (hab : 0 ≤ a (Fin.last (k + 1)) + b) (m' : Fin (k + 1) → ℕ) :
    (∑' u : ℕ, warLhsTerm q a b (Fin.snoc (α := fun _ ↦ ℕ) m' u)) =
      ∑ r ∈ Finset.range ((a (Fin.last (k + 1)) + b).toNat + 1),
        (q ^ ((r : ℤ) * ((r : ℤ) - a (Fin.last (k + 1)))) *
          QAnalogue.qBinom q (a (Fin.last (k + 1)) + b).toNat r) *
          warLhsTerm q (Fin.init a) ((r : ℤ) - a (Fin.last (k + 1))) m' := by
  by_cases hm' : Antitone m'
  · let M : ℕ := m' (Fin.last k)
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun u hu ↦ by
        rw [warLhsTerm_eq_unrestricted, Finset.prod_eq_zero (Finset.mem_univ (Fin.last k)) (by
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          exact QAnalogue.qBinom_eq_zero_of_lt q (by simpa [Finset.mem_range] using hu)), mul_zero],
      Finset.sum_congr rfl fun (u : ℕ) hu ↦ show warLhsTerm q a b (Fin.snoc (α := fun _ ↦ ℕ) m' u) =
          (q ^ (∑ i : Fin (k + 1), (m' i : ℤ) * ((m' i : ℤ) - a i.castSucc)) *
            (TauCeti.qPochhammer q q (m' 0))⁻¹ *
            (∏ i : Fin k, QAnalogue.qBinom q (m' i.castSucc) (m' i.succ)) *
            TauCeti.qPochhammer q q M) *
          (q ^ ((u : ℤ) * ((u : ℤ) - a (Fin.last (k + 1)))) *
            (TauCeti.qPochhammer q q (M - u))⁻¹ * (TauCeti.qPochhammer q q u)⁻¹ *
            (if 0 ≤ (u : ℤ) + b then
              (TauCeti.qPochhammer q q ((u : ℤ) + b).toNat)⁻¹ else 0)) from by
        rw [warLhsTerm_eq_unrestricted, Fin.sum_univ_castSucc, Fin.snoc_last, zpow_add₀ hq0,
          Fin.prod_univ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc,
          Finset.sum_congr rfl (fun i _ ↦ by rw [Fin.snoc_castSucc]),
          Finset.prod_congr rfl (fun i _ ↦ by
            rw [Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc from rfl,
              Fin.snoc_castSucc]),
          show Fin.snoc (α := fun _ ↦ ℕ) m' u 0 = m' 0 by
            simpa only [Fin.castSucc_zero] using
              Fin.snoc_castSucc (α := fun _ ↦ ℕ) u m' (0 : Fin (k + 1)),
          QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)), div_eq_mul_inv, mul_inv]
        dsimp only [M]; ring,
      ← Finset.mul_sum,
      sum_inv_qPochhammer_eq_mul_sum_qBinom hq0 (one_sub_pow_succ_ne_zero hq) M
        (a (Fin.last (k + 1))) b hab,
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [warLhsTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
      show (M : ℤ) + (r : ℤ) - a (Fin.last (k + 1)) =
        (m' (Fin.last k) : ℤ) + ((r : ℤ) - a (Fin.last (k + 1))) by dsimp [M]; ring]
    change (q ^ (∑ i : Fin (k + 1), (m' i : ℤ) * ((m' i : ℤ) - Fin.init a i)) *
        (TauCeti.qPochhammer q q (m' 0))⁻¹ *
        (∏ i : Fin k, QAnalogue.qBinom q (m' i.castSucc) (m' i.succ)) *
        TauCeti.qPochhammer q q M * (TauCeti.qPochhammer q q M)⁻¹) * _ = _
    rw [mul_assoc _ (TauCeti.qPochhammer q q M),
      mul_inv_cancel₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq M), mul_one]; ring
  · have hnot : ∀ u : ℕ, ¬ Antitone (Fin.snoc (α := fun _ ↦ ℕ) m' u) := fun _ h ↦
      hm' fun _ _ hij ↦ by
        simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_le_castSucc_iff.mpr hij)
    simp [hm', hnot]

/-- Unified Warnaar multisum transformation: for `q ≠ 0`, `‖q‖ < 1`, antitone `a : Fin (k + 1) → ℤ`,
and `0 ≤ a (Fin.last k) + b`,
$\sum_m \mathrm{warLhsTerm}(q,a,b,m) = (q;q)_\infty^{-1}
\sum_m \mathrm{warRhsTerm}(q,a,(a_k+b)_+,m)$. -/
theorem tsum_war_unified {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : Antitone a) (b : ℤ) (hab : 0 ≤ a (Fin.last k) + b) :
    ∑' m : Fin (k + 1) → ℕ, warLhsTerm q a b m =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' m : Fin (k + 1) → ℕ, warRhsTerm q a (a (Fin.last k) + b).toNat m := by
  induction k generalizing b with
  | zero =>
    let e0 : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
    rw [← e0.tsum_eq (warLhsTerm q a b), ← e0.tsum_eq (warRhsTerm q a (a (Fin.last 0) + b).toNat),
      show (fun m : ℕ ↦ warLhsTerm q a b (e0 m)) = fun m : ℕ ↦ q ^ ((m : ℤ) * ((m : ℤ) - a 0)) *
          (TauCeti.qPochhammer q q m)⁻¹ * (if 0 ≤ (m : ℤ) + b then
            (TauCeti.qPochhammer q q ((m : ℤ) + b).toNat)⁻¹ else 0) from
        funext fun m ↦ by rw [warLhsTerm_zero]; rfl,
      (hasSum_war_base hq0 hq (a 0) b hab).tsum_eq,
      tsum_eq_sum (s := Finset.range ((a 0 + b).toNat + 1)) fun r hr ↦ by
        simp [e0, Fin.last,
          QAnalogue.qBinom_eq_zero_of_lt q (by simpa [Finset.mem_range] using hr)]]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by simp [e0, Fin.last])
  | succ k ih =>
    set B : ℕ := (a (Fin.last (k + 1)) + b).toNat
    rw [tsum_snoc_left (summable_warLhsTerm hq a b)]
    simp_rw [tsum_snoc_warLhsTerm_eq_sum hq0 hq a b hab]
    rw [Summable.tsum_finsetSum (f := fun (r : ℕ) (m' : Fin (k + 1) → ℕ) ↦
        (q ^ ((r : ℤ) * ((r : ℤ) - a (Fin.last (k + 1)))) * QAnalogue.qBinom q B r) *
          warLhsTerm q (Fin.init a) ((r : ℤ) - a (Fin.last (k + 1))) m') fun r _ ↦
        (summable_warLhsTerm hq (Fin.init a) ((r : ℤ) - a (Fin.last (k + 1)))).mul_left _]
    have ha_init : Antitone (Fin.init a) := fun _ _ hij ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [Finset.sum_congr rfl fun r _ ↦ by
        have hle : a (Fin.last (k + 1)) ≤ a (Fin.last k).castSucc := ha (Fin.le_last _)
        have hab_r : 0 ≤ Fin.init a (Fin.last k) + ((r : ℤ) - a (Fin.last (k + 1))) := by
          change 0 ≤ a (Fin.last k).castSucc + ((r : ℤ) - a (Fin.last (k + 1))); omega
        change _ = (TauCeti.qPochhammerInf q q)⁻¹ *
          ∑' m' : Fin (k + 1) → ℕ, warRhsTerm q a B (Fin.snoc (α := fun _ ↦ ℕ) m' r)
        rw [tsum_mul_left, ih (Fin.init a) ha_init ((r : ℤ) - a (Fin.last (k + 1))) hab_r,
          mul_left_comm, ← tsum_mul_left]
        refine congrArg _ (tsum_congr fun m' ↦ ?_)
        rw [warRhsTerm_def, warRhsTerm_def]
        conv_rhs =>
          rw [Fin.sum_univ_castSucc, Fin.snoc_last, zpow_add₀ hq0,
            Fin.prod_univ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc,
            Finset.sum_congr rfl (fun i _ ↦ by rw [Fin.snoc_castSucc]),
            Finset.prod_congr rfl (fun i _ ↦ by
              rw [Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc from rfl,
                Fin.snoc_castSucc])]
        rw [show (Fin.init a (Fin.last k) + ((r : ℤ) - a (Fin.last (k + 1)))).toNat =
            (a (Fin.last k).castSucc - a (Fin.last (k + 1))).toNat + r by
            change (a (Fin.last k).castSucc + ((r : ℤ) - a (Fin.last (k + 1)))).toNat = _; omega]
        change _ = (q ^ (∑ i : Fin (k + 1), (m' i : ℤ) * ((m' i : ℤ) - Fin.init a i)) * _) * _ *
          ((∏ i : Fin k, QAnalogue.qBinom q
            ((Fin.init a i.castSucc - Fin.init a i.succ).toNat + m' i.succ) (m' i.castSucc)) * _)
        ring,
      ← Finset.mul_sum]; congr 1
    let eSwap := (Equiv.prodComm ℕ (Fin (k + 1) → ℕ)).trans (finSnocEquiv (k + 1)).symm
    have hsum_rhs : Summable fun p : ℕ × (Fin (k + 1) → ℕ) ↦ warRhsTerm q a B (eSwap p) :=
      (summable_warRhsTerm q a B).comp_injective eSwap.injective
    rw [← eSwap.tsum_eq (warRhsTerm q a B),
      hsum_rhs.tsum_prod' fun r ↦ hsum_rhs.comp_injective (Prod.mk_right_injective r)]
    refine (tsum_eq_sum (s := Finset.range (B + 1)) fun r hr ↦ ?_).symm
    have h0 : ∀ m' : Fin (k + 1) → ℕ, warRhsTerm q a B (Fin.snoc (α := fun _ ↦ ℕ) m' r) = 0 :=
      fun _ ↦ by
        rw [warRhsTerm_def, Fin.snoc_last,
          QAnalogue.qBinom_eq_zero_of_lt q (by simpa [Finset.mem_range] using hr), mul_zero,
          zero_mul]
    simp [h0]

end UnifiedMultisum

/-! ### Positive- and negative-sign multisum specializations -/

section WarnaarSpecializations

private lemma nat_quad_eq_int (m n s : ℕ) :
    ((m ^ 2 + n ^ 2 + s * m - m * n : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) - ((n : ℤ) - (s : ℤ))) + (n : ℤ) ^ 2 := by
  have hle : m * n ≤ m ^ 2 + n ^ 2 + s * m := by
    have : m * n ≤ m ^ 2 + n ^ 2 := by zify; nlinarith [sq_nonneg ((m : ℤ) - (n : ℤ))]
    omega
  zify [hle]; ring

private lemma nat_quad_eq_zero_iff (m n s : ℕ) :
    m ^ 2 + n ^ 2 + s * m - m * n = 0 ↔ m = 0 ∧ n = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn⟩ ↦ by subst hm hn; simp⟩
  have hz : ((m ^ 2 + n ^ 2 + s * m - m * n : ℕ) : ℤ) = 0 := by exact_mod_cast h
  rw [nat_quad_eq_int] at hz
  have : (0 : ℤ) ≤ 2 * (s : ℤ) * (m : ℤ) := by positivity
  have hm0 : (m : ℤ) ^ 2 = 0 := by nlinarith [sq_nonneg ((m : ℤ) - (n : ℤ)), sq_nonneg (n : ℤ)]
  have hn0 : (n : ℤ) ^ 2 = 0 := by nlinarith [sq_nonneg ((m : ℤ) - (n : ℤ)), sq_nonneg (m : ℤ)]
  exact ⟨by exact_mod_cast sq_eq_zero_iff.mp hm0, by exact_mod_cast sq_eq_zero_iff.mp hn0⟩

private lemma zero_pow_sum_quad_eq_zero_of_ne {k : ℕ} (n : Fin (k + 1) → ℕ) (s : ℕ)
    (m : Fin (k + 1) → ℕ) (h : m ≠ 0 ∨ n ≠ 0) :
    (0 : ℂ) ^ (∑ i : Fin (k + 1), (m i ^ 2 + n i ^ 2 + s * m i - m i * n i)) = 0 := by
  refine zero_pow fun hzero ↦ ?_
  have hall : ∀ i, m i = 0 ∧ n i = 0 := fun i ↦
    (nat_quad_eq_zero_iff (m i) (n i) s).mp (Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i))
  exact h.elim (fun hm ↦ hm (funext fun i ↦ (hall i).1)) (fun hn ↦ hn (funext fun i ↦ (hall i).2))

private lemma pow_sum_quad_eq_mul_zpow {q : ℂ} (hq0 : q ≠ 0) {k : ℕ}
    (m n : Fin (k + 1) → ℕ) (s : ℕ) :
    q ^ (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) =
      q ^ (∑ i : Fin (k + 1), (n i) ^ 2) *
        q ^ (∑ i : Fin (k + 1), (m i : ℤ) * ((m i : ℤ) - ((n i : ℤ) - (s : ℤ)))) := by
  rw [← zpow_natCast q _, ← zpow_natCast q (∑ i, (n i) ^ 2), ← zpow_add₀ hq0]
  congr 1; push_cast; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nat_quad_eq_int, add_comm]

private lemma tsum_warRhsTerm_quad {q : ℂ} (hq0 : q ≠ 0) {k : ℕ}
    (n : Fin (k + 1) → ℕ) (hn : Antitone n) (s B : ℕ) :
    (∑' m : Fin (k + 1) → ℕ,
        q ^ (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
          QAnalogue.qBinom q B (m (Fin.last k)) *
          ∏ i : Fin k, QAnalogue.qBinom q (n i.castSucc - n i.succ + m i.succ) (m i.castSucc)) =
      q ^ (∑ i : Fin (k + 1), (n i) ^ 2) *
        ∑' m : Fin (k + 1) → ℕ, warRhsTerm q (fun i ↦ (n i : ℤ) - s) B m := by
  rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [warRhsTerm_def, pow_sum_quad_eq_mul_zpow hq0 m n s,
    show (∏ i : Fin k, QAnalogue.qBinom q
        ((((n i.castSucc : ℤ) - s) - ((n i.succ : ℤ) - s)).toNat + m i.succ) (m i.castSucc)) =
        ∏ i : Fin k, QAnalogue.qBinom q (n i.castSucc - n i.succ + m i.succ) (m i.castSucc) from
      Finset.prod_congr rfl fun i _ ↦ by have := hn (Fin.castSucc_le_succ i); congr 2; omega]
  ring

/-- Positive-sign multisum transformation ($\varepsilon = +1$, valid for all `‖q‖ < 1` including
`q = 0`) for any shift $s \in \mathbb{N}$ and antitone $n : \mathrm{Fin}\,(k+1) \to \mathbb{N}$. -/
theorem warnaar_lemma_pos {q : ℂ} (hq : ‖q‖ < 1) (s : ℕ) {k : ℕ}
    (n : Fin (k + 1) → ℕ) (hn : Antitone n) :
    TauCeti.qPochhammerInf q q *
      ∑' m : Fin (k + 1) → ℕ,
        q ^ (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
          (TauCeti.qPochhammer q q (m 0))⁻¹ *
          (TauCeti.qPochhammer q q (m (Fin.last k) + n (Fin.last k) + s))⁻¹ *
          ∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ) =
      ∑' m : Fin (k + 1) → ℕ,
        q ^ (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
          QAnalogue.qBinom q (2 * n (Fin.last k)) (m (Fin.last k)) *
          ∏ i : Fin k, QAnalogue.qBinom q (n i.castSucc - n i.succ + m i.succ) (m i.castSucc) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_left, one_mul,
      tsum_eq_single 0 fun m hm ↦ by rw [zero_pow_sum_quad_eq_zero_of_ne n s m (Or.inl hm)]; simp,
      tsum_eq_single 0 fun m hm ↦ by rw [zero_pow_sum_quad_eq_zero_of_ne n s m (Or.inl hm)]; simp]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [zero_pow_sum_quad_eq_zero_of_ne n s 0 (Or.inr hn0)]; simp
  · let a : Fin (k + 1) → ℤ := fun i ↦ (n i : ℤ) - (s : ℤ)
    let b : ℤ := (n (Fin.last k) : ℤ) + (s : ℤ)
    have hunified := tsum_war_unified hq0 hq a (fun _ _ h ↦ by dsimp [a]; have := hn h; omega) b
      (by dsimp only [a, b]; omega)
    rw [show (a (Fin.last k) + b).toNat = 2 * n (Fin.last k) by dsimp only [a, b]; omega]
      at hunified
    rw [show (∑' m : Fin (k + 1) → ℕ,
          q ^ (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
            (TauCeti.qPochhammer q q (m 0))⁻¹ *
            (TauCeti.qPochhammer q q (m (Fin.last k) + n (Fin.last k) + s))⁻¹ *
            ∏ i : Fin k, QAnalogue.qBinom q (m i.castSucc) (m i.succ)) =
          q ^ (∑ i : Fin (k + 1), (n i) ^ 2) * ∑' m : Fin (k + 1) → ℕ, warLhsTerm q a b m by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
          rw [warLhsTerm_eq_unrestricted,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp only [b]; omega) h),
            show ((m (Fin.last k) : ℤ) + b).toNat = m (Fin.last k) + n (Fin.last k) + s by
              dsimp only [b]; omega, pow_sum_quad_eq_mul_zpow hq0 m n s]; dsimp only [a]; ring,
      tsum_warRhsTerm_quad hq0 n hn s (2 * n (Fin.last k)), hunified]
    linear_combination (q ^ (∑ i : Fin (k + 1), (n i) ^ 2) *
      ∑' m : Fin (k + 1) → ℕ, warRhsTerm q a (2 * n (Fin.last k)) m) *
        mul_inv_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Negative-sign base multisum identity ($\varepsilon = -1$, $k = 0$): for any `‖q‖ < 1`
(including `q = 0`) and `s n : ℕ`,
$(q;q)_\infty \sum_{m=0}^\infty q^{m^2 + m n + n^2 + s m} (q;q)_m^{-1} (q;q)_{m+n+s}^{-1}
= q^{n^2}$. -/
theorem warnaar_lemma_neg_zero {q : ℂ} (hq : ‖q‖ < 1) (s n : ℕ) :
    TauCeti.qPochhammerInf q q *
      ∑' m : ℕ,
        q ^ (m ^ 2 + m * n + n ^ 2 + s * m) * (TauCeti.qPochhammer q q m)⁻¹ *
          (TauCeti.qPochhammer q q (m + n + s))⁻¹ =
      q ^ (n ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_left, one_mul, tsum_eq_single 0 fun m hm ↦ by
      have : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) 2; rw [zero_pow (by omega)]; simp]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [zero_pow (show n ^ 2 ≠ 0 by positivity)]
  · have htsum := (hasSum_war_base hq0 hq (-((n : ℤ) + (s : ℤ))) ((n : ℤ) + (s : ℤ))
      (by omega)).tsum_eq
    rw [show (-((n : ℤ) + (s : ℤ)) + ((n : ℤ) + (s : ℤ))).toNat = 0 by omega] at htsum
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul,
      zpow_zero, QAnalogue.qBinom_zero_right, mul_one] at htsum
    rw [show (∑' m : ℕ, q ^ (m ^ 2 + m * n + n ^ 2 + s * m) * (TauCeti.qPochhammer q q m)⁻¹ *
          (TauCeti.qPochhammer q q (m + n + s))⁻¹) = q ^ (n ^ 2) * ∑' m : ℕ,
            q ^ ((m : ℤ) * ((m : ℤ) - -((n : ℤ) + (s : ℤ)))) * (TauCeti.qPochhammer q q m)⁻¹ *
              (if 0 ≤ (m : ℤ) + ((n : ℤ) + (s : ℤ)) then
                (TauCeti.qPochhammer q q ((m : ℤ) + ((n : ℤ) + (s : ℤ))).toNat)⁻¹ else 0) by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            show ((m : ℤ) + ((n : ℤ) + (s : ℤ))).toNat = m + n + s by omega,
            show q ^ (m ^ 2 + m * n + n ^ 2 + s * m) =
              q ^ (n ^ 2) * q ^ ((m : ℤ) * ((m : ℤ) - -((n : ℤ) + (s : ℤ)))) by
              rw [← zpow_natCast q _, ← zpow_natCast q (n ^ 2), ← zpow_add₀ hq0]
              congr 1; push_cast; ring]; ring, htsum]
    linear_combination q ^ (n ^ 2) *
      mul_inv_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Negative-sign multisum transformation ($\varepsilon = -1$, rank $k + 2 \ge 2$, valid for all
`‖q‖ < 1` including `q = 0`) for any shift $s \in \mathbb{N}$ and antitone
$n : \mathrm{Fin}\,(k+2) \to \mathbb{N}$. -/
theorem warnaar_lemma_neg {q : ℂ} (hq : ‖q‖ < 1) (s : ℕ) {k : ℕ}
    (n : Fin (k + 2) → ℕ) (hn : Antitone n) :
    TauCeti.qPochhammerInf q q *
      ∑' m : Fin (k + 2) → ℕ,
        q ^ (2 * m (Fin.last (k + 1)) * n (Fin.last (k + 1)) +
              ∑ i : Fin (k + 2), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
          (TauCeti.qPochhammer q q (m 0))⁻¹ *
          (TauCeti.qPochhammer q q (m (Fin.last (k + 1)) + n (Fin.last (k + 1)) + s))⁻¹ *
          ∏ i : Fin (k + 1), QAnalogue.qBinom q (m i.castSucc) (m i.succ) =
      q ^ ((n (Fin.last (k + 1))) ^ 2) *
        ∑' m : Fin (k + 1) → ℕ,
          q ^ (∑ i : Fin (k + 1),
                ((m i) ^ 2 + (n i.castSucc) ^ 2 + s * m i - m i * n i.castSucc)) *
            QAnalogue.qBinom q (n (Fin.last k).castSucc + n (Fin.last (k + 1))) (m (Fin.last k)) *
            ∏ i : Fin k,
              QAnalogue.qBinom q (n i.castSucc.castSucc - n i.succ.castSucc + m i.succ)
                (m i.castSucc) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_left, one_mul,
      tsum_eq_single 0 fun m hm ↦ by
        rw [pow_add, zero_pow_sum_quad_eq_zero_of_ne n s m (Or.inl hm)]; simp,
      tsum_eq_single 0 fun m hm ↦ by
        have h0 := zero_pow_sum_quad_eq_zero_of_ne (Fin.init n) s m (Or.inl hm)
        dsimp only [Fin.init] at h0; rw [h0]; simp]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [pow_add, zero_pow_sum_quad_eq_zero_of_ne n s 0 (Or.inr hn0), mul_zero, zero_mul,
        zero_mul, zero_mul]
      by_cases hlast : n (Fin.last (k + 1)) = 0
      · have h0 := zero_pow_sum_quad_eq_zero_of_ne (Fin.init n) s 0 (Or.inr fun hi ↦ hn0 <|
          funext fun i ↦ Fin.lastCases hlast (fun j ↦ congrFun hi j) i)
        dsimp only [Fin.init] at h0; rw [h0]; simp
      · rw [zero_pow (by positivity), zero_mul]
  · let aInit : Fin (k + 1) → ℤ := fun i ↦ (n i.castSucc : ℤ) - (s : ℤ)
    let b : ℤ := (n (Fin.last (k + 1)) : ℤ) + (s : ℤ)
    let aFull : Fin (k + 2) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) aInit (-b)
    have hnInit : Antitone (Fin.init n) := fun _ _ h ↦ hn (Fin.castSucc_le_castSucc_iff.mpr h)
    have hcollapse : (∑' m : Fin (k + 2) → ℕ, warLhsTerm q aFull b m) =
        ∑' m' : Fin (k + 1) → ℕ, warLhsTerm q aInit b m' := by
      rw [tsum_snoc_left (summable_warLhsTerm hq aFull b)]
      exact tsum_congr fun m' ↦ by
        rw [tsum_snoc_warLhsTerm_eq_sum hq0 hq aFull b (by simp [aFull]) m']; simp [aFull]
    have hunified := tsum_war_unified hq0 hq aInit
      (fun _ _ h ↦ by dsimp [aInit]; have := hn (Fin.castSucc_le_castSucc_iff.mpr h); omega) b
      (by dsimp only [aInit, b]; omega)
    rw [show (aInit (Fin.last k) + b).toNat = n (Fin.last k).castSucc + n (Fin.last (k + 1)) by
      dsimp only [aInit, b]; omega] at hunified
    have hlhs : (∑' m : Fin (k + 2) → ℕ,
        q ^ (2 * m (Fin.last (k + 1)) * n (Fin.last (k + 1)) +
              ∑ i : Fin (k + 2), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) *
          (TauCeti.qPochhammer q q (m 0))⁻¹ *
          (TauCeti.qPochhammer q q (m (Fin.last (k + 1)) + n (Fin.last (k + 1)) + s))⁻¹ *
          ∏ i : Fin (k + 1), QAnalogue.qBinom q (m i.castSucc) (m i.succ)) =
        q ^ (∑ i : Fin (k + 2), (n i) ^ 2) * ∑' m : Fin (k + 2) → ℕ, warLhsTerm q aFull b m := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [warLhsTerm_eq_unrestricted,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp only [b]; omega) h),
        show ((m (Fin.last (k + 1)) : ℤ) + b).toNat =
          m (Fin.last (k + 1)) + n (Fin.last (k + 1)) + s by dsimp only [b]; omega,
        show q ^ (2 * m (Fin.last (k + 1)) * n (Fin.last (k + 1)) +
              ∑ i : Fin (k + 2), ((m i) ^ 2 + (n i) ^ 2 + s * m i - m i * n i)) =
            q ^ (∑ i : Fin (k + 2), (n i) ^ 2) *
              q ^ (∑ i : Fin (k + 2), (m i : ℤ) * ((m i : ℤ) - aFull i)) by
          rw [← zpow_natCast q _, ← zpow_natCast q (∑ i, (n i) ^ 2), ← zpow_add₀ hq0]
          congr 1; push_cast
          rw [Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1),
            Fin.sum_univ_castSucc (n := k + 1),
            show ∑ i : Fin (k + 1), (((m i.castSucc) ^ 2 + (n i.castSucc) ^ 2 +
                s * m i.castSucc - m i.castSucc * n i.castSucc : ℕ) : ℤ) =
              ∑ i : Fin (k + 1), (((n i.castSucc) ^ 2 : ℤ) +
                (m i.castSucc : ℤ) * ((m i.castSucc : ℤ) - aFull i.castSucc)) from
              Finset.sum_congr rfl fun i _ ↦ by
                rw [show aFull i.castSucc = (n i.castSucc : ℤ) - s by simp [aFull, aInit],
                  nat_quad_eq_int, add_comm],
            Finset.sum_add_distrib, nat_quad_eq_int, show aFull (Fin.last (k + 1)) = -b by
              simp [aFull]]
          dsimp only [b]; ring]
      ring
    have hrhs := tsum_warRhsTerm_quad hq0 (Fin.init n) hnInit s
      (n (Fin.last k).castSucc + n (Fin.last (k + 1)))
    dsimp only [Fin.init] at hrhs
    rw [hlhs, hrhs, hcollapse, hunified, Fin.sum_univ_castSucc, pow_add]
    linear_combination (q ^ ((n (Fin.last (k + 1))) ^ 2) *
      q ^ (∑ i : Fin (k + 1), (n i.castSucc) ^ 2) *
      ∑' m : Fin (k + 1) → ℕ,
        warRhsTerm q aInit (n (Fin.last k).castSucc + n (Fin.last (k + 1))) m) *
        mul_inv_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

end WarnaarSpecializations

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `warnaar_lemma_neg_zero` at $q = 1 / 2$, $s = 0$, $n = 1$. -/
theorem warnaar_lemma_neg_zero_witness_half :
    TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) *
      ∑' m : ℕ, (1 / 2 : ℂ) ^ (m ^ 2 + m * 1 + 1 ^ 2 + 0 * m) *
        (TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) m)⁻¹ *
        (TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) (m + 1 + 0))⁻¹ = (1 / 2 : ℂ) := by
  simpa using warnaar_lemma_neg_zero (q := (1 / 2 : ℂ)) (by norm_num) 0 1

/-- Concrete non-vacuity witness for `warnaar_lemma_pos` at $q = 0$, $k = 0$, $s = 0$, $n = 0$. -/
theorem warnaar_lemma_pos_witness_zero :
    TauCeti.qPochhammerInf (0 : ℂ) 0 *
      ∑' m : Fin 1 → ℕ, (0 : ℂ) ^ (∑ i : Fin 1, ((m i) ^ 2 + ((0 : Fin 1 → ℕ) i) ^ 2 + 0 * m i -
          m i * (0 : Fin 1 → ℕ) i)) * (TauCeti.qPochhammer (0 : ℂ) 0 (m 0))⁻¹ *
        (TauCeti.qPochhammer (0 : ℂ) 0 (m (Fin.last 0) + (0 : Fin 1 → ℕ) (Fin.last 0) + 0))⁻¹ *
        ∏ i : Fin 0, QAnalogue.qBinom (0 : ℂ) (m i.castSucc) (m i.succ) = 1 := by
  rw [warnaar_lemma_pos (by norm_num) 0 (0 : Fin 1 → ℕ) antitone_const,
    tsum_eq_single (0 : Fin 1 → ℕ) fun m hm ↦ by
      rw [zero_pow_sum_quad_eq_zero_of_ne (0 : Fin 1 → ℕ) 0 m (Or.inl hm)]; simp]
  simp

end Witnesses

end QSeries.WarnaarSums
