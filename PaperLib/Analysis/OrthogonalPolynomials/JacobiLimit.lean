module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import PaperLib.Analysis.Polynomial.EulerRayleigh

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Szegő Jacobi-to-Laguerre Limit and the Gupta–Muldoon Laguerre Zero Bound

This module establishes the classical Szegő asymptotic limit from Jacobi polynomials to generalized
Laguerre polynomials, deduces convergence of all rescaled Jacobi zeros to the corresponding
generalized Laguerre zeros, and proves the Gupta–Muldoon (2007) upper bound for the smallest zero
of `Polynomial.genLaguerre ℝ α n` via the fourth-order Euler–Rayleigh lower bound on
`Polynomial.genLaguerreReciprocalPoly α n`.

## Main declarations

* `Polynomial.tendsto_eval_jacobiPoly_one_sub_two_mul_div`: classical Szegő polynomial limit
  `lim_{β → ∞} P_n^{(α, β)}(1 - 2 x / β) = L_n^{(α)}(x)` for all `α, x : ℝ` and `n : ℕ`.
* `Polynomial.tendsto_half_mul_one_sub_jacobiZero_rev`,
  `Polynomial.tendsto_half_mul_one_sub_jacobiLargestZero`,
  `Polynomial.tendsto_half_mul_one_add_jacobiSmallestZero`: convergence of rescaled Jacobi zeros
  `(β / 2) * (1 - x_{n - k, n}(α, β)) → l_{k, n}(α)` as `β → ∞` for `-1 < α`, specializing to
  `jacobiLargestZero` and `jacobiSmallestZero` converging to `genLaguerreSmallestZero`.
* `Polynomial.altCoeff_genLaguerreReciprocalPoly`,
  `Polynomial.genLaguerreReciprocalPoly_maxRealRoot`,
  `Polynomial.genLaguerreReciprocalPoly_rootPowerSum_one`,
  `Polynomial.genLaguerreReciprocalPoly_rootPowerSum_two`,
  `Polynomial.genLaguerreReciprocalPoly_rootPowerSum_three`,
  `Polynomial.genLaguerreReciprocalPoly_rootPowerSum_four`: alternating-sign coefficients,
  maximal root `(genLaguerreSmallestZero α n)⁻¹`, and explicit root power sums `p₁, …, p₄` of
  `genLaguerreReciprocalPoly α n`.
* `Polynomial.guptaMuldoonBound`, `Polynomial.guptaMuldoonBound_def`,
  `Polynomial.guptaMuldoonBound_pos`, `Polynomial.guptaMuldoonBound_one`,
  `Polynomial.inv_eulerRayleighLower_four_genLaguerreReciprocalPoly`: Gupta–Muldoon rational bound
  and its identification with `(eulerRayleighLower (genLaguerreReciprocalPoly α n) 4)⁻¹`.
* `Polynomial.genLaguerreSmallestZero_lt_guptaMuldoonBound`,
  `Polynomial.genLaguerreSmallestZero_le_guptaMuldoonBound`,
  `Polynomial.genLaguerreSmallestZero_one_eq_guptaMuldoonBound`,
  `Polynomial.not_genLaguerreSmallestZero_one_lt_guptaMuldoonBound`,
  `Polynomial.counterexample_strict_guptaMuldoonBound_one`,
  `Polynomial.guptaMuldoonBound_witness_two`: strict Gupta–Muldoon upper bound for `n ≥ 2`,
  non-strict bound for `n ≥ 1`, exact boundary equality and refutation of `<` at `n = 1`, and
  concrete witnesses at `n = 1` and `n = 2`.
-/

@[expose] public section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Szegő Jacobi-to-Laguerre Polynomial Limit -/

section PolynomialLimit

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (m : ℕ) :
    (m ! : ℝ) * Ring.choose (r + m - 1) m = (ascPochhammer ℝ m).eval r := by
  have h1 : (m ! : ℝ) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma tendsto_ascPochhammer_add_div_pow (d : ℝ) (j : ℕ) :
    Tendsto (fun β : ℝ ↦ (ascPochhammer ℝ j).eval (β + d) / β ^ j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simp only [ascPochhammer_zero, eval_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ k ih =>
    have hfac : Tendsto (fun β : ℝ ↦ 1 + (d + (k : ℝ)) / β) atTop (𝓝 1) := by
      have h0 : Tendsto (fun β : ℝ ↦ (d + (k : ℝ)) / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add h0
    have hmul : Tendsto (fun β : ℝ ↦
        ((ascPochhammer ℝ k).eval (β + d) / β ^ k) * (1 + (d + (k : ℝ)) / β)) atTop (𝓝 1) := by
      simpa using ih.mul hfac
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [ascPochhammer_succ_eval, pow_succ]
    field_simp [hβ.ne']
    ring

private lemma tendsto_ringChoose_add_div_pow (c : ℝ) (j : ℕ) :
    Tendsto (fun β : ℝ ↦ Ring.choose (β + c) j / β ^ j) atTop (𝓝 ((j ! : ℝ)⁻¹)) := by
  have hlim := (tendsto_ascPochhammer_add_div_pow (c - (j : ℝ) + 1) j).const_mul (j ! : ℝ)⁻¹
  rw [mul_one] at hlim
  refine hlim.congr fun β ↦ ?_
  have hpoch := factorial_mul_choose_eq_ascPochhammer (β + (c - (j : ℝ) + 1)) j
  rw [show β + (c - (j : ℝ) + 1) + (j : ℝ) - 1 = β + c by ring] at hpoch
  have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [← hpoch]
  field_simp [hj]

/-- **Szegő's Jacobi-to-Laguerre polynomial limit**: for all `α, x : ℝ` and `n : ℕ`,
`P_n^{(α, β)}(1 - 2 x / β) → L_n^{(α)}(x)` as `β → +∞`. -/
theorem tendsto_eval_jacobiPoly_one_sub_two_mul_div (α : ℝ) (n : ℕ) (x : ℝ) :
    Tendsto (fun β : ℝ ↦ (jacobiPoly ℝ α β n).eval (1 - 2 * x / β))
      atTop (𝓝 ((genLaguerre ℝ α n).eval x)) := by
  have hsum : Tendsto (fun β : ℝ ↦ ∑ j ∈ range (n + 1),
      ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) *
        (Ring.choose (β + ((n : ℝ) + α + j)) j / β ^ j))
      atTop (𝓝 (∑ j ∈ range (n + 1),
        ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) * (j ! : ℝ)⁻¹)) :=
    tendsto_finsetSum _ fun j _ ↦
      (tendsto_ringChoose_add_div_pow ((n : ℝ) + α + j) j).const_mul _
  have htarget : (∑ j ∈ range (n + 1),
      ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) * (j ! : ℝ)⁻¹) =
      (genLaguerre ℝ α n).eval x := by
    rw [genLaguerre_def, eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  have harg : (2 : ℝ)⁻¹ * (1 - 2 * x / β - 1) = (-1) * x / β := by
    field_simp [hβ.ne']
    ring
  rw [harg, div_pow, mul_pow, show (n : ℝ) + α + β + j = β + ((n : ℝ) + α + j) by ring]
  ring

end PolynomialLimit

/-! ### Section 2: Convergence of Rescaled Jacobi Zeros to Generalized Laguerre Zeros -/

section ZeroLimit

private lemma derivative_eval_ne_zero_of_separable {P : ℝ[X]} (hsep : P.Separable) {r : ℝ}
    (hr : P.eval r = 0) : P.derivative.eval r ≠ 0 := by
  intro hd
  rcases hsep with ⟨a, b, hab⟩
  have h1 := congrArg (eval r) hab
  simp only [eval_add, eval_mul, eval_one, hr, hd, mul_zero, add_zero] at h1
  exact zero_ne_one h1

private lemma exists_sign_change_of_isRoot_of_derivative_ne_zero {P : ℝ[X]} {r : ℝ}
    (hr : P.eval r = 0) (hd : P.derivative.eval r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ Set.Ioo 0 δ, P.eval (r - η) * P.eval (r + η) < 0 := by
  set d : ℝ := P.derivative.eval r
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (P.eval (r + h) - P.eval r)) (𝓝[≠] 0) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope_zero.mp (P.hasDerivAt r)
  have hpos_lim : Tendsto (fun h : ℝ ↦ P.eval (r + h) / h) (𝓝[>] 0) (𝓝 d) := by
    refine (hslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr fun h ↦ ?_
    simp [hr, smul_eq_mul, div_eq_inv_mul]
  have hneg_map : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_ne_zero.mpr (ne_of_gt hh)
  have hneg_lim : Tendsto (fun h : ℝ ↦ P.eval (r - h) / (-h)) (𝓝[>] 0) (𝓝 d) := by
    refine (hslope.comp hneg_map).congr fun h ↦ ?_
    simp [hr, smul_eq_mul, sub_eq_add_neg, div_eq_inv_mul]
  have hprod : Tendsto (fun h : ℝ ↦ (P.eval (r - h) / (-h)) * (P.eval (r + h) / h))
      (𝓝[>] 0) (𝓝 (d * d)) := hneg_lim.mul hpos_lim
  have hdd : 0 < d * d := mul_self_pos.mpr hd
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo 0 δ ∧ 0 < (P.eval (r - h) / (-h)) * (P.eval (r + h) / h) :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hδ) (hprod.eventually (lt_mem_nhds hdd))
  obtain ⟨η, hη_Ioo, hη_pos⟩ := hev.exists
  refine ⟨η, hη_Ioo, ?_⟩
  have hη_sq : 0 < η ^ 2 := sq_pos_of_pos hη_Ioo.1
  have hrew : (P.eval (r - η) / (-η)) * (P.eval (r + η) / η) =
      -(P.eval (r - η) * P.eval (r + η)) / η ^ 2 := by
    field_simp [hη_Ioo.1.ne']
  rw [hrew, div_pos_iff_of_pos_right hη_sq] at hη_pos
  linarith

private lemma exists_root_in_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) : ∃ c ∈ Set.Ioo a b, f c = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · have hb : 0 < f b := pos_of_mul_neg_right hsign ha.le
    exact intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩
  · have hb : f b < 0 := neg_of_mul_neg_right hsign ha.le
    exact intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩

/-- **Convergence of all rescaled Jacobi zeros to generalized Laguerre zeros**: for `-1 < α`,
`n : ℕ`, and `k : Fin n`,
`(β / 2) * (1 - x_{n - 1 - k, n}(α, β)) → l_{k, n}(α)` as `β → +∞`. -/
theorem tendsto_half_mul_one_sub_jacobiZero_rev {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    Tendsto (fun β : ℝ ↦ (β / 2) * (1 - jacobiZero α β n k.rev))
      atTop (𝓝 (genLaguerreZero α n k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : Fin n → ℝ := genLaguerreZero α n
  let gaps : Finset ℝ :=
    insert ε ((univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ (r p.2 - r p.1) / 3)
  have hgaps_ne : gaps.Nonempty := insert_nonempty _ _
  let δ₀ : ℝ := gaps.min' hgaps_ne
  have hδ₀_pos : 0 < δ₀ := by
    refine (lt_min'_iff gaps hgaps_ne).mpr fun y hy ↦ ?_
    rcases mem_insert.mp hy with rfl | hy'
    · exact hε
    · rcases mem_image.mp hy' with ⟨p, hp, rfl⟩
      have hlt : r p.1 < r p.2 := strictMono_genLaguerreZero hα n (mem_filter.mp hp).2
      linarith
  have hδ₀_le_ε : δ₀ ≤ ε := min'_le gaps ε (mem_insert_self _ _)
  have hδ₀_le_gap : ∀ i j : Fin n, i < j → δ₀ ≤ (r j - r i) / 3 := fun i j hij ↦
    min'_le gaps _
      (mem_insert_of_mem (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩))
  have hex_η : ∀ i : Fin n, ∃ η ∈ Set.Ioo 0 δ₀,
      (genLaguerre ℝ α n).eval (r i - η) * (genLaguerre ℝ α n).eval (r i + η) < 0 := fun i ↦
    exists_sign_change_of_isRoot_of_derivative_ne_zero (eval_genLaguerreZero hα n i)
      (derivative_eval_ne_zero_of_separable (separable_genLaguerre hα n)
        (eval_genLaguerreZero hα n i)) hδ₀_pos
  choose η hη_Ioo hη_sign using hex_η
  let g : ℝ → ℝ → ℝ := fun β t ↦ (jacobiPoly ℝ α β n).eval (1 - 2 * t / β)
  have hev_i : ∀ i : Fin n, ∀ᶠ β : ℝ in atTop, g β (r i - η i) * g β (r i + η i) < 0 := fun i ↦
    ((tendsto_eval_jacobiPoly_one_sub_two_mul_div α n (r i - η i)).mul
      (tendsto_eval_jacobiPoly_one_sub_two_mul_div α n (r i + η i))).eventually
        (gt_mem_nhds (hη_sign i))
  have hev_all : ∀ᶠ β : ℝ in atTop,
      0 < β ∧ ∀ i : Fin n, g β (r i - η i) * g β (r i + η i) < 0 :=
    (eventually_gt_atTop (0 : ℝ)).and (eventually_all.mpr hev_i)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev_all
  refine ⟨B, fun β hβB ↦ ?_⟩
  obtain ⟨hβpos, hsign⟩ := hB β hβB
  have hg_cont : Continuous (g β) :=
    (jacobiPoly ℝ α β n).continuous.comp
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const β))
  have hex_t : ∀ i : Fin n, ∃ t ∈ Set.Ioo (r i - η i) (r i + η i), g β t = 0 := fun i ↦
    exists_root_in_Ioo_of_mul_neg hg_cont (by linarith [(hη_Ioo i).1]) (hsign i)
  choose t ht_Ioo ht_root using hex_t
  have ht_mono : StrictMono t := fun i j hij ↦ by
    have hgap := hδ₀_le_gap i j hij
    linarith [(ht_Ioo i).2, (ht_Ioo j).1, (hη_Ioo i).2, (hη_Ioo j).2]
  have hβ1 : -1 < β := by linarith
  let x : Fin n → ℝ := fun j ↦ 1 - 2 * t j.rev / β
  have hx_mono : StrictMono x := fun i j hij ↦ by
    have hlt : t j.rev < t i.rev := ht_mono (Fin.rev_lt_rev.mpr hij)
    have hdiv : 2 * t j.rev / β < 2 * t i.rev / β :=
      div_lt_div_of_pos_right (by linarith) hβpos
    dsimp only [x]
    linarith
  have hx_mem : ∀ j : Fin n, x j ∈ (jacobiPoly ℝ α β n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n), IsRoot.def]
    exact ht_root j.rev
  have hcard := card_roots_toFinset_jacobiPoly hα hβ1 n
  have huniq := orderEmbOfFin_unique hcard hx_mem hx_mono
  have hxk : x k.rev = jacobiZero α β n k.rev := by
    simpa [jacobiZero_def, hcard] using congrFun huniq k.rev
  have htk : (β / 2) * (1 - jacobiZero α β n k.rev) = t k := by
    rw [← hxk]
    dsimp only [x]
    rw [Fin.rev_rev]
    field_simp [hβpos.ne']
    ring
  rw [htk, Real.dist_eq, abs_lt]
  constructor <;> linarith [(ht_Ioo k).1, (ht_Ioo k).2, (hη_Ioo k).2, hδ₀_le_ε]

/-- **Convergence of the rescaled largest Jacobi zero to the smallest generalized Laguerre zero**:
for `-1 < α` and `0 < n`, `(β / 2) * (1 - x_{nn}(α, β)) → l_{1, n}(α)` as `β → +∞`. -/
theorem tendsto_half_mul_one_sub_jacobiLargestZero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ (β / 2) * (1 - jacobiLargestZero α β n))
      atTop (𝓝 (genLaguerreSmallestZero α n)) := by
  have hlim := tendsto_half_mul_one_sub_jacobiZero_rev hα n ⟨0, hn⟩
  have hrev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    ext
    simp [Fin.rev]
  simpa [jacobiLargestZero_def, genLaguerreSmallestZero_def, hn, hrev] using hlim

/-- **Reflection-symmetric convergence of the rescaled smallest Jacobi zero**: for `-1 < β` and
`0 < n`, `(α / 2) * (1 + x_{1, n}(α, β)) → l_{1, n}(β)` as `α → +∞`. -/
theorem tendsto_half_mul_one_add_jacobiSmallestZero {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun α : ℝ ↦ (α / 2) * (1 + jacobiSmallestZero α β n))
      atTop (𝓝 (genLaguerreSmallestZero β n)) := by
  refine (tendsto_half_mul_one_sub_jacobiLargestZero hβ hn).congr' ?_
  filter_upwards [eventually_gt_atTop (-1 : ℝ)] with α hα
  rw [one_add_jacobiSmallestZero_eq_one_sub_jacobiLargestZero hα hβ n]

end ZeroLimit

/-! ### Section 3: Reciprocal-Root Power Sums and the Gupta–Muldoon Laguerre Bound -/

section GuptaMuldoon

/-- Alternating-sign coefficients of `genLaguerreReciprocalPoly α n` agree with
`genLaguerreReciprocalCoeff α n i` for all `i : ℕ` (including `i > n`, where both vanish). -/
@[simp]
theorem altCoeff_genLaguerreReciprocalPoly (α : ℝ) (n i : ℕ) :
    (genLaguerreReciprocalPoly α n).altCoeff i = genLaguerreReciprocalCoeff α n i := by
  by_cases hi : i ≤ n
  · rw [altCoeff_of_le (by rwa [natDegree_genLaguerreReciprocalPoly]),
      natDegree_genLaguerreReciprocalPoly, coeff_genLaguerreReciprocalPoly_sub α hi,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hlt : n < i := Nat.lt_of_not_ge hi
    rw [altCoeff_of_gt (by rwa [natDegree_genLaguerreReciprocalPoly]),
      genLaguerreReciprocalCoeff_def, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]

/-- For `-1 < α` and `0 < n`, the largest real root of `genLaguerreReciprocalPoly α n` equals
the reciprocal `(genLaguerreSmallestZero α n)⁻¹` of the smallest generalized Laguerre zero. -/
theorem genLaguerreReciprocalPoly_maxRealRoot {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    (genLaguerreReciprocalPoly α n).maxRealRoot = (genLaguerreSmallestZero α n)⁻¹ := by
  set Q := genLaguerreReciprocalPoly α n
  have hQsplits : Q.Splits := splits_genLaguerreReciprocalPoly hα n
  have hQdeg : 1 ≤ Q.natDegree := by rw [natDegree_genLaguerreReciprocalPoly]; omega
  have hr₀_pos : 0 < genLaguerreSmallestZero α n := genLaguerreSmallestZero_pos hα hn
  have hr₀_mem : genLaguerreSmallestZero α n ∈ (genLaguerre ℝ α n).roots :=
    (mem_roots (genLaguerre_ne_zero ℝ α n)).mpr (eval_genLaguerreSmallestZero hα hn)
  have hinv_mem : (genLaguerreSmallestZero α n)⁻¹ ∈ Q.roots := by
    rw [mem_roots_genLaguerreReciprocalPoly_iff hα n, inv_inv]
    exact ⟨inv_ne_zero hr₀_pos.ne', hr₀_mem⟩
  have hle1 : (genLaguerreSmallestZero α n)⁻¹ ≤ Q.maxRealRoot :=
    le_maxRealRoot_of_mem_roots hinv_mem
  have hmax_mem : Q.maxRealRoot ∈ Q.roots := hQsplits.maxRealRoot_mem_roots hQdeg
  have hmax_pos : 0 < Q.maxRealRoot := pos_of_mem_roots_genLaguerreReciprocalPoly hα n hmax_mem
  have hmax_inv_mem : Q.maxRealRoot⁻¹ ∈ (genLaguerre ℝ α n).roots :=
    ((mem_roots_genLaguerreReciprocalPoly_iff hα n).mp hmax_mem).2
  obtain ⟨k, hk⟩ := (mem_roots_genLaguerre_iff_exists_genLaguerreZero hα n).mp hmax_inv_mem
  have hle_inv : genLaguerreSmallestZero α n ≤ Q.maxRealRoot⁻¹ :=
    hk ▸ genLaguerreSmallestZero_le_genLaguerreZero hα n k
  have hle2 : Q.maxRealRoot ≤ (genLaguerreSmallestZero α n)⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hr₀_pos hle_inv
  exact le_antisymm hle2 hle1

private lemma choose_cast_eq_descPochhammer_div (n k : ℕ) :
    (n.choose k : ℝ) = (descPochhammer ℝ k).eval (n : ℝ) / (k ! : ℝ) := by
  have h : (n.descFactorial k : ℝ) = (k ! : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  rw [descPochhammer_eval_eq_descFactorial, h]
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk]

private lemma genLaguerreReciprocalCoeff_one (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalCoeff α n 1 = (n : ℝ) / (α + 1) := by
  rw [genLaguerreReciprocalCoeff_def, Nat.choose_one_right, ascPochhammer_one, eval_X]

private lemma genLaguerreReciprocalCoeff_two (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalCoeff α n 2 =
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (α + 1) * (α + 2)) := by
  rw [genLaguerreReciprocalCoeff_def, choose_cast_eq_descPochhammer_div, div_div]
  simp only [descPochhammer_succ_eval, descPochhammer_one, eval_X, Nat.cast_one,
    ascPochhammer_succ_eval, ascPochhammer_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

private lemma genLaguerreReciprocalCoeff_three (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalCoeff α n 3 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (α + 1) * (α + 2) * (α + 3)) := by
  rw [genLaguerreReciprocalCoeff_def, choose_cast_eq_descPochhammer_div, div_div]
  simp only [descPochhammer_succ_eval, descPochhammer_one, eval_X, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_one, Nat.factorial_succ, Nat.factorial_zero]
  norm_num
  ring

private lemma genLaguerreReciprocalCoeff_four (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalCoeff α n 4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
        (24 * (α + 1) * (α + 2) * (α + 3) * (α + 4)) := by
  rw [genLaguerreReciprocalCoeff_def, choose_cast_eq_descPochhammer_div, div_div]
  simp only [descPochhammer_succ_eval, descPochhammer_one, eval_X, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_one, Nat.factorial_succ, Nat.factorial_zero]
  norm_num
  ring

/-- First root power sum of `genLaguerreReciprocalPoly α n`:
`p₁ = n / (α + 1)` for `-1 < α` and all `n : ℕ`. -/
theorem genLaguerreReciprocalPoly_rootPowerSum_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).rootPowerSum 1 = (n : ℝ) / (α + 1) := by
  rw [(splits_genLaguerreReciprocalPoly hα n).rootPowerSum_one_eq_altCoeff
      (genLaguerreReciprocalPoly_monic α n),
    altCoeff_genLaguerreReciprocalPoly, genLaguerreReciprocalCoeff_one]

/-- Second root power sum of `genLaguerreReciprocalPoly α n`:
`p₂ = n (n + α + 1) / ((α + 1)² (α + 2))` for `-1 < α` and all `n : ℕ`. -/
theorem genLaguerreReciprocalPoly_rootPowerSum_two {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).rootPowerSum 2 =
      (n : ℝ) * ((n : ℝ) + α + 1) / ((α + 1) ^ 2 * (α + 2)) := by
  rw [(splits_genLaguerreReciprocalPoly hα n).rootPowerSum_two_eq_altCoeff
      (genLaguerreReciprocalPoly_monic α n),
    altCoeff_genLaguerreReciprocalPoly, altCoeff_genLaguerreReciprocalPoly,
    genLaguerreReciprocalCoeff_one, genLaguerreReciprocalCoeff_two]
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : α + 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Third root power sum of `genLaguerreReciprocalPoly α n`:
`p₃ = n (n + α + 1) (2 n + α + 1) / ((α + 1)³ (α + 2) (α + 3))` for `-1 < α` and all `n : ℕ`. -/
theorem genLaguerreReciprocalPoly_rootPowerSum_three {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).rootPowerSum 3 =
      (n : ℝ) * ((n : ℝ) + α + 1) * (2 * (n : ℝ) + α + 1) /
        ((α + 1) ^ 3 * (α + 2) * (α + 3)) := by
  rw [(splits_genLaguerreReciprocalPoly hα n).rootPowerSum_three_eq_altCoeff
      (genLaguerreReciprocalPoly_monic α n),
    altCoeff_genLaguerreReciprocalPoly, altCoeff_genLaguerreReciprocalPoly,
    altCoeff_genLaguerreReciprocalPoly, genLaguerreReciprocalCoeff_one,
    genLaguerreReciprocalCoeff_two, genLaguerreReciprocalCoeff_three]
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : α + 2 ≠ 0 := by linarith
  have h3 : α + 3 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- Fourth root power sum of `genLaguerreReciprocalPoly α n`:
`p₄ = n (n + α + 1) ((5 α + 11) n (n + α + 1) + (α + 1)² (α + 2)) /`
`((α + 1)⁴ (α + 2)² (α + 3) (α + 4))` for `-1 < α` and all `n : ℕ`. -/
theorem genLaguerreReciprocalPoly_rootPowerSum_four {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).rootPowerSum 4 =
      (n : ℝ) * ((n : ℝ) + α + 1) *
        ((5 * α + 11) * (n : ℝ) * ((n : ℝ) + α + 1) + (α + 1) ^ 2 * (α + 2)) /
        ((α + 1) ^ 4 * (α + 2) ^ 2 * (α + 3) * (α + 4)) := by
  rw [(splits_genLaguerreReciprocalPoly hα n).rootPowerSum_four_eq_altCoeff
      (genLaguerreReciprocalPoly_monic α n),
    altCoeff_genLaguerreReciprocalPoly, altCoeff_genLaguerreReciprocalPoly,
    altCoeff_genLaguerreReciprocalPoly, altCoeff_genLaguerreReciprocalPoly,
    genLaguerreReciprocalCoeff_one, genLaguerreReciprocalCoeff_two,
    genLaguerreReciprocalCoeff_three, genLaguerreReciprocalCoeff_four]
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : α + 2 ≠ 0 := by linarith
  have h3 : α + 3 ≠ 0 := by linarith
  have h4 : α + 4 ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4]
  ring

/-- The Gupta–Muldoon (2007) rational upper bound for the smallest zero of the generalized
Laguerre polynomial $L_n^{(\alpha)}$:
`((α + 1)(α + 2)(α + 4)(2n + α + 1)) / ((5α + 11)n(n + α + 1) + (α + 1)²(α + 2))`. -/
noncomputable def guptaMuldoonBound (α : ℝ) (n : ℕ) : ℝ :=
  (α + 1) * (α + 2) * (α + 4) * (2 * (n : ℝ) + α + 1) /
    ((5 * α + 11) * (n : ℝ) * ((n : ℝ) + α + 1) + (α + 1) ^ 2 * (α + 2))

/-- Definitional expansion of `Polynomial.guptaMuldoonBound`. -/
theorem guptaMuldoonBound_def (α : ℝ) (n : ℕ) :
    guptaMuldoonBound α n =
      (α + 1) * (α + 2) * (α + 4) * (2 * (n : ℝ) + α + 1) /
        ((5 * α + 11) * (n : ℝ) * ((n : ℝ) + α + 1) + (α + 1) ^ 2 * (α + 2)) :=
  rfl

/-- Positivity of `guptaMuldoonBound α n` for all `-1 < α` and `n : ℕ`. -/
theorem guptaMuldoonBound_pos {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 < guptaMuldoonBound α n := by
  rw [guptaMuldoonBound_def]
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < α + 2 := by linarith
  have h4 : 0 < α + 4 := by linarith
  have h5 : 0 < 5 * α + 11 := by linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hna : 0 < (n : ℝ) + α + 1 := by linarith
  have h2na : 0 < 2 * (n : ℝ) + α + 1 := by linarith
  positivity

/-- At degree `n = 1`, `guptaMuldoonBound α 1 = α + 1` for every `-1 < α`. -/
@[simp]
theorem guptaMuldoonBound_one {α : ℝ} (hα : -1 < α) : guptaMuldoonBound α 1 = α + 1 := by
  rw [guptaMuldoonBound_def]
  simp only [Nat.cast_one]
  have hden : (5 * α + 11) * 1 * (1 + α + 1) + (α + 1) ^ 2 * (α + 2) ≠ 0 := by
    have h1 : 0 < α + 1 := by linarith
    have h2 : 0 < α + 2 := by linarith
    have h12 : 0 < 1 + α + 1 := by linarith
    have h5 : 0 < 5 * α + 11 := by linarith
    positivity
  rw [div_eq_iff hden]
  ring

/-- Identification of the Gupta–Muldoon bound with the reciprocal of the fourth-order lower
Euler–Rayleigh approximant of `genLaguerreReciprocalPoly α n` for `-1 < α` and `1 ≤ n`. -/
theorem inv_eulerRayleighLower_four_genLaguerreReciprocalPoly {α : ℝ} (hα : -1 < α) {n : ℕ}
    (hn : 1 ≤ n) :
    ((genLaguerreReciprocalPoly α n).eulerRayleighLower 4)⁻¹ = guptaMuldoonBound α n := by
  rw [eulerRayleighLower_def, inv_div, show 4 - 1 = 3 from rfl,
    genLaguerreReciprocalPoly_rootPowerSum_three hα n,
    genLaguerreReciprocalPoly_rootPowerSum_four hα n, guptaMuldoonBound_def]
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < α + 2 := by linarith
  have h3 : 0 < α + 3 := by linarith
  have h4 : 0 < α + 4 := by linarith
  have h5 : 0 < 5 * α + 11 := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna : 0 < (n : ℝ) + α + 1 := by linarith
  have hden : 0 < (5 * α + 11) * (n : ℝ) * ((n : ℝ) + α + 1) + (α + 1) ^ 2 * (α + 2) := by
    positivity
  field_simp [h1.ne', h2.ne', h3.ne', h4.ne', hnpos.ne', hna.ne', hden.ne']

/-- **Gupta–Muldoon (2007) strict upper bound** for the smallest zero of `genLaguerre ℝ α n`:
for `-1 < α` and `2 ≤ n`, `genLaguerreSmallestZero α n < guptaMuldoonBound α n`. -/
theorem genLaguerreSmallestZero_lt_guptaMuldoonBound {α : ℝ} (hα : -1 < α) {n : ℕ}
    (hn : 2 ≤ n) : genLaguerreSmallestZero α n < guptaMuldoonBound α n := by
  set Q := genLaguerreReciprocalPoly α n
  have hQsplits : Q.Splits := splits_genLaguerreReciprocalPoly hα n
  have hQnodup : Q.roots.Nodup := nodup_roots_genLaguerreReciprocalPoly hα n
  have hQpos : ∀ z ∈ Q.roots, 0 < z := fun _ hz ↦
    pos_of_mem_roots_genLaguerreReciprocalPoly hα n hz
  have hQdeg2 : 2 ≤ Q.natDegree := by rw [natDegree_genLaguerreReciprocalPoly]; exact hn
  have hQdeg1 : 1 ≤ Q.natDegree := by omega
  have hlt : Q.eulerRayleighLower 4 < Q.maxRealRoot :=
    hQsplits.eulerRayleighLower_lt_maxRealRoot hQnodup hQdeg2 hQpos (by omega)
  have hlow_pos : 0 < Q.eulerRayleighLower 4 := by
    rw [eulerRayleighLower_def]
    exact div_pos (hQsplits.rootPowerSum_pos hQdeg1 hQpos 4)
      (hQsplits.rootPowerSum_pos hQdeg1 hQpos 3)
  have hinv := inv_strictAnti₀ hlow_pos hlt
  rw [genLaguerreReciprocalPoly_maxRealRoot hα (by omega), inv_inv,
    inv_eulerRayleighLower_four_genLaguerreReciprocalPoly hα (by omega)] at hinv
  exact hinv

/-- **Gupta–Muldoon (2007) non-strict upper bound** for the smallest zero of `genLaguerre ℝ α n`:
for `-1 < α` and `1 ≤ n`, `genLaguerreSmallestZero α n ≤ guptaMuldoonBound α n`. -/
theorem genLaguerreSmallestZero_le_guptaMuldoonBound {α : ℝ} (hα : -1 < α) {n : ℕ}
    (hn : 1 ≤ n) : genLaguerreSmallestZero α n ≤ guptaMuldoonBound α n := by
  set Q := genLaguerreReciprocalPoly α n
  have hQsplits : Q.Splits := splits_genLaguerreReciprocalPoly hα n
  have hQpos : ∀ z ∈ Q.roots, 0 < z := fun _ hz ↦
    pos_of_mem_roots_genLaguerreReciprocalPoly hα n hz
  have hQdeg1 : 1 ≤ Q.natDegree := by rw [natDegree_genLaguerreReciprocalPoly]; exact hn
  have hle : Q.eulerRayleighLower 4 ≤ Q.maxRealRoot :=
    hQsplits.eulerRayleighLower_le_maxRealRoot hQdeg1 hQpos (by omega)
  have hlow_pos : 0 < Q.eulerRayleighLower 4 := by
    rw [eulerRayleighLower_def]
    exact div_pos (hQsplits.rootPowerSum_pos hQdeg1 hQpos 4)
      (hQsplits.rootPowerSum_pos hQdeg1 hQpos 3)
  have hinv := inv_anti₀ hlow_pos hle
  rw [genLaguerreReciprocalPoly_maxRealRoot hα (by omega), inv_inv,
    inv_eulerRayleighLower_four_genLaguerreReciprocalPoly hα hn] at hinv
  exact hinv

/-- Sharp boundary equality at `n = 1`: `genLaguerreSmallestZero α 1 = guptaMuldoonBound α 1`
for every `-1 < α`. -/
theorem genLaguerreSmallestZero_one_eq_guptaMuldoonBound {α : ℝ} (hα : -1 < α) :
    genLaguerreSmallestZero α 1 = guptaMuldoonBound α 1 := by
  rw [genLaguerreSmallestZero_one hα, guptaMuldoonBound_one hα]

/-- Sharpness of the `2 ≤ n` hypothesis in the strict Gupta–Muldoon bound: at `n = 1`, strict
inequality fails for every `-1 < α`. -/
theorem not_genLaguerreSmallestZero_one_lt_guptaMuldoonBound {α : ℝ} (hα : -1 < α) :
    ¬ genLaguerreSmallestZero α 1 < guptaMuldoonBound α 1 := by
  rw [genLaguerreSmallestZero_one_eq_guptaMuldoonBound hα]
  exact lt_irrefl _

/-- Concrete boundary counterexample at `α = 0, n = 1` refuting strict `<` in the Gupta–Muldoon
bound when `n = 1`: both sides equal `1`. -/
theorem counterexample_strict_guptaMuldoonBound_one :
    (-1 : ℝ) < 0 ∧ genLaguerreSmallestZero 0 1 = 1 ∧ guptaMuldoonBound 0 1 = 1 ∧
      ¬ genLaguerreSmallestZero 0 1 < guptaMuldoonBound 0 1 := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  refine ⟨h0, ?_, ?_, not_genLaguerreSmallestZero_one_lt_guptaMuldoonBound h0⟩
  · rw [genLaguerreSmallestZero_one h0]; norm_num
  · rw [guptaMuldoonBound_one h0]; norm_num

/-- Non-vacuity witness at `α = 0, n = 2`: `genLaguerreSmallestZero 0 2 < guptaMuldoonBound 0 2`
and `guptaMuldoonBound 0 2 = 10 / 17`. -/
theorem guptaMuldoonBound_witness_two :
    genLaguerreSmallestZero 0 2 < guptaMuldoonBound 0 2 ∧
      guptaMuldoonBound 0 2 = 10 / 17 := by
  refine ⟨genLaguerreSmallestZero_lt_guptaMuldoonBound (by norm_num) (by omega), ?_⟩
  rw [guptaMuldoonBound_def]
  norm_num

end GuptaMuldoon

end Polynomial
