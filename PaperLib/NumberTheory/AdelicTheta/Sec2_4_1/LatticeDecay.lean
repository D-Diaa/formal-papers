module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Pi

/-!
# Multiplicative Lattice Decay Estimate

This module establishes the elementary analytic estimate behind the logarithmic upper bound for
$S$-local adelic theta functions over $\mathbb{Q}$ as the idelic norm tends to $0^+$.

Given $M$ real bases $a_1, \dots, a_M > 1$, an exponent $N > 0$, and a function
$\phi : \mathbb{R} \to \mathbb{C}$ satisfying $\|\phi(t)\| \le C$ for all $t > 0$ and
$\|\phi(t)\| \le A t^{-N}$ for all $t \ge T$ (with $C, A, T > 0$), the multiplicative lattice sum
$$
  \sum_{k \in \mathbb{N}^M} \left\|\phi\!\left(\left(\prod_{j=1}^M a_j^{k_j}\right) t\right)\right\|
$$
is summable for every $t > 0$ and satisfies an explicit upper bound valid on $(0, T]$ together with
an asymptotic bound $C_\phi \lvert\log t\rvert^M$ for $0 < t < T_0$.

The proof splits $\mathbb{N}^M$ into the finite box where $k_j \le \lfloor \log_{a_j}(T / t)\rfloor$
for every coordinate $j$ (at most $\prod_j (1 + \log_{a_j}(T / t))$ terms, each bounded by $C$) and
its complement where at least one coordinate satisfies $a_j^{k_j} t \ge T$, whose contribution is
bounded uniformly for $t \in (0, T]$ by the geometric tail sum
$M A T^{-N} \prod_{j=1}^M (1 - a_j^{-N})^{-1}$.

## Main declarations

* `NumberField.AdelicTheta.summable_norm_comp_pow_mul`: summability of
  $k \mapsto \|\phi((\prod_j a_j^{k_j}) t)\|$ on $\mathrm{Fin}\, M \to \mathbb{N}$ for $t > 0$.
* `NumberField.AdelicTheta.tsum_norm_comp_pow_mul_le_explicit`: explicit upper bound valid for
  $t \in (0, T]$ separating the box and geometric tail terms.
* `NumberField.AdelicTheta.exists_tsum_norm_comp_pow_mul_le_log_pow`: existence of $T_0, C_\phi > 0$
  such that the lattice sum is bounded by $C_\phi \lvert\log t\rvert^M$ for $0 < t < T_0$.
* `NumberField.AdelicTheta.exists_tsum_norm_comp_pow_mul_le_log_pow_of_gt_one`: specialization for
  integer exponents $N > 1$ and $M \ge 1$.

## Source correspondence

* Multiplicative lattice decay estimate on $(0, \infty)$:
  `NumberField.AdelicTheta.summable_norm_comp_pow_mul`,
  `NumberField.AdelicTheta.tsum_norm_comp_pow_mul_le_explicit`,
  `NumberField.AdelicTheta.exists_tsum_norm_comp_pow_mul_le_log_pow`,
  `NumberField.AdelicTheta.exists_tsum_norm_comp_pow_mul_le_log_pow_of_gt_one`.
-/

public section

open Filter Finset Real Topology

namespace NumberField.AdelicTheta

section GeometricTail

/-- Real power distributes over a finite product of nonnegative reals. -/
private lemma prod_rpow_eq_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For a base `a > 1`, exponent `N > 0`, and integer shift `m : ℕ`, the shifted geometric series
`∑_{k : ℕ} (a ^ (k + m)) ^ (-N)` equals `(a ^ m) ^ (-N) / (1 - a ^ (-N))`. -/
private lemma hasSum_tail_rpow_neg {a N : ℝ} (ha : 1 < a) (hN : 0 < N) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (a ^ (k + m)) ^ (-N))
      ((a ^ m) ^ (-N) / (1 - a ^ (-N))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hr_nonneg : 0 ≤ a ^ (-N) := rpow_nonneg ha0.le _
  have hr_lt : a ^ (-N) < 1 := rpow_lt_one_of_one_lt_of_neg ha (neg_lt_zero.mpr hN)
  have hgeom : HasSum (fun k : ℕ ↦ (a ^ (-N)) ^ k) (1 - a ^ (-N))⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt
  have hmul := hgeom.mul_left ((a ^ m) ^ (-N))
  rw [div_eq_mul_inv]
  refine hmul.congr_fun fun k ↦ ?_
  rw [pow_add, mul_rpow (pow_nonneg ha0.le _) (pow_nonneg ha0.le _), mul_comm ((a ^ m) ^ (-N))]
  congr 1
  rw [← rpow_natCast a k, ← rpow_mul ha0.le, ← rpow_natCast (a ^ (-N)) k, ← rpow_mul ha0.le,
    mul_comm (k : ℝ) (-N)]

/-- Summability and closed form of the `M`-dimensional geometric series
`k ↦ ∏ j, (a j ^ k j) ^ (-N)`. -/
private lemma hasSum_prod_rpow_neg : ∀ (M : ℕ) {a : Fin M → ℝ}, (∀ j, 1 < a j) →
    ∀ {N : ℝ}, 0 < N →
      HasSum (fun k : Fin M → ℕ ↦ ∏ j : Fin M, (a j ^ k j) ^ (-N))
        (∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹)
  | 0, _, _, _, _ => by
    simp
  | M + 1, a, ha, N, hN => by
    have h0 : HasSum (fun n : ℕ ↦ (a 0 ^ n) ^ (-N)) (1 - (a 0) ^ (-N))⁻¹ := by
      simpa only [add_zero, pow_zero, one_rpow, one_div] using hasSum_tail_rpow_neg (ha 0) hN 0
    have hrest : HasSum (fun k : Fin M → ℕ ↦ ∏ j : Fin M, (a j.succ ^ k j) ^ (-N))
        (∏ j : Fin M, (1 - (a j.succ) ^ (-N))⁻¹) :=
      hasSum_prod_rpow_neg M (fun j ↦ ha j.succ) hN
    have h0_nn : 0 ≤ fun n : ℕ ↦ (a 0 ^ n) ^ (-N) := fun n ↦
      rpow_nonneg (pow_nonneg (zero_lt_one.trans (ha 0)).le _) _
    have hrest_nn : 0 ≤ fun k : Fin M → ℕ ↦ ∏ j : Fin M, (a j.succ ^ k j) ^ (-N) := fun k ↦
      Finset.prod_nonneg fun j _ ↦
        rpow_nonneg (pow_nonneg (zero_lt_one.trans (ha j.succ)).le _) _
    have hmul_sum : Summable (fun p : ℕ × (Fin M → ℕ) ↦
        (a 0 ^ p.1) ^ (-N) * ∏ j : Fin M, (a j.succ ^ p.2 j) ^ (-N)) :=
      h0.summable.mul_of_nonneg hrest.summable h0_nn hrest_nn
    have hmul : HasSum
        (fun p : ℕ × (Fin M → ℕ) ↦ (a 0 ^ p.1) ^ (-N) * ∏ j : Fin M, (a j.succ ^ p.2 j) ^ (-N))
        ((1 - (a 0) ^ (-N))⁻¹ * ∏ j : Fin M, (1 - (a j.succ) ^ (-N))⁻¹) :=
      h0.mul hrest hmul_sum
    rw [Fin.prod_univ_succ]
    refine (Fin.consEquiv (fun _ : Fin (M + 1) ↦ ℕ)).hasSum_iff.mp ?_
    refine hmul.congr_fun fun p ↦ ?_
    simp [Fin.prod_univ_succ]

/-- Closed form of the coordinate tail sum `∑_{k : m ≤ k j₀} ∏ j, (a j ^ k j) ^ (-N)`. -/
private lemma tsum_ite_ge_prod_rpow_neg {M : ℕ} {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {N : ℝ} (hN : 0 < N) (j₀ : Fin M) (m : ℕ) :
    (∑' k : Fin M → ℕ, if m ≤ k j₀ then ∏ j : Fin M, (a j ^ k j) ^ (-N) else 0) =
      (a j₀ ^ m) ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹ := by
  classical
  have ha0 : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans (ha j)
  let e : (Fin M → ℕ) ≃ {k : Fin M → ℕ // m ≤ k j₀} :=
    { toFun := fun k ↦ ⟨Function.update k j₀ (k j₀ + m), by simp⟩
      invFun := fun k ↦ Function.update k.1 j₀ (k.1 j₀ - m)
      left_inv := fun k ↦ by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      right_inv := fun k ↦ by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [Nat.sub_add_cancel k.2]
        · simp [hj] }
  have hsub : (∑' k : Fin M → ℕ, if m ≤ k j₀ then ∏ j : Fin M, (a j ^ k j) ^ (-N) else 0) =
      ∑' k : {k : Fin M → ℕ // m ≤ k j₀}, ∏ j : Fin M, (a j ^ k.1 j) ^ (-N) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {k : Fin M → ℕ | m ≤ k j₀})
      (f := fun k ↦ if m ≤ k j₀ then ∏ j : Fin M, (a j ^ k j) ^ (-N) else 0)]
    · exact tsum_congr fun k ↦ ite_eq_left_of_eq_true _ _ (eq_true k.2)
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      by_contra hnot
      exact hk (ite_eq_right_of_eq_false _ _ (eq_false hnot))
  rw [hsub, ← e.tsum_eq]
  have hcongr : ∀ k : Fin M → ℕ,
      (∏ j : Fin M, (a j ^ (e k).1 j) ^ (-N)) =
        (a j₀ ^ m) ^ (-N) * (∏ j : Fin M, (a j ^ k j) ^ (-N)) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), ← mul_assoc]
    congr 1
    · change (a j₀ ^ (Function.update k j₀ (k j₀ + m) j₀)) ^ (-N) =
        (a j₀ ^ m) ^ (-N) * (a j₀ ^ k j₀) ^ (-N)
      rw [Function.update_self, pow_add, mul_rpow (pow_nonneg (ha0 j₀).le _)
        (pow_nonneg (ha0 j₀).le _), mul_comm]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      change (a j ^ (Function.update k j₀ (k j₀ + m) j)) ^ (-N) = (a j ^ k j) ^ (-N)
      rw [Function.update_of_ne hne]
  simp_rw [hcongr, tsum_mul_left]
  rw [(hasSum_prod_rpow_neg M ha hN).tsum_eq]

/-- If `a j > 1` for all `j` and `k j₀` exceeds `log (T / t) / log (a j₀)`, then
`(∏ j, a j ^ k j) * t ≥ T`. -/
private lemma le_prod_pow_mul_of_log_div_le {M : ℕ} {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {T t : ℝ} (hT : 0 < T) (ht : 0 < t) {k : Fin M → ℕ} {j₀ : Fin M}
    (hk : Real.log (T / t) / Real.log (a j₀) ≤ (k j₀ : ℝ)) :
    T ≤ (∏ j : Fin M, a j ^ k j) * t := by
  have ha0 : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans (ha j)
  have hlog_pos : 0 < Real.log (a j₀) := Real.log_pos (ha j₀)
  have h1 : Real.log (T / t) ≤ (k j₀ : ℝ) * Real.log (a j₀) :=
    (div_le_iff₀ hlog_pos).mp hk
  have h2 : T / t ≤ a j₀ ^ k j₀ := by
    rw [← Real.exp_log (div_pos hT ht)]
    calc Real.exp (Real.log (T / t))
        ≤ Real.exp ((k j₀ : ℝ) * Real.log (a j₀)) := Real.exp_le_exp.mpr h1
      _ = (a j₀) ^ (k j₀ : ℝ) := by rw [Real.rpow_def_of_pos (ha0 j₀), mul_comm]
      _ = a j₀ ^ k j₀ := Real.rpow_natCast _ _
  have h3 : a j₀ ^ k j₀ ≤ ∏ j : Fin M, a j ^ k j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ a j ^ k j) (Finset.mem_univ j₀)]
    refine le_mul_of_one_le_right (pow_nonneg (ha0 j₀).le _) ?_
    exact Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ (ha j).le
  exact (div_le_iff₀ ht).mp (h2.trans h3)

end GeometricTail

section LatticeDecay

/-- For any `a : Fin M → ℝ` with `a j > 1`, `N > 0`, and `ϕ : ℝ → ℂ` bounded on `(0, ∞)` and
satisfying `‖ϕ t‖ ≤ A * t ^ (-N)` for `t ≥ T`, the lattice series
`k ↦ ‖ϕ ((∏ j, a j ^ k j) * t)‖` is summable for every `t > 0`. -/
theorem summable_norm_comp_pow_mul {M : ℕ} {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {N A T C : ℝ} (hN : 0 < N) (hA : 0 < A) (hT : 0 < T)
    {ϕ : ℝ → ℂ} (hϕ_bdd : ∀ t > 0, ‖ϕ t‖ ≤ C)
    (hϕ_dec : ∀ t ≥ T, ‖ϕ t‖ ≤ A * t ^ (-N))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun k : Fin M → ℕ ↦ ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖) := by
  classical
  have ha0 : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans (ha j)
  have hprod_pos : ∀ k : Fin M → ℕ, 0 < ∏ j : Fin M, a j ^ k j := fun k ↦
    Finset.prod_pos fun j _ ↦ pow_pos (ha0 j) _
  have hdom : Summable (fun k : Fin M → ℕ ↦
      A * t ^ (-N) * ∏ j : Fin M, (a j ^ k j) ^ (-N)) :=
    (hasSum_prod_rpow_neg M ha hN).summable.mul_left (A * t ^ (-N))
  let m : Fin M → ℕ := fun j ↦ Nat.ceil (Real.log (T / t) / Real.log (a j))
  let box : Finset (Fin M → ℕ) := Fintype.piFinset fun j ↦ Finset.range (m j + 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (f := fun k ↦
      (if k ∈ box then C else 0) + A * t ^ (-N) * ∏ j : Fin M, (a j ^ k j) ^ (-N))
    (fun k ↦ ?_) ((summable_of_ne_finset_zero (s := box) fun k hk ↦ by simp [hk]).add hdom)
  by_cases hkb : k ∈ box
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hkb)]
    have h1 : ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖ ≤ C :=
      hϕ_bdd _ (mul_pos (hprod_pos k) ht)
    have h2 : 0 ≤ A * t ^ (-N) * ∏ j : Fin M, (a j ^ k j) ^ (-N) :=
      mul_nonneg (mul_nonneg hA.le (rpow_nonneg ht.le _))
        (Finset.prod_nonneg fun j _ ↦ rpow_nonneg (pow_nonneg (ha0 j).le _) _)
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hkb), zero_add]
    have hex : ∃ j : Fin M, m j < k j := by
      by_contra hall
      push Not at hall
      refine hkb (Fintype.mem_piFinset.mpr fun j ↦ ?_)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    have hge_log : Real.log (T / t) / Real.log (a j₀) ≤ (k j₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hj₀.le)
    have hge_T : T ≤ (∏ j : Fin M, a j ^ k j) * t :=
      le_prod_pow_mul_of_log_div_le ha hT ht hge_log
    calc ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖
        ≤ A * ((∏ j : Fin M, a j ^ k j) * t) ^ (-N) := hϕ_dec _ hge_T
      _ = A * t ^ (-N) * ∏ j : Fin M, (a j ^ k j) ^ (-N) := by
        rw [mul_rpow (hprod_pos k).le ht.le,
          prod_rpow_eq_finset_prod _ _ (fun j _ ↦ pow_nonneg (ha0 j).le _)]
        ring

/-- Explicit upper bound for the multiplicative lattice sum valid for every `t ∈ (0, T]`:
the box contribution is bounded by `C * ∏ j, (1 + Real.log (T / t) / Real.log (a j))` and the tail
contribution is bounded uniformly in `t ∈ (0, T]` by
`(M : ℝ) * A * T ^ (-N) * ∏ j, (1 - (a j) ^ (-N))⁻¹`. -/
theorem tsum_norm_comp_pow_mul_le_explicit {M : ℕ} {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {N A T C : ℝ} (hN : 0 < N) (hA : 0 < A) (hT : 0 < T) (hC : 0 < C)
    {ϕ : ℝ → ℂ} (hϕ_bdd : ∀ t > 0, ‖ϕ t‖ ≤ C)
    (hϕ_dec : ∀ t ≥ T, ‖ϕ t‖ ≤ A * t ^ (-N))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    ∑' k : Fin M → ℕ, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖ ≤
      C * (∏ j : Fin M, (1 + Real.log (T / t) / Real.log (a j))) +
        (M : ℝ) * A * T ^ (-N) * (∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹) := by
  classical
  have ha0 : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans (ha j)
  have hprod_pos : ∀ k : Fin M → ℕ, 0 < ∏ j : Fin M, a j ^ k j := fun k ↦
    Finset.prod_pos fun j _ ↦ pow_pos (ha0 j) _
  have hTt_ge : 1 ≤ T / t := (one_le_div ht0).mpr htT
  have hlogTt_nonneg : 0 ≤ Real.log (T / t) := Real.log_nonneg hTt_ge
  let u : Fin M → ℝ := fun j ↦ Real.log (T / t) / Real.log (a j)
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j ↦ div_nonneg hlogTt_nonneg (Real.log_pos (ha j)).le
  let m : Fin M → ℕ := fun j ↦ Nat.floor (u j)
  let box : Finset (Fin M → ℕ) := Fintype.piFinset fun j ↦ Finset.range (m j + 1)
  have hmem_box : ∀ k, k ∈ box ↔ ∀ j, k j ≤ m j := fun k ↦ by
    simp only [box, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  have hsum := summable_norm_comp_pow_mul ha hN hA hT hϕ_bdd hϕ_dec ht0
  have hsplit :
      ∑' k : Fin M → ℕ, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖ =
        (∑ k ∈ box, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖) +
          ∑' k : {k : Fin M → ℕ // k ∉ box}, ‖ϕ ((∏ j : Fin M, a j ^ k.1 j) * t)‖ :=
    (hsum.sum_add_tsum_compl (s := box)).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have hcard : (box.card : ℝ) ≤ ∏ j : Fin M, (1 + u j) := by
      rw [Fintype.card_piFinset]
      simp only [Finset.card_range, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      linarith [Nat.floor_le (hu_nonneg j)]
    calc ∑ k ∈ box, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖
        ≤ ∑ _k ∈ box, C := Finset.sum_le_sum fun k _ ↦ hϕ_bdd _ (mul_pos (hprod_pos k) ht0)
      _ = (box.card : ℝ) * C := by simp
      _ = C * (box.card : ℝ) := mul_comm _ _
      _ ≤ C * ∏ j : Fin M, (1 + u j) := mul_le_mul_of_nonneg_left hcard hC.le
  · let term : Fin M → (Fin M → ℕ) → ℝ := fun j₀ k ↦
      if m j₀ + 1 ≤ k j₀ then ∏ j : Fin M, (a j ^ k j) ^ (-N) else 0
    have hterm_nonneg : ∀ j₀ k, 0 ≤ term j₀ k := fun j₀ k ↦ by
      dsimp only [term]
      split_ifs
      · exact Finset.prod_nonneg fun j _ ↦ rpow_nonneg (pow_nonneg (ha0 j).le _) _
      · exact le_rfl
    have hterm_summable : ∀ j₀ : Fin M, Summable (term j₀) := fun j₀ ↦
      Summable.of_nonneg_of_le (hterm_nonneg j₀)
        (fun k ↦ by
          dsimp only [term]
          split_ifs
          · exact le_rfl
          · exact Finset.prod_nonneg fun j _ ↦ rpow_nonneg (pow_nonneg (ha0 j).le _) _)
        (hasSum_prod_rpow_neg M ha hN).summable
    let g : (Fin M → ℕ) → ℝ := fun k ↦ A * t ^ (-N) * ∑ j₀ : Fin M, term j₀ k
    have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦
      mul_nonneg (mul_nonneg hA.le (rpow_nonneg ht0.le _))
        (Finset.sum_nonneg fun j₀ _ ↦ hterm_nonneg j₀ k)
    have hg_summable : Summable g :=
      (summable_sum fun j₀ _ ↦ hterm_summable j₀).mul_left (A * t ^ (-N))
    have hsub_le : ∑' k : {k : Fin M → ℕ // k ∉ box}, ‖ϕ ((∏ j : Fin M, a j ^ k.1 j) * t)‖ ≤
        ∑' k : Fin M → ℕ, g k := by
      calc ∑' k : {k : Fin M → ℕ // k ∉ box}, ‖ϕ ((∏ j : Fin M, a j ^ k.1 j) * t)‖
          ≤ ∑' k : {k : Fin M → ℕ // k ∉ box}, g k.1 := by
            refine (hsum.subtype _).tsum_le_tsum (fun k ↦ ?_) (hg_summable.subtype _)
            have hex : ∃ j₀ : Fin M, m j₀ + 1 ≤ k.1 j₀ := by
              have hk := k.2
              rw [hmem_box] at hk
              push Not at hk
              obtain ⟨j₀, hj₀⟩ := hk
              exact ⟨j₀, hj₀⟩
            obtain ⟨j₀, hj₀⟩ := hex
            have hu_lt : u j₀ < (k.1 j₀ : ℝ) :=
              (Nat.lt_floor_add_one (u j₀)).trans_le (by exact_mod_cast hj₀)
            have hge_T : T ≤ (∏ j : Fin M, a j ^ k.1 j) * t :=
              le_prod_pow_mul_of_log_div_le ha hT ht0 hu_lt.le
            calc ‖ϕ ((∏ j : Fin M, a j ^ k.1 j) * t)‖
                ≤ A * ((∏ j : Fin M, a j ^ k.1 j) * t) ^ (-N) := hϕ_dec _ hge_T
              _ = A * t ^ (-N) * (∏ j : Fin M, (a j ^ k.1 j) ^ (-N)) := by
                rw [mul_rpow (hprod_pos k.1).le ht0.le,
                  prod_rpow_eq_finset_prod _ _ (fun j _ ↦ pow_nonneg (ha0 j).le _)]
                ring
              _ ≤ g k.1 := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA.le (rpow_nonneg ht0.le _))
                have hmem_single : (∏ j : Fin M, (a j ^ k.1 j) ^ (-N)) = term j₀ k.1 := by
                  dsimp only [term]
                  exact (ite_eq_left_of_eq_true _ _ (eq_true hj₀)).symm
                rw [hmem_single]
                exact Finset.single_le_sum (fun j₁ _ ↦ hterm_nonneg j₁ k.1) (Finset.mem_univ j₀)
        _ ≤ ∑' k : Fin M → ℕ, g k := by
            rw [← hg_summable.sum_add_tsum_compl (s := box)]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hg_nonneg k)
    have hg_eq : ∑' k : Fin M → ℕ, g k =
        A * t ^ (-N) *
          ∑ j₀ : Fin M, ((a j₀ ^ (m j₀ + 1)) ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹) := by
      dsimp only [g]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j₀ _ ↦ hterm_summable j₀)]
      congr 1
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      exact tsum_ite_ge_prod_rpow_neg ha hN j₀ (m j₀ + 1)
    have hprod_inv_nonneg : 0 ≤ ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹ := by
      refine Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr ?_)
      exact (rpow_lt_one_of_one_lt_of_neg (ha j) (neg_lt_zero.mpr hN)).le
    have htail_le : ∀ j₀ : Fin M, (a j₀ ^ (m j₀ + 1)) ^ (-N) ≤ (T / t) ^ (-N) := by
      intro j₀
      have hlog_pos : 0 < Real.log (a j₀) := Real.log_pos (ha j₀)
      have hu_lt : u j₀ < ((m j₀ + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u j₀)
      have h1 : Real.log (T / t) ≤ ((m j₀ + 1 : ℕ) : ℝ) * Real.log (a j₀) :=
        (div_le_iff₀ hlog_pos).mp hu_lt.le
      have h2 : T / t ≤ a j₀ ^ (m j₀ + 1) := by
        rw [← Real.exp_log (div_pos hT ht0)]
        calc Real.exp (Real.log (T / t))
            ≤ Real.exp (((m j₀ + 1 : ℕ) : ℝ) * Real.log (a j₀)) := Real.exp_le_exp.mpr h1
          _ = (a j₀) ^ (((m j₀ + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos (ha0 j₀), mul_comm]
          _ = a j₀ ^ (m j₀ + 1) := Real.rpow_natCast _ _
      exact rpow_le_rpow_of_nonpos (div_pos hT ht0) h2 (neg_nonpos.mpr hN.le)
    refine hsub_le.trans ?_
    rw [hg_eq]
    calc A * t ^ (-N) *
            ∑ j₀ : Fin M, ((a j₀ ^ (m j₀ + 1)) ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹)
        ≤ A * t ^ (-N) *
            ∑ _j₀ : Fin M, ((T / t) ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ ↦ ?_)
            (mul_nonneg hA.le (rpow_nonneg ht0.le _))
          exact mul_le_mul_of_nonneg_right (htail_le j₀) hprod_inv_nonneg
      _ = (M : ℝ) * A * (t ^ (-N) * (T / t) ^ (-N)) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = (M : ℝ) * A * T ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹ := by
          congr 2
          rw [← mul_rpow ht0.le (div_pos hT ht0).le, mul_div_cancel₀ _ ht0.ne']

/-- **Multiplicative lattice decay estimate**: given real bases `a : Fin M → ℝ` with `a j > 1`,
an exponent `N > 0`, and `ϕ : ℝ → ℂ` bounded by `C > 0` on `(0, ∞)` and decaying as
`‖ϕ t‖ ≤ A * t ^ (-N)` for `t ≥ T`, there exist `T₀ > 0` and `Cϕ > 0` such that
$$
  \sum_{k \in \mathbb{N}^M} \left\|\phi\!\left(\left(\prod_{j=1}^M a_j^{k_j}\right) t\right)\right\|
    \le C_\phi \lvert\log t\rvert^M
$$
for all `0 < t < T₀`. This holds for every `M : ℕ` (including `M = 0`). -/
theorem exists_tsum_norm_comp_pow_mul_le_log_pow {M : ℕ} {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {N A T C : ℝ} (hN : 0 < N) (hA : 0 < A) (hT : 0 < T) (hC : 0 < C)
    {ϕ : ℝ → ℂ} (hϕ_bdd : ∀ t > 0, ‖ϕ t‖ ≤ C)
    (hϕ_dec : ∀ t ≥ T, ‖ϕ t‖ ≤ A * t ^ (-N)) :
    ∃ T₀ > 0, ∃ Cϕ > 0, ∀ t : ℝ, 0 < t → t < T₀ →
      ∑' k : Fin M → ℕ, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖ ≤ Cϕ * |Real.log t| ^ M := by
  let T₀ : ℝ := min (Real.exp (-1)) (min T (T * Real.exp (-1)))
  have hT₀_pos : 0 < T₀ := by
    refine lt_min (Real.exp_pos _) (lt_min hT (mul_pos hT (Real.exp_pos _)))
  have hT₀_le_exp : T₀ ≤ Real.exp (-1) := min_le_left _ _
  have hT₀_le_T : T₀ ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  let L : ℝ := |Real.log T|
  let B_tail : ℝ := (M : ℝ) * A * T ^ (-N) * ∏ j : Fin M, (1 - (a j) ^ (-N))⁻¹
  have hB_tail_nonneg : 0 ≤ B_tail := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA.le) (rpow_nonneg hT.le _)) ?_
    refine Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr ?_)
    exact (rpow_lt_one_of_one_lt_of_neg (ha j) (neg_lt_zero.mpr hN)).le
  let B_box : ℝ := C * ∏ j : Fin M, (1 + (L + 1) / Real.log (a j))
  have hB_box_pos : 0 < B_box := by
    refine mul_pos hC (Finset.prod_pos fun j _ ↦ ?_)
    have hlog_pos : 0 < Real.log (a j) := Real.log_pos (ha j)
    positivity
  refine ⟨T₀, hT₀_pos, B_box + B_tail, add_pos_of_pos_of_nonneg hB_box_pos hB_tail_nonneg,
    fun t ht0 htT₀ ↦ ?_⟩
  have ht_le_T : t ≤ T := htT₀.le.trans hT₀_le_T
  have ht_le_exp : t ≤ Real.exp (-1) := htT₀.le.trans hT₀_le_exp
  have hlogt_le : Real.log t ≤ -1 := by
    calc Real.log t ≤ Real.log (Real.exp (-1)) := Real.log_le_log ht0 ht_le_exp
      _ = -1 := Real.log_exp (-1)
  have hone_le_abs : 1 ≤ |Real.log t| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have habs_eq : |Real.log t| = -Real.log t := abs_of_neg (by linarith)
  have hone_le_pow : 1 ≤ |Real.log t| ^ M := one_le_pow₀ hone_le_abs
  have hlogTt_le : Real.log (T / t) ≤ (L + 1) * |Real.log t| := by
    rw [Real.log_div hT.ne' ht0.ne', sub_eq_add_neg, ← habs_eq]
    have h1 : Real.log T ≤ L := le_abs_self _
    have h2 : L ≤ L * |Real.log t| := le_mul_of_one_le_right (abs_nonneg _) hone_le_abs
    linarith
  have hbox_le :
      ∏ j : Fin M, (1 + Real.log (T / t) / Real.log (a j)) ≤
        (∏ j : Fin M, (1 + (L + 1) / Real.log (a j))) * |Real.log t| ^ M := by
    have hpow_eq : |Real.log t| ^ M = ∏ _j : Fin M, |Real.log t| := by
      simp
    rw [hpow_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
    · have hlog_pos : 0 < Real.log (a j) := Real.log_pos (ha j)
      have hTt_ge : 1 ≤ T / t := (one_le_div ht0).mpr ht_le_T
      have hlogTt_nonneg : 0 ≤ Real.log (T / t) := Real.log_nonneg hTt_ge
      positivity
    · have hlog_pos : 0 < Real.log (a j) := Real.log_pos (ha j)
      calc 1 + Real.log (T / t) / Real.log (a j)
          ≤ |Real.log t| + ((L + 1) * |Real.log t|) / Real.log (a j) :=
            add_le_add hone_le_abs (div_le_div_of_nonneg_right hlogTt_le hlog_pos.le)
        _ = (1 + (L + 1) / Real.log (a j)) * |Real.log t| := by ring
  have hexp := tsum_norm_comp_pow_mul_le_explicit ha hN hA hT hC hϕ_bdd hϕ_dec ht0 ht_le_T
  calc ∑' k : Fin M → ℕ, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖
      ≤ C * (∏ j : Fin M, (1 + Real.log (T / t) / Real.log (a j))) + B_tail := hexp
    _ ≤ B_box * |Real.log t| ^ M + B_tail * |Real.log t| ^ M := by
        refine add_le_add ?_ (le_mul_of_one_le_right hB_tail_nonneg hone_le_pow)
        calc C * (∏ j : Fin M, (1 + Real.log (T / t) / Real.log (a j)))
            ≤ C * ((∏ j : Fin M, (1 + (L + 1) / Real.log (a j))) * |Real.log t| ^ M) :=
              mul_le_mul_of_nonneg_left hbox_le hC.le
          _ = B_box * |Real.log t| ^ M := by dsimp only [B_box]; ring
    _ = (B_box + B_tail) * |Real.log t| ^ M := by ring

/-- Specialization of `exists_tsum_norm_comp_pow_mul_le_log_pow` to natural-number exponents
`N > 1`, matching the standard lattice-counting lemma interface (and valid for all `M : ℕ`). -/
theorem exists_tsum_norm_comp_pow_mul_le_log_pow_of_gt_one {N M : ℕ} (hN : 1 < N)
    {a : Fin M → ℝ} (ha : ∀ j, 1 < a j)
    {C A T : ℝ} (hC : 0 < C) (hA : 0 < A) (hT : 0 < T)
    {ϕ : ℝ → ℂ} (hϕ_bdd : ∀ t > 0, ‖ϕ t‖ ≤ C)
    (hϕ_dec : ∀ t ≥ T, ‖ϕ t‖ ≤ A * t ^ (-(N : ℝ))) :
    ∃ T₀ > 0, ∃ Cϕ > 0, ∀ t : ℝ, 0 < t → t < T₀ →
      ∑' k : Fin M → ℕ, ‖ϕ ((∏ j : Fin M, a j ^ k j) * t)‖ ≤ Cϕ * |Real.log t| ^ M :=
  exists_tsum_norm_comp_pow_mul_le_log_pow ha (by exact_mod_cast (Nat.zero_lt_of_lt hN)) hA hT hC
    hϕ_bdd hϕ_dec

end LatticeDecay

end NumberField.AdelicTheta
