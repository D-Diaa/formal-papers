module

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Basic
public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
public import Mathlib.Data.List.Infix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gallager Random-Coding Lower Bound for the Binary Deletion Channel

Combinatorial supersequence counting, basic operational capacity bounds, and Gallager's
random-coding lower bound $C(d) \ge 1 - h_2(d)$ for the operational capacity `deletionCapacity`
of the binary deletion channel $\mathrm{BDC}(d)$ at deletion probability $d \in [0, 1/2)$.

## Main declarations

- `InformationTheory.card_filter_sublist_ofFn`: Levenshtein's exact formula
  $|\{x \in \{0, 1\}^n : z \preceq x\}| = \sum_{k=0}^{n-|z|} \binom{n}{k}$ for the number of
  length-`n` binary supersequences of a binary word `z` of length at most `n`.
- `InformationTheory.card_filter_sublist_ofFn_le_mul_choose`: binomial upper bound
  $|\{x \in \{0, 1\}^n : z \preceq x\}| \le (k + 1)\binom{n}{k}$ for $n - |z| \le k \le n/2$.
- `InformationTheory.card_filter_sublist_ofFn_le_pow_binEntropyBase2`: binary-entropy upper bound
  $|\{x \in \{0, 1\}^n : z \preceq x\}| \le (n + 1)\,2^{n h_2(k/n)}$ for $n - |z| \le k \le n/2$.
- `InformationTheory.deletionBlockCode_card_mul_one_sub_avgError_le`: finite-blockland bound
  $M(1 - P_e(\mathcal{C}, d)) \le 2^{n+1}$ on any `(n, M)` deletion block code.
- `InformationTheory.isAchievableDeletionRate_le_one`,
  `InformationTheory.bddAbove_isAchievableDeletionRate`,
  `InformationTheory.deletionCapacity_nonneg`,
  `InformationTheory.deletionCapacity_le_one`: basic operational capacity bounds
  $0 \le C(d) \le 1$.
- `InformationTheory.sum_maskProb_tail_count_false_le`: Chebyshev upper tail bound for the
  number of deleted positions under `maskProb`.
- `InformationTheory.exists_deletionBlockCode_avgError_le`: finite-block random-coding existence
  bound for `DeletionBlockCode n M` under an arbitrary typicality-decoding relation.
- `InformationTheory.isAchievableDeletionRate_of_lt_one_sub_binEntropyBase2`: achievability of
  every nonnegative rate $R < 1 - h_2(d)$ for $d \in [0, 1/2)$.
- `InformationTheory.gallager_deletionCapacity_lower_bound`: Gallager's lower bound
  $1 - h_2(d) \le C(d)$ for $d \in [0, 1/2)$.
- `InformationTheory.deletionCapacity_zero`: exact capacity $C(0) = 1$ at zero deletion rate.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace InformationTheory

open PaperLib.InformationTheory

/-! ### Levenshtein binary supersequence count and binary-entropy upper bound -/

/-- Pascal-type recurrence for partial binomial row sums
$\sum_{k=0}^{n-m} \binom{n}{k}$. -/
private lemma sum_choose_range_succ_succ {n m : ℕ} (hm : m < n) :
    (∑ k ∈ Finset.range (n - m + 1), (n + 1).choose k) =
      (∑ k ∈ Finset.range (n - (m + 1) + 1), n.choose k) +
        (∑ k ∈ Finset.range (n - m + 1), n.choose k) := by
  set r : ℕ := n - m
  have hr1 : n - (m + 1) + 1 = r := by omega
  rw [hr1]
  have hsplit : ∀ f : ℕ → ℕ,
      (∑ k ∈ Finset.range (r + 1), f k) = f 0 + ∑ k ∈ Finset.range r, f (k + 1) := by
    intro f
    rw [Finset.sum_range_succ', add_comm]
  rw [hsplit (fun k ↦ (n + 1).choose k), hsplit (fun k ↦ n.choose k)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
  ring

/-- **Levenshtein exact binary supersequence count**: for any binary word `z : List Bool` of
length at most `n`, the number of length-`n` binary words `x : Fin n → Bool` containing `z` as a
subsequence equals $\sum_{k=0}^{n - |z|} \binom{n}{k}$, independent of the bits of `z`. -/
theorem card_filter_sublist_ofFn (n : ℕ) {z : List Bool} (hz : z.length ≤ n) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ z.Sublist (List.ofFn x)).card =
      ∑ k ∈ Finset.range (n - z.length + 1), n.choose k := by
  induction n generalizing z with
  | zero =>
    have hz0 : z = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hz)
    subst hz0
    simp
  | succ n ih =>
    cases z with
    | nil =>
      simp only [List.nil_sublist, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, List.length_nil, Nat.sub_zero]
      exact (Nat.sum_range_choose (n + 1)).symm
    | cons b zs =>
      simp only [List.length_cons] at hz ⊢
      have hzs : zs.length ≤ n := Nat.succ_le_succ_iff.mp hz
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        Fin.consEquiv (fun _ ↦ Bool)
      have hcard :
          (Finset.univ.filter fun x : Fin (n + 1) → Bool ↦
              (b :: zs).Sublist (List.ofFn x)).card =
            (Finset.univ.filter fun p : Bool × (Fin n → Bool) ↦
              (b :: zs).Sublist (p.1 :: List.ofFn p.2)).card := by
        refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hof : List.ofFn x = (e.symm x).1 :: List.ofFn (e.symm x).2 := by
            have hx' : x = e (e.symm x) := (e.apply_symm_apply x).symm
            conv_lhs => rw [hx']
            exact List.ofFn_succ
          rwa [← hof]
        · intro x₁ _ x₂ _ h
          exact e.symm.injective h
        · intro p hp
          refine ⟨e p, ?_, e.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hof : List.ofFn (e p) = p.1 :: List.ofFn p.2 := List.ofFn_succ
          rwa [hof]
      rw [hcard]
      have hsplit :
          (Finset.univ.filter fun p : Bool × (Fin n → Bool) ↦
              (b :: zs).Sublist (p.1 :: List.ofFn p.2)).card =
            (Finset.univ.filter fun y : Fin n → Bool ↦ zs.Sublist (List.ofFn y)).card +
            (Finset.univ.filter fun y : Fin n → Bool ↦ (b :: zs).Sublist (List.ofFn y)).card := by
        have hsum := Finset.card_filter (fun p : Bool × (Fin n → Bool) ↦
          (b :: zs).Sublist (p.1 :: List.ofFn p.2)) Finset.univ
        rw [hsum, Fintype.sum_prod_type]
        have hbool : ∀ f : Bool → ℕ, (∑ c : Bool, f c) = f b + f (!b) := by
          intro f
          cases b <;> simp [add_comm]
        rw [hbool]
        congr 1
        · rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [List.cons_sublist_cons]
        · rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hiff : (b :: zs).Sublist ((!b) :: List.ofFn y) ↔
              (b :: zs).Sublist (List.ofFn y) := by
            constructor
            · intro h
              generalize hc : (!b) = c at h
              have hne' : c ≠ b := by rw [← hc]; cases b <;> decide
              cases h with
              | cons _ h' => exact h'
              | cons_cons _ _ => exact False.elim (hne' rfl)
            · intro h
              exact List.Sublist.cons (!b) h
          simp [hiff]
      rw [hsplit, ih hzs]
      by_cases hlt : zs.length < n
      · have hzs1 : (b :: zs).length ≤ n := by simpa using hlt
        rw [ih hzs1]
        simp only [List.length_cons, Nat.add_sub_add_right]
        rw [sum_choose_range_succ_succ hlt]
        ring
      · have heq : zs.length = n := by omega
        have hempty :
            (Finset.univ.filter fun y : Fin n → Bool ↦
              (b :: zs).Sublist (List.ofFn y)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hsub
          have hlen := hsub.length_le
          simp [List.length_ofFn, heq] at hlen
        rw [hempty, add_zero, heq]
        simp

/-- Monotonicity of binomial coefficients `n.choose j ≤ n.choose k` in the left half
`j ≤ k` with `2 * k ≤ n`. -/
private lemma choose_le_choose_of_le_half {n j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    n.choose j ≤ n.choose k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    subst hj
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hk' : 2 * k ≤ n := by omega
      refine (ih hjk' hk').trans ?_
      have hmul : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
        Nat.choose_succ_right_eq n k
      have hle : k + 1 ≤ n - k := by omega
      have hstep : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
        rw [hmul]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)

/-- Binomial upper bound on the number of length-`n` binary supersequences of `z`: when
$n - |z| \le k$ and $2k \le n$, at most $(k + 1)\binom{n}{k}$ binary words of length `n` contain
`z` as a subsequence. -/
theorem card_filter_sublist_ofFn_le_mul_choose {n k : ℕ} (hk : 2 * k ≤ n)
    {z : List Bool} (hzn : z.length ≤ n) (hz : n - z.length ≤ k) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ z.Sublist (List.ofFn x)).card ≤
      (k + 1) * n.choose k := by
  rw [card_filter_sublist_ofFn n hzn]
  calc ∑ j ∈ Finset.range (n - z.length + 1), n.choose j
      ≤ ∑ _j ∈ Finset.range (n - z.length + 1), n.choose k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact choose_le_choose_of_le_half (by omega) hk
    _ = (n - z.length + 1) * n.choose k := by simp
    _ ≤ (k + 1) * n.choose k := Nat.mul_le_mul_right _ (Nat.add_le_add_right hz 1)

/-- Standard binary-entropy upper bound $\binom{n}{k} \le 2^{n h_2(k / n)}$ for `k ≤ n`. -/
private lemma choose_le_two_rpow_binEntropyBase2 {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / (n : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [binEntropyBase2_zero]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have hn0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    simp [div_self hn0, binEntropyBase2_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkn)
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hbin : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    have hsum :
        (∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ)) = 1 := by
      rw [← add_pow p (1 - p) n]
      simp
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle := Finset.single_le_sum
      (f := fun j ↦ p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg h1p0.le _))
        (Nat.cast_nonneg _))
      hmem
    linarith
  have hprod_pos : 0 < p ^ k * (1 - p) ^ (n - k) :=
    mul_pos (pow_pos hp0 k) (pow_pos h1p0 (n - k))
  have hlog :
      Real.log (p ^ k * (1 - p) ^ (n - k)) = -((n : ℝ) * Real.binEntropy p) := by
    rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos h1p0 (n - k)).ne',
      Real.log_pow, Real.log_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ (k : ℝ) hn_pos.ne'
    have hn1p : (n : ℝ) * (1 - p) = (n : ℝ) - (k : ℝ) := by
      rw [mul_sub, mul_one, hnp]
    rw [hnk, ← hn1p, ← hnp]
    ring
  have hpow_eq :
      (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 p) = (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropyBase2_def]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hexp : Real.log 2 * ((n : ℝ) * (Real.binEntropy p / Real.log 2)) =
        (n : ℝ) * Real.binEntropy p := by
      field_simp [hlog2]
    rw [hexp]
    have hinv : p ^ k * (1 - p) ^ (n - k) = Real.exp (-((n : ℝ) * Real.binEntropy p)) := by
      rw [← hlog, Real.exp_log hprod_pos]
    rw [hinv, ← Real.exp_neg, neg_neg]
  have hle_inv : (n.choose k : ℝ) ≤ (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
    rw [← one_div, le_div_iff₀ hprod_pos]
    calc (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
        = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by ring
      _ ≤ 1 := hbin
  exact hle_inv.trans_eq hpow_eq.symm

/-- Binary-entropy upper bound on the number of length-`n` binary supersequences of `z`: when
$n - |z| \le k$ and $2k \le n$,
$|\{x \in \{0, 1\}^n : z \preceq x\}| \le (n + 1)\,2^{n h_2(k / n)}$. -/
theorem card_filter_sublist_ofFn_le_pow_binEntropyBase2 {n k : ℕ} (hk : 2 * k ≤ n)
    {z : List Bool} (hzn : z.length ≤ n) (hz : n - z.length ≤ k) :
    ((Finset.univ.filter fun x : Fin n → Bool ↦ z.Sublist (List.ofFn x)).card : ℝ) ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / (n : ℝ))) := by
  have hkn : k ≤ n := by omega
  have h1 :
      ((Finset.univ.filter fun x : Fin n → Bool ↦ z.Sublist (List.ofFn x)).card : ℝ) ≤
        (((k + 1) * n.choose k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_filter_sublist_ofFn_le_mul_choose hk hzn hz)
  have h2 : ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have h3 := choose_le_two_rpow_binEntropyBase2 hkn
  calc ((Finset.univ.filter fun x : Fin n → Bool ↦ z.Sublist (List.ofFn x)).card : ℝ)
      ≤ (((k + 1) * n.choose k : ℕ) : ℝ) := h1
    _ = ((k : ℝ) + 1) * (n.choose k : ℝ) := by push_cast; ring
    _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / (n : ℝ))) :=
        mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)

/-! ### Operational capacity bounds `0 ≤ deletionCapacity ≤ 1` -/

/-- Cardinality upper bound $|\mathcal{Y}_n| \le 2^{n+1}$ on the bounded binary output
alphabet. -/
private lemma card_boundedBitWord_le (n : ℕ) :
    Fintype.card (BoundedBitWord n) ≤ 2 ^ (n + 1) := by
  rw [Fintype.card_congr (BoundedBitWord.sigmaVectorEquiv n).symm, Fintype.card_sigma]
  have hcard : (∑ k : Fin (n + 1), Fintype.card (List.Vector Bool k.val)) =
      ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (List.Vector Bool k)) (n + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [card_vector]
  have hgeom : (∑ k ∈ Finset.range (n + 1), 2 ^ k) + 1 = 2 ^ (n + 1) := by
    clear hcard
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (n + 1)]
      omega
  rw [hcard]
  omega

/-- Finite-block cardinality bound for any `(n, M)` deletion block code:
$M(1 - P_e(\mathcal{C}, d)) \le 2^{n+1}$. -/
theorem deletionBlockCode_card_mul_one_sub_avgError_le (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {n M : ℕ} (hM : 0 < M) (C : DeletionBlockCode n M) :
    (M : ℝ) * (1 - deletionAvgError d hd0 hd1 C) ≤ (2 : ℝ) ^ (n + 1) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hrew : (M : ℝ) * (1 - deletionAvgError d hd0 hd1 C) =
      ∑ m : Fin M, (1 - deletionWordError d hd0 hd1 C m) := by
    rw [deletionAvgError_def, mul_sub, mul_one, mul_div_cancel₀ _ hM_ne,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hrew]
  have hcompl : ∀ m : Fin M, 1 - deletionWordError d hd0 hd1 C m =
      ∑ y : BoundedBitWord n,
        if C.decoder y = m then (deletionChannel d hd0 hd1 n (C.encoder m) y).toReal else 0 := by
    intro m
    rw [deletionWordError_def]
    have hsum1 :
        (∑ y : BoundedBitWord n, (deletionChannel d hd0 hd1 n (C.encoder m) y).toReal) = 1 :=
      PMF.sum_toReal_eq_one (deletionChannel d hd0 hd1 n (C.encoder m))
    rw [← hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : C.decoder y = m <;> simp [hy]
  simp_rw [hcompl]
  rw [Finset.sum_comm]
  have hinner : ∀ y : BoundedBitWord n,
      (∑ m : Fin M,
        if C.decoder y = m then (deletionChannel d hd0 hd1 n (C.encoder m) y).toReal else 0) =
      (deletionChannel d hd0 hd1 n (C.encoder (C.decoder y)) y).toReal := by
    intro y
    rw [Finset.sum_eq_single (C.decoder y)]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simp_rw [hinner]
  calc (∑ y : BoundedBitWord n,
          (deletionChannel d hd0 hd1 n (C.encoder (C.decoder y)) y).toReal)
      ≤ ∑ _y : BoundedBitWord n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hle1 : (deletionChannel d hd0 hd1 n (C.encoder (C.decoder y)) y).toReal ≤
            ∑ z : BoundedBitWord n,
              (deletionChannel d hd0 hd1 n (C.encoder (C.decoder y)) z).toReal :=
          Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
        rwa [PMF.sum_toReal_eq_one] at hle1
    _ = (Fintype.card (BoundedBitWord n) : ℝ) := by simp
    _ ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (card_boundedBitWord_le n)
    _ = (2 : ℝ) ^ (n + 1) := by push_cast; rfl

/-- Every achievable rate for the binary deletion channel satisfies `R ≤ 1`. -/
theorem isAchievableDeletionRate_le_one {d : ℝ} {hd0 : 0 ≤ d} {hd1 : d ≤ 1} {R : ℝ}
    (hR : IsAchievableDeletionRate d hd0 hd1 R) : R ≤ 1 := by
  rcases isAchievableDeletionRate_iff.mp hR with ⟨_, M, C, hM, herr, hrate⟩
  have hev_err : ∀ᶠ n in atTop, deletionAvgError d hd0 hd1 (C n) ≤ 1 / 2 :=
    herr.eventually (ge_mem_nhds (by norm_num))
  have hev_rate : ∀ᶠ n in atTop, deletionCodeRate n (M n) ≤ 1 + 2 / (n : ℝ) := by
    filter_upwards [hev_err, eventually_ge_atTop (1 : ℕ)] with n hn_err hn1
    have hMn : 0 < M n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hM n hn1)
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn
    have hbound := deletionBlockCode_card_mul_one_sub_avgError_le d hd0 hd1 hMn (C n)
    have hhalf : (M n : ℝ) * (1 / 2) ≤ (2 : ℝ) ^ (n + 1) :=
      (mul_le_mul_of_nonneg_left (by linarith) hMn_pos.le).trans hbound
    have hM_le : (M n : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) * 2 := by rw [pow_succ]
      linarith
    have hlog : Real.log (M n : ℝ) ≤ ((n : ℝ) + 2) * Real.log 2 := by
      have h1 := Real.log_le_log hMn_pos hM_le
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [deletionCodeRate_def, div_le_iff₀ (mul_pos hn_pos hlog2_pos)]
    have hmul : (1 + 2 / (n : ℝ)) * ((n : ℝ) * Real.log 2) = ((n : ℝ) + 2) * Real.log 2 := by
      field_simp [hn_pos.ne']
    rw [hmul]
    exact hlog
  have hlim : Tendsto (fun n : ℕ ↦ 1 + 2 / (n : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hrate hlim hev_rate

/-! ### Chebyshev tail bound for deleted positions under `maskProb` -/

/-- Equivalence splitting a length-`(n + 1)` vector into its leading bit and length-`n` tail. -/
private def vectorSplitEquiv (n : ℕ) :
    (Bool × List.Vector Bool n) ≃ List.Vector Bool (n + 1) where
  toFun p := p.2.cons p.1
  invFun v := (v.head, v.tail)
  left_inv := fun ⟨b, v⟩ ↦ by simp
  right_inv v := by simp

/-- Expected number of deleted coordinates (`false` entries) under `maskProb d`. -/
private lemma sum_maskProb_mul_count_false (d : ℝ) (n : ℕ) :
    (∑ e : List.Vector Bool n, maskProb d e.1 * (e.1.count false : ℝ)) = (n : ℝ) * d := by
  induction n with
  | zero =>
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    have hnil : (List.Vector.nil : List.Vector Bool 0).1 = [] := rfl
    simp [hnil]
  | succ n ih =>
    rw [← (vectorSplitEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue :
        (∑ v : List.Vector Bool n,
          maskProb d ((vectorSplitEquiv n) (true, v)).1 *
            (((vectorSplitEquiv n) (true, v)).1.count false : ℝ)) =
        (1 - d) * (∑ v : List.Vector Bool n, maskProb d v.1 * (v.1.count false : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change maskProb d (true :: v.1) * ((true :: v.1).count false : ℝ) = _
      rw [maskProb_cons_true, List.count_cons_of_ne (by decide)]
      ring
    have hfalse :
        (∑ v : List.Vector Bool n,
          maskProb d ((vectorSplitEquiv n) (false, v)).1 *
            (((vectorSplitEquiv n) (false, v)).1.count false : ℝ)) =
        d * (∑ v : List.Vector Bool n, maskProb d v.1 * (v.1.count false : ℝ)) +
          d * (∑ v : List.Vector Bool n, maskProb d v.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change maskProb d (false :: v.1) * ((false :: v.1).count false : ℝ) = _
      rw [maskProb_cons_false, List.count_cons_self]
      push_cast
      ring
    rw [htrue, hfalse, ih, sum_maskProb_vector]
    push_cast
    ring

/-- Variance of the number of deleted coordinates (`false` entries) under `maskProb d`. -/
private lemma sum_maskProb_mul_sq_sub_count_false (d : ℝ) (n : ℕ) :
    (∑ e : List.Vector Bool n,
        maskProb d e.1 * ((e.1.count false : ℝ) - (n : ℝ) * d) ^ 2) =
      (n : ℝ) * d * (1 - d) := by
  induction n with
  | zero =>
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    have hnil : (List.Vector.nil : List.Vector Bool 0).1 = [] := rfl
    simp [hnil]
  | succ n ih =>
    have hcenter :
        (∑ v : List.Vector Bool n,
          maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d)) = 0 := by
      have h1 :
          (∑ v : List.Vector Bool n,
            maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d)) =
          (∑ v : List.Vector Bool n, maskProb d v.1 * (v.1.count false : ℝ)) -
            (n : ℝ) * d * (∑ v : List.Vector Bool n, maskProb d v.1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [h1, sum_maskProb_mul_count_false, sum_maskProb_vector]
      ring
    rw [← (vectorSplitEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue :
        (∑ v : List.Vector Bool n,
          maskProb d ((vectorSplitEquiv n) (true, v)).1 *
            ((((vectorSplitEquiv n) (true, v)).1.count false : ℝ) -
              ((n + 1 : ℕ) : ℝ) * d) ^ 2) =
        (1 - d) * (∑ v : List.Vector Bool n,
            maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d) ^ 2) -
          2 * d * (1 - d) * (∑ v : List.Vector Bool n,
            maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d)) +
          (1 - d) * d ^ 2 * (∑ v : List.Vector Bool n, maskProb d v.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change maskProb d (true :: v.1) *
        (((true :: v.1).count false : ℝ) - ((n + 1 : ℕ) : ℝ) * d) ^ 2 = _
      rw [maskProb_cons_true, List.count_cons_of_ne (by decide)]
      push_cast
      ring
    have hfalse :
        (∑ v : List.Vector Bool n,
          maskProb d ((vectorSplitEquiv n) (false, v)).1 *
            ((((vectorSplitEquiv n) (false, v)).1.count false : ℝ) -
              ((n + 1 : ℕ) : ℝ) * d) ^ 2) =
        d * (∑ v : List.Vector Bool n,
            maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d) ^ 2) +
          2 * d * (1 - d) * (∑ v : List.Vector Bool n,
            maskProb d v.1 * ((v.1.count false : ℝ) - (n : ℝ) * d)) +
          d * (1 - d) ^ 2 * (∑ v : List.Vector Bool n, maskProb d v.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change maskProb d (false :: v.1) *
        (((false :: v.1).count false : ℝ) - ((n + 1 : ℕ) : ℝ) * d) ^ 2 = _
      rw [maskProb_cons_false, List.count_cons_self]
      push_cast
      ring
    rw [htrue, hfalse, ih, hcenter, sum_maskProb_vector]
    push_cast
    ring

/-- **Chebyshev tail bound for the deletion count**: for `d ∈ [0, 1]`, `δ > 0`, and `1 ≤ n`,
the total probability weight under `maskProb d` of masks deleting strictly more than
`(d + δ) * n` bits is at most `d * (1 - d) / (n * δ ^ 2)`. -/
theorem sum_maskProb_tail_count_false_le {d δ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ e : List.Vector Bool n,
        if (d + δ) * (n : ℝ) < (e.1.count false : ℝ) then maskProb d e.1 else 0) ≤
      d * (1 - d) / ((n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdenom_pos : 0 < ((n : ℝ) * δ) ^ 2 := by positivity
  have hmul_le :
      ((n : ℝ) * δ) ^ 2 *
        (∑ e : List.Vector Bool n,
          if (d + δ) * (n : ℝ) < (e.1.count false : ℝ) then maskProb d e.1 else 0) ≤
      (n : ℝ) * d * (1 - d) := by
    rw [← sum_maskProb_mul_sq_sub_count_false d n, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hp : 0 ≤ maskProb d e.1 := maskProb_nonneg hd0 hd1 e.1
    split_ifs with hlt
    · have hdiff : (n : ℝ) * δ ≤ (e.1.count false : ℝ) - (n : ℝ) * d := by linarith
      have hsq : ((n : ℝ) * δ) ^ 2 ≤ ((e.1.count false : ℝ) - (n : ℝ) * d) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      calc ((n : ℝ) * δ) ^ 2 * maskProb d e.1
          = maskProb d e.1 * ((n : ℝ) * δ) ^ 2 := mul_comm _ _
        _ ≤ maskProb d e.1 * ((e.1.count false : ℝ) - (n : ℝ) * d) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hp
    · rw [mul_zero]
      exact mul_nonneg hp (sq_nonneg _)
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
  have heq :
      (∑ e : List.Vector Bool n,
          if (d + δ) * (n : ℝ) < (e.1.count false : ℝ)
          then maskProb d e.1 else 0) * ((n : ℝ) * δ ^ 2) =
      (((n : ℝ) * δ) ^ 2 *
        (∑ e : List.Vector Bool n,
          if (d + δ) * (n : ℝ) < (e.1.count false : ℝ) then maskProb d e.1 else 0)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [heq, div_le_iff₀ hn_pos]
  calc ((n : ℝ) * δ) ^ 2 *
          (∑ e : List.Vector Bool n,
            if (d + δ) * (n : ℝ) < (e.1.count false : ℝ) then maskProb d e.1 else 0)
      ≤ (n : ℝ) * d * (1 - d) := hmul_le
    _ = d * (1 - d) * (n : ℝ) := by ring

/-! ### Finite-block random-coding existence bound for deletion block codes -/

/-- `maskSubseq x e` is always a subsequence of `x`. -/
private lemma maskSubseq_sublist (x e : List Bool) : (maskSubseq x e).Sublist x := by
  induction x generalizing e with
  | nil => simp
  | cons b xs ih =>
    cases e with
    | nil => simp
    | cons m es =>
      cases m with
      | false =>
        simp only [maskSubseq_cons_false]
        exact List.Sublist.cons b (ih es)
      | true =>
        simp only [maskSubseq_cons_true]
        exact List.Sublist.cons_cons b (ih es)

/-- Splitting a function `Fin M → α` at a distinguished coordinate `m : Fin M`. -/
private def piSplitAtCoord {α : Type*} {M : ℕ} (m : Fin M) :
    (Fin M → α) ≃ α × ({j : Fin M // j ≠ m} → α) where
  toFun X := (X m, fun j ↦ X j.1)
  invFun p j := if h : j = m then p.1 else p.2 ⟨j, h⟩
  left_inv X := by
    funext j
    by_cases h : j = m
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨a, f⟩ ↦ by
    refine Prod.ext ?_ ?_
    · simp
    · funext ⟨j, hj⟩
      simp [hj]

/-- **Finite-block random-coding existence lemma for the binary deletion channel**: given a
decoding compatibility relation `P : (Fin n → Bool) → BoundedBitWord n → Prop` whose
atypical-output probability is uniformly at most `ε_tail` for every input codeword and whose
compatible input-ball size is uniformly at most `K` for every channel output, there exists a
deterministic `(n, M)` deletion block code whose uniform-message average decoding error is at
most `ε_tail + ((M - 1 : ℕ) : ℝ) * (K / 2 ^ n)`. -/
theorem exists_deletionBlockCode_avgError_le (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {n M : ℕ} (hM : 0 < M) (P : (Fin n → Bool) → BoundedBitWord n → Prop)
    [∀ x y, Decidable (P x y)]
    {ε_tail K : ℝ}
    (htail : ∀ x : Fin n → Bool,
      (∑ y : BoundedBitWord n,
        if ¬ P x y then (deletionChannel d hd0 hd1 n (List.Vector.ofFn x) y).toReal else 0) ≤
        ε_tail)
    (hball : ∀ y : BoundedBitWord n,
      ((Finset.univ.filter fun x : Fin n → Bool ↦ P x y).card : ℝ) ≤ K) :
    ∃ C : DeletionBlockCode n M,
      deletionAvgError d hd0 hd1 C ≤ ε_tail + ((M - 1 : ℕ) : ℝ) * (K / (2 : ℝ) ^ n) := by
  let randCode : (Fin M → Fin n → Bool) → DeletionBlockCode n M := fun X ↦
    { encoder := fun m ↦ List.Vector.ofFn (X m)
      decoder := fun y ↦
        if h : (Finset.univ.filter fun m : Fin M ↦ P (X m) y).Nonempty then
          (Finset.univ.filter fun m : Fin M ↦ P (X m) y).min' h
        else ⟨0, hM⟩ }
  set B : ℝ := ε_tail + ((M - 1 : ℕ) : ℝ) * (K / (2 : ℝ) ^ n)
  set N : ℕ := Fintype.card (Fin M → Fin n → Bool)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Fintype.card_pos_iff.mpr ⟨fun _ _ ↦ false⟩
    exact Nat.cast_pos.mpr this
  have hper_msg : ∀ m : Fin M,
      (∑ X : Fin M → Fin n → Bool, deletionWordError d hd0 hd1 (randCode X) m) ≤ (N : ℝ) * B := by
    intro m
    have hpt : ∀ X : Fin M → Fin n → Bool,
        deletionWordError d hd0 hd1 (randCode X) m ≤
          (∑ y : BoundedBitWord n,
            if ¬ P (X m) y then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) +
          ∑ m' ∈ Finset.univ.erase m,
            ∑ y : BoundedBitWord n,
              if P (X m') y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0 := by
      intro X
      rw [deletionWordError_def]
      rw [Finset.sum_comm (s := Finset.univ.erase m) (t := Finset.univ)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hw : 0 ≤ (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal :=
        ENNReal.toReal_nonneg
      have hsum_nonneg : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
          if P (X m') y then
            (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hw; exact le_rfl]
      by_cases hdec : (randCode X).decoder y ≠ m
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hdec)]
        by_cases hPm : P (X m) y
        · have hne : (Finset.univ.filter fun j : Fin M ↦ P (X j) y).Nonempty :=
            ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hPm⟩⟩
          set m₀ : Fin M := (Finset.univ.filter fun j : Fin M ↦ P (X j) y).min' hne
          have hdec_eq : (randCode X).decoder y = m₀ := dite_eq_left hne
          have hm₀_mem : m₀ ∈ Finset.univ.filter fun j : Fin M ↦ P (X j) y :=
            Finset.min'_mem _ hne
          have hPm₀ : P (X m₀) y := (Finset.mem_filter.mp hm₀_mem).2
          have hm₀_ne : m₀ ≠ m := hdec_eq ▸ hdec
          have hsingle :
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal ≤
                ∑ m' ∈ Finset.univ.erase m,
                  if P (X m') y then
                    (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0 := by
            have hmem' : m₀ ∈ Finset.univ.erase m :=
              Finset.mem_erase.mpr ⟨hm₀_ne, Finset.mem_univ m₀⟩
            have hle := Finset.single_le_sum
              (f := fun m' ↦ if P (X m') y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> [exact hw; exact le_rfl])
              hmem'
            simpa [hPm₀] using hle
          have hfirst : 0 ≤ (if ¬ P (X m) y then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) := by
            simp [hPm]
          linarith
        · have hfirst :
              (if ¬ P (X m) y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) =
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal := by
            simp [hPm]
          linarith
      · push Not at hdec
        have hzero :
            (if (randCode X).decoder y ≠ m then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) = 0 := by
          simp [hdec]
        rw [hzero]
        have hfirst : 0 ≤ (if ¬ P (X m) y then
            (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) := by
          split_ifs <;> linarith
        exact add_nonneg hfirst hsum_nonneg
    have hsum1 :
        (∑ X : Fin M → Fin n → Bool,
          ∑ y : BoundedBitWord n,
            if ¬ P (X m) y then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) ≤
        (N : ℝ) * ε_tail := by
      have hcard_split :
          (N : ℝ) = (Fintype.card (Fin n → Bool) : ℝ) *
            (Fintype.card ({j : Fin M // j ≠ m} → Fin n → Bool) : ℝ) := by
        have h := Fintype.card_congr (piSplitAtCoord (α := Fin n → Bool) m)
        rw [Fintype.card_prod] at h
        exact_mod_cast h
      rw [← (piSplitAtCoord (α := Fin n → Bool) m).symm.sum_comp, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin n → Bool,
          (∑ Xr : {j : Fin M // j ≠ m} → Fin n → Bool,
            ∑ y : BoundedBitWord n,
              if ¬ P ((piSplitAtCoord m).symm (x, Xr) m) y then
                (deletionChannel d hd0 hd1 n
                  (List.Vector.ofFn ((piSplitAtCoord m).symm (x, Xr) m)) y).toReal
              else 0) ≤
          (Fintype.card ({j : Fin M // j ≠ m} → Fin n → Bool) : ℝ) * ε_tail := by
        intro x
        have hconst : ∀ Xr : {j : Fin M // j ≠ m} → Fin n → Bool,
            (piSplitAtCoord m).symm (x, Xr) m = x := fun _ ↦ by
          simp [piSplitAtCoord]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (htail x) (Nat.cast_nonneg _)
      calc (∑ x : Fin n → Bool,
              ∑ Xr : {j : Fin M // j ≠ m} → Fin n → Bool,
                ∑ y : BoundedBitWord n,
                  if ¬ P ((piSplitAtCoord m).symm (x, Xr) m) y then
                    (deletionChannel d hd0 hd1 n
                      (List.Vector.ofFn ((piSplitAtCoord m).symm (x, Xr) m)) y).toReal
                  else 0)
          ≤ ∑ _x : Fin n → Bool,
              (Fintype.card ({j : Fin M // j ≠ m} → Fin n → Bool) : ℝ) * ε_tail :=
            Finset.sum_le_sum fun x _ ↦ hinner x
        _ = (Fintype.card (Fin n → Bool) : ℝ) *
              ((Fintype.card ({j : Fin M // j ≠ m} → Fin n → Bool) : ℝ) * ε_tail) := by
            simp [nsmul_eq_mul]
        _ = (N : ℝ) * ε_tail := by rw [hcard_split]; ring
    have hsum2 : ∀ m' ∈ Finset.univ.erase m,
        (∑ X : Fin M → Fin n → Bool,
          ∑ y : BoundedBitWord n,
            if P (X m') y then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) ≤
        (N : ℝ) * (K / (2 : ℝ) ^ n) := by
      intro m' hm'
      have hm'_ne : m ≠ m' := (Finset.mem_erase.mp hm').1.symm
      have hcard_split :
          (N : ℝ) = (2 : ℝ) ^ n *
            (Fintype.card ({j : Fin M // j ≠ m'} → Fin n → Bool) : ℝ) := by
        have h : N = 2 ^ n * Fintype.card ({j : Fin M // j ≠ m'} → Fin n → Bool) := by
          have hc := Fintype.card_congr (piSplitAtCoord (α := Fin n → Bool) m')
          rw [Fintype.card_prod] at hc
          have h1 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
          rw [h1] at hc
          exact hc
        exact_mod_cast h
      rw [← (piSplitAtCoord (α := Fin n → Bool) m').symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      have hinner : ∀ Xr : {j : Fin M // j ≠ m'} → Fin n → Bool,
          (∑ x' : Fin n → Bool,
            ∑ y : BoundedBitWord n,
              if P ((piSplitAtCoord m').symm (x', Xr) m') y then
                (deletionChannel d hd0 hd1 n
                  (List.Vector.ofFn ((piSplitAtCoord m').symm (x', Xr) m)) y).toReal
              else 0) ≤ K := by
        intro Xr
        have hm'eq : ∀ x' : Fin n → Bool,
            (piSplitAtCoord m').symm (x', Xr) m' = x' := fun _ ↦ by
          simp [piSplitAtCoord]
        have hmeq : ∀ x' : Fin n → Bool,
            (piSplitAtCoord m').symm (x', Xr) m = Xr ⟨m, hm'_ne⟩ := fun _ ↦ by
          simp [piSplitAtCoord, hm'_ne]
        simp_rw [hm'eq, hmeq]
        rw [Finset.sum_comm]
        calc (∑ y : BoundedBitWord n,
                ∑ x' : Fin n → Bool,
                  if P x' y then
                    (deletionChannel d hd0 hd1 n
                      (List.Vector.ofFn (Xr ⟨m, hm'_ne⟩)) y).toReal
                  else 0)
            = ∑ y : BoundedBitWord n,
                ((Finset.univ.filter fun x' : Fin n → Bool ↦ P x' y).card : ℝ) *
                  (deletionChannel d hd0 hd1 n
                    (List.Vector.ofFn (Xr ⟨m, hm'_ne⟩)) y).toReal := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y : BoundedBitWord n,
                K * (deletionChannel d hd0 hd1 n
                  (List.Vector.ofFn (Xr ⟨m, hm'_ne⟩)) y).toReal :=
              Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_right (hball y) ENNReal.toReal_nonneg
          _ = K * ∑ y : BoundedBitWord n,
                (deletionChannel d hd0 hd1 n
                  (List.Vector.ofFn (Xr ⟨m, hm'_ne⟩)) y).toReal := (Finset.mul_sum _ _ _).symm
          _ = K := by rw [PMF.sum_toReal_eq_one, mul_one]
      calc (∑ Xr : {j : Fin M // j ≠ m'} → Fin n → Bool,
              ∑ x' : Fin n → Bool,
                ∑ y : BoundedBitWord n,
                  if P ((piSplitAtCoord m').symm (x', Xr) m') y then
                    (deletionChannel d hd0 hd1 n
                      (List.Vector.ofFn ((piSplitAtCoord m').symm (x', Xr) m)) y).toReal
                  else 0)
          ≤ ∑ _Xr : {j : Fin M // j ≠ m'} → Fin n → Bool, K :=
            Finset.sum_le_sum fun Xr _ ↦ hinner Xr
        _ = (Fintype.card ({j : Fin M // j ≠ m'} → Fin n → Bool) : ℝ) * K := by
            simp [nsmul_eq_mul]
        _ = (N : ℝ) * (K / (2 : ℝ) ^ n) := by
            rw [hcard_split]
            have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
            field_simp [h2n]
    calc (∑ X : Fin M → Fin n → Bool, deletionWordError d hd0 hd1 (randCode X) m)
        ≤ ∑ X : Fin M → Fin n → Bool,
            ((∑ y : BoundedBitWord n,
              if ¬ P (X m) y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) +
            ∑ m' ∈ Finset.univ.erase m,
              ∑ y : BoundedBitWord n,
                if P (X m') y then
                  (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) :=
          Finset.sum_le_sum fun X _ ↦ hpt X
      _ = (∑ X : Fin M → Fin n → Bool,
            ∑ y : BoundedBitWord n,
              if ¬ P (X m) y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) +
          ∑ X : Fin M → Fin n → Bool,
            ∑ m' ∈ Finset.univ.erase m,
              ∑ y : BoundedBitWord n,
                if P (X m') y then
                  (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0 := by
          rw [Finset.sum_add_distrib]
      _ = (∑ X : Fin M → Fin n → Bool,
            ∑ y : BoundedBitWord n,
              if ¬ P (X m) y then
                (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0) +
          ∑ m' ∈ Finset.univ.erase m,
            ∑ X : Fin M → Fin n → Bool,
              ∑ y : BoundedBitWord n,
                if P (X m') y then
                  (deletionChannel d hd0 hd1 n (List.Vector.ofFn (X m)) y).toReal else 0 := by
          congr 1
          exact Finset.sum_comm
      _ ≤ (N : ℝ) * ε_tail +
            ∑ _m' ∈ Finset.univ.erase m, (N : ℝ) * (K / (2 : ℝ) ^ n) :=
          add_le_add hsum1 (Finset.sum_le_sum hsum2)
      _ = (N : ℝ) * ε_tail + ((M - 1 : ℕ) : ℝ) * ((N : ℝ) * (K / (2 : ℝ) ^ n)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) * B := by dsimp [B]; ring
  have havg_sum :
      (∑ X : Fin M → Fin n → Bool, deletionAvgError d hd0 hd1 (randCode X)) ≤ (N : ℝ) * B := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    simp_rw [deletionAvgError_def]
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hM_pos]
    calc (∑ m : Fin M,
            ∑ X : Fin M → Fin n → Bool, deletionWordError d hd0 hd1 (randCode X) m)
        ≤ ∑ _m : Fin M, (N : ℝ) * B := Finset.sum_le_sum fun m _ ↦ hper_msg m
      _ = (N : ℝ) * B * (M : ℝ) := by simp [mul_comm]
  by_contra hno
  push Not at hno
  have hgt :
      (N : ℝ) * B < ∑ X : Fin M → Fin n → Bool, deletionAvgError d hd0 hd1 (randCode X) := by
    have hne : (Finset.univ : Finset (Fin M → Fin n → Bool)).Nonempty :=
      ⟨fun _ _ ↦ false, Finset.mem_univ _⟩
    calc (N : ℝ) * B
        = ∑ _X : Fin M → Fin n → Bool, B := by simp [N, nsmul_eq_mul]
      _ < ∑ X : Fin M → Fin n → Bool, deletionAvgError d hd0 hd1 (randCode X) :=
          Finset.sum_lt_sum_of_nonempty hne fun X _ ↦ hno (randCode X)
  linarith

/-! ### Gallager's random-coding lower bound on `deletionCapacity` -/

/-- Monotonicity of `binEntropyBase2` on `[0, 1 / 2]`. -/
private lemma binEntropyBase2_mono_on {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binEntropyBase2 p ≤ binEntropyBase2 q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBase2_def, binEntropyBase2_def]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have h2inv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hp_mem : p ∈ Set.Icc (0 : ℝ) (2 : ℝ)⁻¹ := ⟨hp0, by linarith⟩
  have hq_mem : q ∈ Set.Icc (0 : ℝ) (2 : ℝ)⁻¹ := ⟨hp0.trans hpq, by linarith⟩
  exact Real.binEntropy_strictMonoOn.monotoneOn hp_mem hq_mem hpq

/-- Pushing a test function forward along `deletionChannel` to an expectation over retention
masks. -/
private lemma sum_deletionChannel_ite_eq_maskProb (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {n : ℕ} (x : Fin n → Bool) (Q : BoundedBitWord n → Prop) [DecidablePred Q] :
    (∑ y : BoundedBitWord n,
        if Q y then (deletionChannel d hd0 hd1 n (List.Vector.ofFn x) y).toReal else 0) =
      ∑ e : List.Vector Bool n,
        if Q ⟨maskSubseq (List.ofFn x) e.1,
            (length_maskSubseq_le _ _).trans (List.length_ofFn).le⟩
        then maskProb d e.1 else 0 := by
  have hrew : ∀ y : BoundedBitWord n,
      (deletionChannel d hd0 hd1 n (List.Vector.ofFn x) y).toReal =
        ∑ e : List.Vector Bool n,
          if maskSubseq (List.ofFn x) e.1 = y.1 then maskProb d e.1 else 0 := by
    intro y
    rw [deletionChannel_apply, toReal_deletionWordPMF_apply]
    have hval : (List.Vector.ofFn x).1 = List.ofFn x := List.Vector.toList_ofFn x
    have hlen : (List.Vector.ofFn x).1.length = n := (List.Vector.ofFn x).2
    refine Finset.sum_bij (fun e _ ↦ ⟨e.1, e.2.trans hlen⟩) ?_ ?_ ?_ ?_
    · intro e _
      exact Finset.mem_univ _
    · intro e₁ _ e₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro e _
      exact ⟨⟨e.1, e.2.trans hlen.symm⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro e _
      simp only [hval]
  simp_rw [hrew]
  have hpush : ∀ y : BoundedBitWord n,
      (if Q y then
          ∑ e : List.Vector Bool n,
            if maskSubseq (List.ofFn x) e.1 = y.1 then maskProb d e.1 else 0
        else 0) =
      ∑ e : List.Vector Bool n,
        if Q y ∧ maskSubseq (List.ofFn x) e.1 = y.1 then maskProb d e.1 else 0 := by
    intro y
    by_cases hQy : Q y
    · simp [hQy]
    · simp [hQy]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let y₀ : BoundedBitWord n :=
    ⟨maskSubseq (List.ofFn x) e.1, (length_maskSubseq_le _ _).trans (List.length_ofFn).le⟩
  rw [Finset.sum_eq_single y₀]
  · simp [y₀]
  · intro y _ hy
    have hne : maskSubseq (List.ofFn x) e.1 ≠ y.1 := fun h ↦ hy (Subtype.ext h.symm)
    simp [hne]
  · intro h
    exact False.elim (h (Finset.mem_univ y₀))

/-- Polynomial-times-geometric decay `((n : ℝ) + 1) * r ^ n → 0` for `0 ≤ r < 1`. -/
private lemma tendsto_add_one_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (nhds 0) := by
    simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one (1 : ℕ) hr0 hr1
  have h2 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsum : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n + r ^ n) atTop (nhds (0 + 0)) := h1.add h2
  simpa [add_mul, one_mul] using hsum

/-- **Achievability below the Gallager rate**: for every deletion probability $d \in [0, 1/2)$
and every rate $0 \le R < 1 - h_2(d)$, the rate `R` is operationally achievable for the binary
deletion channel. -/
theorem isAchievableDeletionRate_of_lt_one_sub_binEntropyBase2 {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hd_half : d < 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < 1 - binEntropyBase2 d) :
    IsAchievableDeletionRate d hd0 hd1 R := by
  classical
  have hcont : Continuous binEntropyBase2 :=
    (Real.binEntropy_continuous.div_const (Real.log 2)).congr fun p ↦
      (binEntropyBase2_def p).symm
  have hlt_h2 : binEntropyBase2 d < 1 - R := by linarith
  have hopen : IsOpen {p : ℝ | p < 1 / 2 ∧ binEntropyBase2 p < 1 - R} :=
    (isOpen_lt continuous_id continuous_const).inter (isOpen_lt hcont continuous_const)
  have hd_mem : d ∈ {p : ℝ | p < 1 / 2 ∧ binEntropyBase2 p < 1 - R} := ⟨hd_half, hlt_h2⟩
  rcases Metric.isOpen_iff.mp hopen d hd_mem with ⟨ε, hε, hball_open⟩
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hdist : dist (d + δ) d < ε := by
    rw [Real.dist_eq]
    have hsub : d + δ - d = δ := by ring
    rw [hsub, abs_of_pos hδ]
    exact half_lt_self hε
  have hdδ_prop := hball_open hdist
  have hdδ_half : d + δ < 1 / 2 := hdδ_prop.1
  have hdδ_ent : binEntropyBase2 (d + δ) < 1 - R := hdδ_prop.2
  set η : ℝ := 1 - R - binEntropyBase2 (d + δ)
  have hη : 0 < η := by dsimp [η]; linarith
  let M : ℕ → ℕ := fun n ↦ max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  let k_hi : ℕ → ℕ := fun n ↦ Nat.floor ((d + δ) * (n : ℝ))
  let errBound : ℕ → ℝ := fun n ↦
    d * (1 - d) / ((n : ℝ) * δ ^ 2) + ((n : ℝ) + 1) * ((2 : ℝ) ^ (-η)) ^ n
  have hexists : ∀ n : ℕ, ∃ C : DeletionBlockCode n (M n),
      1 ≤ n → deletionAvgError d hd0 hd1 C ≤ errBound n := by
    intro n
    by_cases hn1 : 1 ≤ n
    · have hMn : 0 < M n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
      let P : (Fin n → Bool) → BoundedBitWord n → Prop :=
        fun x y ↦ y.1.Sublist (List.ofFn x) ∧ n - y.1.length ≤ k_hi n
      have htail : ∀ x : Fin n → Bool,
          (∑ y : BoundedBitWord n,
            if ¬ P x y then
              (deletionChannel d hd0 hd1 n (List.Vector.ofFn x) y).toReal else 0) ≤
          d * (1 - d) / ((n : ℝ) * δ ^ 2) := by
        intro x
        rw [sum_deletionChannel_ite_eq_maskProb d hd0 hd1 x (fun y ↦ ¬ P x y)]
        have hle_sum :
            (∑ e : List.Vector Bool n,
              if ¬ P x ⟨maskSubseq (List.ofFn x) e.1,
                  (length_maskSubseq_le _ _).trans (List.length_ofFn).le⟩
              then maskProb d e.1 else 0) ≤
            ∑ e : List.Vector Bool n,
              if (d + δ) * (n : ℝ) < (e.1.count false : ℝ) then maskProb d e.1 else 0 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hp : 0 ≤ maskProb d e.1 := maskProb_nonneg hd0 hd1 e.1
          by_cases hnot : ¬ P x ⟨maskSubseq (List.ofFn x) e.1,
              (length_maskSubseq_le _ _).trans (List.length_ofFn).le⟩
          · by_cases hlt : (d + δ) * (n : ℝ) < (e.1.count false : ℝ)
            · simp [hnot, hlt]
            · exfalso
              apply hnot
              refine ⟨maskSubseq_sublist (List.ofFn x) e.1, ?_⟩
              have hlen_eq : (List.ofFn x).length = e.1.length := by
                rw [List.length_ofFn, e.2]
              have hsub_len : (maskSubseq (List.ofFn x) e.1).length = e.1.count true :=
                length_maskSubseq_eq_count_true hlen_eq
              have hsum_cnt := count_true_add_count_false e.1
              have hsub_cf : n - (maskSubseq (List.ofFn x) e.1).length = e.1.count false := by
                have he2 := e.2
                omega
              rw [hsub_cf]
              have hle_r : (e.1.count false : ℝ) ≤ (d + δ) * (n : ℝ) := not_lt.mp hlt
              exact Nat.le_floor hle_r
          · simp only [hnot, ↓reduceIte]
            split_ifs
            · exact hp
            · exact le_rfl
        exact hle_sum.trans (sum_maskProb_tail_count_false_le hd0 hd1 hδ hn1)
      have hk_le_real : (k_hi n : ℝ) ≤ (d + δ) * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) hn_pos.le)
      have h2k : 2 * k_hi n ≤ n := by
        have hlt : (2 * k_hi n : ℝ) < (n : ℝ) := by
          have : (2 : ℝ) * (k_hi n : ℝ) ≤ 2 * ((d + δ) * (n : ℝ)) := by linarith
          have : 2 * ((d + δ) * (n : ℝ)) < (n : ℝ) := by nlinarith
          linarith
        exact_mod_cast hlt.le
      have hdiv_le : (k_hi n : ℝ) / (n : ℝ) ≤ d + δ := (div_le_iff₀ hn_pos).mpr hk_le_real
      have hball : ∀ y : BoundedBitWord n,
          ((Finset.univ.filter fun x : Fin n → Bool ↦ P x y).card : ℝ) ≤
            ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ)) := by
        intro y
        by_cases hy : n - y.1.length ≤ k_hi n
        · have hsub_le :
              (Finset.univ.filter fun x : Fin n → Bool ↦ P x y).card ≤
                (Finset.univ.filter fun x : Fin n → Bool ↦ y.1.Sublist (List.ofFn x)).card :=
            Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hx ⊢
              exact hx.1
          have h1 :
              ((Finset.univ.filter fun x : Fin n → Bool ↦ P x y).card : ℝ) ≤
                ((n : ℝ) + 1) *
                  (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k_hi n : ℝ) / (n : ℝ))) :=
            (Nat.cast_le.mpr hsub_le).trans
              (card_filter_sublist_ofFn_le_pow_binEntropyBase2 h2k y.2 hy)
          have hmono :
              binEntropyBase2 ((k_hi n : ℝ) / (n : ℝ)) ≤ binEntropyBase2 (d + δ) :=
            binEntropyBase2_mono_on (by positivity) hdiv_le hdδ_half.le
          have hrpow :
              (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k_hi n : ℝ) / (n : ℝ))) ≤
                (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hmono hn_pos.le)
          exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
        · have hempty : (Finset.univ.filter fun x : Fin n → Bool ↦ P x y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x _ hP
            exact hy hP.2
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          positivity
      rcases exists_deletionBlockCode_avgError_le d hd0 hd1 hMn P htail hball with ⟨C, hC⟩
      refine ⟨C, fun _ ↦ hC.trans ?_⟩
      have hM_sub : ((M n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        dsimp [M]
        by_cases hfl : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) = 0
        · rw [hfl]; simp [Real.rpow_nonneg]
        · have hfl1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.pos_of_ne_zero hfl
          rw [max_eq_right hfl1]
          have hle1 : ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) - 1 : ℕ) : ℝ) ≤
              (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le _ _)
          exact hle1.trans (Nat.floor_le (Real.rpow_nonneg (by norm_num) _))
      have hfrac_nonneg :
          0 ≤ (((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ))) / (2 : ℝ) ^ n := by
        positivity
      have hterm2 :
          ((M n - 1 : ℕ) : ℝ) *
              ((((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ))) / (2 : ℝ) ^ n) ≤
            ((n : ℝ) + 1) * ((2 : ℝ) ^ (-η)) ^ n := by
        calc ((M n - 1 : ℕ) : ℝ) *
                ((((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ))) / (2 : ℝ) ^ n)
            ≤ (2 : ℝ) ^ ((n : ℝ) * R) *
                ((((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ))) / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right hM_sub hfrac_nonneg
          _ = ((n : ℝ) + 1) * ((2 : ℝ) ^ (-η)) ^ n := by
              have h2pos : (0 : ℝ) < 2 := by norm_num
              rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (-η)) n,
                ← Real.rpow_mul h2pos.le]
              have hprod :
                  (2 : ℝ) ^ ((n : ℝ) * R) *
                    ((2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ)) / (2 : ℝ) ^ (n : ℝ)) =
                  (2 : ℝ) ^ (-η * (n : ℝ)) := by
                rw [mul_div_assoc', ← Real.rpow_add h2pos, ← Real.rpow_sub h2pos]
                congr 1
                dsimp [η]
                ring
              calc (2 : ℝ) ^ ((n : ℝ) * R) *
                      ((((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ))) /
                        (2 : ℝ) ^ (n : ℝ))
                  = ((n : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) * R) *
                      ((2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 (d + δ)) / (2 : ℝ) ^ (n : ℝ))) := by
                    ring
                _ = ((n : ℝ) + 1) * (2 : ℝ) ^ (-η * (n : ℝ)) := by rw [hprod]
      dsimp [errBound]
      linarith
    · exact ⟨{ encoder := fun _ ↦ List.Vector.replicate n false
               decoder := fun _ ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩ },
        fun h ↦ False.elim (hn1 h)⟩
  choose C hC using hexists
  refine isAchievableDeletionRate_iff.mpr ⟨hR0, M, C, fun n _ ↦ le_max_left 1 _, ?_, ?_⟩
  · have hbound_tendsto : Tendsto errBound atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ d * (1 - d) / ((n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
        have h := tendsto_const_div_atTop_nhds_zero_nat (d * (1 - d) / δ ^ 2)
        refine h.congr fun n ↦ ?_
        ring
      have hr0 : 0 ≤ (2 : ℝ) ^ (-η) := Real.rpow_nonneg (by norm_num) _
      have hr1 : (2 : ℝ) ^ (-η) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη)
      have h2 := tendsto_add_one_mul_pow_zero hr0 hr1
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      exact deletionAvgError_nonneg d hd0 hd1 (C n)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      exact hC n hn1
  · have hlow_tendsto : Tendsto (fun n : ℕ ↦ R - 1 / (n : ℝ)) atTop (nhds R) := by
      have h0 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_ge1 : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        simpa using Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le hR0)
      have hfl1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.le_floor hpow_ge1
      have hMeq : M n = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := max_eq_right hfl1
      have hhalf_le : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M n : ℝ) := by
        rw [hMeq]
        have hlt : (2 : ℝ) ^ ((n : ℝ) * R) < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h1 : (1 : ℝ) ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := Nat.one_le_cast.mpr hfl1
        linarith
      have hlog_le : ((n : ℝ) * R - 1) * Real.log 2 ≤ Real.log (M n : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hhalf_le
        rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num),
          Real.log_rpow (by norm_num)] at h1
        linarith
      rw [deletionCodeRate_def, le_div_iff₀ (mul_pos hn_pos hlog2_pos)]
      have heq : (R - 1 / (n : ℝ)) * ((n : ℝ) * Real.log 2) = ((n : ℝ) * R - 1) * Real.log 2 := by
        field_simp [hn_pos.ne']
      rw [heq]
      exact hlog_le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_ge1 : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        simpa using Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le hR0)
      have hfl1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.le_floor hpow_ge1
      have hMeq : M n = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := max_eq_right hfl1
      have hM_le : (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        rw [hMeq]
        exact Nat.floor_le (by positivity)
      have hMn_pos : (0 : ℝ) < (M n : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      have hlog_le : Real.log (M n : ℝ) ≤ (n : ℝ) * R * Real.log 2 := by
        have h1 := Real.log_le_log hMn_pos hM_le
        rwa [Real.log_rpow (by norm_num)] at h1
      rw [deletionCodeRate_def, div_le_iff₀ (mul_pos hn_pos hlog2_pos)]
      linarith

/-- The set of achievable rates for the binary deletion channel is bounded above (by `1`). -/
theorem bddAbove_isAchievableDeletionRate (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    BddAbove {R : ℝ | IsAchievableDeletionRate d hd0 hd1 R} :=
  ⟨1, fun _ hR ↦ isAchievableDeletionRate_le_one hR⟩

/-- The operational capacity of the binary deletion channel is nonnegative. -/
theorem deletionCapacity_nonneg (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ deletionCapacity d hd0 hd1 := by
  rw [deletionCapacity_def]
  exact le_csSup (bddAbove_isAchievableDeletionRate d hd0 hd1)
    (isAchievableDeletionRate_zero d hd0 hd1)

/-- The operational capacity of the binary deletion channel is at most `1`. -/
theorem deletionCapacity_le_one (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionCapacity d hd0 hd1 ≤ 1 := by
  rw [deletionCapacity_def]
  exact csSup_le ⟨0, isAchievableDeletionRate_zero d hd0 hd1⟩
    (fun _ hR ↦ isAchievableDeletionRate_le_one hR)

/-- **Gallager's random-coding lower bound for the binary deletion channel**: for every deletion
probability $d \in [0, 1/2)$,
$1 - h_2(d) \le C(d)$. -/
theorem gallager_deletionCapacity_lower_bound {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hd_half : d < 1 / 2) :
    1 - binEntropyBase2 d ≤ deletionCapacity d hd0 hd1 := by
  refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
  by_cases hR0 : 0 ≤ R
  · rw [deletionCapacity_def]
    exact le_csSup (bddAbove_isAchievableDeletionRate d hd0 hd1)
      (isAchievableDeletionRate_of_lt_one_sub_binEntropyBase2 hd0 hd1 hd_half hR0 hR)
  · exact (not_le.mp hR0).le.trans (deletionCapacity_nonneg d hd0 hd1)

/-- At zero deletion probability `d = 0`, the operational capacity of the binary deletion channel
equals `1`. -/
theorem deletionCapacity_zero : deletionCapacity 0 le_rfl zero_le_one = 1 := by
  apply le_antisymm (deletionCapacity_le_one 0 le_rfl zero_le_one)
  have h := gallager_deletionCapacity_lower_bound (d := 0) le_rfl zero_le_one (by norm_num)
  simpa [binEntropyBase2_zero] using h

end InformationTheory

end
