module

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Diagonal Zero-Sum Capacity in Bounded-Exponent Finite Abelian Groups

This module proves the Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) exponential upper
bound for diagonal zero-sum triple systems `u, v, w : J → H` (`u a + v b + w c = 0 ↔ a = b ∧ b = c`)
in finite abelian groups `H` of bounded exponent.

1. **Diagonal Zero-Sum Capacity (`AddCommGroup.diagZeroSumCap`)**: Maximum size `n` of a triple
   of maps `u, v, w : Fin n → H` satisfying `u a + v b + w c = 0 ↔ a = b ∧ b = c`, bounded by
   `Fintype.card H`.
2. **Vandermonde–Lucas Slice-Rank Bound on `p`-Groups**: For `P = ∀ i : Fin t, ZMod (p ^ k i)`
   with `1 ≤ k i` and `p ^ k i ≤ M`, Lucas's theorem and Chu–Vandermonde express the zero-sum
   indicator as a slice-rank-bounded tensor over `ZMod p`. A rational Chernoff bound with
   `x = 1 - 1 / (2 * M)` yields
   `Fintype.card J ≤ 3 * (Fintype.card P : ℝ) * (1 - 53 / (3456 * M)) ^ (t / 3)`.
3. **Sylow and Splitting-Field Character Sum Reduction**: Splitting any finite abelian group `H`
   of exponent dividing `M` (`2 ≤ M`) into its largest `p`-Sylow summand `P` (`|H| ≤ |P| ^ M`)
   and coprime complement `Q`, and realizing characters of `Q` over
   `GaloisField p (Nat.totient (AddMonoid.exponent Q))`, yields
   `Fintype.card J ≤ 3 * (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M)`.

## Main declarations

* `AddCommGroup.diagZeroSumCap`, `AddCommGroup.diagZeroSumCap_def`,
  `AddCommGroup.diagZeroSumCap_le_card`, `AddCommGroup.exists_diag_zeroSum_eq_diagZeroSumCap`,
  `AddCommGroup.card_le_diagZeroSumCap`.
* `AddCommGroup.card_le_three_mul_card_mul_one_sub_pow_of_diag_zeroSum`.
* `AddCommGroup.stppExponentSaving`, `AddCommGroup.stppExponentSaving_def`,
  `AddCommGroup.stppExponentSaving_pos_lt_one`.
* `AddCommGroup.card_le_three_mul_card_rpow_of_diagZeroSum`,
  `AddCommGroup.diagZeroSumCap_le_three_mul_card_rpow`.

## Source correspondence

* Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017), *On cap sets and the
  group-theoretic approach to matrix multiplication*, Discrete Anal. 2017:3.
* Tao and Sawin (2016), *Notes on the "slice rank" of tensors*.
-/

@[expose] public section

namespace AddCommGroup

/-! ### 1. Diagonal Zero-Sum Capacity -/

private lemma diag_zeroSum_card_le_card {H J : Type*} [AddCommGroup H] [Fintype H] [Fintype J]
    {u v w : J → H} (h : ∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) :
    Fintype.card J ≤ Fintype.card H := by
  refine Fintype.card_le_of_injective u fun a₁ a₂ ha ↦ ?_
  have h1 : u a₁ + v a₁ + w a₁ = 0 := (h a₁ a₁ a₁).mpr ⟨rfl, rfl⟩
  exact ((h a₂ a₁ a₁).mp (by rw [← ha]; exact h1)).1.symm

/-- Maximum size `n` of a diagonal zero-sum triple system `u, v, w : Fin n → H` satisfying
`u a + v b + w c = 0 ↔ a = b ∧ b = c`. -/
noncomputable def diagZeroSumCap (H : Type*) [AddCommGroup H] [Fintype H] : ℕ := by
  classical
  exact Nat.findGreatest
    (fun n ↦ ∃ u v w : Fin n → H, ∀ a b c : Fin n, u a + v b + w c = 0 ↔ a = b ∧ b = c)
    (Fintype.card H)

theorem diagZeroSumCap_def (H : Type*) [AddCommGroup H] [Fintype H] :
    diagZeroSumCap H = by
      classical
      exact Nat.findGreatest
        (fun n ↦ ∃ u v w : Fin n → H, ∀ a b c : Fin n, u a + v b + w c = 0 ↔ a = b ∧ b = c)
        (Fintype.card H) :=
  rfl

/-- `diagZeroSumCap H` is bounded above by `Fintype.card H`. -/
theorem diagZeroSumCap_le_card (H : Type*) [AddCommGroup H] [Fintype H] :
    diagZeroSumCap H ≤ Fintype.card H := by
  classical
  exact Nat.findGreatest_le _

/-- `diagZeroSumCap H` is attained by a diagonal zero-sum triple system on
`Fin (diagZeroSumCap H)`. -/
theorem exists_diag_zeroSum_eq_diagZeroSumCap (H : Type*) [AddCommGroup H] [Fintype H] :
    ∃ u v w : Fin (diagZeroSumCap H) → H,
      ∀ a b c : Fin (diagZeroSumCap H), u a + v b + w c = 0 ↔ a = b ∧ b = c := by
  classical
  exact Nat.findGreatest_spec
    (P := fun n ↦ ∃ u v w : Fin n → H, ∀ a b c : Fin n, u a + v b + w c = 0 ↔ a = b ∧ b = c)
    (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun a ↦ a.elim0⟩

/-- Every finite diagonal zero-sum triple system in `H` has cardinality at most
`diagZeroSumCap H`. -/
theorem card_le_diagZeroSumCap {H J : Type*} [AddCommGroup H] [Fintype H] [Fintype J]
    {u v w : J → H} (h : ∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) :
    Fintype.card J ≤ diagZeroSumCap H := by
  classical
  refine Nat.le_findGreatest (diag_zeroSum_card_le_card h) ?_
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨u ∘ e, v ∘ e, w ∘ e, fun a b c ↦ ?_⟩
  simpa only [Function.comp_apply, e.apply_eq_iff_eq] using h (e a) (e b) (e c)

/-! ### 2. Vandermonde–Lucas Slice-Rank Bound on Finite Abelian `p`-Groups -/

private lemma mod_pow_eq_sub_one_of_forall_div_mod {n p k : ℕ} (hp : p.Prime)
    (h : ∀ i < k, n / p ^ i % p = p - 1) :
    n % p ^ k = p ^ k - 1 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hk : n % p ^ k = p ^ k - 1 := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hlast : n / p ^ k % p = p - 1 := h k (Nat.lt_succ_self k)
    have hp_pos : 0 < p := hp.pos
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp_pos (k + 1)
    have hrem_eq : (p - 1) * p ^ k + (p ^ k - 1) = p ^ (k + 1) - 1 := by
      have hpow : (p : ℤ) ^ (k + 1) = (p : ℤ) * (p : ℤ) ^ k := by rw [pow_succ']
      zify [hp_pos, hpk_pos, hpk1_pos]; rw [hpow]; ring
    have hdiv : n = (n / p ^ (k + 1)) * p ^ (k + 1) + ((p - 1) * p ^ k + (p ^ k - 1)) := by
      have h1 : n = (n / p ^ k) * p ^ k + n % p ^ k := (Nat.div_add_mod' n (p ^ k)).symm
      have h2 : n / p ^ k = (n / p ^ (k + 1)) * p + n / p ^ k % p := by
        have h2' := (Nat.div_add_mod' (n / p ^ k) p).symm
        rwa [Nat.div_div_eq_div_mul, ← pow_succ] at h2'
      calc n = ((n / p ^ (k + 1)) * p + (p - 1)) * p ^ k + (p ^ k - 1) := by
            rw [← hk, ← hlast, ← h2, ← h1]
        _ = (n / p ^ (k + 1)) * (p * p ^ k) + ((p - 1) * p ^ k + (p ^ k - 1)) := by ring
        _ = (n / p ^ (k + 1)) * p ^ (k + 1) + ((p - 1) * p ^ k + (p ^ k - 1)) := by
            rw [← pow_succ']
    have hrem_lt : (p - 1) * p ^ k + (p ^ k - 1) < p ^ (k + 1) :=
      hrem_eq ▸ Nat.sub_lt hpk1_pos zero_lt_one
    rw [hdiv, add_comm ((n / p ^ (k + 1)) * p ^ (k + 1)), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hrem_lt, hrem_eq]

private lemma pow_sub_one_div_pow_mod {p k i : ℕ} (hp : p.Prime) (hik : i < k) :
    (p ^ k - 1) / p ^ i % p = p - 1 := by
  have hp_pos : 0 < p := hp.pos
  have hpi_pos : 0 < p ^ i := pow_pos hp_pos i
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have hpki_pos : 0 < p ^ (k - i) := pow_pos hp_pos (k - i)
  have hpk_eq : p ^ k = p ^ (k - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hik.le]
  have hsplit : p ^ k - 1 = (p ^ (k - i) - 1) * p ^ i + (p ^ i - 1) := by
    have hpk_z : (p : ℤ) ^ k = (p : ℤ) ^ (k - i) * (p : ℤ) ^ i := by exact_mod_cast hpk_eq
    zify [hpk_pos, hpki_pos, hpi_pos]; rw [hpk_z]; ring
  rw [hsplit, add_comm, Nat.add_mul_div_right _ _ hpi_pos,
    Nat.div_eq_of_lt (Nat.sub_lt hpi_pos zero_lt_one), zero_add]
  rcases dvd_pow_self p (by omega : k - i ≠ 0) with ⟨q, hq⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, mul_zero] at hq; exact hpki_pos.ne' hq
  have hqsplit : p ^ (k - i) - 1 = (q - 1) * p + (p - 1) := by
    have hq_z : (p : ℤ) ^ (k - i) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    zify [hpki_pos, hq_pos, hp_pos]; rw [hq_z]; ring
  rw [hqsplit, add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.sub_lt hp_pos zero_lt_one)]

private lemma choose_add_pow_sub_one_zmod {p k : ℕ} [Fact p.Prime] (s : ℕ) :
    ((Nat.choose (s + (p ^ k - 1)) (p ^ k - 1) : ℕ) : ZMod p) =
      if p ^ k ∣ s then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hlucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (p := p) (n := s + (p ^ k - 1)) (k := p ^ k - 1) k
  have hm_div : (p ^ k - 1) / p ^ k = 0 :=
    Nat.div_eq_of_lt (Nat.sub_lt hpk_pos zero_lt_one)
  simp only [hm_div, Nat.choose_zero_right] at hlucas
  have hzmod : ((Nat.choose (s + (p ^ k - 1)) (p ^ k - 1) : ℕ) : ZMod p) =
      ∏ i ∈ Finset.range k,
        (((Nat.choose ((s + (p ^ k - 1)) / p ^ i % p)
          ((p ^ k - 1) / p ^ i % p) : ℕ) : ZMod p)) := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hlucas
  rw [hzmod]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
    have hpk_eq : p ^ k = p ^ (k - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hik.le]
    have hdiv : (p ^ k * q + (p ^ k - 1)) / p ^ i = q * p ^ (k - i) + (p ^ k - 1) / p ^ i := by
      calc (p ^ k * q + (p ^ k - 1)) / p ^ i
          = (p ^ k - 1 + (q * p ^ (k - i)) * p ^ i) / p ^ i := by rw [hpk_eq]; ring_nf
        _ = (p ^ k - 1) / p ^ i + q * p ^ (k - i) := Nat.add_mul_div_right _ _ hpi_pos
        _ = q * p ^ (k - i) + (p ^ k - 1) / p ^ i := add_comm _ _
    have hp_dvd : p ∣ q * p ^ (k - i) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
    have hmod_add : (q * p ^ (k - i) + (p ^ k - 1) / p ^ i) % p = (p ^ k - 1) / p ^ i % p := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hp_dvd, zero_add, Nat.mod_mod]
    rw [hdiv, hmod_add, pow_sub_one_div_pow_mod hp hik, Nat.choose_self]; simp
  · have hmod_ne : s % p ^ k ≠ 0 := mt Nat.dvd_of_mod_eq_zero hdvd
    have hnot_all : ¬ ∀ i < k, (s + (p ^ k - 1)) / p ^ i % p = p - 1 := by
      intro hall
      have hmod_eq := mod_pow_eq_sub_one_of_forall_div_mod hp hall
      have hs_split : s = (s / p ^ k) * p ^ k + s % p ^ k := (Nat.div_add_mod' s (p ^ k)).symm
      have h1le : 1 ≤ s % p ^ k := Nat.pos_of_ne_zero hmod_ne
      have hlt : s % p ^ k < p ^ k := Nat.mod_lt s hpk_pos
      have hn_split : s + (p ^ k - 1) = (s / p ^ k + 1) * p ^ k + (s % p ^ k - 1) := by
        have h1 : s + (p ^ k - 1) = (s / p ^ k) * p ^ k + s % p ^ k + (p ^ k - 1) := by
          conv_lhs => rw [hs_split]
        zify [h1le, hpk_pos] at h1 ⊢; linarith
      have hrem_lt : s % p ^ k - 1 < p ^ k := lt_of_le_of_lt (Nat.sub_le _ _) hlt
      rw [hn_split, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt] at hmod_eq
      omega
    push Not at hnot_all
    rcases hnot_all with ⟨i, hik, hne⟩
    have hlt : (s + (p ^ k - 1)) / p ^ i % p < p - 1 := by
      have hmod_lt : (s + (p ^ k - 1)) / p ^ i % p < p := Nat.mod_lt _ hp.pos
      omega
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hik) ?_
    rw [pow_sub_one_div_pow_mod hp hik, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

private lemma sum_antidiagonal_eq_sum_fin_pair {d : ℕ} (n : ℕ) (hn : n < d) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 =
      ∑ a : Fin d, ∑ b : Fin d, if a.1 + b.1 = n then f a.1 b.1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ k ∈ Finset.range (n + 1), f k (n - k) =
      ∑ a : Fin d, if a.1 ≤ n then f a.1 (n - a.1) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hn⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun b hb ↦ ⟨b.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2),
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.1 ≤ n
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n - a.1, by omega⟩]
    · simp [Nat.add_sub_of_le ha]
    · intro b _ hne
      have hne' : a.1 + b.1 ≠ n := fun heq ↦ hne (Fin.ext (by dsimp; omega))
      simp [hne']
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [ha, ↓reduceIte]
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    have hne' : a.1 + b.1 ≠ n := by omega
    simp [hne']

private lemma choose_add_three_eq_sum_quads {d : ℕ} (hd : 1 ≤ d) (a b c : ℕ) :
    (a + b + c + (d - 1)).choose (d - 1) =
      ∑ q : Fin d × Fin d × Fin d × Fin d,
        if q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1 = d - 1 then
          a.choose q.1.1 * b.choose q.2.1.1 * c.choose q.2.2.1.1 * (d - 1).choose q.2.2.2.1
        else 0 := by
  let m := d - 1
  have hm_lt : m < d := Nat.sub_lt hd zero_lt_one
  rw [show a + b + c + m = (a + b) + (c + m) by omega, Nat.add_choose_eq]
  have hr : ∀ r ∈ Finset.antidiagonal m,
      (a + b).choose r.1 * (c + m).choose r.2 =
        ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ δ : Fin d,
          if α.1 + β.1 = r.1 ∧ γ.1 + δ.1 = r.2 then
            a.choose α.1 * b.choose β.1 * c.choose γ.1 * m.choose δ.1
          else 0 := fun r hr_mem ↦ by
    have hrm : r.1 + r.2 = m := Finset.mem_antidiagonal.mp hr_mem
    have hr1 : r.1 < d := by dsimp only [m] at hrm; omega
    have hr2 : r.2 < d := by dsimp only [m] at hrm; omega
    rw [Nat.add_choose_eq, Nat.add_choose_eq,
      sum_antidiagonal_eq_sum_fin_pair r.1 hr1 (fun x y ↦ a.choose x * b.choose y),
      sum_antidiagonal_eq_sum_fin_pair r.2 hr2 (fun x y ↦ c.choose x * m.choose y),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          by_cases h1 : α.1 + β.1 = r.1 <;> by_cases h2 : γ.1 + δ.1 = r.2
          · simp only [h1, h2, and_self, ↓reduceIte, mul_assoc]
          · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
          · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
          · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hr]
  have hreassoc : ∀ r ∈ Finset.antidiagonal m,
      (∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ δ : Fin d,
        if α.1 + β.1 = r.1 ∧ γ.1 + δ.1 = r.2 then
          a.choose α.1 * b.choose β.1 * c.choose γ.1 * m.choose δ.1
        else 0) =
      ∑ q : Fin d × Fin d × Fin d × Fin d,
        if q.1.1 + q.2.1.1 = r.1 ∧ q.2.2.1.1 + q.2.2.2.1 = r.2 then
          a.choose q.1.1 * b.choose q.2.1.1 * c.choose q.2.2.1.1 * m.choose q.2.2.2.1
        else 0 := fun r _ ↦ by
    simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl hreassoc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases htot : q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1 = m
  · have hmem : (q.1.1 + q.2.1.1, q.2.2.1.1 + q.2.2.2.1) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (q.1.1 + q.2.1.1, q.2.2.1.1 + q.2.2.2.1)]
    · dsimp only [m] at htot ⊢
      split_ifs with h1
      · rfl
      · exact absurd ⟨rfl, rfl⟩ h1
    · intro r _ hne
      split_ifs with h
      · exact absurd (Prod.ext h.1.symm h.2.symm) hne
      · rfl
    · intro hc; exact absurd hmem hc
  · dsimp only [m] at htot ⊢
    split_ifs
    refine Finset.sum_eq_zero fun r hr_mem ↦ ?_
    have hr_eq : r.1 + r.2 = m := Finset.mem_antidiagonal.mp hr_mem
    split_ifs with h12
    · exact absurd (by dsimp only [m] at hr_eq; omega) htot
    · rfl

private lemma pGroupTensor_hasSliceRankLe {p t : ℕ} [Fact p.Prime] (d : Fin t → ℕ)
    (hd : ∀ i : Fin t, 1 ≤ d i) {J : Type*} (u v w : J → (∀ i : Fin t, ZMod (d i))) :
    HasSliceRankLe
      (fun a b c : J ↦
        ∏ i : Fin t, ((Nat.choose ((u a i).val + (v b i).val + (w c i).val + (d i - 1))
          (d i - 1) : ℕ) : ZMod p))
      (3 * (Finset.univ.filter fun α : (∀ i : Fin t, Fin (d i)) ↦
        ∑ i : Fin t, (α i).1 ≤ (∑ i : Fin t, (d i - 1)) / 3).card) := by
  classical
  let Q := ∀ i : Fin t, Fin (d i) × Fin (d i) × Fin (d i) × Fin (d i)
  let isQuad : Q → Prop := fun φ ↦
    ∀ i : Fin t, (φ i).1.1 + (φ i).2.1.1 + (φ i).2.2.1.1 + (φ i).2.2.2.1 = d i - 1
  let Ω : Finset Q := Finset.univ.filter isQuad
  let S : ℕ := ∑ i : Fin t, (d i - 1)
  let Mlow : Finset (∀ i : Fin t, Fin (d i)) :=
    Finset.univ.filter fun α ↦ (∑ i : Fin t, (α i).1) ≤ S / 3
  let proj₁ : Q → (∀ i : Fin t, Fin (d i)) := fun φ i ↦ (φ i).1
  let proj₂ : Q → (∀ i : Fin t, Fin (d i)) := fun φ i ↦ (φ i).2.1
  let proj₃ : Q → (∀ i : Fin t, Fin (d i)) := fun φ i ↦ (φ i).2.2.1
  let degSum : (∀ i : Fin t, Fin (d i)) → ℕ := fun α ↦ ∑ i : Fin t, (α i).1
  let Ω₁ := Ω.filter fun φ ↦ degSum (proj₁ φ) ≤ S / 3
  let Ω₂ := Ω.filter fun φ ↦ ¬ (degSum (proj₁ φ) ≤ S / 3) ∧ degSum (proj₂ φ) ≤ S / 3
  let Ω₃ := Ω.filter fun φ ↦ ¬ (degSum (proj₁ φ) ≤ S / 3) ∧ ¬ (degSum (proj₂ φ) ≤ S / 3)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, degSum (proj₃ φ) ≤ S / 3 := fun φ hφ ↦ by
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot : degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ) ≤ S :=
      calc degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ)
          = ∑ i : Fin t, ((φ i).1.1 + (φ i).2.1.1 + (φ i).2.2.1.1) := by
            simp only [degSum, proj₁, proj₂, proj₃, ← Finset.sum_add_distrib]
        _ ≤ ∑ i : Fin t, (d i - 1) := Finset.sum_le_sum fun i _ ↦ by have := hmem i; omega
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ; simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : degSum (proj₁ φ) ≤ S / 3 <;>
      by_cases h2 : degSum (proj₂ φ) ≤ S / 3 <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let eM : Fin Mlow.card ≃ {α // α ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Mlow)).symm
  let monU : (∀ i : Fin t, Fin (d i)) → J → ZMod p := fun α a ↦
    ∏ i : Fin t, ((Nat.choose (u a i).val (α i).1 : ℕ) : ZMod p)
  let monV : (∀ i : Fin t, Fin (d i)) → J → ZMod p := fun β b ↦
    ∏ i : Fin t, ((Nat.choose (v b i).val (β i).1 : ℕ) : ZMod p)
  let monW : (∀ i : Fin t, Fin (d i)) → J → ZMod p := fun γ c ↦
    ∏ i : Fin t, ((Nat.choose (w c i).val (γ i).1 : ℕ) : ZMod p)
  let cProd : Q → ZMod p := fun φ ↦
    ∏ i : Fin t, ((Nat.choose (d i - 1) (φ i).2.2.2.1 : ℕ) : ZMod p)
  have hfiber : ∀ (R : Finset Q) (pr : Q → ∀ i : Fin t, Fin (d i))
      (hp : ∀ φ ∈ R, pr φ ∈ Mlow) (mon : (∀ i : Fin t, Fin (d i)) → J → ZMod p)
      (x : J) (rem : Q → ZMod p),
      ∑ φ ∈ R, mon (pr φ) x * rem φ =
        ∑ s : Fin Mlow.card,
          mon (eM s).1 x * ∑ φ ∈ R.filter (fun φ ↦ pr φ = (eM s).1), rem φ := by
    intro R pr hp mon x rem
    rw [← Finset.sum_fiberwise_of_maps_to hp, ← Finset.sum_coe_sort Mlow, ← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  rw [hasSliceRankLe_def]
  refine ⟨Mlow.card, Mlow.card, Mlow.card, (by dsimp only [Mlow, S]; omega),
    (fun s a ↦ monU (eM s).1 a),
    (fun s b c ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ proj₁ φ = (eM s).1),
      cProd φ * monV (proj₂ φ) b * monW (proj₃ φ) c),
    (fun s b ↦ monV (eM s).1 b),
    (fun s a c ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ proj₂ φ = (eM s).1),
      cProd φ * monU (proj₁ φ) a * monW (proj₃ φ) c),
    (fun s c ↦ monW (eM s).1 c),
    (fun s a b ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ proj₃ φ = (eM s).1),
      cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b), ?_⟩
  intro a b c
  have hT_expand :
      (∏ i : Fin t, ((Nat.choose ((u a i).val + (v b i).val + (w c i).val + (d i - 1))
          (d i - 1) : ℕ) : ZMod p)) =
        ∑ φ ∈ Ω, cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b * monW (proj₃ φ) c := by
    have hcoord : ∀ i : Fin t,
        ((Nat.choose ((u a i).val + (v b i).val + (w c i).val + (d i - 1))
          (d i - 1) : ℕ) : ZMod p) =
        ∑ q : Fin (d i) × Fin (d i) × Fin (d i) × Fin (d i),
          if q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1 = d i - 1 then
            ((Nat.choose (d i - 1) q.2.2.2.1 : ℕ) : ZMod p) *
            ((Nat.choose (u a i).val q.1.1 : ℕ) : ZMod p) *
            ((Nat.choose (v b i).val q.2.1.1 : ℕ) : ZMod p) *
            ((Nat.choose (w c i).val q.2.2.1.1 : ℕ) : ZMod p)
          else 0 := fun i ↦ by
      have hcast := congrArg (Nat.cast : ℕ → ZMod p)
        (choose_add_three_eq_sum_quads (hd i) (u a i).val (v b i).val (w c i).val)
      push_cast at hcast; rw [hcast]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp [mul_comm, mul_assoc]
    simp_rw [hcoord]
    rw [Fintype.prod_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    split_ifs with hq
    · have hprod : ∀ i : Fin t,
          (if (φ i).1.1 + (φ i).2.1.1 + (φ i).2.2.1.1 + (φ i).2.2.2.1 = d i - 1 then
            ((Nat.choose (d i - 1) (φ i).2.2.2.1 : ℕ) : ZMod p) *
            ((Nat.choose (u a i).val (φ i).1.1 : ℕ) : ZMod p) *
            ((Nat.choose (v b i).val (φ i).2.1.1 : ℕ) : ZMod p) *
            ((Nat.choose (w c i).val (φ i).2.2.1.1 : ℕ) : ZMod p)
          else 0) =
            ((Nat.choose (d i - 1) (φ i).2.2.2.1 : ℕ) : ZMod p) *
            ((Nat.choose (u a i).val (φ i).1.1 : ℕ) : ZMod p) *
            ((Nat.choose (v b i).val (φ i).2.1.1 : ℕ) : ZMod p) *
            ((Nat.choose (w c i).val (φ i).2.2.1.1 : ℕ) : ZMod p) := fun i ↦ by
        split_ifs with hi
        · rfl
        · exact absurd (hq i) hi
      simp_rw [hprod]
      dsimp only [cProd, monU, monV, monW, proj₁, proj₂, proj₃]
      simp_rw [← Finset.prod_mul_distrib]
    · push Not at hq; rcases hq with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs with hqi
      · exact absurd hqi hi
      · rfl
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
  congr 1
  · congr 1
    · calc ∑ φ ∈ Ω₁, cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b * monW (proj₃ φ) c
          = ∑ φ ∈ Ω₁, monU (proj₁ φ) a *
              (cProd φ * monV (proj₂ φ) b * monW (proj₃ φ) c) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₁ proj₁
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩)
            monU a _
    · calc ∑ φ ∈ Ω₂, cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b * monW (proj₃ φ) c
          = ∑ φ ∈ Ω₂, monV (proj₂ φ) b *
              (cProd φ * monU (proj₁ φ) a * monW (proj₃ φ) c) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₂ proj₂
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩)
            monV b _
  · calc ∑ φ ∈ Ω₃, cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b * monW (proj₃ φ) c
        = ∑ φ ∈ Ω₃, monW (proj₃ φ) c *
            (cProd φ * monU (proj₁ φ) a * monV (proj₂ φ) b) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := hfiber Ω₃ proj₃
          (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩) monW c _

private lemma one_sub_pow_ge_sub_choose_three {h : ℚ} (hh1 : h ≤ 1) (d : ℕ) :
    1 - (d : ℚ) * h + (d.choose 2 : ℚ) * h ^ 2 - (d.choose 3 : ℚ) * h ^ 3 ≤ (1 - h) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : (1 - (d : ℚ) * h + (d.choose 2 : ℚ) * h ^ 2 -
        (d.choose 3 : ℚ) * h ^ 3) * (1 - h) ≤ (1 - h) ^ (d + 1) := by
      rw [pow_succ (1 - h) d]
      exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hh1)
    have hexp : (1 - (d : ℚ) * h + (d.choose 2 : ℚ) * h ^ 2 -
        (d.choose 3 : ℚ) * h ^ 3) * (1 - h) =
        (1 - ((d + 1 : ℕ) : ℚ) * h + ((d + 1).choose 2 : ℚ) * h ^ 2 -
          ((d + 1).choose 3 : ℚ) * h ^ 3) + (d.choose 3 : ℚ) * h ^ 4 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.choose_succ_succ']; push_cast; ring
    linarith [show 0 ≤ (d.choose 3 : ℚ) * h ^ 4 by positivity]

private lemma one_sub_mul_le_one_sub_pow {h : ℚ} (hh1 : h ≤ 1) (m : ℕ) :
    1 - (m : ℚ) * h ≤ (1 - h) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (1 - (m : ℚ) * h) * (1 - h) ≤ (1 - h) ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hh1)
    have hrem : (1 - (m : ℚ) * h) * (1 - h) =
        (1 - ((m + 1 : ℕ) : ℚ) * h) + (m : ℚ) * h ^ 2 := by push_cast; ring
    linarith [show 0 ≤ (m : ℚ) * h ^ 2 by positivity]

private lemma rat_poly_chernoff_core {t : ℚ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    (1 - t / 2 + t ^ 2 / 6) ^ 3 ≤ (1 - t) * (1 - (53 / 3456) * t) := by
  have hQ : 0 ≤ (1675 / 3456 : ℚ) - (917 / 3456) * t +
      (163 / 1728) * t ^ 2 - (17 / 864) * t ^ 3 + (1 / 432) * t ^ 4 := by
    have h2 : 0 ≤ ((163 / 1728 : ℚ) - (17 / 864) * t) * t ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg t)
    linarith [show (0 : ℚ) ≤ (1 / 432 : ℚ) * t ^ 4 by positivity]
  have hid : (1 - t) * (1 - (53 / 3456) * t) - (1 - t / 2 + t ^ 2 / 6) ^ 3 =
      t * (1 - 2 * t) * ((1675 / 3456 : ℚ) - (917 / 3456) * t +
        (163 / 1728) * t ^ 2 - (17 / 864) * t ^ 3 + (1 / 432) * t ^ 4) := by ring
  linarith [mul_nonneg (mul_nonneg ht0 (by linarith : 0 ≤ 1 - 2 * t)) hQ]

private lemma single_coord_geom_sum_cube_le {d M : ℕ} (hd2 : 2 ≤ d) (hdM : d ≤ M) :
    ((∑ a : Fin d, (1 - 1 / (2 * (M : ℚ))) ^ a.1) / (d : ℚ)) ^ 3 ≤
      (1 - 1 / (2 * (M : ℚ))) ^ (d - 1) * (1 - 53 / (3456 * (M : ℚ))) := by
  let h : ℚ := 1 / (2 * (M : ℚ))
  let x : ℚ := 1 - h
  have hM2 : 2 ≤ M := hd2.trans hdM
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le_q : h ≤ 1 / 4 := by
    dsimp [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (2 : ℚ) ≤ (M : ℚ) by exact_mod_cast hM2]
  have hh_le_one : h ≤ 1 := hh_le_q.trans (by norm_num)
  have hx_nonneg : 0 ≤ x := sub_nonneg.mpr hh_le_one
  have hgeom : (∑ a : Fin d, x ^ a.1) * h = 1 - x ^ d := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ x ^ k) d]
    have hmul := geom_sum_mul x d
    rw [show x - 1 = -h by dsimp [x]; ring] at hmul; linarith
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hd_eq2 : d = 2
  · subst hd_eq2
    have hsum2 : (∑ a : Fin 2, x ^ a.1) / (2 : ℚ) = 1 - h / 2 := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, x]; ring
    change ((∑ a : Fin 2, x ^ a.1) / (2 : ℚ)) ^ 3 ≤ x ^ (2 - 1) * (1 - 53 / (3456 * (M : ℚ)))
    rw [hsum2, show 2 - 1 = 1 by rfl, pow_one]
    have hpoly2 : x * (1 - 53 / (3456 * (M : ℚ))) - (1 - h / 2) ^ 3 =
        h * ((811 / 1728 : ℚ) - (1243 / 1728) * h + (1 / 8) * h ^ 2) := by
      rw [show (53 / (3456 * (M : ℚ))) = (53 / 1728) * h by dsimp [h]; field_simp; ring]
      dsimp [x]; ring
    have hquad : 0 ≤ (811 / 1728 : ℚ) - (1243 / 1728) * h + (1 / 8) * h ^ 2 := by
      linarith [hh_le_q, show (0 : ℚ) ≤ (1 / 8 : ℚ) * h ^ 2 by positivity]
    linarith [mul_nonneg hh_pos.le hquad]
  · have hd3 : 3 ≤ d := by omega
    have hpow := one_sub_pow_ge_sub_choose_three hh_le_one d
    have h1x_le : 1 - x ^ d ≤ (d : ℚ) * h - (d.choose 2 : ℚ) * h ^ 2 + (d.choose 3 : ℚ) * h ^ 3 :=
      by dsimp [x]; linarith
    have hA_nonneg : 0 ≤ (∑ a : Fin d, x ^ a.1) / (d : ℚ) :=
      div_nonneg (Finset.sum_nonneg fun a _ ↦ pow_nonneg hx_nonneg _) hd_pos.le
    have hcho2 : (d.choose 2 : ℚ) = (d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2 := by
      have hnat : 2 * d.choose 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
      push_cast [show 1 ≤ d by omega] at hcast ⊢; linarith
    have hcho3 : (d.choose 3 : ℚ) = (d : ℚ) * ((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ) / 6 := by
      have hnat : 6 * d.choose 3 = d * (d - 1) * (d - 2) := by
        have hdesc : 6 * d.choose 3 = d.descFactorial 3 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose d 3, show Nat.factorial 3 = 6 by decide]
        rw [hdesc, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
      have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
      push_cast [show 1 ≤ d by omega, show 2 ≤ d by omega] at hcast ⊢; linarith
    let t : ℚ := ((d - 1 : ℕ) : ℚ) * h
    have hA_le : (∑ a : Fin d, x ^ a.1) / (d : ℚ) ≤ 1 - t / 2 + t ^ 2 / 6 := by
      have hlhs : ((d : ℚ) * h) * ((∑ a : Fin d, x ^ a.1) / (d : ℚ)) = 1 - x ^ d := by
        calc ((d : ℚ) * h) * ((∑ a : Fin d, x ^ a.1) / (d : ℚ))
            = (∑ a : Fin d, x ^ a.1) * h := by field_simp
          _ = 1 - x ^ d := hgeom
      have hd12 : ((d - 2 : ℕ) : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : d - 2 ≤ d - 1)
      have hstep1 : (d : ℚ) * ((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ) / 6 * h ^ 3 ≤
          (d : ℚ) * ((d - 1 : ℕ) : ℚ) * ((d - 1 : ℕ) : ℚ) / 6 * h ^ 3 := by gcongr
      have hring : ((d : ℚ) * h) * (1 - t / 2 + t ^ 2 / 6) =
          (d : ℚ) * h - ((d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2) * h ^ 2 +
            ((d : ℚ) * ((d - 1 : ℕ) : ℚ) * ((d - 1 : ℕ) : ℚ) / 6) * h ^ 3 := by
        dsimp [t]; ring
      rw [hcho2, hcho3] at h1x_le
      exact le_of_mul_le_mul_left (by linarith) (mul_pos hd_pos hh_pos)
    have ht_ge : 1 / (M : ℚ) ≤ t := by
      have hd1 : (2 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ d - 1)
      calc 1 / (M : ℚ) = 2 * h := by dsimp [h]; ring
        _ ≤ ((d - 1 : ℕ) : ℚ) * h := by gcongr
    have ht_le : t ≤ 1 / 2 := by
      have hd1 : ((d - 1 : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : d - 1 ≤ M)
      calc ((d - 1 : ℕ) : ℚ) * h ≤ (M : ℚ) * h := by gcongr
        _ = 1 / 2 := by dsimp [h]; field_simp
    have hM_cmp : 1 - (53 / 3456 : ℚ) * t ≤ 1 - 53 / (3456 * (M : ℚ)) := by
      have : 53 / (3456 * (M : ℚ)) ≤ (53 / 3456 : ℚ) * t := by
        calc 53 / (3456 * (M : ℚ)) = (53 / 3456 : ℚ) * (1 / (M : ℚ)) := by ring
          _ ≤ (53 / 3456 : ℚ) * t := by gcongr
      linarith
    have hM_nonneg : 0 ≤ 1 - 53 / (3456 * (M : ℚ)) := by
      have : 53 / (3456 * (M : ℚ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (2 : ℚ) ≤ M by exact_mod_cast hM2]
      linarith
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    calc ((∑ a : Fin d, x ^ a.1) / (d : ℚ)) ^ 3
        ≤ (1 - t / 2 + t ^ 2 / 6) ^ 3 := pow_le_pow_left₀ hA_nonneg hA_le 3
      _ ≤ (1 - t) * (1 - (53 / 3456) * t) := rat_poly_chernoff_core (by positivity) ht_le
      _ ≤ (1 - t) * (1 - 53 / (3456 * (M : ℚ))) := by gcongr
      _ ≤ x ^ (d - 1) * (1 - 53 / (3456 * (M : ℚ))) := by
          gcongr; exact one_sub_mul_le_one_sub_pow hh_le_one (d - 1)

private lemma card_monomials_le_card_mul_pow {t M : ℕ} (hM : 2 ≤ M) (d : Fin t → ℕ)
    (hd : ∀ i : Fin t, 2 ≤ d i ∧ d i ≤ M) :
    ((Finset.univ.filter fun α : (∀ i : Fin t, Fin (d i)) ↦
        ∑ i : Fin t, (α i).1 ≤ (∑ i : Fin t, (d i - 1)) / 3).card : ℝ) ≤
      (∏ i : Fin t, (d i : ℝ)) * (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3) := by
  let S : ℕ := ∑ i : Fin t, (d i - 1)
  let Mlow : Finset (∀ i : Fin t, Fin (d i)) :=
    Finset.univ.filter fun α ↦ (∑ i : Fin t, (α i).1) ≤ S / 3
  let h : ℚ := 1 / (2 * (M : ℚ))
  let x : ℚ := 1 - h
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hx_pos : 0 < x := by
    have : h ≤ 1 / 4 := by
      dsimp [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (2 : ℚ) ≤ (M : ℚ) by exact_mod_cast hM]
    dsimp [x]; linarith
  have hx_le_one : x ≤ 1 := by dsimp [x, h]; linarith [show 0 < h by dsimp [h]; positivity]
  have hlow_sum : (Mlow.card : ℚ) * x ^ (S / 3) ≤ ∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1 := by
    have hsum_all : ∑ α : (∀ i : Fin t, Fin (d i)), x ^ (∑ i : Fin t, (α i).1) =
        ∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1 := by
      simp_rw [← Finset.prod_pow_eq_pow_sum Finset.univ _ x]
      exact (Fintype.prod_sum (fun i (a : Fin (d i)) ↦ x ^ a.1)).symm
    calc (Mlow.card : ℚ) * x ^ (S / 3)
        = ∑ _α ∈ Mlow, x ^ (S / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ α ∈ Mlow, x ^ (∑ i : Fin t, (α i).1) := Finset.sum_le_sum fun α hα ↦
          pow_le_pow_of_le_one hx_pos.le hx_le_one (Finset.mem_filter.mp hα).2
      _ ≤ ∑ α : (∀ i : Fin t, Fin (d i)), x ^ (∑ i : Fin t, (α i).1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
            fun _ _ _ ↦ pow_nonneg hx_pos.le _
      _ = ∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1 := hsum_all
  have hpow3 : (Mlow.card : ℚ) ^ 3 * (∏ i : Fin t, x ^ (d i - 1)) ≤
      (∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1) ^ 3 := by
    have hxS : ∏ i : Fin t, x ^ (d i - 1) ≤ (x ^ (S / 3)) ^ 3 := by
      rw [← pow_mul, mul_comm (S / 3) 3, Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hx_pos.le hx_le_one (Nat.mul_div_le S 3)
    calc (Mlow.card : ℚ) ^ 3 * (∏ i : Fin t, x ^ (d i - 1))
        ≤ (Mlow.card : ℚ) ^ 3 * (x ^ (S / 3)) ^ 3 := by gcongr
      _ = ((Mlow.card : ℚ) * x ^ (S / 3)) ^ 3 := by ring
      _ ≤ (∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hlow_sum 3
  have hprod_bound : (∏ i : Fin t, ∑ a : Fin (d i), x ^ a.1) ^ 3 ≤
      (∏ i : Fin t, (d i : ℚ)) ^ 3 * (∏ i : Fin t, x ^ (d i - 1)) *
        (1 - 53 / (3456 * (M : ℚ))) ^ t := by
    have hd_pos : ∀ i : Fin t, (0 : ℚ) < (d i : ℚ) := fun i ↦ by
      have := (hd i).1; exact_mod_cast (by omega : 0 < d i)
    have hdiv_prod :
        ∏ i : Fin t, ((∑ a : Fin (d i), x ^ a.1) / (d i : ℚ)) ^ 3 ≤
          ∏ i : Fin t, (x ^ (d i - 1) * (1 - 53 / (3456 * (M : ℚ)))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
        single_coord_geom_sum_cube_le (hd i).1 (hd i).2
    rw [Finset.prod_pow, Finset.prod_div_distrib, div_pow, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdiv_prod
    have hden_pos : 0 < (∏ i : Fin t, (d i : ℚ)) ^ 3 :=
      pow_pos (Finset.prod_pos fun i _ ↦ hd_pos i) 3
    rw [div_le_iff₀ hden_pos] at hdiv_prod
    linarith
  have hprod_x_pos : 0 < ∏ i : Fin t, x ^ (d i - 1) :=
    Finset.prod_pos fun i _ ↦ pow_pos hx_pos _
  have hrat : (Mlow.card : ℚ) ^ 3 ≤
      (∏ i : Fin t, (d i : ℚ)) ^ 3 * (1 - 53 / (3456 * (M : ℚ))) ^ t :=
    le_of_mul_le_mul_right (by linarith) hprod_x_pos
  have hreal : (Mlow.card : ℝ) ^ 3 ≤
      (∏ i : Fin t, (d i : ℝ)) ^ 3 * (1 - 53 / (3456 * (M : ℝ))) ^ t := by
    have hcast := Rat.cast_le (K := ℝ) |>.mpr hrat
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod,
      Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using hcast
  have hbase_nonneg : 0 ≤ 1 - 53 / (3456 * (M : ℝ)) := by
    have : 53 / (3456 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
    linarith
  have hrhs_cube :
      ((∏ i : Fin t, (d i : ℝ)) * (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3)) ^ 3 =
      (∏ i : Fin t, (d i : ℝ)) ^ 3 * (1 - 53 / (3456 * (M : ℝ))) ^ t := by
    rw [mul_pow, ← Real.rpow_natCast ((1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3)) 3,
      ← Real.rpow_mul hbase_nonneg, show ((t : ℝ) / 3) * (3 : ℕ) = (t : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  rw [hrhs_cube]; exact hreal

/-- **Vandermonde–Lucas Slice-Rank Bound on Finite Abelian `p`-Groups**: if
`P = ∀ i : Fin t, ZMod (p ^ k i)` where `p` is prime and `1 ≤ k i`, `p ^ k i ≤ M` (`2 ≤ M`),
then any diagonal zero-sum triple system `u, v, w : J → P` satisfies
`Fintype.card J ≤ 3 * (Fintype.card P : ℝ) * (1 - 53 / (3456 * M)) ^ (t / 3)`. -/
theorem card_le_three_mul_card_mul_one_sub_pow_of_diag_zeroSum {p t M : ℕ} [Fact p.Prime]
    (hM : 2 ≤ M) (k : Fin t → ℕ) (hk : ∀ i : Fin t, 1 ≤ k i ∧ p ^ k i ≤ M)
    {J : Type*} [Fintype J] (u v w : J → (∀ i : Fin t, ZMod (p ^ k i)))
    (h : ∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) :
    (Fintype.card J : ℝ) ≤
      3 * (Fintype.card (∀ i : Fin t, ZMod (p ^ k i)) : ℝ) *
        (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3) := by
  classical
  have hp : p.Prime := Fact.out
  let d : Fin t → ℕ := fun i ↦ p ^ k i
  have hd_bounds : ∀ i : Fin t, 2 ≤ d i ∧ d i ≤ M := fun i ↦
    ⟨hp.two_le.trans (Nat.le_self_pow (by have := (hk i).1; omega) p), (hk i).2⟩
  let T : J → J → J → ZMod p := fun a b c ↦
    ∏ i : Fin t, ((Nat.choose ((u a i).val + (v b i).val + (w c i).val + (d i - 1))
      (d i - 1) : ℕ) : ZMod p)
  have hT_ind : ∀ a b c : J, T a b c = if a = b ∧ b = c then 1 else 0 := fun a b c ↦ by
    have hcoord : ∀ i : Fin t,
        ((Nat.choose ((u a i).val + (v b i).val + (w c i).val + (d i - 1))
          (d i - 1) : ℕ) : ZMod p) =
          if u a i + v b i + w c i = 0 then 1 else 0 := fun i ↦ by
      have hdvd_iff : d i ∣ (u a i).val + (v b i).val + (w c i).val ↔
          u a i + v b i + w c i = 0 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simpa only [d, hdvd_iff] using choose_add_pow_sub_one_zmod (p := p) (k := k i)
        ((u a i).val + (v b i).val + (w c i).val)
    dsimp [T]; simp_rw [hcoord]
    split_ifs with habc
    · have hsum0 : u a + v b + w c = 0 := (h a b c).mpr habc
      refine Finset.prod_eq_one fun i _ ↦ ?_
      split_ifs with hsi
      · rfl
      · exact absurd (congrFun hsum0 i) hsi
    · have hsum_ne : u a + v b + w c ≠ 0 := mt (h a b c).mp habc
      have hex : ∃ i : Fin t, u a i + v b i + w c i ≠ 0 := by
        by_contra hall; push Not at hall; exact hsum_ne (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs with hsi
      · exact absurd hsi hi
      · rfl
  have hdiag : ∀ x : J, T x x x ≠ 0 := fun x ↦ by
    have h0 : T x x x = 1 := by simp only [hT_ind, and_self, ↓reduceIte]
    rw [h0]; exact one_ne_zero
  have hoff : ∀ x y z : J, T x y z ≠ 0 → x = y ∧ y = z := fun x y z hne' ↦ by
    rw [hT_ind x y z] at hne'; by_contra hnot; simp [hnot] at hne'
  have hsl := pGroupTensor_hasSliceRankLe (p := p) d
    (fun i ↦ by have := (hd_bounds i).1; omega) u v w
  have hJ_le : Fintype.card J ≤
      3 * (Finset.univ.filter fun α : (∀ i : Fin t, Fin (d i)) ↦
        ∑ i : Fin t, (α i).1 ≤ (∑ i : Fin t, (d i - 1)) / 3).card :=
    hsl.diag_card_le hdiag hoff
  have hP_card : (Fintype.card (∀ i : Fin t, ZMod (p ^ k i)) : ℝ) = ∏ i : Fin t, (d i : ℝ) := by
    rw [Fintype.card_pi]; push_cast
    exact Finset.prod_congr rfl fun i _ ↦ by rw [ZMod.card]
  have hreal_J : (Fintype.card J : ℝ) ≤
      3 * ((Finset.univ.filter fun α : (∀ i : Fin t, Fin (d i)) ↦
        ∑ i : Fin t, (α i).1 ≤ (∑ i : Fin t, (d i - 1)) / 3).card : ℝ) := by
    exact_mod_cast hJ_le
  have hm := card_monomials_le_card_mul_pow hM d hd_bounds
  rw [hP_card]; nlinarith

/-! ### 3. Sylow Splitting and Galois-Field Character Sum Reduction -/

/-- Explicit exponential saving constant for finite abelian groups of exponent dividing `M`:
`-Real.log (1 - 53 / (3456 * M)) / (3 * M * Real.log M)`. -/
noncomputable def stppExponentSaving (M : ℕ) : ℝ :=
  -Real.log (1 - 53 / (3456 * (M : ℝ))) / (3 * (M : ℝ) * Real.log (M : ℝ))

theorem stppExponentSaving_def (M : ℕ) :
    stppExponentSaving M =
      -Real.log (1 - 53 / (3456 * (M : ℝ))) / (3 * (M : ℝ) * Real.log (M : ℝ)) :=
  rfl

/-- For `2 ≤ M`, the exponential saving `stppExponentSaving M` satisfies `0 < c < 1`. -/
theorem stppExponentSaving_pos_lt_one {M : ℕ} (hM : 2 ≤ M) :
    0 < stppExponentSaving M ∧ stppExponentSaving M < 1 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have heps_pos : 0 < 53 / (3456 * (M : ℝ)) := by positivity
  have heps_le : 53 / (3456 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1eps_pos : 0 < 1 - 53 / (3456 * (M : ℝ)) := by linarith
  have h1eps_lt : 1 - 53 / (3456 * (M : ℝ)) < 1 := by linarith
  have hlog_neg : Real.log (1 - 53 / (3456 * (M : ℝ))) < 0 :=
    Real.log_neg h1eps_pos h1eps_lt
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hden_pos : 0 < 3 * (M : ℝ) * Real.log (M : ℝ) := by positivity
  refine ⟨div_pos (neg_pos.mpr hlog_neg) hden_pos, ?_⟩
  have hlog_le2 : -Real.log (1 - 53 / (3456 * (M : ℝ))) ≤ Real.log 2 := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr h1eps_pos) ?_
    rw [inv_le_comm₀ h1eps_pos (by norm_num)]; linarith
  have hlog2_le_M : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM2
  rw [stppExponentSaving_def, div_lt_one hden_pos]
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma hasSliceRankLe_map {I K L : Type*} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) {T : I → I → I → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun x y z ↦ f (T x y z)) r := by
  rw [hasSliceRankLe_def] at h ⊢
  rcases h with ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  refine ⟨r₁, r₂, r₃, hle,
    (fun a x ↦ f (f₁ a x)), (fun a y z ↦ f (g₁ a y z)),
    (fun b y ↦ f (f₂ b y)), (fun b x z ↦ f (g₂ b x z)),
    (fun c z ↦ f (f₃ c z)), (fun c x y ↦ f (g₃ c x y)), fun x y z ↦ ?_⟩
  simp only [hT x y z, map_add, map_sum, map_mul]

private lemma hasSliceRankLe_mul_tripleSum {I Q K : Type*} [CommSemiring K] [Fintype Q]
    {T : I → I → I → K} {r : ℕ} (hT : HasSliceRankLe T r) (α β γ : Q → I → K) :
    HasSliceRankLe (fun x y z ↦ T x y z * ∑ q : Q, α q x * β q y * γ q z)
      (r * Fintype.card Q) := by
  classical
  rw [hasSliceRankLe_def] at hT ⊢
  rcases hT with ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hTeq⟩
  let eQ : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let e₁ : Fin r₁ × Fin (Fintype.card Q) ≃ Fin (r₁ * Fintype.card Q) := finProdFinEquiv
  let e₂ : Fin r₂ × Fin (Fintype.card Q) ≃ Fin (r₂ * Fintype.card Q) := finProdFinEquiv
  let e₃ : Fin r₃ × Fin (Fintype.card Q) ≃ Fin (r₃ * Fintype.card Q) := finProdFinEquiv
  refine ⟨r₁ * Fintype.card Q, r₂ * Fintype.card Q, r₃ * Fintype.card Q,
    (by rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ hle),
    (fun s x ↦ f₁ (e₁.symm s).1 x * α (eQ (e₁.symm s).2) x),
    (fun s y z ↦ g₁ (e₁.symm s).1 y z * (β (eQ (e₁.symm s).2) y * γ (eQ (e₁.symm s).2) z)),
    (fun s y ↦ f₂ (e₂.symm s).1 y * β (eQ (e₂.symm s).2) y),
    (fun s x z ↦ g₂ (e₂.symm s).1 x z * (α (eQ (e₂.symm s).2) x * γ (eQ (e₂.symm s).2) z)),
    (fun s z ↦ f₃ (e₃.symm s).1 z * γ (eQ (e₃.symm s).2) z),
    (fun s x y ↦ g₃ (e₃.symm s).1 x y * (α (eQ (e₃.symm s).2) x * β (eQ (e₃.symm s).2) y)),
    fun x y z ↦ ?_⟩
  have hfact : ∀ (n : ℕ) (e : Fin n × Fin (Fintype.card Q) ≃ Fin (n * Fintype.card Q))
      (F : Fin n → K) (G : Q → K),
      ∑ s : Fin (n * Fintype.card Q), F (e.symm s).1 * G (eQ (e.symm s).2) =
        (∑ a : Fin n, F a) * ∑ q : Q, G q := fun n e F G ↦ by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp eQ, Finset.mul_sum]
  have h1 := hfact r₁ e₁ (fun a ↦ f₁ a x * g₁ a y z) (fun q ↦ α q x * β q y * γ q z)
  have h2 := hfact r₂ e₂ (fun b ↦ f₂ b y * g₂ b x z) (fun q ↦ α q x * β q y * γ q z)
  have h3 := hfact r₃ e₃ (fun c ↦ f₃ c z * g₃ c x y) (fun q ↦ α q x * β q y * γ q z)
  simp_rw [show ∀ a q, (f₁ a x * α q x) * (g₁ a y z * (β q y * γ q z)) =
      (f₁ a x * g₁ a y z) * (α q x * β q y * γ q z) from fun _ _ ↦ by ring,
    show ∀ b q, (f₂ b y * β q y) * (g₂ b x z * (α q x * γ q z)) =
      (f₂ b y * g₂ b x z) * (α q x * β q y * γ q z) from fun _ _ ↦ by ring,
    show ∀ c q, (f₃ c z * γ q z) * (g₃ c x y * (α q x * β q y)) =
      (f₃ c z * g₃ c x y) * (α q x * β q y * γ q z) from fun _ _ ↦ by ring]
  rw [hTeq x y z, add_mul, add_mul, h1, h2, h3]

private lemma zmod_pi_char_sum_orthogonality {p : ℕ} [Fact p.Prime]
    {ι_Q : Type} [Fintype ι_Q] [DecidableEq ι_Q] (d_Q : ι_Q → ℕ) [∀ j, NeZero (d_Q j)]
    (hcop : Nat.Coprime p (Fintype.card (∀ j : ι_Q, ZMod (d_Q j)))) :
    let Q := ∀ j : ι_Q, ZMod (d_Q j)
    let r := Nat.totient (AddMonoid.exponent Q)
    let K := GaloisField p r
    ∃ (χ : Q → Q → K),
      (∀ c q₁ q₂ : Q, χ c (q₁ + q₂) = χ c q₁ * χ c q₂) ∧
      (∀ q : Q, (if q = 0 then (1 : K) else 0) =
        (Fintype.card Q : K)⁻¹ * ∑ c : Q, χ c q) := by
  classical
  intro Q r K
  have he_dvd : AddMonoid.exponent Q ∣ Fintype.card Q := AddGroup.exponent_dvd_card
  have he_pos : 0 < AddMonoid.exponent Q := Nat.pos_of_dvd_of_pos he_dvd Fintype.card_pos
  have hr_pos : 0 < r := Nat.totient_pos.mpr he_pos
  have hfinK : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = p ^ r := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr_pos.ne']
  have hKu_card : Fintype.card Kˣ = p ^ r - 1 := by rw [Fintype.card_units, hK_card]
  have he_dvd_Ku : AddMonoid.exponent Q ∣ Fintype.card Kˣ := by
    have hcop_e : Nat.Coprime p (AddMonoid.exponent Q) := hcop.coprime_dvd_right he_dvd
    have hmod : p ^ r ≡ 1 [MOD AddMonoid.exponent Q] := Nat.ModEq.pow_totient hcop_e
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hz : ((AddMonoid.exponent Q : ℤ)) ∣ ((p ^ r - 1 : ℕ) : ℤ) := by
      have hdiv := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
      simpa only [Nat.cast_sub h1, Nat.cast_one] using hdiv
    rw [hKu_card]; exact Int.natCast_dvd_natCast.mp hz
  have hd_dvd_e : ∀ j : ι_Q, d_Q j ∣ AddMonoid.exponent Q := fun j ↦ by
    have hns : AddMonoid.exponent Q • (Pi.single j (1 : ZMod (d_Q j)) : Q) = 0 :=
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl _
    have hj : (AddMonoid.exponent Q : ZMod (d_Q j)) = 0 := by
      simpa using congrFun hns j
    exact (ZMod.natCast_eq_zero_iff (AddMonoid.exponent Q) (d_Q j)).mp hj
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hg_ord : orderOf g = Fintype.card Kˣ := by
    rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  let ζu : ι_Q → Kˣ := fun j ↦ g ^ (Fintype.card Kˣ / d_Q j)
  have hζ_ord : ∀ j : ι_Q, orderOf (ζu j) = d_Q j := fun j ↦ by
    have hjdvd : d_Q j ∣ orderOf g := hg_ord ▸ (hd_dvd_e j).trans he_dvd_Ku
    dsimp [ζu]; rw [← hg_ord]; exact orderOf_pow_orderOf_div (hg_ord ▸ Fintype.card_pos.ne') hjdvd
  have hζ_pow : ∀ j : ι_Q, ((ζu j : Kˣ) : K) ^ d_Q j = 1 := fun j ↦ by
    have h1 : ζu j ^ d_Q j = 1 := by rw [← hζ_ord j, pow_orderOf_eq_one]
    simpa using congrArg Units.val h1
  let ψ : ∀ j : ι_Q, ZMod (d_Q j) → AddChar (ZMod (d_Q j)) K := fun j c_j ↦
    (AddChar.zmodChar (d_Q j) (hζ_pow j)).mulShift c_j
  let χ : Q → Q → K := fun c q ↦ ∏ j : ι_Q, ψ j (c j) (q j)
  refine ⟨χ, fun c q₁ q₂ ↦ ?_, fun q ↦ ?_⟩
  · dsimp only [χ]
    calc ∏ j : ι_Q, ψ j (c j) ((q₁ + q₂) j)
        = ∏ j : ι_Q, (ψ j (c j) (q₁ j) * ψ j (c j) (q₂ j)) :=
          Finset.prod_congr rfl fun j _ ↦ AddChar.map_add_eq_mul (ψ j (c j)) (q₁ j) (q₂ j)
      _ = (∏ j : ι_Q, ψ j (c j) (q₁ j)) * ∏ j : ι_Q, ψ j (c j) (q₂ j) :=
          Finset.prod_mul_distrib
  · have hcoord_sum : ∀ j : ι_Q,
        ∑ c_j : ZMod (d_Q j), ψ j c_j (q j) = if q j = 0 then (d_Q j : K) else 0 := fun j ↦ by
      have hterm : ∀ c_j : ZMod (d_Q j),
          ψ j c_j (q j) = (((ζu j : Kˣ) : K) ^ (q j).val) ^ c_j.val := fun c_j ↦ by
        simp only [ψ, AddChar.mulShift_apply, AddChar.zmodChar_apply, mul_comm c_j (q j)]
        rw [ZMod.val_mul, ← pow_eq_pow_mod _ (hζ_pow j), pow_mul]
      simp_rw [hterm]
      have heq_range : ∑ c_j : ZMod (d_Q j), (((ζu j : Kˣ) : K) ^ (q j).val) ^ c_j.val =
          ∑ m ∈ Finset.range (d_Q j), (((ζu j : Kˣ) : K) ^ (q j).val) ^ m := by
        refine Finset.sum_bij (fun c _ ↦ c.val)
          (fun c _ ↦ Finset.mem_range.mpr (ZMod.val_lt c))
          (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
          (fun m hm ↦ ⟨(m : ZMod (d_Q j)), Finset.mem_univ _,
            (ZMod.val_natCast _ m).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hm))⟩)
          (fun _ _ ↦ rfl)
      rw [heq_range]
      by_cases hqj : q j = 0
      · simp [hqj]
      · simp only [hqj, ↓reduceIte]
        have hζ_ne : ((ζu j : Kˣ) : K) ^ (q j).val ≠ 1 := by
          intro h1
          have h1u : (ζu j) ^ (q j).val = 1 := Units.ext (by simpa using h1)
          have hdvd_ord : orderOf (ζu j) ∣ (q j).val := orderOf_dvd_iff_pow_eq_one.mpr h1u
          rw [hζ_ord j] at hdvd_ord
          have hval_pos : 0 < (q j).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hqj)
          exact absurd (ZMod.val_lt (q j)) (not_lt.mpr (Nat.le_of_dvd hval_pos hdvd_ord))
        have hgeom := geom_sum_mul (((ζu j : Kˣ) : K) ^ (q j).val) (d_Q j)
        have hpow_d : (((ζu j : Kˣ) : K) ^ (q j).val) ^ d_Q j = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ_pow j, one_pow]
        rw [hpow_d, sub_self] at hgeom
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hζ_ne) hgeom
    have hsum_prod : ∑ c : Q, χ c q =
        ∏ j : ι_Q, ∑ c_j : ZMod (d_Q j), ψ j c_j (q j) := by
      dsimp [χ]; exact (Fintype.prod_sum fun j c_j ↦ ψ j c_j (q j)).symm
    rw [hsum_prod]; simp_rw [hcoord_sum]
    have hQ_ne : (Fintype.card Q : K) ≠ 0 := by
      have hp_ndvd : ¬ p ∣ Fintype.card Q := fun hdvd ↦
        (Fact.out : p.Prime).not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hdvd dvd_rfl)
      rwa [Ne, CharP.cast_eq_zero_iff K p]
    by_cases hq0 : q = 0
    · subst hq0
      have hcard_Q : (∏ j : ι_Q, (d_Q j : K)) = (Fintype.card Q : K) := by
        rw [Fintype.card_pi]; push_cast
        exact Finset.prod_congr rfl fun j _ ↦ by rw [ZMod.card]
      have h0j : ∀ j : ι_Q,
          (if (0 : Q) j = 0 then (d_Q j : K) else 0) = (d_Q j : K) := fun j ↦ by
        change (if (0 : ZMod (d_Q j)) = 0 then (d_Q j : K) else 0) = (d_Q j : K); simp
      simp only [↓reduceIte, h0j, hcard_Q, inv_mul_cancel₀ hQ_ne]
    · simp only [hq0, ↓reduceIte]
      have hex : ∃ j : ι_Q, q j ≠ 0 := by
        by_contra hall; push Not at hall; exact hq0 (funext hall)
      rcases hex with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte]), mul_zero]

private lemma card_primeFactors_le_self {M : ℕ} (hM : 1 ≤ M) : M.primeFactors.card ≤ M := by
  have hsub : M.primeFactors ⊆ Finset.Icc 1 M := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
      Nat.le_of_dvd hM (Nat.dvd_of_mem_primeFactors hp)⟩
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma zmod_pi_diag_bound_of_sylow_split {H J : Type*} [AddCommGroup H] [Fintype H]
    [Fintype J] {M : ℕ} (hM : 2 ≤ M) (hH_exp : ∀ h : H, M • h = 0)
    (u v w : J → H) (h : ∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c)
    (hH_gt1 : 1 < Fintype.card H) :
    (Fintype.card J : ℝ) ≤ 3 * (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  have hne_all : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let e_prod : H ≃+ (∀ i : ι, ZMod (p i ^ e i)) := f.trans (DirectSum.addEquivProd _)
  let ι' := {i : ι // 1 ≤ e i}
  have hne' : ∀ i : ι', NeZero (p i.1 ^ e i.1) := fun i ↦ hne_all i.1
  let e' : H ≃+ (∀ i : ι', ZMod (p i.1 ^ e i.1)) :=
    e_prod.trans
      { toFun := fun g i ↦ g i.1
        invFun := fun g i ↦ if hi : 1 ≤ e i then g ⟨i, hi⟩ else 0
        left_inv := fun g ↦ funext fun i ↦ by
          by_cases hi : 1 ≤ e i
          · simp [hi]
          · have he0 : e i = 0 := by omega
            have hsub : Subsingleton (ZMod (p i ^ e i)) := by rw [he0, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
        right_inv := fun g ↦ funext fun i ↦ by
          simp only [i.2, ↓reduceDIte]; rfl
        map_add' := fun _ _ ↦ rfl }
  have hdvd_M : ∀ i : ι', p i.1 ^ e i.1 ∣ M := fun i ↦ by
    have h0 := congrArg e' (hH_exp (e'.symm (Pi.single i (1 : ZMod (p i.1 ^ e i.1)))))
    rw [map_nsmul, e'.apply_symm_apply, map_zero] at h0
    simpa [ZMod.natCast_eq_zero_iff] using congrFun h0 i
  have hp_mem : ∀ i : ι', p i.1 ∈ M.primeFactors := fun i ↦
    Nat.mem_primeFactors.mpr ⟨hp i.1, (dvd_pow_self _ (by have := i.2; omega)).trans (hdvd_M i),
      by omega⟩
  let cardP : ℕ → ℕ := fun q ↦ ∏ i ∈ Finset.univ.filter (fun i : ι' ↦ p i.1 = q), p i.1 ^ e i.1
  have hcard_H_prod : Fintype.card H = ∏ q ∈ M.primeFactors, cardP q := by
    rw [Fintype.card_congr e'.toEquiv, Fintype.card_pi]
    simp_rw [ZMod.card]
    exact (Finset.prod_fiberwise_of_maps_to (fun i _ ↦ hp_mem i) (fun i : ι' ↦ p i.1 ^ e i.1)).symm
  have hpf_ne : M.primeFactors.Nonempty := by
    obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, by omega⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := M.primeFactors.exists_max_image cardP hpf_ne
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hfact_p₀ : Fact p₀.Prime := ⟨hp₀_prime⟩
  let ι_P := {i : ι' // p i.1 = p₀}
  let ι_Q := {i : ι' // p i.1 ≠ p₀}
  let t : ℕ := Fintype.card ι_P
  let e_t : Fin t ≃ ι_P := (Fintype.equivFin ι_P).symm
  let k : Fin t → ℕ := fun a ↦ e (e_t a).1.1
  have hk_spec : ∀ a : Fin t, 1 ≤ k a ∧ p₀ ^ k a ≤ M := fun a ↦ by
    have hdvd : p₀ ^ k a ∣ M := by rw [← (e_t a).2]; exact hdvd_M (e_t a).1
    exact ⟨(e_t a).1.2, Nat.le_of_dvd (by omega) hdvd⟩
  let d_Q : ι_Q → ℕ := fun j ↦ p j.1.1 ^ e j.1.1
  have hne_Q : ∀ j : ι_Q, NeZero (d_Q j) := fun j ↦ hne' j.1
  let P₀ := ∀ i : ι_P, ZMod (p i.1.1 ^ e i.1.1)
  let P := ∀ a : Fin t, ZMod (p₀ ^ k a)
  let Q := ∀ j : ι_Q, ZMod (d_Q j)
  let e_PQ₀ : H ≃+ P₀ × Q :=
    e'.trans
      { toFun := fun g ↦ (fun i ↦ g i.1, fun j ↦ g j.1)
        invFun := fun pq i ↦
          if hi : p i.1 = p₀ then pq.1 ⟨i, hi⟩ else pq.2 ⟨i, hi⟩
        left_inv := fun g ↦ funext fun i ↦ by
          by_cases hi : p i.1 = p₀ <;> simp [hi]
        right_inv := fun pq ↦ Prod.ext
          (funext fun i ↦ by simp only [i.2, ↓reduceDIte]; rfl)
          (funext fun j ↦ by simp only [j.2, ↓reduceDIte]; rfl)
        map_add' := fun _ _ ↦ rfl }
  let e_P₁ : P₀ ≃+ (∀ i : ι_P, ZMod (p₀ ^ e i.1.1)) :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [i.2])).toAddEquiv
  let e_P₂ : (∀ i : ι_P, ZMod (p₀ ^ e i.1.1)) ≃+ P :=
    { toEquiv := Equiv.piCongrLeft' (fun i : ι_P ↦ ZMod (p₀ ^ e i.1.1)) e_t.symm
      map_add' := fun _ _ ↦ rfl }
  let e_P : P₀ ≃+ P := e_P₁.trans e_P₂
  let e_split : H ≃+ P × Q := e_PQ₀.trans (e_P.prodCongr (AddEquiv.refl Q))
  have hP_card : Fintype.card P = cardP p₀ := by
    rw [Fintype.card_pi]
    have hc : ∀ a : Fin t, Fintype.card (ZMod (p₀ ^ k a)) = p (e_t a).1.1 ^ e (e_t a).1.1 :=
      fun a ↦ by rw [ZMod.card, (e_t a).2]
    simp_rw [hc]
    rw [Equiv.prod_comp e_t (fun i : ι_P ↦ p i.1.1 ^ e i.1.1)]
    exact (Finset.prod_subtype (Finset.univ.filter (fun i : ι' ↦ p i.1 = p₀))
      (fun _ ↦ by simp) (fun i ↦ p i.1 ^ e i.1)).symm
  have hH_card_prod : Fintype.card H = Fintype.card P * Fintype.card Q := by
    rw [Fintype.card_congr e_split.toEquiv, Fintype.card_prod]
  have hH_le_PM : Fintype.card H ≤ (Fintype.card P) ^ M := by
    calc Fintype.card H = ∏ q ∈ M.primeFactors, cardP q := hcard_H_prod
      _ ≤ ∏ _q ∈ M.primeFactors, cardP p₀ := Finset.prod_le_prod fun q hq ↦ hp₀_max q hq
      _ = (cardP p₀) ^ M.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (cardP p₀) ^ M := Nat.pow_le_pow_right
          (Finset.prod_pos fun i _ ↦ pow_pos (hp i.1).pos _)
          (card_primeFactors_le_self (by omega))
      _ = (Fintype.card P) ^ M := by rw [hP_card]
  have hP_gt1 : 1 < Fintype.card P := by
    by_contra hle
    have hP1 : Fintype.card P = 1 := le_antisymm (not_lt.mp hle) Fintype.card_pos
    rw [hP1, one_pow] at hH_le_PM; omega
  have hcop_Q : Nat.Coprime p₀ (Fintype.card Q) := by
    rw [Fintype.card_pi]
    refine Nat.Coprime.prod_right fun j _ ↦ ?_
    rw [ZMod.card]
    exact Nat.Coprime.pow_right _ ((hp₀_prime.coprime_iff_not_dvd).mpr fun hdvd ↦
      j.2 ((Nat.prime_dvd_prime_iff_eq hp₀_prime (hp j.1.1)).mp hdvd).symm)
  obtain ⟨χ, hχ_mul, hχ_orth⟩ := zmod_pi_char_sum_orthogonality (p := p₀) d_Q hcop_Q
  let r := Nat.totient (AddMonoid.exponent Q)
  let K := GaloisField p₀ r
  have hfinK : Fintype K := Fintype.ofFinite K
  let uP : J → P := fun a ↦ (e_split (u a)).1
  let vP : J → P := fun b ↦ (e_split (v b)).1
  let wP : J → P := fun c ↦ (e_split (w c)).1
  let uQ : J → Q := fun a ↦ (e_split (u a)).2
  let vQ : J → Q := fun b ↦ (e_split (v b)).2
  let wQ : J → Q := fun c ↦ (e_split (w c)).2
  let TP : J → J → J → ZMod p₀ := fun a b c ↦
    ∏ i : Fin t, ((Nat.choose ((uP a i).val + (vP b i).val + (wP c i).val + (p₀ ^ k i - 1))
      (p₀ ^ k i - 1) : ℕ) : ZMod p₀)
  let TQ : J → J → J → K := fun a b c ↦
    (Fintype.card Q : K)⁻¹ * ∑ q : Q, χ q (uQ a) * χ q (vQ b) * χ q (wQ c)
  let T : J → J → J → K := fun a b c ↦ algebraMap (ZMod p₀) K (TP a b c) * TQ a b c
  have hTP_ind : ∀ a b c : J, TP a b c = if uP a + vP b + wP c = 0 then 1 else 0 := fun a b c ↦ by
    have hcoord : ∀ i : Fin t,
        ((Nat.choose ((uP a i).val + (vP b i).val + (wP c i).val + (p₀ ^ k i - 1))
          (p₀ ^ k i - 1) : ℕ) : ZMod p₀) =
          if uP a i + vP b i + wP c i = 0 then 1 else 0 := fun i ↦ by
      have hdvd_iff : p₀ ^ k i ∣ (uP a i).val + (vP b i).val + (wP c i).val ↔
          uP a i + vP b i + wP c i = 0 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simpa only [hdvd_iff] using choose_add_pow_sub_one_zmod (p := p₀) (k := k i)
        ((uP a i).val + (vP b i).val + (wP c i).val)
    dsimp [TP]; simp_rw [hcoord]
    by_cases hsum : uP a + vP b + wP c = 0
    · simp only [hsum]
      exact Finset.prod_eq_one fun i _ ↦ by
        have hsi : uP a i + vP b i + wP c i = 0 := congrFun hsum i
        simp only [hsi, ↓reduceIte]
    · simp only [hsum, ↓reduceIte]
      have hex : ∃ i : Fin t, uP a i + vP b i + wP c i ≠ 0 := by
        by_contra hall; push Not at hall; exact hsum (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
  have hTQ_ind : ∀ a b c : J, TQ a b c = if uQ a + vQ b + wQ c = 0 then 1 else 0 := fun a b c ↦ by
    have hmul : ∀ q : Q, χ q (uQ a) * χ q (vQ b) * χ q (wQ c) = χ q (uQ a + vQ b + wQ c) :=
      fun q ↦ by rw [hχ_mul, hχ_mul]
    dsimp [TQ]; simp_rw [hmul]; exact (hχ_orth (uQ a + vQ b + wQ c)).symm
  have hT_ind : ∀ a b c : J, T a b c = if a = b ∧ b = c then 1 else 0 := fun a b c ↦ by
    have hsplit_eq : uP a + vP b + wP c = 0 ∧ uQ a + vQ b + wQ c = 0 ↔ a = b ∧ b = c := by
      rw [← h a b c, ← e_split.map_eq_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      simp only [uP, vP, wP, uQ, vQ, wQ, map_add, Prod.fst_add, Prod.snd_add]
    dsimp [T]; rw [hTP_ind, hTQ_ind]
    by_cases habc : a = b ∧ b = c
    · have hp1 := (hsplit_eq.mpr habc).1
      have hp2 := (hsplit_eq.mpr habc).2
      rw [hp1, hp2]; simp [habc]
    · simp only [habc, ↓reduceIte]
      by_cases hP0 : uP a + vP b + wP c = 0
      · have hQne : uQ a + vQ b + wQ c ≠ 0 := fun hQ0 ↦ habc (hsplit_eq.mp ⟨hP0, hQ0⟩)
        simp [hP0, hQne]
      · simp [hP0]
  have hdiag : ∀ x : J, T x x x ≠ 0 := fun x ↦ by
    have h0 : T x x x = 1 := by simp only [hT_ind, and_self, ↓reduceIte]
    rw [h0]; exact one_ne_zero
  have hoff : ∀ x y z : J, T x y z ≠ 0 → x = y ∧ y = z := fun x y z hne' ↦ by
    rw [hT_ind x y z] at hne'; by_contra hnot; simp [hnot] at hne'
  let Mlow : Finset (∀ i : Fin t, Fin (p₀ ^ k i)) :=
    Finset.univ.filter fun α ↦ (∑ i : Fin t, (α i).1) ≤ (∑ i : Fin t, (p₀ ^ k i - 1)) / 3
  have hslP : HasSliceRankLe TP (3 * Mlow.card) :=
    pGroupTensor_hasSliceRankLe (p := p₀) (fun i ↦ p₀ ^ k i)
      (fun i ↦ Nat.one_le_pow _ _ hp₀_prime.pos) uP vP wP
  have hslPK : HasSliceRankLe (fun a b c : J ↦ algebraMap (ZMod p₀) K (TP a b c)) (3 * Mlow.card) :=
    hasSliceRankLe_map (algebraMap (ZMod p₀) K) hslP
  have hslT : HasSliceRankLe T (3 * Mlow.card * Fintype.card Q) := by
    have hTeq : T = fun a b c ↦ (algebraMap (ZMod p₀) K (TP a b c)) *
        ∑ q : Q, ((Fintype.card Q : K)⁻¹ * χ q (uQ a)) * χ q (vQ b) * χ q (wQ c) := by
      ext a b c; dsimp [T, TQ]; rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hTeq]
    exact hasSliceRankLe_mul_tripleSum hslPK
      (fun q a ↦ (Fintype.card Q : K)⁻¹ * χ q (uQ a)) (fun q b ↦ χ q (vQ b)) (fun q c ↦ χ q (wQ c))
  have hJ_le : Fintype.card J ≤ 3 * Mlow.card * Fintype.card Q := hslT.diag_card_le hdiag hoff
  have hm_le := card_monomials_le_card_mul_pow hM (fun i ↦ p₀ ^ k i)
    (fun i ↦ ⟨hp₀_prime.two_le.trans (Nat.le_self_pow (by have := (hk_spec i).1; omega) p₀),
      (hk_spec i).2⟩)
  have hP_card_eq : (Fintype.card P : ℝ) = ∏ i : Fin t, ((p₀ ^ k i : ℕ) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [ZMod.card]
  have hP_le_Mt : Fintype.card P ≤ M ^ t := by
    rw [Fintype.card_pi]
    calc ∏ i : Fin t, Fintype.card (ZMod (p₀ ^ k i))
        = ∏ i : Fin t, p₀ ^ k i := Finset.prod_congr rfl fun i _ ↦ ZMod.card _
      _ ≤ ∏ _i : Fin t, M := Finset.prod_le_prod fun i _ ↦ (hk_spec i).2
      _ = M ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hH_le_MMt : (Fintype.card H : ℝ) ≤ (M : ℝ) ^ (M * t) := by
    have hnat : Fintype.card H ≤ M ^ (M * t) :=
      hH_le_PM.trans ((Nat.pow_le_pow_left hP_le_Mt M).trans_eq (by rw [← pow_mul, mul_comm]))
    exact_mod_cast hnat
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have ht_ge_log : Real.log (Fintype.card H : ℝ) / ((M : ℝ) * Real.log (M : ℝ)) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (mul_pos (by positivity) hlogM_pos)]
    have hlogH := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hH_le_MMt
    rw [Real.log_pow] at hlogH; push_cast at hlogH; linarith
  have hbase_pos : 0 < 1 - 53 / (3456 * (M : ℝ)) := by
    have : 53 / (3456 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
    linarith
  have hpow_le_rpow : (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3) ≤
      (Fintype.card H : ℝ) ^ (-stppExponentSaving M) := by
    rw [Real.rpow_def_of_pos hbase_pos, mul_comm,
      Real.rpow_def_of_pos (Nat.cast_pos.mpr Fintype.card_pos), mul_comm, Real.exp_le_exp]
    have hlog_neg : Real.log (1 - 53 / (3456 * (M : ℝ))) < 0 :=
      Real.log_neg hbase_pos (by linarith [show 0 < 53 / (3456 * (M : ℝ)) by positivity])
    have h1 : (Real.log (Fintype.card H : ℝ) / (3 * (M : ℝ) * Real.log (M : ℝ))) *
        (-Real.log (1 - 53 / (3456 * (M : ℝ)))) ≤
        ((t : ℝ) / 3) * (-Real.log (1 - 53 / (3456 * (M : ℝ)))) := by
      refine mul_le_mul_of_nonneg_right ?_ (neg_pos.mpr hlog_neg).le
      rw [show Real.log (Fintype.card H : ℝ) / (3 * (M : ℝ) * Real.log (M : ℝ)) =
        (Real.log (Fintype.card H : ℝ) / ((M : ℝ) * Real.log (M : ℝ))) / 3 by ring]
      exact div_le_div_of_nonneg_right ht_ge_log (by norm_num)
    have h2 : -stppExponentSaving M * Real.log (Fintype.card H : ℝ) =
        -(Real.log (Fintype.card H : ℝ) / (3 * (M : ℝ) * Real.log (M : ℝ))) *
          (-Real.log (1 - 53 / (3456 * (M : ℝ)))) := by dsimp [stppExponentSaving]; ring
    linarith
  have hreal_J : (Fintype.card J : ℝ) ≤ 3 * (Mlow.card : ℝ) * (Fintype.card Q : ℝ) := by
    exact_mod_cast hJ_le
  have hPQ : (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) = (Fintype.card H : ℝ) := by
    exact_mod_cast hH_card_prod.symm
  have hrpow_split : (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M) =
      (Fintype.card H : ℝ) * (Fintype.card H : ℝ) ^ (-stppExponentSaving M) := by
    rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr Fintype.card_pos), Real.rpow_one]
  rw [hrpow_split]
  calc (Fintype.card J : ℝ)
      ≤ 3 * (Mlow.card : ℝ) * (Fintype.card Q : ℝ) := hreal_J
    _ ≤ 3 * ((Fintype.card P : ℝ) * (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3)) *
          (Fintype.card Q : ℝ) := by gcongr; rwa [← hP_card_eq] at hm_le
    _ = 3 * (Fintype.card H : ℝ) * (1 - 53 / (3456 * (M : ℝ))) ^ ((t : ℝ) / 3) := by
        rw [← hPQ]; ring
    _ ≤ 3 * (Fintype.card H : ℝ) * (Fintype.card H : ℝ) ^ (-stppExponentSaving M) := by gcongr
    _ = 3 * ((Fintype.card H : ℝ) * (Fintype.card H : ℝ) ^ (-stppExponentSaving M)) := by ring

/-- **Exponential Diagonal Zero-Sum Bound for Bounded-Exponent Finite Abelian Groups**: for any
`2 ≤ M`, any finite abelian group `H` satisfying `∀ h : H, M • h = 0`, and any diagonal zero-sum
triple system `u, v, w : J → H` (`u a + v b + w c = 0 ↔ a = b ∧ b = c`), we have
`Fintype.card J ≤ 3 * (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M)`. -/
theorem card_le_three_mul_card_rpow_of_diagZeroSum {H J : Type*} [AddCommGroup H] [Fintype H]
    [Fintype J] {M : ℕ} (hM : 2 ≤ M) (hH_exp : ∀ h : H, M • h = 0)
    (u v w : J → H) (h : ∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) :
    (Fintype.card J : ℝ) ≤ 3 * (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M) := by
  by_cases hH1 : 1 < Fintype.card H
  · exact zmod_pi_diag_bound_of_sylow_split hM hH_exp u v w h hH1
  · have hH_eq1 : Fintype.card H = 1 := le_antisymm (not_lt.mp hH1) Fintype.card_pos
    have hJ_real : (Fintype.card J : ℝ) ≤ 1 := by
      exact_mod_cast (diag_zeroSum_card_le_card h).trans_eq hH_eq1
    rw [hH_eq1, Nat.cast_one, Real.one_rpow, mul_one]; linarith

/-- Bounded-exponent cap bound for `AddCommGroup.diagZeroSumCap H`. -/
theorem diagZeroSumCap_le_three_mul_card_rpow {H : Type*} [AddCommGroup H] [Fintype H]
    {M : ℕ} (hM : 2 ≤ M) (hH_exp : ∀ h : H, M • h = 0) :
    (diagZeroSumCap H : ℝ) ≤ 3 * (Fintype.card H : ℝ) ^ (1 - stppExponentSaving M) := by
  obtain ⟨u, v, w, h⟩ := exists_diag_zeroSum_eq_diagZeroSumCap H
  simpa only [Fintype.card_fin] using
    card_le_three_mul_card_rpow_of_diagZeroSum hM hH_exp u v w h

/-! ### 4. Witnesses -/

/-- Positive witness for `AddCommGroup.diagZeroSumCap`: on `ZMod 3`, the maps `id, id, id`
form a `2`-element diagonal zero-sum triple system on `{0, 1} ⊆ ZMod 3`. -/
theorem two_le_diagZeroSumCap_zmod3 : 2 ≤ diagZeroSumCap (ZMod 3) := by
  have h := card_le_diagZeroSumCap (H := ZMod 3) (J := Fin 2)
    (u := fun i ↦ (i : ℕ)) (v := fun i ↦ (i : ℕ)) (w := fun i ↦ (i : ℕ)) fun a b c ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  simpa only [Fintype.card_fin] using h

end AddCommGroup
