module

public import PaperLib.Combinatorics.Words.Balanced

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic Power Densities of Balanced Infinite Words

Complete formalization (under standard Lean axioms) of the Altman–Gaujal–Hordijk Zimin-block
rigidity theorem (Altman, Gaujal, and Hordijk, *J. ACM* 47 (2000), 752–775): for any `1`-balanced
right-infinite word `w : ℕ → Fin k` over an ordered alphabet of size `k ≥ 3` whose letters admit
strictly decreasing positive asymptotic densities `r₀ > r₁ > ⋯ > r_{k - 1} > 0`, if every letter
`i : Fin k` has two occurrences with all strictly intervening letters `< i` (equivalently, two
consecutive occurrences with no larger letter between them), then `w` is eventually
`(2 ^ k - 1)`-periodic with period block `ziminPeriod k` and `r = twoPowerDensity k`.

We also prove equivalence of the consecutive-occurrence, strict-upper-bound, and
weak-upper-bound intervening-letter conditions over arbitrary linear orders, verify that
`ziminWord k` satisfies the hypothesis on the intended domain `k ≥ 3`, and establish sharpness
of the threshold `k ≥ 3` via the binary `(0, 0, 0, 1)^ω` counterexample `counterexampleWordTwo`
at `k = 2`.

## Main declarations

* `InfiniteWord.exists_consec_no_gt_iff_exists_no_gt_between`,
  `InfiniteWord.exists_no_gt_between_iff_exists_le_between`.
* `InfiniteWord.eq_twoPowerDensity_of_isBalanced_of_no_gt_between`,
  `InfiniteWord.eq_twoPowerDensity_apply_of_isBalanced_of_no_gt_between`,
  `InfiniteWord.eq_twoPowerDensity_of_isBalanced_of_consec_no_gt`.
* `InfiniteWord.exists_no_gt_between_ziminWord`,
  `InfiniteWord.exists_consec_no_gt_ziminWord`,
  `InfiniteWord.exists_isBalanced_no_gt_between_twoPowerDensity`,
  `InfiniteWord.exists_isBalanced_no_gt_between_ne_twoPowerDensity_two`.
-/

public section

namespace InfiniteWord

/-! ### 1. Equivalence of Intervening-Letter Formulations -/

section InterveningEquiv

/-- Over any linearly ordered alphabet, existence of two consecutive occurrences of `a` with no
intervening letter strictly greater than `a` is equivalent to existence of two occurrences of `a`
with all strictly intervening letters `< a`. -/
theorem exists_consec_no_gt_iff_exists_no_gt_between {α : Type*} [LinearOrder α]
    (w : ℕ → α) (a : α) :
    (∃ p q : ℕ, p < q ∧ w p = a ∧ w q = a ∧
        (∀ m : ℕ, p < m → m < q → w m ≠ a) ∧
        (∀ m : ℕ, p < m → m < q → ¬ a < w m)) ↔
      (∃ p q : ℕ, p < q ∧ w p = a ∧ w q = a ∧
        ∀ m : ℕ, p < m → m < q → w m < a) := by
  refine ⟨fun ⟨p, q, hpq, hp, hq, hne, hngt⟩ ↦ ⟨p, q, hpq, hp, hq, fun m hpm hmq ↦ ?_⟩,
    fun ⟨p, q, hpq, hp, hq, hlt⟩ ↦ ⟨p, q, hpq, hp, hq, fun m hpm hmq ↦ (hlt m hpm hmq).ne,
      fun m hpm hmq ↦ (hlt m hpm hmq).not_gt⟩⟩
  exact lt_of_le_of_ne (not_lt.1 (hngt m hpm hmq)) (hne m hpm hmq)

/-- Over any linearly ordered alphabet, existence of two occurrences of `a` with all strictly
intervening letters `< a` is equivalent to existence of two occurrences of `a` with all strictly
intervening letters `≤ a` (by passing to the first occurrence of `a` after `p`). -/
theorem exists_no_gt_between_iff_exists_le_between {α : Type*} [LinearOrder α]
    (w : ℕ → α) (a : α) :
    (∃ p q : ℕ, p < q ∧ w p = a ∧ w q = a ∧
        ∀ m : ℕ, p < m → m < q → w m < a) ↔
      (∃ p q : ℕ, p < q ∧ w p = a ∧ w q = a ∧
        ∀ m : ℕ, p < m → m < q → w m ≤ a) := by
  classical
  refine ⟨fun ⟨p, q, hpq, hp, hq, hlt⟩ ↦ ⟨p, q, hpq, hp, hq, fun m hpm hmq ↦ (hlt m hpm hmq).le⟩,
    fun ⟨p, q, hpq, hp, hq, hle⟩ ↦ ?_⟩
  have hex : ∃ q' : ℕ, p < q' ∧ w q' = a := ⟨q, hpq, hq⟩
  set q' : ℕ := Nat.find hex
  have hq'_spec : p < q' ∧ w q' = a := Nat.find_spec hex
  have hq'_le : q' ≤ q := Nat.find_min' hex ⟨hpq, hq⟩
  refine ⟨p, q', hq'_spec.1, hp, hq'_spec.2, fun m hpm hmq' ↦ ?_⟩
  have hnot : ¬ (p < m ∧ w m = a) := Nat.find_min hex hmq'
  have hne : w m ≠ a := fun hm ↦ hnot ⟨hpm, hm⟩
  exact lt_of_le_of_ne (hle m hpm (hmq'.trans_le hq'_le)) hne

end InterveningEquiv

/-! ### 2. Inductive Zimin-Block Decomposition and the Altman–Gaujal–Hordijk Theorem -/

section DyadicBalanceProof

private lemma eq_getElem_of_infSlice_eq {α : Type*} {w : ℕ → α} {a L : ℕ} {u : List α}
    (h : infSlice w a L = u) {r : ℕ} (hr : r < L) :
    w (a + r) = u[r]'(by rw [← h, length_infSlice]; exact hr) := by
  have hget := getElem_infSlice w a L r (by rw [length_infSlice]; exact hr)
  simpa [h] using hget.symm

private lemma infSlice_three {α : Type*} {w : ℕ → α} {a L R : ℕ} {u v : List α} {g : α}
    (hu : infSlice w a L = u) (hg : w (a + L) = g) (hv : infSlice w (a + L + 1) R = v) :
    infSlice w a (L + 1 + R) = u ++ [g] ++ v := by
  rw [infSlice_add w a (L + 1) R, infSlice_add w a L 1, hu, infSlice_one, hg,
    ← Nat.add_assoc a L 1, hv]

private lemma letterSliceCount_eq_self_iff {α : Type*} {w : ℕ → α} {a : α} {i n : ℕ} :
    letterSliceCount w a i n = n ↔ ∀ j < n, w (i + j) = a := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [letterSliceCount_succ]
    have hle := letterSliceCount_le w a i n
    split_ifs with h
    · refine ⟨fun heq j hj ↦ ?_, fun hall ↦ by rw [ih.2 fun j hj ↦ hall j (by omega)]⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hj) with rfl | hlt
      · exact h
      · exact (ih.1 (by omega)) j hlt
    · exact ⟨fun heq ↦ absurd heq (by omega), fun hall ↦ absurd (hall n (by omega)) h⟩

private lemma letterSliceCount_add_two_le_of_two_ne {α : Type*} {w : ℕ → α} {a : α}
    {i n j₁ j₂ : ℕ} (hj₁ : j₁ < j₂) (hj₂ : j₂ < n)
    (h₁ : w (i + j₁) ≠ a) (h₂ : w (i + j₂) ≠ a) :
    letterSliceCount w a i n + 2 ≤ n := by
  classical
  have hsplit : n = j₁ + 1 + (j₂ - j₁ - 1) + 1 + (n - j₂ - 1) := by omega
  conv_lhs => rw [hsplit]
  simp only [letterSliceCount_add, letterSliceCount_one]
  have hp1 : i + (j₁ + 1 + (j₂ - j₁ - 1)) = i + j₂ := by omega
  rw [hp1]
  have hb1 := letterSliceCount_le w a i j₁
  have hb2 := letterSliceCount_le w a (i + (j₁ + 1)) (j₂ - j₁ - 1)
  have hb3 := letterSliceCount_le w a (i + (j₁ + 1 + (j₂ - j₁ - 1) + 1)) (n - j₂ - 1)
  simp only [h₁, h₂, ↓reduceIte]
  omega

/-- Inductive Zimin-block invariant at order `1 ≤ m ≤ k - 1` along `π : ℕ → ℕ`. -/
private structure ZiminDecompAt {k : ℕ} (hk : 3 ≤ k) (w : ℕ → Fin k) (m : ℕ)
    (π : ℕ → ℕ) : Prop where
  hm1 : 1 ≤ m
  hmk : m ≤ k - 1
  h0_le : π 0 ≤ 2 ^ m - 1
  h0_prev : ∀ p : ℕ, p + 1 < π 0 → (∀ u : ℕ, p < u → u < π 0 → (w u : ℕ) < m) →
    w (π 0 - 1) = ⟨0, by omega⟩
  hblock : ∀ t : ℕ, infSlice w (π t) (2 ^ m - 1) = ziminBlock k m (by omega)
  hstep : ∀ t : ℕ, π (t + 1) = π t + (2 ^ m - 1) ∨
    (π (t + 1) = π t + 2 ^ m ∧ m ≤ (w (π t + (2 ^ m - 1)) : ℕ))
  hno_two_empty : ∀ t : ℕ,
    ¬ (π (t + 1) = π t + (2 ^ m - 1) ∧ π (t + 2) = π (t + 1) + (2 ^ m - 1))
  hzero_before : 2 ≤ m → 0 < π 0 → w (π 0 - 1) = ⟨0, by omega⟩ → π 1 = π 0 + 2 ^ m

private lemma ZiminDecompAt.strictMono {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ} {π : ℕ → ℕ}
    (hπ : ZiminDecompAt hk w m π) : StrictMono π := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have hpow : 2 ≤ 2 ^ m := by
    have := Nat.one_lt_two_pow (by have := hπ.hm1; omega : m ≠ 0); omega
  rcases hπ.hstep t with heq | ⟨heq, _⟩ <;> omega

private lemma ZiminDecompAt.first_eq_zero {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ}
    {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) (t : ℕ) :
    w (π t) = ⟨0, by omega⟩ := by
  have hpow : 1 ≤ 2 ^ m - 1 := by
    have := Nat.one_lt_two_pow (by have := hπ.hm1; omega : m ≠ 0); omega
  have hget := eq_getElem_of_infSlice_eq (hπ.hblock t) hpow
  rw [Nat.add_zero] at hget
  exact hget.trans (getElem_ziminBlock_zero_left hπ.hm1 (by have := hπ.hmk; omega))

private lemma ZiminDecompAt.last_eq_zero {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ}
    {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) (t : ℕ) :
    w (π t + (2 ^ m - 2)) = ⟨0, by omega⟩ := by
  have hpow : 2 ^ m - 2 < 2 ^ m - 1 := by
    have := Nat.one_lt_two_pow (by have := hπ.hm1; omega : m ≠ 0); omega
  have hget := eq_getElem_of_infSlice_eq (hπ.hblock t) hpow
  exact hget.trans (getElem_ziminBlock_last hπ.hm1 (by have := hπ.hmk; omega))

private lemma ZiminDecompAt.val_lt_of_in_block {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ}
    {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) (t : ℕ) {r : ℕ} (hr : r < 2 ^ m - 1) :
    (w (π t + r) : ℕ) < m := by
  have hget := eq_getElem_of_infSlice_eq (hπ.hblock t) hr
  rw [hget]
  exact val_lt_of_mem_ziminBlock (List.getElem_mem _)

private lemma ZiminDecompAt.exists_interval {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ}
    {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) {n : ℕ} (hn : π 0 ≤ n) :
    ∃ t : ℕ, π t ≤ n ∧ n < π (t + 1) := by
  classical
  have hex : ∃ s : ℕ, n < π s := ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (hπ.strictMono.id_le (n + 1))⟩
  set s : ℕ := Nat.find hex
  have hs_spec : n < π s := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra hs0; simp only [Nat.not_lt, Nat.le_zero] at hs0; rw [hs0] at hs_spec; omega
  refine ⟨s - 1, ?_, by simpa [Nat.sub_add_cancel hs_pos] using hs_spec⟩
  exact Nat.not_lt.1 (Nat.find_min hex (Nat.sub_lt hs_pos Nat.zero_lt_one))

private lemma ZiminDecompAt.mem_gap_iff {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {m : ℕ}
    {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) {n : ℕ} (hn : π 0 ≤ n) :
    m ≤ (w n : ℕ) ↔ ∃ t : ℕ, π (t + 1) = π t + 2 ^ m ∧ n = π t + (2 ^ m - 1) := by
  refine ⟨fun hge ↦ ?_, fun ⟨t, hgap, hneq⟩ ↦ ?_⟩
  · obtain ⟨t, hlo, hhi⟩ := hπ.exists_interval hn
    by_cases hlt : n < π t + (2 ^ m - 1)
    · have hv := hπ.val_lt_of_in_block t (r := n - π t) (by omega)
      rw [Nat.add_sub_of_le hlo] at hv; omega
    · rcases hπ.hstep t with hemp | ⟨hgap, _⟩
      · omega
      · exact ⟨t, hgap, by omega⟩
  · rcases hπ.hstep t with hemp | ⟨_, hge⟩
    · have := Nat.one_lt_two_pow (by have := hπ.hm1; omega : m ≠ 0); omega
    · rwa [hneq]

/-- Step 1: Base Zimin-block decomposition at `m = 1` over `Fin k` (`3 ≤ k`). -/
private lemma exists_ziminDecompAt_one {k : ℕ} (hk : 3 ≤ k)
    {w : ℕ → Fin k} {r : Fin k → ℝ} (hw : IsBalanced w 1)
    (hr_pos : ∀ i : Fin k, 0 < r i) (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hno_gt : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      ∀ m : ℕ, p < m → m < q → w m < i) :
    ∃ π : ℕ → ℕ, ZiminDecompAt hk w 1 π := by
  classical
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  let z2 : Fin k := ⟨2, by omega⟩
  -- 1. `00` occurs in `w`, so every slice of length 2 contains `0`.
  have h00 : ∃ p : ℕ, w p = z0 ∧ w (p + 1) = z0 := by
    obtain ⟨p, q, hpq, hp, hq, hmid⟩ := hno_gt z0
    have hq_eq : q = p + 1 := by
      by_contra hne
      have hmid0 := hmid (p + 1) (by omega) (by omega)
      exact Nat.not_lt_zero _ hmid0
    exact ⟨p, hp, hq_eq ▸ hq⟩
  have hadj : ∀ n : ℕ, w n = z0 ∨ w (n + 1) = z0 := by
    obtain ⟨p, hp0, hp1⟩ := h00
    intro n
    have h2 : 2 ≤ letterSliceCount w z0 p 2 :=
      two_le_letterSliceCount_of_lt (j₁ := 0) (j₂ := 1) (by omega) (by omega)
        (by simpa using hp0) (by simpa using hp1)
    have h1 := hw.one_le_letterSliceCount_of_two_le le_rfl h2 n
    by_contra! hne
    have h0 : letterSliceCount w z0 n 2 = 0 :=
      letterSliceCount_eq_zero_iff.2 fun j hj ↦ by
        rcases j with _ | _ | j
        · simpa using hne.1
        · simpa using hne.2
        · omega
    omega
  -- 2. `000` never occurs in `w`.
  have hno_000 : ∀ n : ℕ, ¬ (w n = z0 ∧ w (n + 1) = z0 ∧ w (n + 2) = z0) := by
    intro n₀ ⟨ha0, ha1, ha2⟩
    obtain ⟨L, hLpos, hL1⟩ := hw.exists_pos_forall_one_le_letterSliceCount (hdens z1) (hr_pos z1)
    have hrun_lt : ∀ m i : ℕ, letterSliceCount w z0 i m = m → m < L := by
      intro m i hm
      by_contra! hLm
      have hall0 := letterSliceCount_eq_self_iff.1 hm
      have hcnt1 : letterSliceCount w z1 i L = 0 :=
        letterSliceCount_eq_zero_iff.2 fun j hj ↦ by
          rw [hall0 j (hj.trans_le hLm)]
          intro h; simp [z0, z1, Fin.ext_iff] at h
      have := hL1 i; omega
    have h3_eq : letterSliceCount w z0 n₀ 3 = 3 :=
      letterSliceCount_eq_self_iff.2 fun j hj ↦ by
        rcases j with _ | _ | _ | j
        · simpa using ha0
        · simpa using ha1
        · simpa using ha2
        · omega
    have h3L : 3 < L := hrun_lt 3 n₀ h3_eq
    let S : Finset ℕ := (Finset.Icc 3 L).filter fun m ↦ ∃ i : ℕ, letterSliceCount w z0 i m = m
    have hS_ne : S.Nonempty :=
      ⟨3, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, h3L.le⟩, n₀, h3_eq⟩⟩
    let M : ℕ := S.max' hS_ne
    have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨hM_icc, i₀, hi₀⟩ := Finset.mem_filter.1 hM_mem
    have hM3 : 3 ≤ M := (Finset.mem_Icc.1 hM_icc).1
    have hno_succ : ∀ i : ℕ, letterSliceCount w z0 i (M + 1) < M + 1 := by
      intro i
      by_contra! hge
      have heq : letterSliceCount w z0 i (M + 1) = M + 1 :=
        le_antisymm (letterSliceCount_le _ _ _ _) hge
      have hltL : M + 1 < L := hrun_lt (M + 1) i heq
      have hmem : M + 1 ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hltL.le⟩, i, heq⟩
      have := Finset.le_max' S (M + 1) hmem
      omega
    have hmin_z0 : ∀ j : ℕ, M - 1 ≤ letterSliceCount w z0 j M := fun j ↦ by
      have := hw z0 M i₀ j; omega
    have hsep : ∀ u v : ℕ, u < v → v - u < M → w u ≠ z0 → w v = z0 := by
      intro u v huv hdiff hu_ne
      by_contra hv_ne
      have h2ne := letterSliceCount_add_two_le_of_two_ne (w := w) (a := z0) (i := u) (n := M)
        (j₁ := 0) (j₂ := v - u) (by omega) hdiff (by simpa using hu_ne)
        (by simpa [Nat.add_sub_of_le huv.le] using hv_ne)
      have := hmin_z0 u; omega
    obtain ⟨p₁, q₁, hpq₁, hp₁, hq₁, hmid₁⟩ := hno_gt z1
    have hzeros_between : letterSliceCount w z0 (p₁ + 1) (q₁ - p₁ - 1) = q₁ - p₁ - 1 := by
      refine letterSliceCount_eq_self_iff.2 fun j hj ↦ ?_
      have hlt1 : w (p₁ + 1 + j) < z1 := hmid₁ (p₁ + 1 + j) (by omega) (by omega)
      ext; change (w (p₁ + 1 + j) : ℕ) = 0
      have : (w (p₁ + 1 + j) : ℕ) < 1 := hlt1; omega
    have hgap_le : q₁ - p₁ - 1 ≤ M := by
      by_contra! hgt
      have hall : ∀ j < M + 1, w (p₁ + 1 + j) = z0 := fun j hj ↦
        (letterSliceCount_eq_self_iff.1 hzeros_between) j (by omega)
      have heq := letterSliceCount_eq_self_iff.2 hall
      have := hno_succ (p₁ + 1); omega
    have htwo_z1 : 2 ≤ letterSliceCount w z1 p₁ (q₁ - p₁ + 1) :=
      two_le_letterSliceCount_of_lt (j₁ := 0) (j₂ := q₁ - p₁) (by omega) (by omega)
        (by simpa using hp₁) (by simpa [Nat.add_sub_of_le hpq₁.le] using hq₁)
    obtain ⟨t, ht_ge, hwt⟩ := (hdens z2).exists_ge_eq_of_pos (hr_pos z2) (M - 1)
    have hwt_ne0 : w t ≠ z0 := by rw [hwt]; intro h; simp [z2, z0, Fin.ext_iff] at h
    have hzero_z1 : letterSliceCount w z1 (t - (M - 1)) (2 * M - 1) = 0 := by
      refine letterSliceCount_eq_zero_iff.2 fun j hj ↦ ?_
      by_cases hj1 : j < M - 1
      · have hu_lt : t - (M - 1) + j < t := by omega
        have h_eq0 : w (t - (M - 1) + j) = z0 := by
          by_contra hne0
          have := hsep (t - (M - 1) + j) t hu_lt (by omega) hne0
          exact hwt_ne0 this
        rw [h_eq0]; intro h; simp [z0, z1, Fin.ext_iff] at h
      · by_cases hj2 : j = M - 1
        · rw [hj2, Nat.sub_add_cancel ht_ge, hwt]
          intro h; simp [z2, z1, Fin.ext_iff] at h
        · have hv_gt : t < t - (M - 1) + j := by omega
          have h_eq0 : w (t - (M - 1) + j) = z0 :=
            hsep t (t - (M - 1) + j) hv_gt (by omega) hwt_ne0
          rw [h_eq0]; intro h; simp [z0, z1, Fin.ext_iff] at h
    have h1_le := hw.one_le_letterSliceCount_of_two_le (n₂ := 2 * M - 1) (by omega) htwo_z1
      (t - (M - 1))
    omega
  -- 3. Enumerate all zeros of `w` by stepping `+1` or `+2` via `hadj`.
  let init0 : ℕ := if w 0 = z0 then 0 else 1
  let step0 : ℕ → ℕ := fun prev ↦ if w (prev + 1) = z0 then prev + 1 else prev + 2
  let π : ℕ → ℕ := fun t ↦ Nat.rec init0 (fun _ prev ↦ step0 prev) t
  have hπ0_le : π 0 ≤ 1 := by
    change init0 ≤ 1; dsimp [init0]; split_ifs <;> omega
  have hπ_zero : ∀ t : ℕ, w (π t) = z0 := by
    intro t
    cases t with
    | zero =>
      change w init0 = z0; dsimp [init0]
      split_ifs with h0
      · exact h0
      · exact (hadj 0).resolve_left h0
    | succ t =>
      change w (step0 (π t)) = z0; dsimp [step0]
      split_ifs with h1
      · exact h1
      · exact (hadj (π t + 1)).resolve_left h1
  refine ⟨π, ⟨le_rfl, by omega, hπ0_le, fun p hp _ ↦ by omega, ?_, ?_, ?_, fun hm2 ↦ by omega⟩⟩
  · intro t
    change infSlice w (π t) 1 = ziminBlock k 1 _
    rw [infSlice_one, hπ_zero t]
    rfl
  · intro t
    change step0 (π t) = π t + 1 ∨ (step0 (π t) = π t + 2 ∧ 1 ≤ (w (π t + 1) : ℕ))
    dsimp [step0]
    split_ifs with h1
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra h0
      apply h1; ext; change (w (π t + 1) : ℕ) = 0; omega
  · intro t ⟨he1, he2⟩
    change π (t + 1) = π t + 1 at he1
    change π (t + 2) = π (t + 1) + 1 at he2
    have he02 : π (t + 2) = π t + 2 := by omega
    exact hno_000 (π t) ⟨hπ_zero t, he1 ▸ hπ_zero (t + 1), he02 ▸ hπ_zero (t + 2)⟩

/-- Step 2: Inductive Zimin-block step from `m` to `m + 1` (`1 ≤ m`, `m + 1 ≤ k - 1`). -/
private lemma ZiminDecompAt.exists_succ {k : ℕ} {hk : 3 ≤ k} {w : ℕ → Fin k} {r : Fin k → ℝ}
    (hw : IsBalanced w 1) (hr_pos : ∀ i : Fin k, 0 < r i)
    (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hno_gt : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      ∀ m : ℕ, p < m → m < q → w m < i)
    {m : ℕ} {π : ℕ → ℕ} (hπ : ZiminDecompAt hk w m π) (hm_succ : m + 1 ≤ k - 1) :
    ∃ π' : ℕ → ℕ, ZiminDecompAt hk w (m + 1) π' := by
  classical
  have hm1 : 1 ≤ m := hπ.hm1
  have hpow2 : 2 ≤ 2 ^ m := by
    have := Nat.one_lt_two_pow (by omega : m ≠ 0); omega
  let z0 : Fin k := ⟨0, by omega⟩
  let zm : Fin k := ⟨m, by omega⟩
  let zm1 : Fin k := ⟨m + 1, by omega⟩
  let zlast : Fin k := ⟨k - 1, by omega⟩
  -- 1. `Z_m ++ [m + 1] ++ Z_m` occurs in `w`, forbidding two `m`s at distance `< 2^(m+1) - 1`.
  have hforbid_m : ∀ p q : ℕ, p < q → w p = zm → w q = zm → 2 ^ (m + 1) ≤ q - p + 1 := by
    obtain ⟨n₁, hn₁_ge, hwn₁⟩ := (hdens zm1).exists_ge_eq_of_pos (hr_pos zm1) (π 0)
    have hn₁_val : m ≤ (w n₁ : ℕ) := by rw [hwn₁]; change m ≤ m + 1; omega
    obtain ⟨s₀, hs₀_gap, rfl⟩ := (hπ.mem_gap_iff hn₁_ge).1 hn₁_val
    have hslice_m1 : infSlice w (π s₀) (2 ^ (m + 1) - 1) =
        ziminBlock k m (by omega) ++ [zm1] ++ ziminBlock k m (by omega) := by
      have hlen_eq : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 1 + (2 ^ m - 1) := by rw [pow_succ]; omega
      rw [hlen_eq]
      exact infSlice_three (hπ.hblock s₀) hwn₁
        (by rw [show π s₀ + (2 ^ m - 1) + 1 = π (s₀ + 1) by omega]; exact hπ.hblock (s₀ + 1))
    have hcnt0 : letterSliceCount w zm (π s₀) (2 ^ (m + 1) - 1) = 0 := by
      rw [letterSliceCount_eq_count_infSlice, hslice_m1, List.count_append, List.count_append,
        List.count_singleton, count_ziminBlock]
      have hne : zm1 ≠ zm := fun h ↦ by simp [zm1, zm, Fin.ext_iff] at h
      have hbeq : (zm1 == zm) = false := beq_false_of_ne hne
      have hnlt : ¬ (zm : ℕ) < m := by change ¬ m < m; omega
      simp [hnlt, hbeq]
    intro p q hpq hp hq
    by_contra! hshort
    have h2 : 2 ≤ letterSliceCount w zm p (q - p + 1) :=
      two_le_letterSliceCount_of_lt (j₁ := 0) (j₂ := q - p) (by omega) (by omega)
        (by simpa using hp) (by simpa [Nat.add_sub_of_le hpq.le] using hq)
    have h1 := hw.one_le_letterSliceCount_of_two_le (n₂ := 2 ^ (m + 1) - 1) (by omega) h2 (π s₀)
    omega
  -- 2. Using `hno_gt zm`, every slice of length `2^(m + 1)` contains at least one `zm`.
  have hone_le_m : ∀ j : ℕ, 1 ≤ letterSliceCount w zm j (2 ^ (m + 1)) := by
    obtain ⟨pm, qm, hpqm, hpm, hqm, hmid_m⟩ := hno_gt zm
    have htwo : 2 ≤ letterSliceCount w zm pm (qm - pm + 1) :=
      two_le_letterSliceCount_of_lt (j₁ := 0) (j₂ := qm - pm) (by omega) (by omega)
        (by simpa using hpm) (by simpa [Nat.add_sub_of_le hpqm.le] using hqm)
    have hspan : qm - pm + 1 ≤ 2 ^ (m + 1) := by
      by_cases hq_lt : qm < π 0
      · have := hπ.h0_le; rw [pow_succ]; omega
      · push Not at hq_lt
        have hqm_ge : m ≤ (w qm : ℕ) := by rw [hqm]
        obtain ⟨t₂, ht₂_gap, hqm_eq⟩ := (hπ.mem_gap_iff hq_lt).1 hqm_ge
        by_cases hp_ge : π 0 ≤ pm
        · have hpm_ge : m ≤ (w pm : ℕ) := by rw [hpm]
          obtain ⟨t₁, ht₁_gap, hpm_eq⟩ := (hπ.mem_gap_iff hp_ge).1 hpm_ge
          have ht12 : t₁ < t₂ := by
            by_contra! hge
            have hle_π : π t₂ ≤ π t₁ := hπ.strictMono.monotone hge
            omega
          have hempty_mid : ∀ t : ℕ, t₁ < t → t < t₂ → π (t + 1) = π t + (2 ^ m - 1) := by
            intro t ht1 ht2
            rcases hπ.hstep t with hemp | ⟨hgap, hval⟩
            · exact hemp
            · exfalso
              have hle1 : π (t₁ + 1) ≤ π t := hπ.strictMono.monotone (by omega)
              have hle2 : π (t + 1) ≤ π t₂ := hπ.strictMono.monotone (by omega)
              have hlt_zm := hmid_m (π t + (2 ^ m - 1)) (by omega) (by omega)
              change (w (π t + (2 ^ m - 1)) : ℕ) < m at hlt_zm
              omega
          have ht2_le : t₂ ≤ t₁ + 2 := by
            by_contra! hgt
            exact hπ.hno_two_empty (t₁ + 1)
              ⟨hempty_mid (t₁ + 1) (by omega) (by omega),
               hempty_mid (t₁ + 2) (by omega) (by omega)⟩
          rcases eq_or_lt_of_le ht2_le with rfl | hlt2
          · have he1 := hempty_mid (t₁ + 1) (by omega) (by omega)
            change π (t₁ + 2) = π (t₁ + 1) + (2 ^ m - 1) at he1
            rw [pow_succ]; omega
          · have ht2_eq : t₂ = t₁ + 1 := by omega
            subst ht2_eq; rw [pow_succ]; omega
        · push Not at hp_ge
          have hempty_init : ∀ t : ℕ, t < t₂ → π (t + 1) = π t + (2 ^ m - 1) := by
            intro t ht2
            rcases hπ.hstep t with hemp | ⟨hgap, hval⟩
            · exact hemp
            · exfalso
              have hle0 : π 0 ≤ π t := hπ.strictMono.monotone (by omega)
              have hle2 : π (t + 1) ≤ π t₂ := hπ.strictMono.monotone (by omega)
              have hlt_zm := hmid_m (π t + (2 ^ m - 1)) (by omega) (by omega)
              change (w (π t + (2 ^ m - 1)) : ℕ) < m at hlt_zm
              omega
          have ht2_le1 : t₂ ≤ 1 := by
            by_contra! hgt
            exact hπ.hno_two_empty 0 ⟨hempty_init 0 (by omega), hempty_init 1 (by omega)⟩
          rcases eq_or_lt_of_le ht2_le1 with rfl | ht2_0
          · have he0 : π 1 = π 0 + (2 ^ m - 1) := hempty_init 0 (by omega)
            have hpm_adj : ¬ pm + 1 < π 0 := by
              intro hlt_p
              have hw_prev : w (π 0 - 1) = z0 :=
                hπ.h0_prev pm hlt_p fun u hpu hu0 ↦ hmid_m u hpu (by omega)
              by_cases hm2 : 2 ≤ m
              · have := hπ.hzero_before hm2 (by omega) hw_prev; omega
              · have hm_eq1 : m = 1 := by omega
                have := hπ.h0_le; subst hm_eq1; omega
            rw [pow_succ]; omega
          · have ht2_eq0 : t₂ = 0 := by omega
            subst ht2_eq0
            have := hπ.h0_le; rw [pow_succ]; omega
    intro j
    exact hw.one_le_letterSliceCount_of_two_le hspan htwo j
  -- 3. Gaps strictly alternate between `= zm` and `≠ zm`.
  let IsGapM : ℕ → Prop := fun t ↦ π (t + 1) = π t + 2 ^ m ∧ w (π t + (2 ^ m - 1)) = zm
  have halt : ∀ t : ℕ, IsGapM (t + 1) ↔ ¬ IsGapM t := by
    intro t
    refine ⟨fun h1 h0 ↦ ?_, fun hnot0 ↦ ?_⟩
    · have hdist := hforbid_m (π t + (2 ^ m - 1)) (π (t + 1) + (2 ^ m - 1))
        (by rw [h0.1]; omega) h0.2 h1.2
      rw [h0.1, pow_succ] at hdist; omega
    · by_contra hnot1
      have hlen_ge : 2 ^ (m + 1) ≤ π (t + 2) + (2 ^ m - 1) - π t := by
        have hnot2 := hπ.hno_two_empty t
        have hstep0 := hπ.hstep t
        have hstep1 := hπ.hstep (t + 1)
        change π (t + 2) = π (t + 1) + (2 ^ m - 1) ∨
          (π (t + 2) = π (t + 1) + 2 ^ m ∧ m ≤ (w (π (t + 1) + (2 ^ m - 1)) : ℕ)) at hstep1
        rcases hstep0 with he0 | ⟨hg0, _⟩ <;>
          rcases hstep1 with he1 | ⟨hg1, _⟩ <;> rw [pow_succ] <;> omega
      have hzero_slice : letterSliceCount w zm (π t) (2 ^ (m + 1)) = 0 := by
        refine letterSliceCount_eq_zero_iff.2 fun j hj hwm ↦ ?_
        have hge0 : π 0 ≤ π t + j := by
          have h0t : π 0 ≤ π t := hπ.strictMono.monotone (by omega)
          omega
        have hval_ge : m ≤ (w (π t + j) : ℕ) := by rw [hwm]
        obtain ⟨s, hs_gap, hs_eq⟩ := (hπ.mem_gap_iff hge0).1 hval_ge
        have hs_ge_t : t ≤ s := by
          by_contra! hlt_s
          have hle_s : π (s + 1) ≤ π t := hπ.strictMono.monotone (by omega)
          omega
        have hs_le_t1 : s ≤ t + 1 := by
          by_contra! hgt_s
          have hle_s : π (t + 2) ≤ π s := hπ.strictMono.monotone (by omega)
          omega
        rcases eq_or_lt_of_le hs_ge_t with rfl | hgt_t
        · exact hnot0 ⟨hs_gap, hs_eq ▸ hwm⟩
        · have hs_eq_t1 : s = t + 1 := by omega
          subst hs_eq_t1
          exact hnot1 ⟨hs_gap, hs_eq ▸ hwm⟩
      have := hone_le_m (π t); omega
  -- 4. Regroup pairs `Z_m ++ [zm] ++ Z_m = Z_{m + 1}`.
  let δ : ℕ := if IsGapM 0 then 0 else 1
  let π' : ℕ → ℕ := fun s ↦ π (2 * s + δ)
  have hδ_even : ∀ s : ℕ, IsGapM (2 * s + δ) := by
    intro s
    induction s with
    | zero =>
      dsimp only [δ]; split_ifs with h0
      · exact h0
      · exact (halt 0).2 h0
    | succ s ih =>
      rw [show 2 * (s + 1) + δ = (2 * s + δ + 1) + 1 by omega]
      exact (halt _).2 ((halt _).1.mt (by simpa using ih))
  have hδ_odd : ∀ s : ℕ, ¬ IsGapM (2 * s + δ + 1) := fun s ↦ by
    intro h1
    exact ((halt (2 * s + δ)).1 h1) (hδ_even s)
  have hblock' : ∀ s : ℕ,
      infSlice w (π' s) (2 ^ (m + 1) - 1) = ziminBlock k (m + 1) (by omega) := by
    intro s
    obtain ⟨hgap, hwm⟩ := hδ_even s
    have hlen_eq : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 1 + (2 ^ m - 1) := by rw [pow_succ]; omega
    dsimp only [π']
    rw [hlen_eq, ziminBlock_succ]
    exact infSlice_three (hπ.hblock _) hwm
      (by rw [show π (2 * s + δ) + (2 ^ m - 1) + 1 = π (2 * s + δ + 1) by omega]
          exact hπ.hblock _)
  have hstep' : ∀ s : ℕ, π' (s + 1) = π' s + (2 ^ (m + 1) - 1) ∨
      (π' (s + 1) = π' s + 2 ^ (m + 1) ∧ m + 1 ≤ (w (π' s + (2 ^ (m + 1) - 1)) : ℕ)) := by
    intro s
    obtain ⟨hgap0, _⟩ := hδ_even s
    have hnot1 := hδ_odd s
    dsimp only [π']
    rw [show 2 * (s + 1) + δ = (2 * s + δ + 1) + 1 by omega]
    rcases hπ.hstep (2 * s + δ + 1) with hemp1 | ⟨hgap1, hval1⟩
    · left; rw [pow_succ]; omega
    · right
      have hpos_eq : π (2 * s + δ + 1) + (2 ^ m - 1) = π (2 * s + δ) + (2 ^ (m + 1) - 1) := by
        rw [pow_succ]; omega
      have hne_zm : w (π (2 * s + δ + 1) + (2 ^ m - 1)) ≠ zm := fun h ↦ hnot1 ⟨hgap1, h⟩
      have hgt_m : m + 1 ≤ (w (π (2 * s + δ + 1) + (2 ^ m - 1)) : ℕ) := by
        by_contra hlt
        apply hne_zm; ext; change (w (π (2 * s + δ + 1) + (2 ^ m - 1)) : ℕ) = m; omega
      rw [hpos_eq] at hgt_m
      exact ⟨by rw [pow_succ]; omega, hgt_m⟩
  have hπ'0_pos : IsGapM 0 → π' 0 = π 0 := fun h0 ↦ by simp [π', δ, h0]
  have hπ'0_neg : ¬ IsGapM 0 → π' 0 = π 1 := fun h0 ↦ by simp [π', δ, h0]
  have hstep0 := hπ.hstep 0
  change π 1 = π 0 + (2 ^ m - 1) ∨
    (π 1 = π 0 + 2 ^ m ∧ m ≤ (w (π 0 + (2 ^ m - 1)) : ℕ)) at hstep0
  have h0_le' : π' 0 ≤ 2 ^ (m + 1) - 1 := by
    by_cases h0 : IsGapM 0
    · rw [hπ'0_pos h0]; have := hπ.h0_le; rw [pow_succ]; omega
    · rw [hπ'0_neg h0]; have := hπ.h0_le
      rcases hstep0 with he0 | ⟨hg0, _⟩ <;> rw [pow_succ] <;> omega
  have h0_prev' : ∀ p : ℕ, p + 1 < π' 0 →
      (∀ u : ℕ, p < u → u < π' 0 → (w u : ℕ) < m + 1) → w (π' 0 - 1) = z0 := by
    intro p hp_lt hp_mid
    by_cases h0 : IsGapM 0
    · rw [hπ'0_pos h0] at hp_lt hp_mid ⊢
      refine hπ.h0_prev p hp_lt fun u hpu hu0 ↦ ?_
      have hlt1 := hp_mid u hpu hu0
      by_contra hge_m
      have heq_m : w u = zm := by ext; change (w u : ℕ) = m; omega
      have hdist := hforbid_m u (π 0 + (2 ^ m - 1)) (by omega) heq_m h0.2
      have := hπ.h0_le; rw [pow_succ] at hdist; omega
    · rw [hπ'0_neg h0] at hp_lt hp_mid ⊢
      rcases hstep0 with hemp0 | ⟨hgap0, hval0⟩
      · have hsub1 : π 1 - 1 = π 0 + (2 ^ m - 2) := by omega
        rw [hsub1]
        exact hπ.last_eq_zero 0
      · exfalso
        have hne_zm : w (π 0 + (2 ^ m - 1)) ≠ zm := fun h ↦ h0 ⟨hgap0, h⟩
        have hgt_m : m + 1 ≤ (w (π 0 + (2 ^ m - 1)) : ℕ) := by
          by_contra hlt; apply hne_zm; ext; change _ = m; omega
        have hlt1 := hp_mid (π 0 + (2 ^ m - 1)) (by omega) (by omega)
        omega
  -- 5. Forbid `0 ++ Z_{m+1} ++ 0` using `zlast = k - 1` gap in `π'`, proving `(c)` for `m + 1`.
  have hno_0Z0 : ∀ idx : ℕ,
      ¬ (w idx = z0 ∧ infSlice w (idx + 1) (2 ^ (m + 1) - 1) = ziminBlock k (m + 1) (by omega) ∧
        w (idx + 2 ^ (m + 1)) = z0) := by
    -- Locate an occurrence of `zlast` at `n ≥ π' 0`; it must be a `π'`-gap!
    obtain ⟨nl, hnl_ge, hwnl⟩ := (hdens zlast).exists_ge_eq_of_pos (hr_pos zlast) (π' 0)
    have hπ'_mono : StrictMono π' := by
      refine strictMono_nat_of_lt_succ fun s ↦ ?_
      rcases hstep' s with he | ⟨hg, _⟩ <;> (rw [pow_succ] at *; omega)
    have hex_s : ∃ s : ℕ, nl < π' s :=
      ⟨nl + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self nl) (hπ'_mono.id_le (nl + 1))⟩
    let s1 : ℕ := Nat.find hex_s
    have hs1_spec : nl < π' s1 := Nat.find_spec hex_s
    have hs1_pos : 0 < s1 := by
      by_contra hs0; simp only [Nat.not_lt, Nat.le_zero] at hs0; rw [hs0] at hs1_spec; omega
    let sl : ℕ := s1 - 1
    have hsl_lo : π' sl ≤ nl :=
      Nat.not_lt.1 (Nat.find_min hex_s (Nat.sub_lt hs1_pos Nat.zero_lt_one))
    have hsl_hi : nl < π' (sl + 1) := by simpa [sl, Nat.sub_add_cancel hs1_pos] using hs1_spec
    have hsl_gap : π' (sl + 1) = π' sl + 2 ^ (m + 1) ∧ nl = π' sl + (2 ^ (m + 1) - 1) := by
      by_cases hlt_b : nl < π' sl + (2 ^ (m + 1) - 1)
      · exfalso
        have hget := eq_getElem_of_infSlice_eq (hblock' sl) (r := nl - π' sl) (by omega)
        rw [Nat.add_sub_of_le hsl_lo, hwnl] at hget
        have hv := val_lt_of_mem_ziminBlock (hget ▸ List.getElem_mem _)
        change k - 1 < m + 1 at hv; omega
      · rcases hstep' sl with hemp | ⟨hgap, _⟩
        · omega
        · exact ⟨hgap, by omega⟩
    -- Extract the central slice `[zm] ++ Z_m ++ [zlast] ++ Z_m ++ [zm]` of length `2^(m+1) + 1`.
    have hright_half :
        infSlice w (π' sl + (2 ^ m - 1)) (1 + (2 ^ m - 1)) =
          [zm] ++ ziminBlock k m (by omega) := by
      have hb := hblock' sl
      rw [show 2 ^ (m + 1) - 1 = (2 ^ m - 1) + (1 + (2 ^ m - 1)) by rw [pow_succ]; omega,
        infSlice_add, ziminBlock_succ, List.append_assoc] at hb
      exact List.append_inj_right hb (by simp [length_infSlice, length_ziminBlock])
    have hleft_half :
        infSlice w (π' (sl + 1)) ((2 ^ m - 1) + 1) =
          ziminBlock k m (by omega) ++ [zm] := by
      have hb := hblock' (sl + 1)
      rw [show 2 ^ (m + 1) - 1 = ((2 ^ m - 1) + 1) + (2 ^ m - 1) by rw [pow_succ]; omega,
        infSlice_add, ziminBlock_succ] at hb
      exact List.append_inj_left hb (by simp [length_infSlice, length_ziminBlock])
    have hcentral :
        infSlice w (π' sl + (2 ^ m - 1)) (2 ^ (m + 1) + 1) =
          ([zm] ++ ziminBlock k m (by omega)) ++ [zlast] ++
            (ziminBlock k m (by omega) ++ [zm]) := by
      have hlen_c : 2 ^ (m + 1) + 1 = (1 + (2 ^ m - 1)) + 1 + ((2 ^ m - 1) + 1) := by
        rw [pow_succ]; omega
      rw [hlen_c]
      refine infSlice_three hright_half ?_ ?_
      · rw [show π' sl + (2 ^ m - 1) + (1 + (2 ^ m - 1)) = nl by rw [hsl_gap.2, pow_succ]; omega]
        exact hwnl
      · rw [show π' sl + (2 ^ m - 1) + (1 + (2 ^ m - 1)) + 1 = π' (sl + 1) by
          rw [hsl_gap.1, pow_succ]; omega]
        exact hleft_half
    have hcnt_central :
        letterSliceCount w z0 (π' sl + (2 ^ m - 1)) (2 ^ (m + 1) + 1) = 2 ^ m := by
      rw [letterSliceCount_eq_count_infSlice, hcentral]
      simp only [List.count_append, List.count_singleton, count_ziminBlock]
      have hzm_ne : (zm == z0) = false :=
        beq_false_of_ne fun h ↦ by simp [zm, z0, Fin.ext_iff] at h; omega
      have hzl_ne : (zlast == z0) = false :=
        beq_false_of_ne fun h ↦ by simp [zlast, z0, Fin.ext_iff] at h; omega
      have h0_lt_m : (z0 : ℕ) < m := hm1
      simp only [hzm_ne, hzl_ne, h0_lt_m, ↓reduceIte, Bool.false_eq_true]
      change 0 + 2 ^ (m - 1 - 0) + 0 + (2 ^ (m - 1 - 0) + 0) = 2 ^ m
      rw [Nat.sub_zero]
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    intro idx ⟨hw0_l, hblk_mid, hw0_r⟩
    have hbad_slice : infSlice w idx (2 ^ (m + 1) + 1) =
        [z0] ++ ziminBlock k (m + 1) (by omega) ++ [z0] := by
      rw [show 2 ^ (m + 1) + 1 = 1 + (2 ^ (m + 1) - 1) + 1 by rw [pow_succ]; omega,
        infSlice_add w idx (1 + (2 ^ (m + 1) - 1)) 1,
        infSlice_add w idx 1 (2 ^ (m + 1) - 1), infSlice_one, infSlice_one, hw0_l, hblk_mid,
        show idx + (1 + (2 ^ (m + 1) - 1)) = idx + 2 ^ (m + 1) by rw [pow_succ]; omega, hw0_r]
    have hcnt_bad : letterSliceCount w z0 idx (2 ^ (m + 1) + 1) = 2 ^ m + 2 := by
      rw [letterSliceCount_eq_count_infSlice, hbad_slice]
      simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
        count_ziminBlock]
      have h0_lt : (z0 : ℕ) < m + 1 := by change 0 < m + 1; omega
      simp only [h0_lt, ↓reduceIte]
      change 1 + 2 ^ (m + 1 - 1 - 0) + 1 = 2 ^ m + 2
      rw [show m + 1 - 1 - 0 = m by omega]
      omega
    have hbal := hw z0 (2 ^ (m + 1) + 1) idx (π' sl + (2 ^ m - 1))
    omega
  -- Conclude `ZiminDecompAt hk w (m + 1) π'`.
  have hfirst' : ∀ s : ℕ, w (π' s) = z0 := fun s ↦ by
    have hget := eq_getElem_of_infSlice_eq (hblock' s) (r := 0) (by rw [pow_succ]; omega)
    rw [Nat.add_zero] at hget
    exact hget.trans (getElem_ziminBlock_zero_left (by omega) (by omega))
  have hlast' : ∀ s : ℕ, w (π' s + (2 ^ (m + 1) - 2)) = z0 := fun s ↦ by
    have hget := eq_getElem_of_infSlice_eq (hblock' s) (r := 2 ^ (m + 1) - 2)
      (by rw [pow_succ]; omega)
    exact hget.trans (getElem_ziminBlock_last (by omega) (by omega))
  refine ⟨π', ⟨by omega, hm_succ, h0_le', h0_prev', hblock', hstep', ?_, ?_⟩⟩
  · intro s ⟨he1, he2⟩
    apply hno_0Z0 (π' s + (2 ^ (m + 1) - 2))
    refine ⟨hlast' s, ?_, ?_⟩
    · rw [show π' s + (2 ^ (m + 1) - 2) + 1 = π' (s + 1) by rw [pow_succ] at *; omega]
      exact hblock' (s + 1)
    · rw [show π' s + (2 ^ (m + 1) - 2) + 2 ^ (m + 1) = π' (s + 2) by rw [pow_succ] at *; omega]
      exact hfirst' (s + 2)
  · intro _ h0_pos hw_prev
    rcases hstep' 0 with hemp0 | ⟨hgap0, _⟩
    · exfalso
      change π' 1 = π' 0 + (2 ^ (m + 1) - 1) at hemp0
      apply hno_0Z0 (π' 0 - 1)
      refine ⟨hw_prev, ?_, ?_⟩
      · rw [Nat.sub_add_cancel h0_pos]; exact hblock' 0
      · rw [show π' 0 - 1 + 2 ^ (m + 1) = π' 1 by rw [pow_succ] at *; omega]
        exact hfirst' 1
    · exact hgap0

private lemma exists_ziminDecompAt {k : ℕ} (hk : 3 ≤ k)
    {w : ℕ → Fin k} {r : Fin k → ℝ} (hw : IsBalanced w 1)
    (hr_pos : ∀ i : Fin k, 0 < r i) (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hno_gt : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      ∀ m : ℕ, p < m → m < q → w m < i)
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) :
    ∃ π : ℕ → ℕ, ZiminDecompAt hk w m π := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact exists_ziminDecompAt_one hk hw hr_pos hdens hno_gt
    · obtain ⟨π, hπ⟩ := ih (by omega) (by omega)
      exact hπ.exists_succ hw hr_pos hdens hno_gt hmk

private lemma eventually_periodic_of_uniform_blocks {α : Type*} {w : ℕ → α} {N P : ℕ} {B : List α}
    (hP : 0 < P) (hblock : ∀ s : ℕ, infSlice w (N + s * P) P = B) :
    ∀ n ≥ N, w (n + P) = w n := by
  intro n hn
  set q : ℕ := (n - N) / P
  set rem : ℕ := (n - N) % P
  have hrem_lt : rem < P := Nat.mod_lt _ hP
  have hn_eq : n = N + q * P + rem := by
    have hdiv : q * P + rem = n - N := Nat.div_add_mod' (n - N) P; omega
  have hnP_eq : n + P = N + (q + 1) * P + rem := by
    rw [hn_eq, Nat.succ_mul]; ring
  have h1 := eq_getElem_of_infSlice_eq (hblock q) hrem_lt
  have h2 := eq_getElem_of_infSlice_eq (hblock (q + 1)) hrem_lt
  rw [← hn_eq] at h1
  rw [← hnP_eq] at h2
  exact h2.trans h1.symm

private lemma ziminBlock_eq_succ_of_eq {k m m' : ℕ} (hm : m ≤ k) (h : m = m' + 1) :
    ziminBlock k m hm =
      ziminBlock k m' (by omega) ++ [⟨m', by omega⟩] ++ ziminBlock k m' (by omega) := by
  subst h
  exact ziminBlock_succ k m' hm

/-- Altman–Gaujal–Hordijk Zimin-block rigidity theorem: for `k ≥ 3`, if `w : ℕ → Fin k` is
`1`-balanced with strictly decreasing positive letter densities `r : Fin k → ℝ` and every letter
`i : Fin k` has two occurrences with all strictly intervening letters `< i`, then
`r = twoPowerDensity k`. -/
theorem eq_twoPowerDensity_of_isBalanced_of_no_gt_between {k : ℕ} (hk : 3 ≤ k)
    {w : ℕ → Fin k} {r : Fin k → ℝ} (hw : IsBalanced w 1) (hr_anti : StrictAnti r)
    (hr_pos : ∀ i : Fin k, 0 < r i) (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hno_gt : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      ∀ m : ℕ, p < m → m < q → w m < i) :
    r = twoPowerDensity k := by
  classical
  obtain ⟨π, hπ⟩ := exists_ziminDecompAt hk hw hr_pos hdens hno_gt (k - 1) (by omega) le_rfl
  let zprev : Fin k := ⟨k - 2, by omega⟩
  let zlast : Fin k := ⟨k - 1, by omega⟩
  have hpow_k1 : 4 ≤ 2 ^ (k - 1) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  have hgap_last : ∀ t : ℕ, π (t + 1) = π t + 2 ^ (k - 1) →
      w (π t + (2 ^ (k - 1) - 1)) = zlast := by
    intro t hgap
    rcases hπ.hstep t with hemp | ⟨_, hge⟩
    · omega
    · ext; change (w (π t + (2 ^ (k - 1) - 1)) : ℕ) = k - 1
      have := (w (π t + (2 ^ (k - 1) - 1))).isLt; omega
  -- 1. Some gap is empty (otherwise `r (k - 2) = r (k - 1)`, contradicting `StrictAnti r`).
  have hex_empty : ∃ s₀ : ℕ, π (s₀ + 1) = π s₀ + (2 ^ (k - 1) - 1) := by
    by_contra! hall_nonempty
    have hall_gap : ∀ t : ℕ, π (t + 1) = π t + 2 ^ (k - 1) := fun t ↦ by
      rcases hπ.hstep t with hemp | ⟨hgap, _⟩
      · exact absurd hemp (hall_nonempty t)
      · exact hgap
    have hπ_arith : ∀ t : ℕ, π t = π 0 + t * 2 ^ (k - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [hall_gap t, ih, Nat.succ_mul]; ring
    have hblk_unif : ∀ t : ℕ,
        infSlice w (π 0 + t * 2 ^ (k - 1)) (2 ^ (k - 1)) =
          ziminBlock k (k - 1) (by omega) ++ [zlast] := by
      intro t
      rw [← hπ_arith t, show (2 ^ (k - 1) : ℕ) = (2 ^ (k - 1) - 1) + 1 by omega,
        infSlice_add, hπ.hblock t, infSlice_one, hgap_last t (hall_gap t)]
    have hper := eventually_periodic_of_uniform_blocks (P := 2 ^ (k - 1)) (by omega) hblk_unif
    have hd_prev := hasLetterDensity_of_eventually_periodic (p := 2 ^ (k - 1)) (N := π 0)
      (by omega) hper zprev
    have hd_last := hasLetterDensity_of_eventually_periodic (p := 2 ^ (k - 1)) (N := π 0)
      (by omega) hper zlast
    have hcnt_prev : letterSliceCount w zprev (π 0) (2 ^ (k - 1)) = 1 := by
      have hb0 := hblk_unif 0; rw [Nat.zero_mul, Nat.add_zero] at hb0
      rw [letterSliceCount_eq_count_infSlice, hb0, List.count_append, List.count_singleton,
        count_ziminBlock]
      have hne : (zlast == zprev) = false :=
        beq_false_of_ne fun h ↦ by simp [zlast, zprev, Fin.ext_iff] at h; omega
      have hlt : (zprev : ℕ) < k - 1 := by change k - 2 < k - 1; omega
      simp only [hne, hlt, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      change 2 ^ (k - 1 - 1 - (k - 2)) = 1
      rw [show k - 1 - 1 - (k - 2) = 0 by omega]; rfl
    have hcnt_last : letterSliceCount w zlast (π 0) (2 ^ (k - 1)) = 1 := by
      have hb0 := hblk_unif 0; rw [Nat.zero_mul, Nat.add_zero] at hb0
      rw [letterSliceCount_eq_count_infSlice, hb0]
      have hnlt : ¬ (zlast : ℕ) < k - 1 := by change ¬ k - 1 < k - 1; omega
      simp [count_ziminBlock, hnlt]
    rw [hcnt_prev] at hd_prev
    rw [hcnt_last] at hd_last
    have heq_r : r zprev = r zlast := ((hdens zprev).unique hd_prev).trans
      ((hdens zlast).unique hd_last).symm
    have hlt_idx : zprev < zlast := by change k - 2 < k - 1; omega
    linarith [hr_anti hlt_idx]
  -- 2. Because `k ≥ 3`, `2^(k-1) + 1 ≤ 2^k - 2`, forbidding two consecutive non-empty gaps.
  have hno_two_full : ∀ t : ℕ,
      ¬ (π (t + 1) = π t + 2 ^ (k - 1) ∧ π (t + 2) = π (t + 1) + 2 ^ (k - 1)) := by
    obtain ⟨s₀, hs₀_empty⟩ := hex_empty
    have hdouble : infSlice w (π s₀) (2 ^ k - 2) =
        ziminBlock k (k - 1) (by omega) ++ ziminBlock k (k - 1) (by omega) := by
      have hlen2 : 2 ^ k - 2 = (2 ^ (k - 1) - 1) + (2 ^ (k - 1) - 1) := by
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        omega
      rw [hlen2, infSlice_add, hπ.hblock s₀, ← hs₀_empty, hπ.hblock (s₀ + 1)]
    have hzero_last : letterSliceCount w zlast (π s₀) (2 ^ k - 2) = 0 := by
      rw [letterSliceCount_eq_count_infSlice, hdouble, List.count_append, count_ziminBlock]
      have hnlt : ¬ (zlast : ℕ) < k - 1 := by change ¬ k - 1 < k - 1; omega
      simp [hnlt]
    intro t ⟨hg1, hg2⟩
    have htwo_last : 2 ≤ letterSliceCount w zlast (π t + (2 ^ (k - 1) - 1)) (2 ^ (k - 1) + 1) :=
      two_le_letterSliceCount_of_lt (j₁ := 0) (j₂ := 2 ^ (k - 1)) (by omega) (by omega)
        (by simpa using hgap_last t hg1)
        (by rw [show π t + (2 ^ (k - 1) - 1) + 2 ^ (k - 1) = π (t + 1) + (2 ^ (k - 1) - 1) by
          omega]; exact hgap_last (t + 1) hg2)
    have hlen_cmp : 2 ^ (k - 1) + 1 ≤ 2 ^ k - 2 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have := hw.one_le_letterSliceCount_of_two_le hlen_cmp htwo_last (π s₀)
    omega
  -- 3. Gaps strictly alternate between `zlast` and empty, giving period `ziminPeriod k`.
  let IsFull : ℕ → Prop := fun t ↦ π (t + 1) = π t + 2 ^ (k - 1)
  have halt_full : ∀ t : ℕ, IsFull (t + 1) ↔ ¬ IsFull t := by
    intro t
    refine ⟨fun h1 h0 ↦ hno_two_full t ⟨h0, h1⟩, fun hnot0 ↦ ?_⟩
    have hemp0 : π (t + 1) = π t + (2 ^ (k - 1) - 1) := by
      rcases hπ.hstep t with he | ⟨hg, _⟩
      · exact he
      · exact absurd hg hnot0
    rcases hπ.hstep (t + 1) with hemp1 | ⟨hg1, _⟩
    · exact absurd ⟨hemp0, hemp1⟩ (hπ.hno_two_empty t)
    · exact hg1
  let δ : ℕ := if IsFull 0 then 0 else 1
  let τ : ℕ → ℕ := fun s ↦ π (2 * s + δ)
  have hτ_full : ∀ s : ℕ, IsFull (2 * s + δ) := by
    intro s
    induction s with
    | zero =>
      dsimp only [δ]; split_ifs with h0
      · exact h0
      · exact (halt_full 0).2 h0
    | succ s ih =>
      rw [show 2 * (s + 1) + δ = (2 * s + δ + 1) + 1 by omega]
      exact (halt_full _).2 ((halt_full _).1.mt (by simpa using ih))
  have hτ_empty : ∀ s : ℕ, π (2 * s + δ + 2) = π (2 * s + δ + 1) + (2 ^ (k - 1) - 1) := by
    intro s
    have hnot1 : ¬ IsFull (2 * s + δ + 1) := fun h1 ↦ (halt_full _).1 h1 (hτ_full s)
    rcases hπ.hstep (2 * s + δ + 1) with he | ⟨hg, _⟩
    · exact he
    · exact absurd hg hnot1
  have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hτ_arith : ∀ s : ℕ, τ s = τ 0 + s * (2 ^ k - 1) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hf : π (2 * s + δ + 1) = π (2 * s + δ) + 2 ^ (k - 1) := hτ_full s
      have he : π (2 * s + δ + 2) = π (2 * s + δ + 1) + (2 ^ (k - 1) - 1) := hτ_empty s
      have hstep_τ : τ (s + 1) = τ s + (2 ^ k - 1) := by
        change π (2 * (s + 1) + δ) = π (2 * s + δ) + (2 ^ k - 1)
        rw [show 2 * (s + 1) + δ = 2 * s + δ + 2 by omega]
        omega
      rw [hstep_τ, ih, Nat.succ_mul, ← Nat.add_assoc]
  have hτ_block : ∀ s : ℕ, infSlice w (τ 0 + s * (2 ^ k - 1)) (2 ^ k - 1) = ziminPeriod k := by
    intro s
    rw [← hτ_arith s]
    have hf : π (2 * s + δ + 1) = π (2 * s + δ) + 2 ^ (k - 1) := hτ_full s
    have hlen_zk : 2 ^ k - 1 = (2 ^ (k - 1) - 1) + 1 + (2 ^ (k - 1) - 1) := by omega
    rw [ziminPeriod_def, ziminBlock_eq_succ_of_eq le_rfl (m' := k - 1) (by omega)]
    dsimp only [τ]
    rw [hlen_zk]
    exact infSlice_three (hπ.hblock _) (hgap_last _ hf)
      (by rw [show π (2 * s + δ) + (2 ^ (k - 1) - 1) + 1 = π (2 * s + δ + 1) by omega]
          exact hπ.hblock _)
  have hP_pos : 0 < 2 ^ k - 1 := by omega
  have hper_zk := eventually_periodic_of_uniform_blocks hP_pos hτ_block
  funext i
  have hd_zk := hasLetterDensity_of_eventually_periodic hP_pos hper_zk i
  have hb0 := hτ_block 0; rw [Nat.zero_mul, Nat.add_zero] at hb0
  rw [letterSliceCount_eq_count_infSlice, hb0, count_ziminPeriod] at hd_zk
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hd_tp : HasLetterDensity w i (twoPowerDensity k i) := by
    simpa only [twoPowerDensity_apply, Nat.cast_pow, Nat.cast_ofNat, hcast] using hd_zk
  exact (hdens i).unique hd_tp

/-- Pointwise form of `eq_twoPowerDensity_of_isBalanced_of_no_gt_between`. -/
theorem eq_twoPowerDensity_apply_of_isBalanced_of_no_gt_between {k : ℕ} (hk : 3 ≤ k)
    {w : ℕ → Fin k} {r : Fin k → ℝ} (hw : IsBalanced w 1) (hr_anti : StrictAnti r)
    (hr_pos : ∀ i : Fin k, 0 < r i) (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hno_gt : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      ∀ m : ℕ, p < m → m < q → w m < i)
    (i : Fin k) :
    r i = twoPowerDensity k i :=
  congrFun (eq_twoPowerDensity_of_isBalanced_of_no_gt_between hk hw hr_anti hr_pos hdens hno_gt) i

/-- Consecutive-occurrence formulation of the Altman–Gaujal–Hordijk Zimin-block rigidity theorem:
if `k ≥ 3`, `w : ℕ → Fin k` is `1`-balanced with strictly decreasing positive letter densities
`r`, and every letter `i : Fin k` has two consecutive occurrences (`w m ≠ i` strictly between
them) with no larger letter `j > i` between them, then `r = twoPowerDensity k`. -/
theorem eq_twoPowerDensity_of_isBalanced_of_consec_no_gt {k : ℕ} (hk : 3 ≤ k)
    {w : ℕ → Fin k} {r : Fin k → ℝ} (hw : IsBalanced w 1) (hr_anti : StrictAnti r)
    (hr_pos : ∀ i : Fin k, 0 < r i) (hdens : ∀ i : Fin k, HasLetterDensity w i (r i))
    (hconsec : ∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
      (∀ m : ℕ, p < m → m < q → w m ≠ i) ∧
      (∀ m : ℕ, p < m → m < q → ¬ i < w m)) :
    r = twoPowerDensity k :=
  eq_twoPowerDensity_of_isBalanced_of_no_gt_between hk hw hr_anti hr_pos hdens fun i ↦
    (exists_consec_no_gt_iff_exists_no_gt_between w i).1 (hconsec i)

end DyadicBalanceProof

/-! ### 3. Intended-Domain Zimin Witnesses and Sharpness at `k = 2` -/

section WitnessesAndSharpness

private lemma getElem_ziminPeriod_iff (k r : ℕ) (hr : r < (ziminPeriod k).length) (c : Fin k) :
    (ziminPeriod k)[r] = c ↔ ∃ s : ℕ, r + 1 = (2 * s + 1) * 2 ^ (c : ℕ) :=
  getElem_ziminBlock_eq_iff k k le_rfl r (by simpa only [ziminPeriod_def] using hr) c

/-- For every `k ≥ 1` and `i : Fin k`, `ziminWord k` has two occurrences `p < q` of `i` across the
first period boundary `2 ^ k - 1` such that all strictly intervening letters satisfy `< i`. -/
theorem exists_no_gt_between_ziminWord (k : ℕ) [NeZero k] (i : Fin k) :
    ∃ p q : ℕ, p < q ∧ ziminWord k p = i ∧ ziminWord k q = i ∧
      ∀ m : ℕ, p < m → m < q → ziminWord k m < i := by
  set P : ℕ := 2 ^ k - 1
  have hk_pos : 0 < k := NeZero.pos k
  have hpow_i_pos : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow
  have hpow_split : 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) = P + 1 := by
    rw [← pow_add, show k - (i : ℕ) + (i : ℕ) = k by have := i.isLt; omega]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have h2_le_ki : 2 ≤ 2 ^ (k - (i : ℕ)) := by
    have := Nat.one_lt_two_pow (by have := i.isLt; omega : k - (i : ℕ) ≠ 0); omega
  have hi_le_P : 2 ^ (i : ℕ) ≤ P := by
    have hmul : 2 * 2 ^ (i : ℕ) ≤ P + 1 := by
      rw [← hpow_split]; exact Nat.mul_le_mul_right _ h2_le_ki
    omega
  have hi_sub_lt_P : 2 ^ (i : ℕ) - 1 < P := by omega
  let p : ℕ := P - 2 ^ (i : ℕ)
  let q : ℕ := P + (2 ^ (i : ℕ) - 1)
  have hp_lt_P : p < P := by omega
  refine ⟨p, q, by omega, ?_, ?_, ?_⟩
  · rw [ziminWord_def]
    have hp_mod : p % P = p := Nat.mod_eq_of_lt hp_lt_P
    have hget : (ziminPeriod k)[p % P]'(by
        rw [length_ziminPeriod]; exact Nat.mod_lt p (by omega)) = i := by
      rw [getElem_ziminPeriod_iff]
      refine ⟨2 ^ (k - 1 - (i : ℕ)) - 1, ?_⟩
      have hki : 2 ^ (k - (i : ℕ)) = 2 * 2 ^ (k - 1 - (i : ℕ)) := by
        conv_lhs => rw [show k - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 by have := i.isLt; omega,
          pow_succ, mul_comm]
      have hd_pos : 1 ≤ 2 ^ (k - 1 - (i : ℕ)) := Nat.one_le_two_pow
      rw [hp_mod]
      have hp1 : p + 1 = (2 ^ (k - (i : ℕ)) - 1) * 2 ^ (i : ℕ) := by
        rw [Nat.sub_one_mul]; omega
      rw [hp1]; congr 1; omega
    exact hget
  · rw [ziminWord_def]
    have hq_mod : q % P = 2 ^ (i : ℕ) - 1 := by
      dsimp only [q]
      rw [Nat.add_comm P, Nat.add_mod_right, Nat.mod_eq_of_lt hi_sub_lt_P]
    have hget : (ziminPeriod k)[q % P]'(by
        rw [length_ziminPeriod]; exact Nat.mod_lt q (by omega)) = i := by
      rw [getElem_ziminPeriod_iff, hq_mod]
      exact ⟨0, by omega⟩
    exact hget
  · intro m hpm hmq
    set c : Fin k := ziminWord k m
    have hc_eq : (ziminPeriod k)[m % P]'(by
        rw [length_ziminPeriod]; exact Nat.mod_lt m (by omega)) = c := by
      change ziminWord k m = c; rfl
    rw [getElem_ziminPeriod_iff] at hc_eq
    obtain ⟨s, hs⟩ := hc_eq
    change (c : ℕ) < (i : ℕ)
    by_contra! hge
    have hdiv_ci : 2 ^ (c : ℕ) = 2 ^ ((c : ℕ) - (i : ℕ)) * 2 ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    by_cases hmP : m < P
    · have hm_mod : m % P = m := Nat.mod_eq_of_lt hmP
      rw [hm_mod, hdiv_ci, ← Nat.mul_assoc] at hs
      set u : ℕ := (2 * s + 1) * 2 ^ ((c : ℕ) - (i : ℕ))
      have hlo : (2 ^ (k - (i : ℕ)) - 1) * 2 ^ (i : ℕ) < u * 2 ^ (i : ℕ) := by
        rw [Nat.sub_one_mul]; omega
      have hhi : u * 2 ^ (i : ℕ) < 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) := by
        rw [hpow_split]; omega
      have hu1 := Nat.lt_of_mul_lt_mul_right hlo
      have hu2 := Nat.lt_of_mul_lt_mul_right hhi
      omega
    · have hm_mod : m % P = m - P := by
        have hlt2 : m - P < P := by omega
        have heq_m : P + (m - P) = m := by omega
        conv_lhs => rw [← heq_m, Nat.add_comm P, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hm_mod] at hs
      have hle_pow : 2 ^ (i : ℕ) ≤ (2 * s + 1) * 2 ^ (c : ℕ) :=
        (Nat.pow_le_pow_right (by omega : 0 < 2) hge).trans (Nat.le_mul_of_pos_left _ (by omega))
      omega

/-- Consecutive-occurrence witness for `ziminWord k` (`k ≥ 1`). -/
theorem exists_consec_no_gt_ziminWord (k : ℕ) [NeZero k] (i : Fin k) :
    ∃ p q : ℕ, p < q ∧ ziminWord k p = i ∧ ziminWord k q = i ∧
      (∀ m : ℕ, p < m → m < q → ziminWord k m ≠ i) ∧
      (∀ m : ℕ, p < m → m < q → ¬ i < ziminWord k m) :=
  (exists_consec_no_gt_iff_exists_no_gt_between (ziminWord k) i).2
    (exists_no_gt_between_ziminWord k i)

/-- Non-vacuity on the intended domain `k ≥ 3`: `ziminWord k` and `twoPowerDensity k` jointly
satisfy all hypotheses of `eq_twoPowerDensity_of_isBalanced_of_no_gt_between`. -/
theorem exists_isBalanced_no_gt_between_twoPowerDensity {k : ℕ} (hk : 3 ≤ k) :
    ∃ (w : ℕ → Fin k) (r : Fin k → ℝ),
      IsBalanced w 1 ∧ StrictAnti r ∧ (∀ i : Fin k, 0 < r i) ∧
      (∀ i : Fin k, HasLetterDensity w i (r i)) ∧
      (∀ i : Fin k, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
        ∀ m : ℕ, p < m → m < q → w m < i) ∧
      r = twoPowerDensity k := by
  have hk0 : NeZero k := ⟨by omega⟩
  exact ⟨ziminWord k, twoPowerDensity k, isBalanced_ziminWord k, strictAnti_twoPowerDensity k,
    twoPowerDensity_pos k, hasLetterDensity_ziminWord k, exists_no_gt_between_ziminWord k, rfl⟩

/-- Sharpness of the alphabet-size hypothesis `3 ≤ k` in
`eq_twoPowerDensity_of_isBalanced_of_no_gt_between`: at `k = 2`, `counterexampleWordTwo` and
`counterexampleDensityTwo` satisfy `1`-balance, strict decrease, positivity, density convergence,
and unisolated consecutive occurrences, yet `counterexampleDensityTwo ≠ twoPowerDensity 2`. -/
theorem exists_isBalanced_no_gt_between_ne_twoPowerDensity_two :
    ∃ (w : ℕ → Fin 2) (r : Fin 2 → ℝ),
      IsBalanced w 1 ∧ StrictAnti r ∧ (∀ i : Fin 2, 0 < r i) ∧
      (∀ i : Fin 2, HasLetterDensity w i (r i)) ∧
      (∀ i : Fin 2, ∃ p q : ℕ, p < q ∧ w p = i ∧ w q = i ∧
        ∀ m : ℕ, p < m → m < q → w m < i) ∧
      r ≠ twoPowerDensity 2 :=
  ⟨counterexampleWordTwo, counterexampleDensityTwo, isBalanced_counterexampleWordTwo,
    strictAnti_counterexampleDensityTwo, counterexampleDensityTwo_pos,
    hasLetterDensity_counterexampleWordTwo, exists_no_gt_between_counterexampleWordTwo,
    counterexampleDensityTwo_ne_twoPowerDensity⟩

end WitnessesAndSharpness

end InfiniteWord
