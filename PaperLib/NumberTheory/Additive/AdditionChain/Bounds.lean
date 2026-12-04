module

public import PaperLib.NumberTheory.Additive.AdditionChain.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Brauer's Upper Bound and Schönhage's Golden-Ratio Inequality

This module establishes the classical upper and lower structural bounds on addition chains and
Brauer (star) chains, verified under standard Lean axioms:

1. **Brauer's upper bound**: every positive integer `n < 2 ^ (m + 1)` admits a Brauer chain of
   length at most `2 ^ k - 2 + m + m / k` for every `k ≥ 1`, yielding
   `PaperLib.Nat.minAddChainLength n ≤ PaperLib.Nat.minBrauerChainLength n` and
   `PaperLib.Nat.minBrauerChainLength n ≤ 2 ^ k - 2 + m + m / k` along with the corresponding
   real-floor bound `⌊(2 ^ k : ℝ) + m + (m : ℝ) / k⌋`.
2. **Doubling and non-doubling step classification**: partitions the step indices `Fin len` of an
   addition chain `c : PaperLib.Nat.AdditionChain len` into doubling indices `a_{j+1} = 2 a_j` and
   non-doubling indices `a_{j+1} ≠ 2 a_j`, with prefix counts
   `PaperLib.Nat.AdditionChain.doublingCountAt` and
   `PaperLib.Nat.AdditionChain.nonDoublingCountAt`.
3. **Schönhage's golden-ratio bound**: proves that every term `c i` satisfies
   `(c i : ℝ) ≤ 2 ^ (c.doublingCountAt i.1) * Real.goldenRatio ^ (c.nonDoublingCountAt i.1)`,
   and deduces that any addition chain of length `m + r` with target `≥ 2 ^ m` has at most
   `r / (1 - Real.logb 2 Real.goldenRatio)` non-doubling steps.

## Main definitions

- `PaperLib.Nat.AdditionChain.doublingIndices`, `PaperLib.Nat.AdditionChain.nonDoublingIndices`:
  finite sets of doubling and non-doubling step indices of an addition chain.
- `PaperLib.Nat.AdditionChain.doublingCountAt`, `PaperLib.Nat.AdditionChain.nonDoublingCountAt`:
  prefix counts of doubling and non-doubling steps below a given step index.

## Main results

- `PaperLib.Nat.minBrauerChainLength_le_brauer`, `PaperLib.Nat.minAddChainLength_le_brauer`,
  `PaperLib.Nat.minAddChainLength_le_floor_brauer`: Brauer's upper bound for
  `PaperLib.Nat.minBrauerChainLength` and `PaperLib.Nat.minAddChainLength`.
- `PaperLib.Nat.AdditionChain.mem_doublingIndices_iff`,
  `PaperLib.Nat.AdditionChain.mem_nonDoublingIndices_iff`,
  `PaperLib.Nat.AdditionChain.mem_nonDoublingIndices_iff_notMem_doublingIndices`:
  membership characterizations for doubling and non-doubling step indices.
- `PaperLib.Nat.AdditionChain.doublingCountAt_zero`,
  `PaperLib.Nat.AdditionChain.nonDoublingCountAt_zero`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_of_le`,
  `PaperLib.Nat.AdditionChain.nonDoublingCountAt_of_le`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_succ`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_succ_of_mem`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_succ_of_notMem`,
  `PaperLib.Nat.AdditionChain.nonDoublingCountAt_succ`,
  `PaperLib.Nat.AdditionChain.nonDoublingCountAt_succ_of_mem`,
  `PaperLib.Nat.AdditionChain.nonDoublingCountAt_succ_of_notMem`: evaluation API for prefix
  doubling and non-doubling step counts.
- `PaperLib.Nat.AdditionChain.disjoint_doubling_nonDoubling`,
  `PaperLib.Nat.AdditionChain.card_doublingIndices_add_nonDoublingIndices`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_add_nonDoublingCountAt`,
  `PaperLib.Nat.AdditionChain.doublingCountAt_add_nonDoublingCountAt_of_le`,
  `PaperLib.Nat.AdditionChain.zero_mem_doublingIndices`,
  `PaperLib.Nat.AdditionChain.one_le_of_notMem_doublingIndices`,
  `PaperLib.Nat.AdditionChain.step_le_pred_add_pred_pred`: partition identities, initial doubling,
  and the two-step predecessor bound at non-doubling indices.
- `PaperLib.Nat.AdditionChain.le_two_pow_mul_goldenRatio_pow`,
  `PaperLib.Nat.AdditionChain.target_le_two_pow_mul_goldenRatio_pow`,
  `PaperLib.Nat.AdditionChain.card_nonDoublingIndices_le`: Schönhage's golden-ratio term bound,
  target bound, and upper bound on the number of non-doubling steps.

## References

- Alfred Brauer (1939), *On addition chains*, Bull. Amer. Math. Soc.,
  doi:10.1090/s0002-9904-1939-07068-7.
- Paul Erdős (1960), *Remarks on number theory III. On addition chains*, Acta Arith.,
  doi:10.4064/aa-6-1-77-81.
- Edward G. Thurber (1973), *On addition chains $\ell(mn) \le \ell(n) - b$ and lower bounds
  for $c(r)$*, Duke Math. J., doi:10.1215/s0012-7094-73-04085-4.
- Arnold Schönhage (1975), *A lower bound for the length of addition chains*,
  Theoret. Comput. Sci. 1, 1–12.
- Donald E. Knuth (1981), *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
  Addison-Wesley.
- Richard K. Guy (2004), *Unsolved Problems in Number Theory*, Springer,
  doi:10.1007/978-0-387-26677-0.

## Tags

addition chain, Brauer chain, upper bound, doubling step, Schönhage bound, golden ratio
-/

public section

namespace PaperLib.Nat

/-! ### 1. Brauer's Upper Bound -/

private lemma extendBrauerChain {len k : ℕ} (c : AdditionChain len) (hc : c.IsBrauer)
    (d r : ℕ) (hr : r < 2 ^ k)
    (hcov : ∀ a, 1 ≤ a → a < 2 ^ k → ∃ idx : Fin (len + 1), c idx = a) :
    ∃ len' ≤ len + d + 1, ∃ c' : AdditionChain len',
      c'.IsBrauer ∧ c'.target = 2 ^ d * c.target + r ∧
      ∀ a, 1 ≤ a → a < 2 ^ k → ∃ idx : Fin (len' + 1), c' idx = a := by
  obtain ⟨c1, hc1_b, hc1_t, hc1_pres⟩ := AdditionChain.powDoubleBrauer c hc d
  by_cases hr0 : r = 0
  · refine ⟨len + d, by omega, c1, hc1_b, ?_, fun a ha1 hak ↦ ?_⟩
    · rw [hc1_t, hr0, add_zero]
    · obtain ⟨idx, hidx⟩ := hcov a ha1 hak
      exact ⟨⟨idx.1, by omega⟩, by rw [hc1_pres idx, hidx]⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    obtain ⟨idx_r, hidx_r⟩ := hcov r hr1 hr
    obtain ⟨c2, hc2_b, hc2_t, hc2_pres⟩ :=
      AdditionChain.appendBrauer c1 hc1_b ⟨idx_r.1, by omega⟩
    refine ⟨len + d + 1, le_rfl, c2, hc2_b, ?_, fun a ha1 hak ↦ ?_⟩
    · rw [hc2_t, hc1_t, hc1_pres idx_r, hidx_r]
    · obtain ⟨idx, hidx⟩ := hcov a ha1 hak
      exact ⟨⟨idx.1, by omega⟩, by rw [hc2_pres ⟨idx.1, by omega⟩, hc1_pres idx, hidx]⟩

private lemma exists_brauerChain_base_interval {k n : ℕ} (hk1 : 1 ≤ k)
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    ∃ len ≤ 2 ^ k, ∃ c : AdditionChain len, c.IsBrauer ∧ c.target = n ∧
      ∀ a, 1 ≤ a → a < 2 ^ k → ∃ idx : Fin (len + 1), c idx = a := by
  have hpow2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  let c0 := AdditionChain.incrementChain (2 ^ k - 1)
  have hc0_b : c0.IsBrauer := AdditionChain.isBrauer_incrementChain (2 ^ k - 1)
  have hc0_t : c0.target = 2 ^ k - 1 := AdditionChain.target_incrementChain (by omega)
  have hc0_cov : ∀ a, 1 ≤ a → a < 2 ^ k →
      ∃ idx : Fin (2 ^ k - 1 - 1 + 1), c0 idx = a := fun a ha1 hak ↦
    ⟨⟨a - 1, by omega⟩, by simp only [c0, AdditionChain.apply_incrementChain]; omega⟩
  by_cases hle : n ≤ 2 * (2 ^ k - 1)
  · have hr1 : 1 ≤ n - (2 ^ k - 1) := by omega
    have hrk : n - (2 ^ k - 1) < 2 ^ k := by omega
    obtain ⟨idx, hidx⟩ := hc0_cov (n - (2 ^ k - 1)) hr1 hrk
    obtain ⟨c1, hc1_b, hc1_t, hc1_pres⟩ := AdditionChain.appendBrauer c0 hc0_b idx
    refine ⟨2 ^ k - 1 - 1 + 1, by omega, c1, hc1_b, ?_, fun a ha1 hak ↦ ?_⟩
    · rw [hc1_t, hc0_t, hidx]
      omega
    · obtain ⟨u, hu⟩ := hc0_cov a ha1 hak
      exact ⟨⟨u.1, by omega⟩, by rw [hc1_pres u, hu]⟩
  · have hn_eq : n = 2 ^ (k + 1) - 1 := by
      rw [pow_succ'] at hhi
      omega
    obtain ⟨idx1, hidx1⟩ := hc0_cov 1 (le_refl 1) (by omega)
    obtain ⟨c1, hc1_b, hc1_t, hc1_pres⟩ := AdditionChain.appendBrauer c0 hc0_b idx1
    obtain ⟨idx_top, hidx_top⟩ := hc0_cov (2 ^ k - 1) (by omega) (by omega)
    obtain ⟨c2, hc2_b, hc2_t, hc2_pres⟩ :=
      AdditionChain.appendBrauer c1 hc1_b ⟨idx_top.1, by omega⟩
    refine ⟨2 ^ k - 1 - 1 + 1 + 1, by omega, c2, hc2_b, ?_, fun a ha1 hak ↦ ?_⟩
    · rw [hc2_t, hc1_t, hc0_t, hc1_pres idx_top, hidx1, hidx_top, hn_eq, pow_succ']
      omega
    · obtain ⟨u, hu⟩ := hc0_cov a ha1 hak
      exact ⟨⟨u.1, by omega⟩, by rw [hc2_pres ⟨u.1, by omega⟩, hc1_pres u, hu]⟩

private lemma exists_brauerChain_base_pow {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ n : ℕ, 2 ^ k ≤ n →
      ∃ len ≤ 2 ^ k - 2 + Nat.log 2 n + Nat.log 2 n / k,
        ∃ c : AdditionChain len, c.IsBrauer ∧ c.target = n ∧
          ∀ a, 1 ≤ a → a < 2 ^ k → ∃ idx : Fin (len + 1), c idx = a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hkn
    have hpow2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hn_ne : n ≠ 0 := by omega
    set L := Nat.log 2 n
    have hL_ge : k ≤ L := Nat.le_log_of_pow_le (by norm_num) hkn
    have h2L_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn_ne
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    by_cases h1 : n < 2 ^ (k + 1)
    · obtain ⟨len, hlen, c, hc_b, hc_t, hc_cov⟩ :=
        exists_brauerChain_base_interval hk1 hkn h1
      have hdiv : 1 ≤ L / k := Nat.div_pos hL_ge (by omega)
      refine ⟨len, by omega, c, hc_b, hc_t, hc_cov⟩
    · have hge_k1 : 2 ^ (k + 1) ≤ n := Nat.le_of_not_lt h1
      by_cases h2 : n < 2 ^ (2 * k)
      · have hL_gt : k < L := by
          by_contra hle
          have hL_eq : L = k := by omega
          rw [hL_eq] at hn_lt
          omega
        have hL_lt : L < 2 * k := (Nat.log_lt_iff_lt_pow (by norm_num) hn_ne).mpr h2
        have hk2 : 2 ≤ k := by omega
        set d := L - k
        have hd_lt : d < k := by omega
        have h2d_pos : 0 < 2 ^ d := Nat.pow_pos (by norm_num)
        have h2d_lt : 2 ^ d < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hd_lt
        set q := n / 2 ^ d
        set r := n % 2 ^ d
        have hq_lo : 2 ^ k ≤ q := by
          rw [Nat.le_div_iff_mul_le h2d_pos, ← Nat.pow_add]
          simpa [show k + d = L by omega] using h2L_le
        have hq_hi : q < 2 ^ (k + 1) := by
          rw [Nat.div_lt_iff_lt_mul h2d_pos, ← Nat.pow_add]
          simpa [show k + 1 + d = L + 1 by omega] using hn_lt
        have hr_lt : r < 2 ^ k := (Nat.mod_lt n h2d_pos).trans h2d_lt
        obtain ⟨len1, hlen1, c1, hc1_b, hc1_t, hc1_cov⟩ :=
          exists_brauerChain_base_interval hk1 hq_lo hq_hi
        obtain ⟨len2, hlen2, c2, hc2_b, hc2_t, hc2_cov⟩ :=
          extendBrauerChain c1 hc1_b d r hr_lt hc1_cov
        have hdiv : 1 ≤ L / k := Nat.div_pos hL_ge (by omega)
        refine ⟨len2, by omega, c2, hc2_b, ?_, hc2_cov⟩
        rw [hc2_t, hc1_t, Nat.div_add_mod]
      · have hge_2k : 2 ^ (2 * k) ≤ n := Nat.le_of_not_lt h2
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
        set q := n / 2 ^ k
        set r := n % 2 ^ k
        have hq_lo : 2 ^ k ≤ q := by
          rw [Nat.le_div_iff_mul_le h2k_pos, ← Nat.pow_add, show k + k = 2 * k by omega]
          exact hge_2k
        have hq_lt : q < n := Nat.div_lt_self (by omega) (by omega)
        have hr_lt : r < 2 ^ k := Nat.mod_lt n h2k_pos
        have hlog_q : Nat.log 2 q = L - k := by
          simpa [q, L] using Nat.log_div_base_pow 2 n k
        obtain ⟨len1, hlen1, c1, hc1_b, hc1_t, hc1_cov⟩ := ih q hq_lt hq_lo
        rw [hlog_q] at hlen1
        obtain ⟨len2, hlen2, c2, hc2_b, hc2_t, hc2_cov⟩ :=
          extendBrauerChain c1 hc1_b k r hr_lt hc1_cov
        have hdiv_eq : (L - k) / k + 1 = L / k := by
          rw [← Nat.add_div_right (L - k) (by omega), Nat.sub_add_cancel hL_ge]
        refine ⟨len2, by omega, c2, hc2_b, ?_, hc2_cov⟩
        rw [hc2_t, hc1_t, Nat.div_add_mod]

/-- **Brauer's upper bound** for minimal Brauer chain length: for every `m : ℕ`, `n ≥ 1`, and
`k ≥ 1` with `n < 2 ^ (m + 1)`,
`PaperLib.Nat.minBrauerChainLength n ≤ 2 ^ k - 2 + m + m / k`. -/
theorem minBrauerChainLength_le_brauer {m n k : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m + 1))
    (hk1 : 1 ≤ k) : minBrauerChainLength n ≤ 2 ^ k - 2 + m + m / k := by
  by_cases hkn : n < 2 ^ k
  · have hpow2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hsub : minBrauerChainLength n ≤ n - 1 := minBrauerChainLength_le_sub_one hn1
    have hle : n - 1 ≤ 2 ^ k - 2 := by omega
    exact hsub.trans (hle.trans ((Nat.le_add_right _ m).trans (Nat.le_add_right _ (m / k))))
  · have hkn_le : 2 ^ k ≤ n := Nat.le_of_not_lt hkn
    obtain ⟨len, hlen, c, hc_b, hc_t, _⟩ := exists_brauerChain_base_pow hk1 n hkn_le
    have hlog_le : Nat.log 2 n ≤ m := by
      have hlt : Nat.log 2 n < m + 1 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hnm
      omega
    have hdiv_le : Nat.log 2 n / k ≤ m / k := Nat.div_le_div_right hlog_le
    exact (minBrauerChainLength_le_of_target hc_b hc_t).trans (by omega)

/-- **Brauer's upper bound** for minimal addition chain length: for every `m : ℕ`, `n ≥ 1`, and
`k ≥ 1` with `n < 2 ^ (m + 1)`,
`PaperLib.Nat.minAddChainLength n ≤ 2 ^ k - 2 + m + m / k`. -/
theorem minAddChainLength_le_brauer {m n k : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m + 1))
    (hk1 : 1 ≤ k) : minAddChainLength n ≤ 2 ^ k - 2 + m + m / k :=
  (minAddChainLength_le_minBrauerChainLength n).trans (minBrauerChainLength_le_brauer hn1 hnm hk1)

/-- Floor form of **Brauer's upper bound**: for every `m : ℕ`, `n ≥ 1`, and `k ≥ 1` with
`n < 2 ^ (m + 1)`,
`(PaperLib.Nat.minAddChainLength n : ℝ) ≤ ⌊(2 ^ k : ℝ) + m + (m : ℝ) / k⌋`. -/
theorem minAddChainLength_le_floor_brauer {m n k : ℕ} (hn1 : 1 ≤ n) (hnm : n < 2 ^ (m + 1))
    (hk1 : 1 ≤ k) :
    (minAddChainLength n : ℝ) ≤ ⌊(2 ^ k : ℝ) + m + (m : ℝ) / k⌋ := by
  have hnat : minAddChainLength n ≤ 2 ^ k - 2 + m + m / k :=
    minAddChainLength_le_brauer hn1 hnm hk1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdiv : ((m / k : ℕ) : ℝ) ≤ (m : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self m k
  have hpow2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hreal_bound : (((2 ^ k - 2 + m + m / k : ℕ) : ℤ) : ℝ) ≤
      (2 ^ k : ℝ) + m + (m : ℝ) / k := by
    have hsub : ((2 ^ k - 2 : ℕ) : ℝ) = (2 ^ k : ℝ) - 2 := by
      rw [Nat.cast_sub hpow2]
      norm_num
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_add, hsub]
    linarith
  have hfloor : ((2 ^ k - 2 + m + m / k : ℕ) : ℤ) ≤ ⌊(2 ^ k : ℝ) + m + (m : ℝ) / k⌋ :=
    Int.le_floor.mpr hreal_bound
  have hnat_int : (minAddChainLength n : ℤ) ≤ ((2 ^ k - 2 + m + m / k : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  calc
    (minAddChainLength n : ℝ) = ((minAddChainLength n : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ ≤ (⌊(2 ^ k : ℝ) + m + (m : ℝ) / k⌋ : ℝ) := Int.cast_le.mpr (hnat_int.trans hfloor)

/-! ### 2. Doubling and Non-Doubling Steps -/

namespace AdditionChain

/-- The finite set of doubling step indices `j : Fin len` where `c j.succ = 2 * c j.castSucc`. -/
@[expose] def doublingIndices {len : ℕ} (c : AdditionChain len) : Finset (Fin len) :=
  Finset.univ.filter (fun j ↦ c j.succ = 2 * c j.castSucc)

/-- Definitional equality for `PaperLib.Nat.AdditionChain.doublingIndices`. -/
theorem doublingIndices_def {len : ℕ} (c : AdditionChain len) :
    c.doublingIndices = Finset.univ.filter (fun j ↦ c j.succ = 2 * c j.castSucc) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.AdditionChain.doublingIndices`. -/
@[simp, grind =]
theorem mem_doublingIndices_iff {len : ℕ} {c : AdditionChain len} {j : Fin len} :
    j ∈ c.doublingIndices ↔ c j.succ = 2 * c j.castSucc := by
  simp [doublingIndices]

/-- The finite set of non-doubling step indices `j : Fin len` where
`c j.succ ≠ 2 * c j.castSucc`. -/
@[expose] def nonDoublingIndices {len : ℕ} (c : AdditionChain len) : Finset (Fin len) :=
  Finset.univ.filter (fun j ↦ c j.succ ≠ 2 * c j.castSucc)

/-- Definitional equality for `PaperLib.Nat.AdditionChain.nonDoublingIndices`. -/
theorem nonDoublingIndices_def {len : ℕ} (c : AdditionChain len) :
    c.nonDoublingIndices = Finset.univ.filter (fun j ↦ c j.succ ≠ 2 * c j.castSucc) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.AdditionChain.nonDoublingIndices`. -/
@[simp, grind =]
theorem mem_nonDoublingIndices_iff {len : ℕ} {c : AdditionChain len} {j : Fin len} :
    j ∈ c.nonDoublingIndices ↔ c j.succ ≠ 2 * c j.castSucc := by
  simp [nonDoublingIndices]

/-- A step index belongs to `nonDoublingIndices` if and only if it does not belong to
`doublingIndices`. -/
theorem mem_nonDoublingIndices_iff_notMem_doublingIndices {len : ℕ} {c : AdditionChain len}
    {j : Fin len} : j ∈ c.nonDoublingIndices ↔ j ∉ c.doublingIndices := by
  simp

/-- The number of doubling steps of `c` with index `< m`. -/
@[expose] def doublingCountAt {len : ℕ} (c : AdditionChain len) (m : ℕ) : ℕ :=
  (c.doublingIndices.filter (fun j ↦ j.1 < m)).card

/-- Definitional equality for `PaperLib.Nat.AdditionChain.doublingCountAt`. -/
theorem doublingCountAt_def {len : ℕ} (c : AdditionChain len) (m : ℕ) :
    c.doublingCountAt m = (c.doublingIndices.filter (fun j ↦ j.1 < m)).card :=
  rfl

/-- The number of non-doubling steps of `c` with index `< m`. -/
@[expose] def nonDoublingCountAt {len : ℕ} (c : AdditionChain len) (m : ℕ) : ℕ :=
  (c.nonDoublingIndices.filter (fun j ↦ j.1 < m)).card

/-- Definitional equality for `PaperLib.Nat.AdditionChain.nonDoublingCountAt`. -/
theorem nonDoublingCountAt_def {len : ℕ} (c : AdditionChain len) (m : ℕ) :
    c.nonDoublingCountAt m = (c.nonDoublingIndices.filter (fun j ↦ j.1 < m)).card :=
  rfl

/-- At `m = 0`, `doublingCountAt` vanishes. -/
@[simp]
theorem doublingCountAt_zero {len : ℕ} (c : AdditionChain len) : c.doublingCountAt 0 = 0 := by
  simp [doublingCountAt]

/-- At `m = 0`, `nonDoublingCountAt` vanishes. -/
@[simp]
theorem nonDoublingCountAt_zero {len : ℕ} (c : AdditionChain len) :
    c.nonDoublingCountAt 0 = 0 := by
  simp [nonDoublingCountAt]

/-- For `len ≤ m`, `doublingCountAt` equals the total number of doubling steps. -/
theorem doublingCountAt_of_le {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : len ≤ m) :
    c.doublingCountAt m = c.doublingIndices.card := by
  rw [doublingCountAt_def, Finset.filter_true_of_mem]
  intro j _
  exact j.2.trans_le hm

/-- For `len ≤ m`, `nonDoublingCountAt` equals the total number of non-doubling steps. -/
theorem nonDoublingCountAt_of_le {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : len ≤ m) :
    c.nonDoublingCountAt m = c.nonDoublingIndices.card := by
  rw [nonDoublingCountAt_def, Finset.filter_true_of_mem]
  intro j _
  exact j.2.trans_le hm

private lemma card_filter_lt_succ {len : ℕ} (S : Finset (Fin len)) {m : ℕ} (hm : m < len) :
    (S.filter (fun j ↦ j.1 < m + 1)).card =
      (S.filter (fun j ↦ j.1 < m)).card + if ⟨m, hm⟩ ∈ S then 1 else 0 := by
  have hsplit : S.filter (fun j ↦ j.1 < m + 1) =
      if ⟨m, hm⟩ ∈ S then insert ⟨m, hm⟩ (S.filter (fun j ↦ j.1 < m))
      else S.filter (fun j ↦ j.1 < m) := by
    ext j
    by_cases hmem : ⟨m, hm⟩ ∈ S
    · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hjS, hjm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
        · exact Or.inr ⟨hjS, hlt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hjS, hlt⟩)
        · exact ⟨hmem, Nat.lt_succ_self m⟩
        · exact ⟨hjS, hlt.trans (Nat.lt_succ_self m)⟩
    · simp only [hmem, ↓reduceIte, Finset.mem_filter]
      constructor
      · rintro ⟨hjS, hjm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
        · exact ⟨hjS, hlt⟩
        · exact False.elim (hmem ((Fin.ext heq.symm : (⟨m, hm⟩ : Fin len) = j) ▸ hjS))
      · rintro ⟨hjS, hlt⟩
        exact ⟨hjS, hlt.trans (Nat.lt_succ_self m)⟩
  rw [hsplit]
  by_cases hmem : ⟨m, hm⟩ ∈ S
  · have hnot : (⟨m, hm⟩ : Fin len) ∉ S.filter (fun j ↦ j.1 < m) := by simp
    simp [hmem, Finset.card_insert_of_notMem hnot]
  · simp [hmem]

/-- One-step recurrence for `PaperLib.Nat.AdditionChain.doublingCountAt`. -/
theorem doublingCountAt_succ {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len) :
    c.doublingCountAt (m + 1) =
      c.doublingCountAt m + if ⟨m, hm⟩ ∈ c.doublingIndices then 1 else 0 := by
  simpa [doublingCountAt_def] using card_filter_lt_succ c.doublingIndices hm

/-- One-step evaluation of `PaperLib.Nat.AdditionChain.doublingCountAt` at a doubling step. -/
theorem doublingCountAt_succ_of_mem {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len)
    (h : ⟨m, hm⟩ ∈ c.doublingIndices) :
    c.doublingCountAt (m + 1) = c.doublingCountAt m + 1 := by
  simp [c.doublingCountAt_succ hm, h]

/-- One-step evaluation of `PaperLib.Nat.AdditionChain.doublingCountAt` at a non-doubling step. -/
theorem doublingCountAt_succ_of_notMem {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len)
    (h : ⟨m, hm⟩ ∉ c.doublingIndices) :
    c.doublingCountAt (m + 1) = c.doublingCountAt m := by
  simp [c.doublingCountAt_succ hm, h]

/-- One-step recurrence for `PaperLib.Nat.AdditionChain.nonDoublingCountAt`. -/
theorem nonDoublingCountAt_succ {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len) :
    c.nonDoublingCountAt (m + 1) =
      c.nonDoublingCountAt m + if ⟨m, hm⟩ ∈ c.nonDoublingIndices then 1 else 0 := by
  simpa [nonDoublingCountAt_def] using card_filter_lt_succ c.nonDoublingIndices hm

/-- One-step evaluation of `PaperLib.Nat.AdditionChain.nonDoublingCountAt` at a non-doubling step.
-/
theorem nonDoublingCountAt_succ_of_mem {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len)
    (h : ⟨m, hm⟩ ∈ c.nonDoublingIndices) :
    c.nonDoublingCountAt (m + 1) = c.nonDoublingCountAt m + 1 := by
  simp [c.nonDoublingCountAt_succ hm, h]

/-- One-step evaluation of `PaperLib.Nat.AdditionChain.nonDoublingCountAt` at a doubling step. -/
theorem nonDoublingCountAt_succ_of_notMem {len : ℕ} (c : AdditionChain len) {m : ℕ} (hm : m < len)
    (h : ⟨m, hm⟩ ∉ c.nonDoublingIndices) :
    c.nonDoublingCountAt (m + 1) = c.nonDoublingCountAt m := by
  simp [c.nonDoublingCountAt_succ hm, h]

/-- The doubling and non-doubling step index sets are disjoint. -/
theorem disjoint_doubling_nonDoubling {len : ℕ} (c : AdditionChain len) :
    Disjoint c.doublingIndices c.nonDoublingIndices := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_doublingIndices_iff] at hj1
  rw [mem_nonDoublingIndices_iff] at hj2
  exact hj2 hj1

/-- The numbers of doubling and non-doubling steps sum to the chain length `len`. -/
theorem card_doublingIndices_add_nonDoublingIndices {len : ℕ} (c : AdditionChain len) :
    c.doublingIndices.card + c.nonDoublingIndices.card = len := by
  rw [doublingIndices_def, nonDoublingIndices_def,
    Finset.card_filter_add_card_filter_not (fun j : Fin len ↦ c j.succ = 2 * c j.castSucc),
    Finset.card_fin]

/-- The prefix doubling and non-doubling counts up to `m` sum to `min m len`. -/
theorem doublingCountAt_add_nonDoublingCountAt {len : ℕ} (c : AdditionChain len) (m : ℕ) :
    c.doublingCountAt m + c.nonDoublingCountAt m = min m len := by
  rw [doublingCountAt_def, nonDoublingCountAt_def, doublingIndices_def, nonDoublingIndices_def]
  have h1 : (Finset.univ.filter (fun j : Fin len ↦ c j.succ = 2 * c j.castSucc)).filter
      (fun j ↦ j.1 < m) =
      (Finset.univ.filter (fun j : Fin len ↦ j.1 < m)).filter
        (fun j ↦ c j.succ = 2 * c j.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have h2 : (Finset.univ.filter (fun j : Fin len ↦ c j.succ ≠ 2 * c j.castSucc)).filter
      (fun j ↦ j.1 < m) =
      (Finset.univ.filter (fun j : Fin len ↦ j.1 < m)).filter
        (fun j ↦ c j.succ ≠ 2 * c j.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [h1, h2, Finset.card_filter_add_card_filter_not
    (fun j : Fin len ↦ c j.succ = 2 * c j.castSucc)]
  have hbij : (Finset.univ.filter (fun j : Fin len ↦ j.1 < m)).card =
      (Finset.range (min m len)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      exact lt_min hj.2 j.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      have hkm : k < m := lt_of_lt_of_le hk (min_le_left m len)
      have hkl : k < len := lt_of_lt_of_le hk (min_le_right m len)
      exact ⟨⟨k, hkl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- For `m ≤ len`, the prefix doubling and non-doubling counts up to `m` sum to `m`. -/
theorem doublingCountAt_add_nonDoublingCountAt_of_le {len : ℕ} (c : AdditionChain len) {m : ℕ}
    (hm : m ≤ len) : c.doublingCountAt m + c.nonDoublingCountAt m = m := by
  rw [c.doublingCountAt_add_nonDoublingCountAt m, min_eq_left hm]

/-- When `1 ≤ len`, step `0` is always a doubling step (`c 1 = 2 * c 0`). -/
theorem zero_mem_doublingIndices {len : ℕ} (c : AdditionChain len) (hlen : 1 ≤ len) :
    (⟨0, hlen⟩ : Fin len) ∈ c.doublingIndices := by
  rw [mem_doublingIndices_iff]
  have h1 : c (⟨0, hlen⟩ : Fin len).succ = c ⟨1, by omega⟩ := rfl
  have h0 : c (⟨0, hlen⟩ : Fin len).castSucc = c 0 := rfl
  rw [h1, h0, c.isAdditionChain.one_eq_two hlen, c.zero_eq]

/-- Every non-doubling step `j ∉ c.doublingIndices` has index `1 ≤ j.1`. -/
theorem one_le_of_notMem_doublingIndices {len : ℕ} {c : AdditionChain len} {j : Fin len}
    (hj : j ∉ c.doublingIndices) : 1 ≤ j.1 := by
  by_contra hlt
  have hj0 : j.1 = 0 := by omega
  have hlen : 1 ≤ len := by omega
  have heq : j = ⟨0, hlen⟩ := Fin.ext hj0
  exact hj (heq ▸ c.zero_mem_doublingIndices hlen)

/-- At every non-doubling step `j ∉ c.doublingIndices`,
`c j.succ ≤ c j.castSucc + c ⟨j.1 - 1, _⟩`. -/
theorem step_le_pred_add_pred_pred {len : ℕ} (c : AdditionChain len) {j : Fin len}
    (hj : j ∉ c.doublingIndices) :
    c j.succ ≤ c j.castSucc + c ⟨j.1 - 1, by omega⟩ := by
  have hj1 : 1 ≤ j.1 := one_le_of_notMem_doublingIndices hj
  obtain ⟨s, t, hst⟩ := c.isAdditionChain.step_exists j
  have hne : c j.succ ≠ 2 * c j.castSucc := by rwa [mem_doublingIndices_iff] at hj
  have hs_le : c ⟨s.1, by omega⟩ ≤ c j.castSucc :=
    c.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp s.2))
  have ht_le : c ⟨t.1, by omega⟩ ≤ c j.castSucc :=
    c.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp t.2))
  have hnot_both : ¬ (s.1 = j.1 ∧ t.1 = j.1) := by
    rintro ⟨hsj, htj⟩
    have hs_eq : (⟨s.1, by omega⟩ : Fin (len + 1)) = j.castSucc := Fin.ext hsj
    have ht_eq : (⟨t.1, by omega⟩ : Fin (len + 1)) = j.castSucc := Fin.ext htj
    rw [hs_eq, ht_eq] at hst
    omega
  by_cases hsj : s.1 < j.1
  · have hs_pred : c ⟨s.1, by omega⟩ ≤ c ⟨j.1 - 1, by omega⟩ :=
      c.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    omega
  · have htj : t.1 < j.1 := by omega
    have ht_pred : c ⟨t.1, by omega⟩ ≤ c ⟨j.1 - 1, by omega⟩ :=
      c.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    omega

/-! ### 3. Schönhage's Golden-Ratio Bound -/

/-- **Schönhage's golden-ratio inequality**: for every addition chain `c` of length `len` and every
index `i : Fin (len + 1)`,
`(c i : ℝ) ≤ 2 ^ (c.doublingCountAt i.1) * Real.goldenRatio ^ (c.nonDoublingCountAt i.1)`. -/
theorem le_two_pow_mul_goldenRatio_pow {len : ℕ} (c : AdditionChain len) (i : Fin (len + 1)) :
    (c i : ℝ) ≤
      (2 : ℝ) ^ (c.doublingCountAt i.1) * Real.goldenRatio ^ (c.nonDoublingCountAt i.1) := by
  have hmain : ∀ m : ℕ, ∀ hm : m < len + 1,
      (c ⟨m, hm⟩ : ℝ) ≤
        (2 : ℝ) ^ (c.doublingCountAt m) * Real.goldenRatio ^ (c.nonDoublingCountAt m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        change (c 0 : ℝ) ≤
          (2 : ℝ) ^ (c.doublingCountAt 0) * Real.goldenRatio ^ (c.nonDoublingCountAt 0)
        rw [c.zero_eq, c.doublingCountAt_zero, c.nonDoublingCountAt_zero]
        norm_num
      | succ k =>
        have hk_lt : k < len := by omega
        let j : Fin len := ⟨k, hk_lt⟩
        have ih_k := ih k (Nat.lt_succ_self k) (by omega)
        have hcast : c j.castSucc = c ⟨k, by omega⟩ := rfl
        have hsucc : c j.succ = c ⟨k + 1, hm⟩ := rfl
        by_cases hj : j ∈ c.doublingIndices
        · have hA : c.doublingCountAt (k + 1) = c.doublingCountAt k + 1 :=
            c.doublingCountAt_succ_of_mem hk_lt hj
          have hN : c.nonDoublingCountAt (k + 1) = c.nonDoublingCountAt k :=
            c.nonDoublingCountAt_succ_of_notMem hk_lt
              (Finset.disjoint_left.mp c.disjoint_doubling_nonDoubling hj)
          have hstep : c j.succ = 2 * c j.castSucc := mem_doublingIndices_iff.mp hj
          rw [← hsucc, hstep, hcast, hA, hN]
          push_cast
          calc
            (2 : ℝ) * (c ⟨k, by omega⟩ : ℝ)
              ≤ 2 * ((2 : ℝ) ^ (c.doublingCountAt k) *
                  Real.goldenRatio ^ (c.nonDoublingCountAt k)) := by linarith
            _ = (2 : ℝ) ^ (c.doublingCountAt k + 1) *
                  Real.goldenRatio ^ (c.nonDoublingCountAt k) := by
                rw [pow_add, pow_one]
                ring
        · have hjN : j ∈ c.nonDoublingIndices :=
            (mem_nonDoublingIndices_iff_notMem_doublingIndices).mpr hj
          have hA : c.doublingCountAt (k + 1) = c.doublingCountAt k :=
            c.doublingCountAt_succ_of_notMem hk_lt hj
          have hN : c.nonDoublingCountAt (k + 1) = c.nonDoublingCountAt k + 1 :=
            c.nonDoublingCountAt_succ_of_mem hk_lt hjN
          have hk1 : 1 ≤ k := one_le_of_notMem_doublingIndices hj
          have hstep_nat : c j.succ ≤ c j.castSucc + c ⟨k - 1, by omega⟩ :=
            c.step_le_pred_add_pred_pred hj
          have hstep : (c ⟨k + 1, hm⟩ : ℝ) ≤
              (c ⟨k, by omega⟩ : ℝ) + (c ⟨k - 1, by omega⟩ : ℝ) := by
            rw [← hsucc, ← hcast]
            exact_mod_cast hstep_nat
          let j' : Fin len := ⟨k - 1, by omega⟩
          have hj'_succ : c j'.succ = c ⟨k, by omega⟩ := by
            congr 1
            exact Fin.ext (by simp [j']; omega)
          have hj'_cast : c j'.castSucc = c ⟨k - 1, by omega⟩ := rfl
          by_cases hj' : j' ∈ c.doublingIndices
          · have hdouble : c ⟨k, by omega⟩ = 2 * c ⟨k - 1, by omega⟩ := by
              rw [← hj'_succ, ← hj'_cast]
              exact mem_doublingIndices_iff.mp hj'
            have hhalf : (c ⟨k - 1, by omega⟩ : ℝ) = (c ⟨k, by omega⟩ : ℝ) / 2 := by
              have hdouble_r : (c ⟨k, by omega⟩ : ℝ) = 2 * (c ⟨k - 1, by omega⟩ : ℝ) := by
                exact_mod_cast hdouble
              linarith
            have hphi32 : (3 / 2 : ℝ) ≤ Real.goldenRatio := by
              have hsq : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
              rw [Real.goldenRatio]
              linarith
            rw [hA, hN]
            calc
              (c ⟨k + 1, hm⟩ : ℝ) ≤ (c ⟨k, by omega⟩ : ℝ) + (c ⟨k - 1, by omega⟩ : ℝ) := hstep
              _ = (3 / 2 : ℝ) * (c ⟨k, by omega⟩ : ℝ) := by rw [hhalf]; ring
              _ ≤ Real.goldenRatio * (c ⟨k, by omega⟩ : ℝ) := by gcongr
              _ ≤ Real.goldenRatio * ((2 : ℝ) ^ (c.doublingCountAt k) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt k)) := by
                  exact mul_le_mul_of_nonneg_left ih_k Real.goldenRatio_pos.le
              _ = (2 : ℝ) ^ (c.doublingCountAt k) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt k + 1) := by
                  rw [pow_add, pow_one]
                  ring
          · have hk_eq : k = (k - 1) + 1 := by omega
            have hA' : c.doublingCountAt k = c.doublingCountAt (k - 1) := by
              conv_lhs => rw [hk_eq]
              exact c.doublingCountAt_succ_of_notMem (by omega) hj'
            have hj'N : j' ∈ c.nonDoublingIndices :=
              (mem_nonDoublingIndices_iff_notMem_doublingIndices).mpr hj'
            have hN' : c.nonDoublingCountAt k = c.nonDoublingCountAt (k - 1) + 1 := by
              conv_lhs => rw [hk_eq]
              exact c.nonDoublingCountAt_succ_of_mem (by omega) hj'N
            have ih_km1 := ih (k - 1) (by omega) (by omega)
            rw [hA', hN'] at ih_k
            rw [hA, hN, hA', hN']
            calc
              (c ⟨k + 1, hm⟩ : ℝ) ≤ (c ⟨k, by omega⟩ : ℝ) + (c ⟨k - 1, by omega⟩ : ℝ) := hstep
              _ ≤ (2 : ℝ) ^ (c.doublingCountAt (k - 1)) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt (k - 1) + 1) +
                  (2 : ℝ) ^ (c.doublingCountAt (k - 1)) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt (k - 1)) := by linarith [ih_k, ih_km1]
              _ = (2 : ℝ) ^ (c.doublingCountAt (k - 1)) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt (k - 1)) * (Real.goldenRatio + 1) := by
                  rw [pow_add, pow_one]
                  ring
              _ = (2 : ℝ) ^ (c.doublingCountAt (k - 1)) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt (k - 1)) * Real.goldenRatio ^ 2 := by
                  rw [Real.goldenRatio_sq]
              _ = (2 : ℝ) ^ (c.doublingCountAt (k - 1)) *
                    Real.goldenRatio ^ (c.nonDoublingCountAt (k - 1) + 1 + 1) := by
                  rw [pow_add]
                  ring
  exact hmain i.1 i.2

/-- Target form of **Schönhage's golden-ratio inequality**:
`(c.target : ℝ) ≤ 2 ^ c.doublingIndices.card * Real.goldenRatio ^ c.nonDoublingIndices.card`. -/
theorem target_le_two_pow_mul_goldenRatio_pow {len : ℕ} (c : AdditionChain len) :
    (c.target : ℝ) ≤
      (2 : ℝ) ^ c.doublingIndices.card * Real.goldenRatio ^ c.nonDoublingIndices.card := by
  have h := c.le_two_pow_mul_goldenRatio_pow (Fin.last len)
  rw [Fin.val_last, c.doublingCountAt_of_le (le_refl len),
    c.nonDoublingCountAt_of_le (le_refl len), ← c.target_def] at h
  exact h

/-- Upper bound on non-doubling steps: for any addition chain `c` of length `m + r` with
`2 ^ m ≤ c.target`, `(c.nonDoublingIndices.card : ℝ) ≤ r / (1 - Real.logb 2 Real.goldenRatio)`. -/
theorem card_nonDoublingIndices_le {m r : ℕ} (c : AdditionChain (m + r)) (hm : 2 ^ m ≤ c.target) :
    (c.nonDoublingIndices.card : ℝ) ≤ (r : ℝ) / (1 - Real.logb 2 Real.goldenRatio) := by
  set A := c.doublingIndices.card
  set B := c.nonDoublingIndices.card
  have hsum : A + B = m + r := c.card_doublingIndices_add_nonDoublingIndices
  have htarget : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ A * Real.goldenRatio ^ B := by
    have hm_r : (2 : ℝ) ^ m ≤ (c.target : ℝ) := by exact_mod_cast hm
    exact hm_r.trans c.target_le_two_pow_mul_goldenRatio_pow
  have hlog : Real.logb 2 ((2 : ℝ) ^ m) ≤ Real.logb 2 ((2 : ℝ) ^ A * Real.goldenRatio ^ B) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos (by norm_num) m) htarget
  have h2A_ne : ((2 : ℝ) ^ A) ≠ 0 := pow_ne_zero A (by norm_num)
  have hphiB_ne : (Real.goldenRatio ^ B) ≠ 0 := pow_ne_zero B Real.goldenRatio_ne_zero
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul h2A_ne hphiB_ne, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_pow] at hlog
  have hsum_r : (A : ℝ) + (B : ℝ) = (m : ℝ) + (r : ℝ) := by exact_mod_cast hsum
  have hmul : (B : ℝ) * (1 - Real.logb 2 Real.goldenRatio) ≤ (r : ℝ) := by
    rw [mul_sub, mul_one]
    linarith
  have hlog_lt : Real.logb 2 Real.goldenRatio < 1 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) Real.goldenRatio_pos Real.goldenRatio_lt_two
  have hden_pos : 0 < 1 - Real.logb 2 Real.goldenRatio := sub_pos.mpr hlog_lt
  exact (le_div_iff₀ hden_pos).mpr hmul

end AdditionChain

end PaperLib.Nat
