module

public import PaperLib.Combinatorics.Words.Antipower.DefantBounds
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Asymptotic Limits and Linearity for Thue–Morse Antipower Functions

This module establishes the asymptotic behavior of the minimal non-antipower order
`PaperLib.List.minNonAntipowerOrder thueMorse n` and the extremal odd antipower functions
`PaperLib.ThueMorse.thueMorseMinOddAntipower` ($\gamma(k)$) and
`PaperLib.ThueMorse.thueMorseMaxOddNonAntipower` ($\Gamma(k)$) of the canonical Thue–Morse sequence
`TauCeti.thueMorse : ℕ → Bool`:

1. **Boundedness and coboundedness of ratios**: `Filter.IsBoundedUnder` and
   `Filter.IsCoboundedUnder` (for both `· ≤ ·` and `· ≥ ·`) of
   `(thueMorseMinOddAntipower k : ℝ) / k` and `(thueMorseMaxOddNonAntipower k : ℝ) / k` along
   `Filter.atTop`.
2. **Exact extremal limits for `thueMorseMaxOddNonAntipower`**:
   $\liminf_{k \to \infty} \Gamma(k) / k = 3 / 2$ and $\limsup_{k \to \infty} \Gamma(k) / k = 3$.
3. **Dyadic lower bound at `2 ^ i + 3` and Defant bounds on `thueMorseMinOddAntipower`**:
   $2^i < \mathfrak{K}(2^i + 3)$ for $i \ge 3$, together with
   $1 / 2 \le \liminf_{k \to \infty} \gamma(k) / k \le 9 / 10$ and
   $1 \le \limsup_{k \to \infty} \gamma(k) / k \le 3 / 2$.
4. **Asymptotic linearity (`Asymptotics.IsTheta`)**:
   $\gamma(k) = \Theta(k)$, $\Gamma(k) = \Theta(k)$, and $\mathfrak{K}(2 m + 1) = \Theta(2 m + 1)$
   along `Filter.atTop`.

## Main declarations

- `PaperLib.ThueMorse.isBoundedUnder_thueMorseMinOddAntipower_div_le`,
  `PaperLib.ThueMorse.isCoboundedUnder_thueMorseMinOddAntipower_div_le`,
  `PaperLib.ThueMorse.isBoundedUnder_thueMorseMinOddAntipower_div_ge`,
  `PaperLib.ThueMorse.isCoboundedUnder_thueMorseMinOddAntipower_div_ge`,
  `PaperLib.ThueMorse.isBoundedUnder_thueMorseMaxOddNonAntipower_div_le`,
  `PaperLib.ThueMorse.isCoboundedUnder_thueMorseMaxOddNonAntipower_div_le`,
  `PaperLib.ThueMorse.isBoundedUnder_thueMorseMaxOddNonAntipower_div_ge`,
  `PaperLib.ThueMorse.isCoboundedUnder_thueMorseMaxOddNonAntipower_div_ge`:
  filter boundedness and coboundedness of the normalized extremal ratios in `ℝ`.
- `PaperLib.ThueMorse.liminf_thueMorseMaxOddNonAntipower_div`,
  `PaperLib.ThueMorse.limsup_thueMorseMaxOddNonAntipower_div`:
  exact limit inferior $3 / 2$ and limit superior $3$ of $\Gamma(k) / k$.
- `PaperLib.ThueMorse.two_pow_lt_minNonAntipowerOrder_thueMorse_two_pow_add_three`,
  `PaperLib.ThueMorse.half_le_liminf_thueMorseMinOddAntipower_div`,
  `PaperLib.ThueMorse.liminf_thueMorseMinOddAntipower_div_le`,
  `PaperLib.ThueMorse.one_le_limsup_thueMorseMinOddAntipower_div`,
  `PaperLib.ThueMorse.limsup_thueMorseMinOddAntipower_div_le`:
  dyadic lower bound at `2 ^ i + 3` and Defant's asymptotic bounds on $\gamma(k) / k$.
- `PaperLib.ThueMorse.isTheta_thueMorseMinOddAntipower`,
  `PaperLib.ThueMorse.isTheta_thueMorseMaxOddNonAntipower`,
  `PaperLib.ThueMorse.isTheta_minNonAntipowerOrder_thueMorse_odd`:
  asymptotic linearity of $\gamma(k)$, $\Gamma(k)$, and $\mathfrak{K}(2 m + 1)$.

## References

- Colin Defant, *Anti-power prefixes of the Thue–Morse word*, Electronic Journal of Combinatorics
  24(1) (2017), #P1.32.
-/

public section

namespace PaperLib.ThueMorse

open TauCeti Asymptotics

/-! ### Private filter and arithmetic helpers -/

section Helpers

private lemma thueMorse_eval {n : ℕ} {b : Bool}
    (h : decide ((Nat.digits 2 n).sum % 2 = 1) = b) : thueMorse n = b := by
  rw [thueMorse_def]; exact h

private lemma le_liminf_of_forall_pos_eventually {u : ℕ → ℝ} {L : ℝ}
    (hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, L - ε ≤ u k) :
    L ≤ Filter.liminf u Filter.atTop := by
  by_contra hlt
  have hpos : 0 < (L - Filter.liminf u Filter.atTop) / 2 := by linarith
  have hle := Filter.le_liminf_of_le hcob (h _ hpos)
  linarith

private lemma limsup_le_of_forall_pos_eventually {u : ℕ → ℝ} {U : ℝ}
    (hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, u k ≤ U + ε) :
    Filter.limsup u Filter.atTop ≤ U := by
  by_contra hgt
  have hpos : 0 < (Filter.limsup u Filter.atTop - U) / 2 := by linarith
  have hle := Filter.limsup_le_of_le hcob (h _ hpos)
  linarith

private lemma liminf_le_of_forall_pos_frequently {u : ℕ → ℝ} {U : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, u k ≤ U + ε) :
    Filter.liminf u Filter.atTop ≤ U := by
  by_contra hgt
  have hpos : 0 < (Filter.liminf u Filter.atTop - U) / 2 := by linarith
  have hfreq : ∃ᶠ k in Filter.atTop, u k ≤ U + (Filter.liminf u Filter.atTop - U) / 2 :=
    Filter.frequently_atTop.mpr (h _ hpos)
  have hle := Filter.liminf_le_of_frequently_le hfreq hbdd
  linarith

private lemma le_limsup_of_forall_pos_frequently {u : ℕ → ℝ} {L : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, L - ε ≤ u k) :
    L ≤ Filter.limsup u Filter.atTop := by
  by_contra hlt
  have hpos : 0 < (L - Filter.limsup u Filter.atTop) / 2 := by linarith
  have hfreq : ∃ᶠ k in Filter.atTop, L - (L - Filter.limsup u Filter.atTop) / 2 ≤ u k :=
    Filter.frequently_atTop.mpr (h _ hpos)
  have hle := Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

private lemma exists_le_mul_two_pow {C ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, C ≤ ε * (2 : ℝ) ^ m := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨M, fun m hm ↦ ?_⟩
  have h1 : C / ε < (2 : ℝ) ^ m := by
    have hm_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hlt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr Nat.lt_two_pow_self
    push_cast at hlt
    linarith
  have h2 := (div_le_iff₀ hε).mp h1.le
  linarith

private lemma thueMorseMaxOddNonAntipower_div_le_three (k : ℕ) :
    (thueMorseMaxOddNonAntipower k : ℝ) / k ≤ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [div_le_iff₀ hkR]
    have hlt : ((thueMorseMaxOddNonAntipower k : ℕ) : ℝ) < ((3 * k : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (thueMorseMaxOddNonAntipower_lt_three_mul hk)
    push_cast at hlt
    exact hlt.le

private lemma thueMorseMinOddAntipower_div_le_four (k : ℕ) :
    (thueMorseMinOddAntipower k : ℝ) / k ≤ 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [div_le_iff₀ hkR]
    have h1 := thueMorseMinOddAntipower_le_thueMorseMaxOddNonAntipower_add_two k
    have h2 := thueMorseMaxOddNonAntipower_lt_three_mul hk
    have hle : thueMorseMinOddAntipower k ≤ 4 * k := by omega
    have hcast : ((thueMorseMinOddAntipower k : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hcast
    exact hcast

private lemma exists_dyadic_bracket {g : ℕ → ℕ} {M₀ M k : ℕ} (hM₀ : 1 ≤ M₀)
    (hg_lo : ∀ m, 2 ^ m ≤ g m) (hg_hi : ∀ m ≥ M₀, g (m - 1) ≤ 2 ^ m)
    (hM : M₀ ≤ M) (hk : 2 ^ M ≤ k) :
    ∃ m ≥ M - 1, g m ≤ k ∧ k < g (m + 1) := by
  have hk_ne : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hk)
  set j := Nat.log 2 k
  have hj_ge : M ≤ j := (Nat.le_log_iff_pow_le one_lt_two hk_ne).mpr hk
  have hj_lo : 2 ^ j ≤ k := Nat.pow_log_le_self 2 hk_ne
  have hj_hi : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  by_cases hgj : g j ≤ k
  · exact ⟨j, by omega, hgj, lt_of_lt_of_le hj_hi (hg_lo (j + 1))⟩
  · refine ⟨j - 1, by omega, le_trans (hg_hi j (by omega)) hj_lo, ?_⟩
    rw [show j - 1 + 1 = j by omega]
    omega

end Helpers

/-! ### Boundedness and coboundedness of normalized extremal ratios -/

section Boundedness

/-- The ratio `(thueMorseMinOddAntipower k : ℝ) / k` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_thueMorseMinOddAntipower_div_le :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) :=
  ⟨4, Filter.eventually_map.mpr (Filter.Eventually.of_forall thueMorseMinOddAntipower_div_le_four)⟩

/-- The ratio `(thueMorseMinOddAntipower k : ℝ) / k` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_thueMorseMinOddAntipower_div_ge :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ by positivity)⟩

/-- The ratio `(thueMorseMinOddAntipower k : ℝ) / k` is cobounded for `· ≤ ·` along
`Filter.atTop`. -/
theorem isCoboundedUnder_thueMorseMinOddAntipower_div_le :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) :=
  isBoundedUnder_thueMorseMinOddAntipower_div_ge.isCoboundedUnder_le

/-- The ratio `(thueMorseMinOddAntipower k : ℝ) / k` is cobounded for `· ≥ ·` along
`Filter.atTop`. -/
theorem isCoboundedUnder_thueMorseMinOddAntipower_div_ge :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) :=
  isBoundedUnder_thueMorseMinOddAntipower_div_le.isCoboundedUnder_ge

/-- The ratio `(thueMorseMaxOddNonAntipower k : ℝ) / k` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_thueMorseMaxOddNonAntipower_div_le :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) :=
  ⟨3, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall thueMorseMaxOddNonAntipower_div_le_three)⟩

/-- The ratio `(thueMorseMaxOddNonAntipower k : ℝ) / k` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_thueMorseMaxOddNonAntipower_div_ge :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ by positivity)⟩

/-- The ratio `(thueMorseMaxOddNonAntipower k : ℝ) / k` is cobounded for `· ≤ ·` along
`Filter.atTop`. -/
theorem isCoboundedUnder_thueMorseMaxOddNonAntipower_div_le :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) :=
  isBoundedUnder_thueMorseMaxOddNonAntipower_div_ge.isCoboundedUnder_le

/-- The ratio `(thueMorseMaxOddNonAntipower k : ℝ) / k` is cobounded for `· ≥ ·` along
`Filter.atTop`. -/
theorem isCoboundedUnder_thueMorseMaxOddNonAntipower_div_ge :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) :=
  isBoundedUnder_thueMorseMaxOddNonAntipower_div_le.isCoboundedUnder_ge

end Boundedness

/-! ### Exact limit inferior and limit superior of `Γ(k) / k` -/

section MaxOddNonAntipowerLimits

/-- Exact limit inferior of `thueMorseMaxOddNonAntipower k / k`:
$\liminf_{k \to \infty} \Gamma(k) / k = 3 / 2$. -/
theorem liminf_thueMorseMaxOddNonAntipower_div :
    Filter.liminf (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) Filter.atTop = 3 / 2 := by
  apply le_antisymm
  · refine Filter.liminf_le_of_frequently_le
      (Filter.frequently_atTop.mpr fun N ↦ ?_) isBoundedUnder_thueMorseMaxOddNonAntipower_div_ge
    refine ⟨2 ^ (N + 1), le_trans (by omega : N ≤ N + 1) Nat.lt_two_pow_self.le, ?_⟩
    have hle := thueMorseMaxOddNonAntipower_le_three_mul_two_pow_sub_one
      (i := N + 1) (k := 2 ^ (N + 1)) le_rfl
    have hnat : thueMorseMaxOddNonAntipower (2 ^ (N + 1)) ≤ 3 * 2 ^ N := by
      have : N + 1 - 1 = N := by omega
      rw [this] at hle; omega
    have hcast : (thueMorseMaxOddNonAntipower (2 ^ (N + 1)) : ℝ) ≤ 3 * (2 : ℝ) ^ N := by
      exact_mod_cast hnat
    have hpow : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ N := by push_cast [pow_succ']; rfl
    have hpos : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos, hpow]
    linarith
  · refine le_liminf_of_forall_pos_eventually isCoboundedUnder_thueMorseMaxOddNonAntipower_div_ge
      fun ε hε ↦ ?_
    obtain ⟨M₁, hM₁⟩ := exists_le_mul_two_pow (C := 14) (ε := ε) hε
    set M := max 7 (2 * M₁ + 1)
    set g : ℕ → ℕ := fun m ↦ 2 ^ m + 2 ^ (m / 2 + 2) + 5
    have hg_hi : ∀ m ≥ 7, g (m - 1) ≤ 2 ^ m := fun m hm ↦ by
      have h1 : 2 ^ ((m - 1) / 2 + 2) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 5 ≤ 2 ^ (m - 2) := by
        have : 2 ^ 5 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpow1 : 2 ^ m = 4 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
        ring
      have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      dsimp only [g]; omega
    refine Filter.eventually_atTop.mpr ⟨2 ^ M, fun k hk ↦ ?_⟩
    obtain ⟨m, hm_ge, hgm_le, hk_lt⟩ := exists_dyadic_bracket (g := g) (by decide : 1 ≤ 7)
      (fun _ ↦ le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hg_hi (le_max_left _ _) hk
    have hm6 : 6 ≤ m := by omega
    have hΓ := three_mul_two_pow_sub_add_one_le_thueMorseMaxOddNonAntipower hm6 hgm_le
    have hsub_le : 2 ^ (m / 2) ≤ 3 * 2 ^ m := by
      have : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hΓR : 3 * (2 : ℝ) ^ m - (2 : ℝ) ^ (m / 2) + 1 ≤ (thueMorseMaxOddNonAntipower k : ℝ) := by
      have hcast : ((3 * 2 ^ m - 2 ^ (m / 2) + 1 : ℕ) : ℝ) ≤
          (thueMorseMaxOddNonAntipower k : ℝ) := Nat.cast_le.mpr hΓ
      rw [Nat.cast_add, Nat.cast_sub hsub_le] at hcast
      push_cast at hcast
      exact hcast
    have hkR : (k : ℝ) ≤ 2 * (2 : ℝ) ^ m + 4 * (2 : ℝ) ^ ((m + 1) / 2) + 5 := by
      have hcast : (k : ℝ) ≤ ((g (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hk_lt.le
      dsimp only [g] at hcast
      push_cast at hcast
      rw [pow_succ', pow_add] at hcast
      linarith
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hk)
    rw [le_div_iff₀ hk_pos]
    by_cases hsign : 0 ≤ 3 / 2 - ε
    · have hpow_a : (2 : ℝ) ^ (m / 2) ≤ (2 : ℝ) ^ ((m + 1) / 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m / 2 ≤ (m + 1) / 2)
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m + 1) / 2) := by
        exact_mod_cast Nat.one_le_two_pow (n := (m + 1) / 2)
      have h14 : 14 ≤ ε * (2 : ℝ) ^ (m / 2) := hM₁ (m / 2) (by omega)
      have hprod : (2 : ℝ) ^ ((m + 1) / 2) * (2 : ℝ) ^ (m / 2) ≤ 2 * (2 : ℝ) ^ m := by
        have : 2 ^ ((m + 1) / 2) * 2 ^ (m / 2) ≤ 2 ^ (m + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hcast : ((2 ^ ((m + 1) / 2) * 2 ^ (m / 2) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr this
        push_cast at hcast
        rwa [pow_succ'] at hcast
      have h14' : 14 * (2 : ℝ) ^ ((m + 1) / 2) ≤ 2 * ε * (2 : ℝ) ^ m := by
        have hstep :=
          mul_le_mul_of_nonneg_right h14 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((m + 1) / 2))
        have hstep2 : ε * (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ ((m + 1) / 2) ≤
            ε * (2 * (2 : ℝ) ^ m) := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ (m / 2))]
          exact mul_le_mul_of_nonneg_left hprod hε.le
        linarith
      have hLHS : (3 / 2 - ε) * (k : ℝ) ≤
          (3 / 2 - ε) * (2 * (2 : ℝ) ^ m + 4 * (2 : ℝ) ^ ((m + 1) / 2) + 5) :=
        mul_le_mul_of_nonneg_left hkR hsign
      nlinarith
    · have : (3 / 2 - ε) * (k : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hk_pos.le
      linarith [show (0 : ℝ) ≤ (thueMorseMaxOddNonAntipower k : ℝ) by positivity]

/-- Exact limit superior of `thueMorseMaxOddNonAntipower k / k`:
$\limsup_{k \to \infty} \Gamma(k) / k = 3$. -/
theorem limsup_thueMorseMaxOddNonAntipower_div :
    Filter.limsup (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ) / k) Filter.atTop = 3 := by
  apply le_antisymm
  · exact Filter.limsup_le_of_le isCoboundedUnder_thueMorseMaxOddNonAntipower_div_le
      (Filter.Eventually.of_forall thueMorseMaxOddNonAntipower_div_le_three)
  · refine le_limsup_of_forall_pos_frequently isBoundedUnder_thueMorseMaxOddNonAntipower_div_le
      fun ε hε N ↦ ?_
    obtain ⟨M, hM⟩ := exists_le_mul_two_pow (C := 27) (ε := ε) hε
    set m := max (max 6 N) (2 * M)
    set k := 2 ^ m + 2 ^ (m / 2 + 2) + 5
    refine ⟨k, ?_, ?_⟩
    · exact le_trans (le_trans (le_trans (le_max_right 6 N) (le_max_left _ _))
        Nat.lt_two_pow_self.le) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · have hm6 : 6 ≤ m := le_trans (le_max_left 6 N) (le_max_left _ _)
      have hΓ := three_mul_two_pow_sub_add_one_le_thueMorseMaxOddNonAntipower hm6 (le_refl k)
      have hsub_le : 2 ^ (m / 2) ≤ 3 * 2 ^ m := by
        have : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hΓR : 3 * (2 : ℝ) ^ m - (2 : ℝ) ^ (m / 2) + 1 ≤
          (thueMorseMaxOddNonAntipower k : ℝ) := by
        have hcast : ((3 * 2 ^ m - 2 ^ (m / 2) + 1 : ℕ) : ℝ) ≤
            (thueMorseMaxOddNonAntipower k : ℝ) := Nat.cast_le.mpr hΓ
        rw [Nat.cast_add, Nat.cast_sub hsub_le] at hcast
        push_cast at hcast
        exact hcast
      have hkR : (k : ℝ) = (2 : ℝ) ^ m + 4 * (2 : ℝ) ^ (m / 2) + 5 := by
        dsimp only [k]
        push_cast
        rw [pow_add]
        ring
      have hk_pos : (0 : ℝ) < k := by positivity
      rw [le_div_iff₀ hk_pos, hkR]
      have h27 : 27 ≤ ε * (2 : ℝ) ^ (m - m / 2) := hM (m - m / 2) (by omega)
      have hprod : (2 : ℝ) ^ (m - m / 2) * (2 : ℝ) ^ (m / 2) = (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self m 2)]
      have h27' : 27 * (2 : ℝ) ^ (m / 2) ≤ ε * (2 : ℝ) ^ m := by
        have := mul_le_mul_of_nonneg_right h27 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m / 2))
        rwa [mul_assoc, hprod] at this
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m / 2) := by
        exact_mod_cast Nat.one_le_two_pow (n := m / 2)
      nlinarith

end MaxOddNonAntipowerLimits

/-! ### Dyadic lower bound at `2 ^ i + 3` and Defant bounds on `γ(k) / k` -/

section MinOddAntipowerBounds

/-- For every `i ≥ 3`, the minimal non-antipower order of `thueMorse` at the odd block length
`2 ^ i + 3` strictly exceeds `2 ^ i`. -/
theorem two_pow_lt_minNonAntipowerOrder_thueMorse_two_pow_add_three {i : ℕ} (hi : 3 ≤ i) :
    2 ^ i < List.minNonAntipowerOrder thueMorse (2 ^ i + 3) := by
  set n := 2 ^ i + 3
  set K := List.minNonAntipowerOrder thueMorse n
  by_contra hle
  have hK2 : 2 ≤ K := List.two_le_minNonAntipowerOrder thueMorse n
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
  have hpow_ge4 : 4 ≤ 2 ^ (i - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i - 1)
  have hn_odd : Odd n := ⟨2 ^ (i - 1) + 1, by omega⟩
  obtain ⟨c, hc_lt, hc_blk⟩ := List.exists_infBlock_eq_sub_one_minNonAntipowerOrder thueMorse n
  rw [List.infBlock_def, List.infBlock_def] at hc_blk
  have hmod : c ≡ K - 1 [MOD 2 ^ (i - 1)] :=
    modEq_two_pow_of_infSlice_thueMorse_eq hn_odd (by omega) hc_blk
  obtain ⟨d, hd_eq⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hK_eq : K - 1 = c + d * 2 ^ (i - 1) := by have := mul_comm (2 ^ (i - 1)) d; omega
  have hd_eq1 : d = 1 := by
    have hd_pos : 1 ≤ d := by
      by_contra h0; rw [show d = 0 by omega, zero_mul] at hK_eq; omega
    have hd_lt2 : d < 2 := by
      by_contra h2
      have : 2 * 2 ^ (i - 1) ≤ d * 2 ^ (i - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  rw [hd_eq1, one_mul] at hK_eq
  have hc_lt_half : c < 2 ^ (i - 1) := by omega
  rw [hK_eq] at hc_blk
  have hmatch := (infSlice_thueMorse_eq_add_two_pow_mul_iff (by positivity : 0 < n)).mp hc_blk
  set lo := c * n / 2 ^ (i - 1)
  set hi_idx := ((c + 1) * n - 1) / 2 ^ (i - 1)
  have hlo2 : lo + 2 ≤ hi_idx := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (i - 1))).mpr ?_
    have hdiv : lo * 2 ^ (i - 1) ≤ c * n := Nat.div_mul_le_self (c * n) (2 ^ (i - 1))
    rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
  have h0 : thueMorse lo = thueMorse (lo + n) := hmatch lo le_rfl (by omega)
  have h1 : thueMorse (lo + 1) = thueMorse (lo + 1 + n) := hmatch (lo + 1) (by omega) (by omega)
  have h2 : thueMorse (lo + 2) = thueMorse (lo + 2 + n) := hmatch (lo + 2) (by omega) hlo2
  have hlo_cases : lo ≤ 2 ^ i - 2 ∨ lo = 2 ^ i := by
    rcases eq_or_lt_of_le (show c ≤ 2 ^ (i - 1) - 1 by omega) with hc_top | hc_small
    · right
      have hcn : c * n = 2 ^ i * 2 ^ (i - 1) + (2 ^ (i - 1) - 3) := by
        dsimp only [n]
        have h1 : 1 ≤ 2 ^ (i - 1) := by omega
        have h3 : 3 ≤ 2 ^ (i - 1) := by omega
        rw [hc_top]
        zify [h1, h3]
        have hpowZ : (2 : ℤ) ^ i = 2 * (2 : ℤ) ^ (i - 1) := by exact_mod_cast hpow_i
        rw [hpowZ]; ring
      dsimp only [lo]
      rw [hcn, mul_comm (2 ^ i) (2 ^ (i - 1)), Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (by omega), add_zero]
    · left
      have hlt : c * n < (2 ^ i - 1) * 2 ^ (i - 1) := by
        have hstep : c * n ≤ (2 ^ (i - 1) - 2) * n := Nat.mul_le_mul_right n (by omega)
        have hexp : (2 ^ (i - 1) - 2) * n + 6 = (2 ^ i - 1) * 2 ^ (i - 1) := by
          dsimp only [n]
          zify [show 2 ≤ 2 ^ (i - 1) by omega, show 1 ≤ 2 ^ i by omega]
          have hpowZ : (2 : ℤ) ^ i = 2 * (2 : ℤ) ^ (i - 1) := by exact_mod_cast hpow_i
          rw [hpowZ]; ring
        omega
      have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (i - 1))).mpr hlt
      omega
  have ht2 : thueMorse 2 = true := thueMorse_eval (by decide)
  have ht3 : thueMorse 3 = false := thueMorse_eval (by decide)
  have ht5 : thueMorse 5 = false := thueMorse_eval (by decide)
  rcases hlo_cases with hlo_le | hlo_eq
  · by_cases hmain : lo + 4 < 2 ^ i
    · have hstep0 : thueMorse lo ≠ thueMorse (lo + 1) := by
        rcases Nat.even_or_odd lo with hev | hodd
        · exact thueMorse_ne_succ_of_even hev
        · rw [h0, h1, show lo + 1 + n = (lo + n) + 1 by omega]
          exact thueMorse_ne_succ_of_even (hodd.add_odd hn_odd)
      have hstep1 : thueMorse (lo + 1) ≠ thueMorse (lo + 2) := by
        rcases Nat.even_or_odd (lo + 1) with hev | hodd
        · exact thueMorse_ne_succ_of_even hev
        · rw [h1, h2, show lo + 2 + n = (lo + 1 + n) + 1 by omega]
          exact thueMorse_ne_succ_of_even (hodd.add_odd hn_odd)
      have hflip0 : thueMorse lo = !thueMorse (lo + 3) := by
        rw [h0, show lo + n = 2 ^ i + (lo + 3) by omega, thueMorse_two_pow_add (by omega)]
      have hflip1 : thueMorse (lo + 1) = !thueMorse (lo + 4) := by
        rw [h1, show lo + 1 + n = 2 ^ i + (lo + 4) by omega, thueMorse_two_pow_add (by omega)]
      refine not_thueMorse_alt_five lo ?_
      cases a0 : thueMorse lo <;> cases a1 : thueMorse (lo + 1) <;>
        cases a2 : thueMorse (lo + 2) <;> cases a3 : thueMorse (lo + 3) <;>
        cases a4 : thueMorse (lo + 4) <;> simp_all
    · have hp : decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;> simp [Nat.add_mod, hm]
      rcases (show lo = 2 ^ i - 4 ∨ lo = 2 ^ i - 3 ∨ lo = 2 ^ i - 2 by omega) with
        h4 | h3 | h2'
      · rw [h4, thueMorse_two_pow_sub (by decide) (by omega), show (4 : ℕ) - 1 = 3 by decide, ht3,
          Bool.xor_false, show 2 ^ i - 4 + n = 2 ^ (i + 1) - 1 by omega,
          thueMorse_two_pow_sub_one, hp] at h0
        cases decide (i % 2 = 1) <;> simp_all
      · rw [h3, thueMorse_two_pow_sub (by decide) (by omega), show (3 : ℕ) - 1 = 2 by decide, ht2,
          Bool.xor_true, show 2 ^ i - 3 + n = 2 ^ (i + 1) by omega, thueMorse_two_pow] at h0
        rw [show lo + 1 = 2 ^ i - 2 by omega, thueMorse_two_pow_sub (by decide) (by omega),
          show (2 : ℕ) - 1 = 1 by decide, thueMorse_one, Bool.xor_true,
          show 2 ^ i - 2 + n = 2 ^ (i + 1) + 1 by omega,
          thueMorse_two_pow_add (by omega), thueMorse_one] at h1
        cases decide (i % 2 = 1) <;> simp_all
      · rw [h2', thueMorse_two_pow_sub (by decide) (by omega), show (2 : ℕ) - 1 = 1 by decide,
          thueMorse_one, Bool.xor_true, show 2 ^ i - 2 + n = 2 ^ (i + 1) + 1 by omega,
          thueMorse_two_pow_add (by omega), thueMorse_one] at h0
        rw [show lo + 1 = 2 ^ i - 1 by omega, thueMorse_two_pow_sub_one,
          show 2 ^ i - 1 + n = 2 ^ (i + 1) + 2 by omega,
          thueMorse_two_pow_add (by omega), ht2] at h1
        cases decide (i % 2 = 1) <;> simp_all
  · rw [hlo_eq, thueMorse_two_pow_add (by omega), ht2,
      show 2 ^ i + 2 + n = 2 ^ (i + 1) + 5 by omega,
      thueMorse_two_pow_add (by omega), ht5] at h2
    exact Bool.false_ne_true h2

/-- Lower bound on the limit inferior of `thueMorseMinOddAntipower k / k`:
$1 / 2 \le \liminf_{k \to \infty} \gamma(k) / k$. -/
theorem half_le_liminf_thueMorseMinOddAntipower_div :
    (1 / 2 : ℝ) ≤
      Filter.liminf (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) Filter.atTop := by
  refine le_liminf_of_forall_pos_eventually isCoboundedUnder_thueMorseMinOddAntipower_div_ge
    fun ε hε ↦ ?_
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp two_pow_lt_thueMorseMinOddAntipower_eventually
  obtain ⟨M₁, hM₁⟩ := exists_le_mul_two_pow (C := 47) (ε := 4 * ε) (by positivity)
  set M := max (max 13 (I₀ + 1)) (2 * M₁ + 1)
  set g : ℕ → ℕ := fun i ↦ 2 ^ i + 2 ^ ((i + 8) / 2) + 15
  have hg_hi : ∀ i ≥ 13, g (i - 1) ≤ 2 ^ i := fun i hi ↦ by
    have h1 : 2 ^ ((i - 1 + 8) / 2) ≤ 2 ^ (i - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 15 ≤ 2 ^ (i - 2) := by
      have : 2 ^ 11 ≤ 2 ^ (i - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow1 : 2 ^ i = 4 * 2 ^ (i - 2) := by
      conv_lhs => rw [show i = (i - 2) + 2 by omega, pow_add]
      ring
    have hpow2 : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := by
      conv_lhs => rw [show i - 1 = (i - 2) + 1 by omega, pow_succ']
    dsimp only [g]; omega
  refine Filter.eventually_atTop.mpr ⟨2 ^ M, fun k hk ↦ ?_⟩
  obtain ⟨i, hi_ge, hgi_le, hk_lt⟩ := exists_dyadic_bracket (g := g) (by decide : 1 ≤ 13)
    (fun _ ↦ le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hg_hi
    (le_trans (le_max_left 13 (I₀ + 1)) (le_max_left _ _)) hk
  have hi_I0 : I₀ ≤ i := by omega
  have hγ := hI₀ i hi_I0 k hgi_le
  have hγR : (2 : ℝ) ^ i ≤ (thueMorseMinOddAntipower k : ℝ) := by
    exact_mod_cast hγ.le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hk)
  rw [le_div_iff₀ hk_pos]
  by_cases hsign : 0 ≤ 1 / 2 - ε
  · have hkR : (k : ℝ) ≤ 2 * (2 : ℝ) ^ i + 32 * (2 : ℝ) ^ (i / 2) + 15 := by
      have hcast : (k : ℝ) ≤ ((g (i + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hk_lt.le
      have hpow_le : 2 ^ ((i + 1 + 8) / 2) ≤ 32 * 2 ^ (i / 2) := by
        calc
          2 ^ ((i + 1 + 8) / 2) ≤ 2 ^ (i / 2 + 5) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 32 * 2 ^ (i / 2) := by rw [pow_add]; ring
      have hpow_leR : (2 : ℝ) ^ ((i + 1 + 8) / 2) ≤ 32 * (2 : ℝ) ^ (i / 2) := by
        exact_mod_cast hpow_le
      dsimp only [g] at hcast
      push_cast at hcast
      rw [pow_succ'] at hcast
      linarith
    have h47 : 47 ≤ 4 * ε * (2 : ℝ) ^ (i - i / 2) := hM₁ (i - i / 2) (by omega)
    have hprod : (2 : ℝ) ^ (i - i / 2) * (2 : ℝ) ^ (i / 2) = (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self i 2)]
    have h47' : 47 * (2 : ℝ) ^ (i / 2) ≤ 4 * ε * (2 : ℝ) ^ i := by
      have := mul_le_mul_of_nonneg_right h47 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i / 2))
      rwa [mul_assoc, hprod] at this
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i / 2) := by
      exact_mod_cast Nat.one_le_two_pow (n := i / 2)
    have hLHS : (1 / 2 - ε) * (k : ℝ) ≤
        (1 / 2 - ε) * (2 * (2 : ℝ) ^ i + 32 * (2 : ℝ) ^ (i / 2) + 15) :=
      mul_le_mul_of_nonneg_left hkR hsign
    nlinarith
  · have : (1 / 2 - ε) * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hk_pos.le
    linarith [show (0 : ℝ) ≤ (thueMorseMinOddAntipower k : ℝ) by positivity]

/-- Upper bound on the limit inferior of `thueMorseMinOddAntipower k / k`:
$\liminf_{k \to \infty} \gamma(k) / k \le 9 / 10$. -/
theorem liminf_thueMorseMinOddAntipower_div_le :
    Filter.liminf (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) Filter.atTop ≤ 9 / 10 := by
  refine liminf_le_of_forall_pos_frequently isBoundedUnder_thueMorseMinOddAntipower_div_ge
    fun ε hε N ↦ ?_
  obtain ⟨M, hM⟩ := exists_le_mul_two_pow (C := 2) (ε := ε) hε
  set i := max (max 2 N) (M + 1)
  set d := 3 * 2 ^ (i - 1) + 1
  set k := 5 * 2 ^ (2 * i - 1) / d
  have hi2 : 2 ≤ i := le_trans (le_max_left 2 N) (le_max_left _ _)
  have hpow_2i1 : 2 ^ (2 * i - 1) = 2 * (2 ^ (i - 1) * 2 ^ (i - 1)) := by
    rw [show 2 * i - 1 = (i - 1) + (i - 1) + 1 by omega, pow_succ', pow_add]
  have hd_pos : 0 < d := by positivity
  have hk_ge_pow : 2 ^ i ≤ k := by
    refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
    have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
    dsimp only [d]; rw [hpow_i, hpow_2i1]; nlinarith
  refine ⟨k, ?_, ?_⟩
  · have hN : N ≤ i := le_trans (le_max_right 2 N) (le_max_left _ _)
    have : i < 2 ^ i := Nat.lt_two_pow_self
    omega
  · have hγ : thueMorseMinOddAntipower k ≤ d :=
      thueMorseMinOddAntipower_le_three_mul_two_pow_add_one hi2 (Nat.mul_div_le _ _)
    have hdiv_gt : 5 * 2 ^ (2 * i - 1) < d * (k + 1) := by
      have h1 : d * k + 5 * 2 ^ (2 * i - 1) % d = 5 * 2 ^ (2 * i - 1) :=
        Nat.div_add_mod (5 * 2 ^ (2 * i - 1)) d
      have h2 := Nat.mod_lt (5 * 2 ^ (2 * i - 1)) hd_pos
      rw [mul_add, mul_one]; omega
    set t : ℝ := (2 : ℝ) ^ (i - 1)
    have ht1 : 1 ≤ t := by dsimp only [t]; exact_mod_cast Nat.one_le_two_pow (n := i - 1)
    have hdR : (d : ℝ) = 3 * t + 1 := by dsimp only [d, t]; push_cast; rfl
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hk_ge_pow)
    have hdk : 10 * t ^ 2 ≤ (3 * t + 1) * ((k : ℝ) + 1) := by
      have hcast : ((5 * 2 ^ (2 * i - 1) : ℕ) : ℝ) ≤ ((d * (k + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdiv_gt.le
      rw [hpow_2i1] at hcast
      push_cast at hcast
      rw [← hdR]; dsimp only [t] at hcast ⊢; nlinarith
    have hγR : (thueMorseMinOddAntipower k : ℝ) ≤ 3 * t + 1 := by
      rw [← hdR]; exact Nat.cast_le.mpr hγ
    have hbound : (3 * t + 1) / (k : ℝ) ≤ 9 / 10 + 2 / t := by
      have : (0 : ℝ) < 10 * t * (k : ℝ) := by positivity
      have hnum : 10 * t * (3 * t + 1) ≤ (9 * t + 20) * (k : ℝ) := by
        have : (0 : ℝ) < 3 * t + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdk (by positivity : (0 : ℝ) ≤ 9 * t + 20)]
      rw [div_le_iff₀ hk_pos]
      have h2 : (9 / 10 + 2 / t) * (k : ℝ) = (9 * t + 20) * (k : ℝ) / (10 * t) := by
        field_simp; ring
      rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < 10 * t)]
      linarith
    have h2t : 2 / t ≤ ε := (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mpr (hM (i - 1) (by omega))
    have hdiv_le : (thueMorseMinOddAntipower k : ℝ) / k ≤ (3 * t + 1) / k :=
      div_le_div_of_nonneg_right hγR hk_pos.le
    linarith

/-- Lower bound on the limit superior of `thueMorseMinOddAntipower k / k`:
$1 \le \limsup_{k \to \infty} \gamma(k) / k$. -/
theorem one_le_limsup_thueMorseMinOddAntipower_div :
    (1 : ℝ) ≤ Filter.limsup (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) Filter.atTop := by
  refine le_limsup_of_forall_pos_frequently isBoundedUnder_thueMorseMinOddAntipower_div_le
    fun ε hε N ↦ ?_
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp two_pow_lt_thueMorseMinOddAntipower_eventually
  obtain ⟨M, hM⟩ := exists_le_mul_two_pow (C := 31) (ε := ε) hε
  set i := max (max I₀ N) (2 * M)
  set k := 2 ^ i + 2 ^ ((i + 8) / 2) + 15
  refine ⟨k, ?_, ?_⟩
  · exact le_trans (le_trans (le_trans (le_max_right I₀ N) (le_max_left _ _))
      Nat.lt_two_pow_self.le) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · have hγ := hI₀ i (le_trans (le_max_left I₀ N) (le_max_left _ _)) k le_rfl
    have hγR : (2 : ℝ) ^ i ≤ (thueMorseMinOddAntipower k : ℝ) := by exact_mod_cast hγ.le
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [le_div_iff₀ hk_pos]
    have hkR : (k : ℝ) = (2 : ℝ) ^ i + 16 * (2 : ℝ) ^ (i / 2) + 15 := by
      have hexp : (i + 8) / 2 = i / 2 + 4 := by omega
      dsimp only [k]
      rw [hexp]
      push_cast
      rw [pow_add]
      ring
    have h31 : 31 ≤ ε * (2 : ℝ) ^ (i - i / 2) := hM (i - i / 2) (by omega)
    have hprod : (2 : ℝ) ^ (i - i / 2) * (2 : ℝ) ^ (i / 2) = (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self i 2)]
    have h31' : 31 * (2 : ℝ) ^ (i / 2) ≤ ε * (2 : ℝ) ^ i := by
      have := mul_le_mul_of_nonneg_right h31 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i / 2))
      rwa [mul_assoc, hprod] at this
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i / 2) := by
      exact_mod_cast Nat.one_le_two_pow (n := i / 2)
    rw [hkR]
    nlinarith

/-- Upper bound on the limit superior of `thueMorseMinOddAntipower k / k`:
$\limsup_{k \to \infty} \gamma(k) / k \le 3 / 2$. -/
theorem limsup_thueMorseMinOddAntipower_div_le :
    Filter.limsup (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ) / k) Filter.atTop ≤ 3 / 2 := by
  refine limsup_le_of_forall_pos_eventually isCoboundedUnder_thueMorseMinOddAntipower_div_le
    fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine Filter.eventually_atTop.mpr ⟨max 16 N, fun k hk ↦ ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left 16 N) hk
  have hkN : N ≤ k := le_trans (le_max_right 16 N) hk
  have hk_ne : k ≠ 0 := by omega
  set i := Nat.log 2 k
  have hi4 : 4 ≤ i := (Nat.le_log_iff_pow_le one_lt_two hk_ne).mpr hk16
  have h2i_le : 2 ^ i ≤ k := Nat.pow_log_le_self 2 hk_ne
  have hk_lt : k < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have hpow_i1 : 2 ^ (i + 1) = 4 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i + 1 = (i - 1) + 2 by omega, pow_add]
    ring
  have hpow_2i1 : 2 ^ (2 * i - 1) = 2 * (2 ^ (i - 1) * 2 ^ (i - 1)) := by
    rw [show 2 * i - 1 = (i - 1) + (i - 1) + 1 by omega, pow_succ', pow_add]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hsub : (3 * 2 ^ (i - 1) + 1) * k ≤ 5 * 2 ^ (2 * i - 1)
  · have hγ := thueMorseMinOddAntipower_le_three_mul_two_pow_add_one (by omega : 2 ≤ i) hsub
    have hγR : (thueMorseMinOddAntipower k : ℝ) ≤ 3 * (2 : ℝ) ^ (i - 1) + 1 := by
      exact_mod_cast hγ
    have h2iR : 2 * (2 : ℝ) ^ (i - 1) ≤ (k : ℝ) := by
      exact_mod_cast (hpow_i ▸ h2i_le)
    have hk_eps : 2 ≤ ε * (k : ℝ) := by
      have : (2 / ε : ℝ) < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hkN)
      linarith [(div_le_iff₀ hε).mp this.le]
    rw [div_le_iff₀ hk_pos]
    linarith
  · have hodd : Odd (2 ^ (i + 1) + 3) := ⟨2 ^ i + 1, by rw [pow_succ']; omega⟩
    have hK := two_pow_lt_minNonAntipowerOrder_thueMorse_two_pow_add_three (by omega : 3 ≤ i + 1)
    have hγ : thueMorseMinOddAntipower k ≤ 2 ^ (i + 1) + 3 :=
      thueMorseMinOddAntipower_le_of_lt_minNonAntipowerOrder hodd (lt_trans hk_lt hK)
    have ht8 : 8 ≤ 2 ^ (i - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ i - 1)
    have hgt : 10 * (2 ^ (i - 1) * 2 ^ (i - 1)) ≤ (3 * 2 ^ (i - 1) + 1) * k := by
      rw [hpow_2i1] at hsub; omega
    have hnat : 2 * (2 ^ (i + 1) + 3) ≤ 3 * k := by
      have hmul : (3 * 2 ^ (i - 1) + 1) * (2 * (2 ^ (i + 1) + 3)) ≤
          (3 * 2 ^ (i - 1) + 1) * (3 * k) := by
        rw [hpow_i1]
        have : 30 * (2 ^ (i - 1) * 2 ^ (i - 1)) ≤ (3 * 2 ^ (i - 1) + 1) * (3 * k) := by
          calc
            30 * (2 ^ (i - 1) * 2 ^ (i - 1)) = 3 * (10 * (2 ^ (i - 1) * 2 ^ (i - 1))) := by ring
            _ ≤ 3 * ((3 * 2 ^ (i - 1) + 1) * k) := Nat.mul_le_mul_left 3 hgt
            _ = (3 * 2 ^ (i - 1) + 1) * (3 * k) := by ring
        nlinarith
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hcast : 2 * (thueMorseMinOddAntipower k : ℝ) ≤ 3 * (k : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_left 2 hγ) hnat
    rw [div_le_iff₀ hk_pos]
    nlinarith

end MinOddAntipowerBounds

/-! ### Asymptotic linearity (`Asymptotics.IsTheta`) -/

section Linearity

/-- Asymptotic linearity of `thueMorseMinOddAntipower`:
`thueMorseMinOddAntipower k = Θ(k)` as `k → ∞`. -/
theorem isTheta_thueMorseMinOddAntipower :
    (fun k : ℕ ↦ (thueMorseMinOddAntipower k : ℝ)) =Θ[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp (thueMorseMinOddAntipower_div_le_four k)
  · have hev : ∀ᶠ k in Filter.atTop,
        (1 / 4 : ℝ) < (thueMorseMinOddAntipower k : ℝ) / k :=
      Filter.eventually_lt_of_lt_liminf
        (lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
          half_le_liminf_thueMorseMinOddAntipower_div)
        isBoundedUnder_thueMorseMinOddAntipower_div_ge
    refine IsBigO.of_bound 4 ?_
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with k hk hk1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hmul := (lt_div_iff₀ hk_pos).mp hk
    linarith

/-- Asymptotic linearity of `thueMorseMaxOddNonAntipower`:
`thueMorseMaxOddNonAntipower k = Θ(k)` as `k → ∞`. -/
theorem isTheta_thueMorseMaxOddNonAntipower :
    (fun k : ℕ ↦ (thueMorseMaxOddNonAntipower k : ℝ)) =Θ[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp (thueMorseMaxOddNonAntipower_div_le_three k)
  · have hev : ∀ᶠ k in Filter.atTop,
        (1 : ℝ) < (thueMorseMaxOddNonAntipower k : ℝ) / k :=
      Filter.eventually_lt_of_lt_liminf
        (by rw [liminf_thueMorseMaxOddNonAntipower_div]; norm_num)
        isBoundedUnder_thueMorseMaxOddNonAntipower_div_ge
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with k hk hk1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hmul := (lt_div_iff₀ hk_pos).mp hk
    linarith

/-- Asymptotic linearity of `List.minNonAntipowerOrder thueMorse` along odd block lengths:
`List.minNonAntipowerOrder thueMorse (2 * m + 1) = Θ(2 * m + 1)` as `m → ∞`. -/
theorem isTheta_minNonAntipowerOrder_thueMorse_odd :
    (fun m : ℕ ↦ (List.minNonAntipowerOrder thueMorse (2 * m + 1) : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound 5 (Filter.eventually_atTop.mpr ⟨2 ^ 11, fun m hm ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    set n := 2 * m + 1
    have hn_odd : Odd n := ⟨m, rfl⟩
    have hn_ge : 2 ^ 11 ≤ n := by omega
    set i := Nat.log 2 n + 1
    have hi12 : 12 ≤ i := by
      have : 11 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hn_ge
      omega
    have hpow_le : 2 ^ (i - 1) ≤ n := by
      rw [show i - 1 = Nat.log 2 n by omega]
      exact Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : 2 ^ (i - 1) < n := by
      rcases eq_or_lt_of_le hpow_le with heq | hlt
      · exfalso
        obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (i - 1) := dvd_pow_self 2 (by omega)
        exact (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩) hn_odd
      · exact hlt
    have hK := minNonAntipowerOrder_thueMorse_le_two_pow_add_of_odd hi12 hn_odd hpow_lt
      (Nat.lt_pow_succ_log_self one_lt_two n)
    have h2i : 2 ^ i ≤ 2 * n := by
      have : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      omega
    have hhalf : 2 ^ ((i + 8) / 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hnat : List.minNonAntipowerOrder thueMorse n ≤ 5 * n := by omega
    have hcast : (List.minNonAntipowerOrder thueMorse n : ℝ) ≤ ((5 * n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  · refine IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    set n := 2 * m + 1
    have hn_odd : Odd n := ⟨m, rfl⟩
    have hK := one_add_two_pow_one_add_log_le_minNonAntipowerOrder_thueMorse hn_odd (by omega)
    have hlt : n / 3 < 2 ^ (Nat.log 2 (n / 3) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n / 3)
    rw [add_comm (Nat.log 2 (n / 3)) 1] at hlt
    have hnat : n ≤ 3 * List.minNonAntipowerOrder thueMorse n := by omega
    have hcast : (n : ℝ) ≤ ((3 * List.minNonAntipowerOrder thueMorse n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast

end Linearity

end PaperLib.ThueMorse
