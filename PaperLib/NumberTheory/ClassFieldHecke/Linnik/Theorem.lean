module

public import PaperLib.NumberTheory.ClassFieldHecke.Linnik.Assembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Linnik's Theorem on the Least Prime in an Arithmetic Progression

We deduce Linnik's theorem (1944) under standard Lean axioms for both natural-number and integer
residue
classes from the large-modulus estimate `TauCeti.LFunctions.exists_linnik_large`, together with
base-case and sharpness witnesses:

- For moduli `d ≥ 2` and `a` coprime to `d`, there exists a prime `p ≡ a [MOD d]`
  (respectively `(p : ℤ) ≡ a [ZMOD (d : ℤ)]`) with `(p : ℝ) ≤ (d : ℝ) ^ L` for an absolute
  exponent `L > 1`; equivalently, the least prime in the residue class (`IsLeast`) obeys the same
  bound.
- For all moduli `d ≥ 1` and `a` coprime to `d`, there exists a prime `p` in the residue class (and
  in particular the least prime via `IsLeast`) with `(p : ℝ) ≤ C * (d : ℝ) ^ L` for absolute
  constants `C > 0` and `L > 1`.
- At `d = 1`, no prime `p` satisfies `(p : ℝ) ≤ (1 : ℝ) ^ L` (`Nat.not_exists_prime_le_rpow_one`),
  showing sharpness of `d ≥ 2` in the constant-free bound, while `d = 4, a = 1` shows sharpness
  of `L > 1` (`Nat.not_exists_prime_modEq_four_one_le_four`).

## Main declarations

- `Nat.exists_prime_modEq_le_rpow_of_two_le`, `Nat.exists_isLeast_prime_modEq_le_rpow_of_two_le`:
  pure-power Linnik bound `p ≤ d ^ L` for `2 ≤ d` (existence and least prime).
- `Nat.exists_prime_modEq_le_rpow`, `Nat.exists_isLeast_prime_modEq_le_rpow`: Linnik's theorem
  `p ≤ C * d ^ L` for all `1 ≤ d` (existence and least prime).
- `Nat.exists_prime_modEq_le_rpow_of_lt`, `Nat.exists_isLeast_prime_modEq_le_rpow_of_lt`:
  Linnik's theorem for `1 ≤ a < d` (existence and least prime).
- `Int.exists_prime_modEq_le_rpow_of_two_le`, `Int.exists_isLeast_prime_modEq_le_rpow_of_two_le`:
  integer pure-power Linnik bound `p ≤ d ^ L` for `2 ≤ d` (existence and least prime).
- `Int.exists_prime_modEq_le_rpow`, `Int.exists_isLeast_prime_modEq_le_rpow`: integer Linnik
  theorem `p ≤ C * d ^ L` for all `1 ≤ d` (existence and least prime).
- `Nat.not_exists_prime_le_rpow_one`: sharpness negation at `d = 1` for the constant-free bound.
- `Nat.exists_prime_modEq_one_le`, `Nat.exists_prime_modEq_four_three`,
  `Nat.not_exists_prime_modEq_four_one_le_four`: concrete base-case and `d = 4` witnesses.
-/

public noncomputable section

open Complex Filter MeasureTheory _root_.NumberField Real Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField Topology

private lemma exists_isLeast_le_of_exists {P : ℕ → Prop} {B : ℝ}
    (h : ∃ q : ℕ, P q ∧ (q : ℝ) ≤ B) :
    ∃ p : ℕ, IsLeast {q : ℕ | P q} p ∧ (p : ℝ) ≤ B := by
  classical
  have hex : ∃ q : ℕ, P q := ⟨h.choose, h.choose_spec.1⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun q hq ↦ Nat.find_min' hex hq⟩, ?_⟩
  exact (Nat.cast_le.mpr (Nat.find_min' hex h.choose_spec.1)).trans h.choose_spec.2

namespace Nat

/-- **Linnik's theorem for `d ≥ 2`**: there exists an absolute constant `L > 1` such that for all
integers `d ≥ 2` and `a` coprime to `d`, there is a prime `p ≡ a [MOD d]` with `p ≤ d ^ L`. -/
theorem exists_prime_modEq_le_rpow_of_two_le :
    ∃ L : ℝ, 1 < L ∧ ∀ {d a : ℕ}, 2 ≤ d → Nat.Coprime a d →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧ (p : ℝ) ≤ (d : ℝ) ^ L := by
  obtain ⟨L, d₀, hL, _, hlarge⟩ := TauCeti.LFunctions.exists_linnik_large
  classical
  let fPair : ℕ × ℕ → ℕ := fun p ↦
    if h : p.1 ≠ 0 ∧ Nat.Coprime p.2 p.1
    then (Nat.forall_exists_prime_gt_and_modEq 0 h.1 h.2).choose
    else 2
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.Ico 2 d₀) ×ˢ (Finset.range d₀)).filter fun p ↦ p.2 < p.1 ∧ Nat.Coprime p.2 p.1
  let Pmax : ℕ := pairs.sup fPair
  set L' : ℝ := max L (Real.log (max (Pmax : ℝ) 2) / Real.log 2 + 1)
  have hL'_gt1 : 1 < L' := lt_of_lt_of_le hL (le_max_left _ _)
  refine ⟨L', hL'_gt1, fun {d a} hd2 hcop ↦ ?_⟩
  by_cases hlarge_d : d₀ ≤ d
  · obtain ⟨p, hp, hmod, hle⟩ := hlarge hlarge_d hcop
    exact ⟨p, hp, hmod, hle.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ d)) (le_max_left _ _))⟩
  · push Not at hlarge_d
    have hd_ne : d ≠ 0 := by omega
    have hcop' : Nat.Coprime (a % d) d :=
      Nat.coprime_iff_gcd_eq_one.mpr ((Nat.gcd_rec d a).symm.trans hcop.symm.gcd_eq_one)
    have hmem : (d, a % d) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hd2, hlarge_d⟩,
        Finset.mem_range.mpr ((Nat.mod_lt a (by omega)).trans hlarge_d)⟩,
        Nat.mod_lt a (by omega), hcop'⟩
    set hspec := Nat.forall_exists_prime_gt_and_modEq 0 hd_ne hcop'
    obtain ⟨_, hp, hmod⟩ := hspec.choose_spec
    refine ⟨hspec.choose, hp, hmod.trans (Nat.mod_modEq a d), ?_⟩
    have hle_P : hspec.choose ≤ Pmax := by
      have hsup : fPair (d, a % d) ≤ Pmax := Finset.le_sup (f := fPair) hmem
      have hf : fPair (d, a % d) = hspec.choose := by
        dsimp only [fPair]; split_ifs with h
        · rfl
        · exact absurd ⟨hd_ne, hcop'⟩ h
      rwa [hf] at hsup
    have hle_real : (hspec.choose : ℝ) ≤ max (Pmax : ℝ) 2 :=
      (Nat.cast_le.mpr hle_P).trans (le_max_left _ _)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_le_dL' : max (Pmax : ℝ) 2 ≤ (2 : ℝ) ^ L' := by
      have hexp : Real.log (max (Pmax : ℝ) 2) / Real.log 2 ≤ L' :=
        (by linarith : Real.log (max (Pmax : ℝ) 2) / Real.log 2 ≤
          Real.log (max (Pmax : ℝ) 2) / Real.log 2 + 1).trans (le_max_right _ _)
      calc max (Pmax : ℝ) 2 = Real.exp (Real.log (max (Pmax : ℝ) 2)) :=
            (Real.exp_log (by positivity)).symm
        _ = (2 : ℝ) ^ (Real.log (max (Pmax : ℝ) 2) / Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num), mul_comm, div_mul_cancel₀ _ hlog2_pos.ne']
        _ ≤ (2 : ℝ) ^ L' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact hle_real.trans (h2_le_dL'.trans
      (Real.rpow_le_rpow (by norm_num) (Nat.ofNat_le_cast.mpr hd2) (by positivity)))

/-- **Linnik's theorem**: there exist absolute constants `L > 1` and `C > 0` such that for all
integers `d ≥ 1` and `a` coprime to `d`, there is a prime `p ≡ a [MOD d]` with `p ≤ C * d ^ L`. -/
theorem exists_prime_modEq_le_rpow :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d a : ℕ}, 1 ≤ d → Nat.Coprime a d →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧ (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, hL, 2, by norm_num, fun {d a} hd1 hcop ↦ ?_⟩
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · exact ⟨2, Nat.prime_two, Nat.modEq_one, by norm_num⟩
  · obtain ⟨p, hp, hmod, hle⟩ := hmain hd2 hcop
    exact ⟨p, hp, hmod, hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

/-- **Linnik's theorem (`1 ≤ a < d`)**: there exist absolute constants `L > 1` and `C > 0` such
that for all `1 ≤ a < d` with `Nat.Coprime a d`, there is a prime `p ≡ a [MOD d]` with
`p ≤ C * d ^ L`. -/
theorem exists_prime_modEq_le_rpow_of_lt :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d a : ℕ}, 1 ≤ a → a < d → Nat.Coprime a d →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧ (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, hL, 1, zero_lt_one, fun {d a} ha1 had hcop ↦ ?_⟩
  obtain ⟨p, hp, hmod, hle⟩ := hmain (by omega : 2 ≤ d) hcop
  exact ⟨p, hp, hmod, by simpa using hle⟩

/-- **Linnik's theorem for the least prime (`d ≥ 2`)**: there exists an absolute constant `L > 1`
such that for all integers `d ≥ 2` and `a` coprime to `d`, the least prime `p ≡ a [MOD d]`
satisfies `(p : ℝ) ≤ (d : ℝ) ^ L`. -/
theorem exists_isLeast_prime_modEq_le_rpow_of_two_le :
    ∃ L : ℝ, 1 < L ∧ ∀ {d a : ℕ}, 2 ≤ d → Nat.Coprime a d →
      ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ q ≡ a [MOD d]} p ∧ (p : ℝ) ≤ (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := exists_prime_modEq_le_rpow_of_two_le
  exact ⟨L, hL, fun hd2 hcop ↦
    exists_isLeast_le_of_exists (P := fun q ↦ q.Prime ∧ q ≡ _ [MOD _]) <| by
      obtain ⟨p, hp, hmod, hle⟩ := hmain hd2 hcop
      exact ⟨p, ⟨hp, hmod⟩, hle⟩⟩

/-- **Linnik's theorem for the least prime (`d ≥ 1`)**: there exist absolute constants `L > 1` and
`C > 0` such that for all integers `d ≥ 1` and `a` coprime to `d`, the least prime `p ≡ a [MOD d]`
satisfies `(p : ℝ) ≤ C * (d : ℝ) ^ L`. -/
theorem exists_isLeast_prime_modEq_le_rpow :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d a : ℕ}, 1 ≤ d → Nat.Coprime a d →
      ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ q ≡ a [MOD d]} p ∧ (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, C, hC, hmain⟩ := exists_prime_modEq_le_rpow
  exact ⟨L, hL, C, hC, fun hd1 hcop ↦
    exists_isLeast_le_of_exists (P := fun q ↦ q.Prime ∧ q ≡ _ [MOD _]) <| by
      obtain ⟨p, hp, hmod, hle⟩ := hmain hd1 hcop
      exact ⟨p, ⟨hp, hmod⟩, hle⟩⟩

/-- **Linnik's theorem for the least prime (`1 ≤ a < d`)**: there exist absolute constants `L > 1`
and `C > 0` such that for all `1 ≤ a < d` with `Nat.Coprime a d`, the least prime `p ≡ a [MOD d]`
satisfies `(p : ℝ) ≤ C * (d : ℝ) ^ L`. -/
theorem exists_isLeast_prime_modEq_le_rpow_of_lt :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d a : ℕ}, 1 ≤ a → a < d → Nat.Coprime a d →
      ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ q ≡ a [MOD d]} p ∧ (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, C, hC, hmain⟩ := exists_prime_modEq_le_rpow_of_lt
  exact ⟨L, hL, C, hC, fun ha1 had hcop ↦
    exists_isLeast_le_of_exists (P := fun q ↦ q.Prime ∧ q ≡ _ [MOD _]) <| by
      obtain ⟨p, hp, hmod, hle⟩ := hmain ha1 had hcop
      exact ⟨p, ⟨hp, hmod⟩, hle⟩⟩

/-- **Sharpness of `d ≥ 2` in the constant-free bound**: at `d = 1`, no prime `p` satisfies
`(p : ℝ) ≤ (1 : ℝ) ^ L`. -/
theorem not_exists_prime_le_rpow_one (L : ℝ) :
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ (1 : ℝ) ^ L := by
  rintro ⟨p, hp, hle⟩
  rw [Real.one_rpow] at hle
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  linarith

/-- **Base-case witness (`d = 1`)**: for every `a : ℕ`, `p = 2` is prime with `2 ≡ a [MOD 1]`
and `2 ≤ 2`. -/
theorem exists_prime_modEq_one_le (a : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD 1] ∧ p ≤ 2 :=
  ⟨2, Nat.prime_two, Nat.modEq_one, le_rfl⟩

/-- **Concrete witness (`d = 4, a = 3`)**: `3` is prime with `3 ≡ 3 [MOD 4]` and `3 ≤ 3`. -/
theorem exists_prime_modEq_four_three :
    ∃ p : ℕ, p.Prime ∧ p ≡ 3 [MOD 4] ∧ p ≤ 3 :=
  ⟨3, Nat.prime_three, rfl, le_rfl⟩

/-- **Sharpness witness (`d = 4, a = 1`)**: no prime `p ≤ 4` satisfies `p ≡ 1 [MOD 4]`. -/
theorem not_exists_prime_modEq_four_one_le_four :
    ¬ ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD 4] ∧ p ≤ 4 := by
  rintro ⟨p, hp, hmod, hle⟩
  have hp2 := hp.two_le
  interval_cases p <;> norm_num [Nat.ModEq] at hmod

end Nat

namespace Int

private lemma nat_coprime_toNat_emod {d : ℕ} (hd : 0 < d) {a : ℤ} (hcop : IsCoprime a (d : ℤ)) :
    Nat.Coprime (a % (d : ℤ)).toNat d := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  have hmod_nn : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a hd_pos.ne'
  have hcop' : IsCoprime (a % (d : ℤ)) (d : ℤ) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u, v + u * (a / (d : ℤ)), ?_⟩
    calc u * (a % (d : ℤ)) + (v + u * (a / (d : ℤ))) * (d : ℤ)
        = u * (a % (d : ℤ) + (d : ℤ) * (a / (d : ℤ))) + v * (d : ℤ) := by ring
      _ = u * a + v * (d : ℤ) := by rw [Int.emod_add_mul_ediv]
      _ = 1 := huv
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hmod_nn
  have hgcd : Int.gcd (a % (d : ℤ)) (d : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop'
  rw [hk, Int.gcd_natCast_natCast] at hgcd
  simpa [hk] using Nat.coprime_iff_gcd_eq_one.mpr hgcd

/-- **Linnik's theorem over `ℤ` for `d ≥ 2`**: there exists an absolute constant `L > 1` such that
for all integers `d ≥ 2` and `a : ℤ` coprime to `(d : ℤ)`, there is a prime `p : ℕ` with
`(p : ℤ) ≡ a [ZMOD (d : ℤ)]` and `(p : ℝ) ≤ (d : ℝ) ^ L`. -/
theorem exists_prime_modEq_le_rpow_of_two_le :
    ∃ L : ℝ, 1 < L ∧ ∀ {d : ℕ} {a : ℤ}, 2 ≤ d → IsCoprime a (d : ℤ) →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD (d : ℤ)] ∧ (p : ℝ) ≤ (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := Nat.exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, hL, fun {d a} hd2 hcop ↦ ?_⟩
  have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (by omega)
  have hmod_nn : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a hd_pos.ne'
  obtain ⟨p, hp, hmod, hle⟩ := hmain hd2 (nat_coprime_toNat_emod (by omega) hcop)
  refine ⟨p, hp, ?_, hle⟩
  have hz : (p : ℤ) ≡ ((a % (d : ℤ)).toNat : ℤ) [ZMOD (d : ℤ)] :=
    Int.natCast_modEq_iff.mpr hmod
  rw [Int.toNat_of_nonneg hmod_nn] at hz
  exact hz.trans (Int.mod_modEq a (d : ℤ))

/-- **Linnik's theorem over `ℤ`**: there exist absolute constants `L > 1` and `C > 0` such that
for all `d ≥ 1` and `a : ℤ` coprime to `(d : ℤ)`, there is a prime `p : ℕ` with
`(p : ℤ) ≡ a [ZMOD (d : ℤ)]` and `(p : ℝ) ≤ C * (d : ℝ) ^ L`. -/
theorem exists_prime_modEq_le_rpow :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {a : ℤ}, 1 ≤ d → IsCoprime a (d : ℤ) →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD (d : ℤ)] ∧ (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, hL, 2, by norm_num, fun {d a} hd1 hcop ↦ ?_⟩
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · exact ⟨2, Nat.prime_two, Int.modEq_one, by norm_num⟩
  · obtain ⟨p, hp, hmod, hle⟩ := hmain hd2 hcop
    exact ⟨p, hp, hmod, hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

/-- **Linnik's theorem over `ℤ` for the least prime (`d ≥ 2`)**: there exists an absolute constant
`L > 1` such that for all integers `d ≥ 2` and `a : ℤ` coprime to `(d : ℤ)`, the least prime
`p : ℕ` with `(p : ℤ) ≡ a [ZMOD (d : ℤ)]` satisfies `(p : ℝ) ≤ (d : ℝ) ^ L`. -/
theorem exists_isLeast_prime_modEq_le_rpow_of_two_le :
    ∃ L : ℝ, 1 < L ∧ ∀ {d : ℕ} {a : ℤ}, 2 ≤ d → IsCoprime a (d : ℤ) →
      ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ (q : ℤ) ≡ a [ZMOD (d : ℤ)]} p ∧
        (p : ℝ) ≤ (d : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := exists_prime_modEq_le_rpow_of_two_le
  exact ⟨L, hL, fun hd2 hcop ↦
    exists_isLeast_le_of_exists (P := fun q ↦ q.Prime ∧ (q : ℤ) ≡ _ [ZMOD _]) <| by
      obtain ⟨p, hp, hmod, hle⟩ := hmain hd2 hcop
      exact ⟨p, ⟨hp, hmod⟩, hle⟩⟩

/-- **Linnik's theorem over `ℤ` for the least prime (`d ≥ 1`)**: there exist absolute constants
`L > 1` and `C > 0` such that for all `d ≥ 1` and `a : ℤ` coprime to `(d : ℤ)`, the least prime
`p : ℕ` with `(p : ℤ) ≡ a [ZMOD (d : ℤ)]` satisfies `(p : ℝ) ≤ C * (d : ℝ) ^ L`. -/
theorem exists_isLeast_prime_modEq_le_rpow :
    ∃ L : ℝ, 1 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {a : ℤ}, 1 ≤ d → IsCoprime a (d : ℤ) →
      ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ (q : ℤ) ≡ a [ZMOD (d : ℤ)]} p ∧
        (p : ℝ) ≤ C * (d : ℝ) ^ L := by
  obtain ⟨L, hL, C, hC, hmain⟩ := exists_prime_modEq_le_rpow
  exact ⟨L, hL, C, hC, fun hd1 hcop ↦
    exists_isLeast_le_of_exists (P := fun q ↦ q.Prime ∧ (q : ℤ) ≡ _ [ZMOD _]) <| by
      obtain ⟨p, hp, hmod, hle⟩ := hmain hd1 hcop
      exact ⟨p, ⟨hp, hmod⟩, hle⟩⟩

end Int
