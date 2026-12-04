module

public import PaperLib.Dynamics.CellularAutomata.BihamMiddletonLevine.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Congruence Obstruction to Free Movement in the BML Model

This module establishes the arithmetic congruence obstruction to asymptotic free movement in the
deterministic two-dimensional Biham–Middleton–Levine (BML) traffic cellular automaton on
$(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$:

1. **Nonnegative Chinese Remainder Theorem**:
   `PaperLib.Dynamics.exists_nat_modEq_and_modEq_of_gcd_dvd` and
   `PaperLib.Dynamics.exists_int_ge_modEq_and_modEq_of_gcd_dvd` show that whenever
   $\gcd(N_1, N_2) \mid a - b$ on positive torus dimensions $N_1, N_2 > 0$, simultaneous
   congruences $s \equiv a \pmod{N_1}$ and $s \equiv b \pmod{N_2}$ admit nonnegative solutions
   $s \in \mathbb{N}$ (and solutions above any integer threshold), together with the modular
   translation identity `PaperLib.Dynamics.zmod_add_natCast_eq_of_modEq`.
2. **Congruence obstruction theorem**: `PaperLib.Dynamics.not_isFreeMovement_of_gcd_lt_three` (and
   its explicit obstruction-time form `PaperLib.Dynamics.exists_not_isFreeStep_of_gcd_lt_three`)
   proves that whenever $\gcd(N_1, N_2) < 3$ and a configuration $X$ contains at least one
   eastbound particle and at least one southbound particle, $X$ cannot enter permanent free
   movement. Under ballistic propagation from any putative free-movement onset time, the two
   residue congruences governing horizontal-phase and vertical-phase two-particle collisions differ
   by $1$, so at least one is divisible by $\gcd(N_1, N_2) \in \{1, 2\}$ and is realized at a finite
   future step.
3. **Sharpness witnesses**: `PaperLib.Dynamics.exists_isFreeMovement_of_gcd_eq_three` exhibits a
   free-moving configuration with both particle types on the $3 \times 3$ torus
   ($\gcd(3, 3) = 3$), while `PaperLib.Dynamics.exists_isFreeMovement_single_type_of_gcd_lt_three`
   and `PaperLib.Dynamics.exists_isFreeMovement_south_only_of_gcd_lt_three` exhibit periodic
   free-moving single-species configurations on the $2 \times 2$ torus ($\gcd(2, 2) = 2 < 3$).

## Main declarations

- `PaperLib.Dynamics.exists_nat_modEq_and_modEq_of_gcd_dvd`
- `PaperLib.Dynamics.exists_int_ge_modEq_and_modEq_of_gcd_dvd`
- `PaperLib.Dynamics.zmod_add_natCast_eq_of_modEq`
- `PaperLib.Dynamics.not_isFreeMovement_of_gcd_lt_three`
- `PaperLib.Dynamics.exists_not_isFreeStep_of_gcd_lt_three`
- `PaperLib.Dynamics.exists_isFreeMovement_of_gcd_eq_three`
- `PaperLib.Dynamics.exists_isFreeMovement_single_type_of_gcd_lt_three`
- `PaperLib.Dynamics.exists_isFreeMovement_south_only_of_gcd_lt_three`
-/

public section

namespace PaperLib.Dynamics

/-! ### Nonnegative Chinese Remainder Theorem -/

section Arithmetic

/-- If `N₁, N₂ > 0` and `gcd N₁ N₂ ∣ a - b` in `ℤ`, then there exists a natural number `s : ℕ`
simultaneously satisfying `s ≡ a [ZMOD N₁]` and `s ≡ b [ZMOD N₂]`. -/
theorem exists_nat_modEq_and_modEq_of_gcd_dvd {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (a b : ℤ) (hdvd : ((Nat.gcd N₁ N₂ : ℕ) : ℤ) ∣ a - b) :
    ∃ s : ℕ, (s : ℤ) ≡ a [ZMOD (N₁ : ℤ)] ∧ (s : ℤ) ≡ b [ZMOD (N₂ : ℤ)] := by
  obtain ⟨q, hq⟩ := hdvd
  have hbez : ((Nat.gcd N₁ N₂ : ℕ) : ℤ) =
      (N₁ : ℤ) * Int.gcdA (N₁ : ℤ) (N₂ : ℤ) +
        (N₂ : ℤ) * Int.gcdB (N₁ : ℤ) (N₂ : ℤ) := by
    simpa [Int.gcd_natCast_natCast] using Int.gcd_eq_gcd_ab (N₁ : ℤ) (N₂ : ℤ)
  set u : ℤ := Int.gcdA (N₁ : ℤ) (N₂ : ℤ)
  set v : ℤ := Int.gcdB (N₁ : ℤ) (N₂ : ℤ)
  set s₀ : ℤ := a - (N₁ : ℤ) * (u * q)
  have hs₀₁ : s₀ ≡ a [ZMOD (N₁ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨u * q, ?_⟩
    simp only [s₀]
    ring
  have hs₀₂ : s₀ ≡ b [ZMOD (N₂ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(v * q), ?_⟩
    calc
      b - s₀ = -(a - b) + (N₁ : ℤ) * (u * q) := by simp only [s₀]; ring
      _ = -(((Nat.gcd N₁ N₂ : ℕ) : ℤ) * q) + (N₁ : ℤ) * (u * q) := by rw [hq]
      _ = -(((N₁ : ℤ) * u + (N₂ : ℤ) * v) * q) + (N₁ : ℤ) * (u * q) := by rw [hbez]
      _ = (N₂ : ℤ) * -(v * q) := by ring
  set sInt : ℤ := s₀ + (s₀.natAbs : ℤ) * ((N₁ : ℤ) * (N₂ : ℤ))
  have hN₁₂ : (1 : ℤ) ≤ (N₁ : ℤ) * (N₂ : ℤ) := by
    exact_mod_cast Nat.mul_pos hN₁ hN₂
  have hsInt_nonneg : 0 ≤ sInt := by
    have habs : (0 : ℤ) ≤ s₀ + (s₀.natAbs : ℤ) := by omega
    have hmul : (s₀.natAbs : ℤ) ≤ (s₀.natAbs : ℤ) * ((N₁ : ℤ) * (N₂ : ℤ)) :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) hN₁₂
    omega
  refine ⟨sInt.toNat, ?_, ?_⟩
  · have hs_cast : ((sInt.toNat : ℕ) : ℤ) = sInt := Int.toNat_of_nonneg hsInt_nonneg
    rw [hs_cast]
    refine Int.ModEq.trans ?_ hs₀₁
    rw [Int.modEq_iff_dvd]
    refine ⟨-((s₀.natAbs : ℤ) * (N₂ : ℤ)), ?_⟩
    simp only [sInt]
    ring
  · have hs_cast : ((sInt.toNat : ℕ) : ℤ) = sInt := Int.toNat_of_nonneg hsInt_nonneg
    rw [hs_cast]
    refine Int.ModEq.trans ?_ hs₀₂
    rw [Int.modEq_iff_dvd]
    refine ⟨-((s₀.natAbs : ℤ) * (N₁ : ℤ)), ?_⟩
    simp only [sInt]
    ring

/-- If `N₁, N₂ > 0` and `gcd N₁ N₂ ∣ a - b` in `ℤ`, then for every integer lower bound `M : ℤ`
there exists `s : ℤ` with `M ≤ s`, `s ≡ a [ZMOD N₁]`, and `s ≡ b [ZMOD N₂]`. -/
theorem exists_int_ge_modEq_and_modEq_of_gcd_dvd {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (a b M : ℤ) (hdvd : ((Nat.gcd N₁ N₂ : ℕ) : ℤ) ∣ a - b) :
    ∃ s : ℤ, M ≤ s ∧ s ≡ a [ZMOD (N₁ : ℤ)] ∧ s ≡ b [ZMOD (N₂ : ℤ)] := by
  have hdvd' : ((Nat.gcd N₁ N₂ : ℕ) : ℤ) ∣ (a - M) - (b - M) := by
    simpa [sub_sub_sub_cancel_right] using hdvd
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_modEq_and_modEq_of_gcd_dvd hN₁ hN₂ (a - M) (b - M) hdvd'
  refine ⟨M + (k : ℤ), by omega, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd] at hk₁ ⊢
    simpa [sub_sub] using hk₁
  · rw [Int.modEq_iff_dvd] at hk₂ ⊢
    simpa [sub_sub] using hk₂

/-- Shifting an element `x : ZMod N` by a natural number `s : ℕ` congruent to `a : ℤ` modulo `N`
equals shifting `x` by `(a : ZMod N)`. -/
theorem zmod_add_natCast_eq_of_modEq {N : ℕ} (x : ZMod N) (s : ℕ) (a : ℤ)
    (h : (s : ℤ) ≡ a [ZMOD (N : ℤ)]) :
    x + (s : ZMod N) = x + (a : ZMod N) := by
  have hs : (s : ZMod N) = (a : ZMod N) := by
    rw [← Int.cast_natCast s]
    exact (ZMod.intCast_eq_intCast_iff (s : ℤ) a N).mpr h
  rw [hs]

end Arithmetic

/-! ### Congruence Obstruction Theorem -/

section Obstruction

/-- Congruence obstruction to deterministic free movement: on any nonempty `N₁ × N₂` torus with
`Nat.gcd N₁ N₂ < 3`, no configuration containing at least one eastbound particle and at least one
southbound particle can enter permanent free movement. -/
theorem not_isFreeMovement_of_gcd_lt_three {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hgcd : Nat.gcd N₁ N₂ < 3) {X : BMLConfig N₁ N₂}
    (heast : 1 ≤ eastCount X) (hsouth : 1 ≤ southCount X) :
    ¬ IsFreeMovement X := by
  rintro ⟨t₀, ht₀⟩
  set X₀ : BMLConfig N₁ N₂ := detStep^[t₀] X
  have heast₀ : 1 ≤ eastCount X₀ := by
    simpa [X₀, eastCount_detStep_iterate] using heast
  have hsouth₀ : 1 ≤ southCount X₀ := by
    simpa [X₀, southCount_detStep_iterate] using hsouth
  obtain ⟨i₁, j₁, hi₁j₁⟩ := exists_east_of_one_le_eastCount heast₀
  obtain ⟨i₂, j₂, hi₂j₂⟩ := exists_south_of_one_le_southCount hsouth₀
  have hstep : ∀ s : ℕ, IsFreeStep (detStep^[s] X₀) := by
    intro s
    have hiter : detStep^[s] X₀ = detStep^[t₀ + s] X := by
      simp only [X₀, ← Function.iterate_add_apply, add_comm]
    rw [hiter]
    exact ht₀ (t₀ + s) (Nat.le_add_right t₀ s)
  have heast_track : ∀ s : ℕ, (detStep^[s] X₀) i₁ (j₁ + s) = .east :=
    fun s => detStep_iterate_east_of_free (fun k _ => hstep k) hi₁j₁
  have hsouth_track : ∀ s : ℕ, (detStep^[s] X₀) (i₂ + s) j₂ = .south :=
    fun s => detStep_iterate_south_of_free (fun k _ => hstep k) hi₂j₂
  set a : ℤ := (i₁.val : ℤ) - (i₂.val : ℤ)
  set b : ℤ := (j₂.val : ℤ) - (j₁.val : ℤ) - 1
  have hgcd_pos : 0 < Nat.gcd N₁ N₂ :=
    Nat.gcd_pos_of_pos_left N₂ (NeZero.pos N₁)
  have hgcd_cases : Nat.gcd N₁ N₂ = 1 ∨ Nat.gcd N₁ N₂ = 2 := by omega
  have hdiv_or :
      ((Nat.gcd N₁ N₂ : ℕ) : ℤ) ∣ a - b ∨
        ((Nat.gcd N₁ N₂ : ℕ) : ℤ) ∣ (a - 1) - b := by
    rcases hgcd_cases with h1 | h2
    · left
      rw [h1]
      exact one_dvd _
    · rw [h2]
      rcases Int.even_or_odd (a - b) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        exact ⟨k, by omega⟩
      · right
        exact ⟨k, by omega⟩
  rcases hdiv_or with hdiv₁ | hdiv₂
  · obtain ⟨s, hs₁, hs₂⟩ :=
      exists_nat_modEq_and_modEq_of_gcd_dvd (NeZero.pos N₁) (NeZero.pos N₂) a b hdiv₁
    have hi : i₂ + (s : ZMod N₁) = i₁ := by
      rw [zmod_add_natCast_eq_of_modEq i₂ s a hs₁]
      simp only [a, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    have hj : j₁ + (s : ZMod N₂) + 1 = j₂ := by
      rw [zmod_add_natCast_eq_of_modEq j₁ s b hs₂]
      simp only [b, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      ring
    have h1 : (detStep^[s] X₀) i₁ (j₁ + s) = .east := heast_track s
    have h2 : (detStep^[s] X₀) (i₂ + s) j₂ = .south := hsouth_track s
    rw [hi, ← hj] at h2
    have hempty : (detStep^[s] X₀) i₁ (j₁ + s + 1) = .empty :=
      (hstep s).1 i₁ (j₁ + s) h1
    exact absurd (h2.symm.trans hempty) (by decide)
  · obtain ⟨s, hs₁, hs₂⟩ :=
      exists_nat_modEq_and_modEq_of_gcd_dvd (NeZero.pos N₁) (NeZero.pos N₂) (a - 1) b hdiv₂
    have hi : i₂ + (s : ZMod N₁) + 1 = i₁ := by
      rw [zmod_add_natCast_eq_of_modEq i₂ s (a - 1) hs₁]
      simp only [a, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      ring
    have hj : j₁ + (s : ZMod N₂) + 1 = j₂ := by
      rw [zmod_add_natCast_eq_of_modEq j₁ s b hs₂]
      simp only [b, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      ring
    have h1 : horizStep (detStep^[s] X₀) i₁ (j₁ + s + 1) = .east :=
      horizStep_east_of_isFreeHorizStep (hstep s).1 (heast_track s)
    have h2 : horizStep (detStep^[s] X₀) (i₂ + s) j₂ = .south :=
      (horizStep_eq_south_iff (detStep^[s] X₀) (i₂ + s) j₂).mpr (hsouth_track s)
    have hempty : horizStep (detStep^[s] X₀) ((i₂ + s) + 1) j₂ = .empty :=
      (hstep s).2 (i₂ + s) j₂ h2
    rw [hi, ← hj] at hempty
    exact absurd (h1.symm.trans hempty) (by decide)

/-- Explicit obstruction-time form of the congruence obstruction theorem: when
`Nat.gcd N₁ N₂ < 3`, `1 ≤ eastCount X`, and `1 ≤ southCount X`, for every time `t₀ : ℕ` there
exists `t ≥ t₀` such that `detStep^[t] X` fails to be a free step. -/
theorem exists_not_isFreeStep_of_gcd_lt_three {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hgcd : Nat.gcd N₁ N₂ < 3) {X : BMLConfig N₁ N₂}
    (heast : 1 ≤ eastCount X) (hsouth : 1 ≤ southCount X) (t₀ : ℕ) :
    ∃ t ≥ t₀, ¬ IsFreeStep (detStep^[t] X) := by
  by_contra! h
  exact not_isFreeMovement_of_gcd_lt_three hgcd heast hsouth ⟨t₀, h⟩

end Obstruction

/-! ### Sharpness Witnesses -/

section Sharpness

private def singleEastSample : BMLConfig 2 2 :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then .east else .empty

private def singleSouthSample : BMLConfig 2 2 :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then .south else .empty

private theorem detStep_iterate_mod_two {X : BMLConfig 2 2} (hper : detStep^[2] X = X) (t : ℕ) :
    detStep^[t] X = detStep^[t % 2] X := by
  have hdiv : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  congr 1
  induction (t / 2) with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]

private theorem isFreeMovement_of_period_two {X : BMLConfig 2 2}
    (h0 : IsFreeStep X) (h1 : IsFreeStep (detStep X)) (hper : detStep^[2] X = X) :
    IsFreeMovement X := by
  refine ⟨0, fun t _ => ?_⟩
  rw [detStep_iterate_mod_two hper]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simpa [h]

/-- Sharpness with respect to `Nat.gcd N₁ N₂ < 3`: on the `3 × 3` torus (`Nat.gcd 3 3 = 3`),
there exists a configuration containing both eastbound and southbound particles that undergoes
free movement. -/
theorem exists_isFreeMovement_of_gcd_eq_three :
    ∃ X : BMLConfig 3 3, 1 ≤ eastCount X ∧ 1 ≤ southCount X ∧ IsFreeMovement X := by
  obtain ⟨X, hmem, hfree⟩ := exists_freeMovement_in_configSet
  rw [mem_configSet_iff] at hmem
  exact ⟨X, hmem.1.ge, hmem.2.ge, hfree⟩

/-- Sharpness with respect to `1 ≤ southCount X`: on the `2 × 2` torus (`Nat.gcd 2 2 = 2 < 3`),
a single eastbound particle with `southCount X = 0` undergoes periodic free movement. -/
theorem exists_isFreeMovement_single_type_of_gcd_lt_three :
    ∃ X : BMLConfig 2 2, 1 ≤ eastCount X ∧ southCount X = 0 ∧ IsFreeMovement X := by
  refine ⟨singleEastSample, by decide, by decide,
    isFreeMovement_of_period_two ?_ ?_ (by decide)⟩ <;>
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- Symmetric sharpness with respect to `1 ≤ eastCount X`: on the `2 × 2` torus
(`Nat.gcd 2 2 = 2 < 3`), a single southbound particle with `eastCount X = 0` undergoes periodic
free movement. -/
theorem exists_isFreeMovement_south_only_of_gcd_lt_three :
    ∃ X : BMLConfig 2 2, eastCount X = 0 ∧ 1 ≤ southCount X ∧ IsFreeMovement X := by
  refine ⟨singleSouthSample, by decide, by decide,
    isFreeMovement_of_period_two ?_ ?_ (by decide)⟩ <;>
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

end Sharpness

end PaperLib.Dynamics
