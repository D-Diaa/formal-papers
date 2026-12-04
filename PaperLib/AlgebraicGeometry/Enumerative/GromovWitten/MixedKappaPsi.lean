module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed $\kappa_1$--$\psi$ Correlators, Shifted Amplitudes, and Positive Kernel Recursions

This module builds the combinatorial and algebraic framework connecting higher-genus
Witten--Kontsevich pure-$\psi$ descendant correlators to normalized correlators, shifted
amplitudes along general background weights, positive kernel recursions, and mixed
$\kappa_1$--$\psi$ Weil--Petersson intersection brackets. All results are proved under standard
Lean axioms.

1. **Weighted and normalized pure-$\psi$ correlators** (`wittenKontsevichPsi_nonneg`,
   `wittenKontsevichWeightedPsi`, `wittenKontsevichNormPsi`, `wittenKontsevichNormPsiFun`):
   double-factorial weighted correlators with string and dilaton equations, normalized pure-$\psi$
   correlators `C_g(e)`, nonnegativity, and exact base evaluations in genera `0`, `1`, and `2`.
2. **Shifted amplitudes along general background weights** (`shiftedPsiAmplitude`):
   finite partition sums over `Nat.Partition m` inserting background markings `k ≥ 2` with
   arbitrary weights `t : ℕ → ℝ` and dilaton parameter `a : ℝ`, zero-deficit reduction,
   nonnegativity for nonnegative weights, and exact base evaluations.
3. **Positive kernel recursion amplitudes** (`listSubseq`, `posKernelAmplitude`):
   well-founded recursion by complexity `h = 2g + n - 2` over arbitrary kernel coefficients
   `θ : ℕ → ℝ`, base cases, unfolded recursion, nonnegativity, monotonicity in `θ`, exact
   degree-`h` homogeneity in `θ`, and concrete genus-`0`/`1` complexity-`2` evaluations.
4. **Mixed $\kappa_1$--$\psi$ Weil--Petersson intersection brackets** (`wpMixedBracket`):
   pure-$\psi$ transform at `t_k = (-1)^k / (k - 1)!` and `a = 1`, vanishing rules, top-degree
   reduction, and exact evaluations `[τ_0^3]_{0,3} = 1`, `[τ_1]_{1,1} = 1/2`, and
   `[τ_0]_{1,1} = π^2 / 12`.
-/

public section

open scoped Nat

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Nonnegativity, Weighted Correlators, and Normalized Pure-$\psi$ Correlators -/

/-- Every higher-genus Witten--Kontsevich descendant correlator is nonnegative. -/
theorem wittenKontsevichPsi_nonneg (g : ℕ) (d : Multiset ℕ) :
    0 ≤ wittenKontsevichPsi g d := by
  suffices ∀ N : ℕ, ∀ g : ℕ, ∀ d : Multiset ℕ, 2 * g + d.card = N →
      0 ≤ wittenKontsevichPsi g d from
    this (2 * g + d.card) g d rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g d hN
    by_cases hstab : 2 * g + d.card ≤ 2
    · rw [wittenKontsevichPsi_of_unstable hstab]
    · by_cases hdim : d.sum + 3 ≠ 3 * g + d.card
      · rw [wittenKontsevichPsi_of_sum_ne hdim]
      · by_cases h000 : g = 0 ∧ d = 0 ::ₘ 0 ::ₘ {0}
        · rcases h000 with ⟨rfl, rfl⟩
          rw [wittenKontsevichPsi_zero_three]; norm_num
        · by_cases h11 : g = 1 ∧ d = {1}
          · rcases h11 with ⟨rfl, rfl⟩
            rw [wittenKontsevichPsi_one_one]; norm_num
          · by_cases h0 : 0 ∈ d
            · let S := d.erase 0
              have hd_eq : 0 ::ₘ S = d := Multiset.cons_erase h0
              have hScard : S.card + 1 = d.card := Multiset.card_erase_add_one h0
              by_cases hSstab : 3 ≤ 2 * g + S.card
              · rw [← hd_eq, wittenKontsevichPsi_cons_zero hSstab]
                refine Multiset.sum_nonneg fun x hx ↦ ?_
                rcases Multiset.mem_map.mp hx with ⟨k, hk, rfl⟩
                split_ifs with hk1
                · have hkcard : ((S.erase k).cons (k - 1)).card = S.card := by
                    rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
                  exact ih (2 * g + S.card) (by omega) g _ (by omega)
                · exact le_rfl
              · exfalso
                by_cases hg1 : 1 ≤ g
                · have hg_eq : g = 1 := by omega
                  have hSe : S = 0 := Multiset.card_eq_zero.mp (by omega)
                  have hd0 : d = {0} := by rw [← hd_eq, hSe]; rfl
                  subst hg_eq hd0; simp at hdim
                · have hg0 : g = 0 := by omega
                  have hdcard3 : d.card = 3 := by omega
                  have hdsum0 : d.sum = 0 := by omega
                  have hrep : d = Multiset.replicate 3 0 := by
                    refine Multiset.eq_replicate.mpr ⟨hdcard3, fun x hx ↦ ?_⟩
                    have hle : x ≤ d.sum := Multiset.le_sum_of_mem hx
                    omega
                  exact h000 ⟨hg0, hrep⟩
            · by_cases h1 : 1 ∈ d
              · let S := d.erase 1
                have hd_eq : 1 ::ₘ S = d := Multiset.cons_erase h1
                have hScard : S.card + 1 = d.card := Multiset.card_erase_add_one h1
                by_cases hSstab : 3 ≤ 2 * g + S.card
                · rw [← hd_eq, wittenKontsevichPsi_cons_one hSstab]
                  have hfac : (0 : ℚ) ≤ 2 * (g : ℚ) - 2 + (S.card : ℚ) := by
                    have hnat : (2 : ℚ) < 2 * (g : ℚ) + (S.card : ℚ) := by
                      exact_mod_cast (by omega : 2 < 2 * g + S.card)
                    linarith
                  exact mul_nonneg hfac (ih (2 * g + S.card) (by omega) g S rfl)
                · exfalso
                  by_cases hg1 : 1 ≤ g
                  · have hg_eq : g = 1 := by omega
                    have hSe : S = 0 := Multiset.card_eq_zero.mp (by omega)
                    have hd1 : d = {1} := by rw [← hd_eq, hSe]; rfl
                    exact h11 ⟨hg_eq, hd1⟩
                  · have hg0 : g = 0 := by omega
                    have hdcard3 : d.card = 3 := by omega
                    have hdsum0 : d.sum = 0 := by omega
                    have hle : 1 ≤ d.sum := Multiset.le_sum_of_mem h1
                    omega
              · have hd_pos : 0 < d.card := by
                  by_contra hc
                  have hd0 : d = 0 := Multiset.card_eq_zero.mp (by omega)
                  subst hd0; simp at hstab hdim; omega
                have hd_ne : d.toFinset.Nonempty :=
                  Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp hd_pos)
                let m := d.toFinset.min' hd_ne
                have hm : m ∈ d := Multiset.mem_toFinset.mp (Finset.min'_mem d.toFinset hd_ne)
                let S := d.erase m
                have hd_eq : m ::ₘ S = d := Multiset.cons_erase hm
                have hScard : S.card + 1 = d.card := Multiset.card_erase_add_one hm
                have hm2 : 2 ≤ m := by
                  by_contra hlt
                  rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
                  · exact h0 (hm0 ▸ hm)
                  · exact h1 (hm1 ▸ hm)
                have hSge : ∀ k ∈ S, m ≤ k := fun k hk ↦
                  Finset.min'_le d.toFinset k
                    (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hk))
                rw [← hd_eq, wittenKontsevichPsi_dvv_of_forall_le g hm2 hSge]
                refine div_nonneg (add_nonneg ?_ ?_) (by positivity)
                · refine Multiset.sum_nonneg fun x hx ↦ ?_
                  rcases Multiset.mem_map.mp hx with ⟨k, hk, rfl⟩
                  have hkcard : ((S.erase k).cons (m + k - 1)).card = S.card := by
                    rw [Multiset.card_cons, Multiset.card_erase_add_one hk]
                  exact mul_nonneg (by positivity)
                    (ih (2 * g + S.card) (by omega) g _ (by omega))
                · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦
                    mul_nonneg (by positivity) (add_nonneg ?_ ?_))
                  · split_ifs with hg1
                    · exact ih (2 * (g - 1) + (S.card + 2)) (by omega) (g - 1) _ (by simp)
                    · exact le_rfl
                  · refine Finset.sum_nonneg fun g₁ hg₁ ↦ Finset.sum_nonneg fun T _ ↦ ?_
                    have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
                    have hTc : T.card + Tᶜ.card = S.card := by
                      have hadd := Finset.card_add_card_compl T
                      rwa [Fintype.card_fin] at hadd
                    by_cases hsp : 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1)
                    · refine mul_nonneg
                        (ih (2 * g₁ + (T.card + 1)) (by omega) g₁ _ (by simp))
                        (ih (2 * (g - g₁) + (Tᶜ.card + 1)) (by omega) (g - g₁) _ (by simp))
                    · push Not at hsp
                      by_cases hL : 3 ≤ 2 * g₁ + (T.card + 1)
                      · have hr0 :
                            wittenKontsevichPsi (g - g₁)
                              ((m - 2 - a) ::ₘ sortedSubmultiset S Tᶜ) = 0 :=
                          wittenKontsevichPsi_of_unstable (by simp; omega)
                        rw [hr0, mul_zero]
                      · have hl0 :
                            wittenKontsevichPsi g₁ (a ::ₘ sortedSubmultiset S T) = 0 :=
                          wittenKontsevichPsi_of_unstable (by simp; omega)
                        rw [hl0, zero_mul]

/-- Double-factorial-weighted Witten--Kontsevich descendant correlator
`⟨⟨τ_{d_1} ⋯ τ_{d_n}⟩⟩_g = (∏_i (2 d_i + 1)‼) * ⟨τ_{d_1} ⋯ τ_{d_n}⟩_g ∈ ℚ`. -/
def wittenKontsevichWeightedPsi (g : ℕ) (d : Multiset ℕ) : ℚ :=
  (d.map fun k ↦ ((2 * k + 1)‼ : ℚ)).prod * wittenKontsevichPsi g d

/-- Definitional unfolding of `wittenKontsevichWeightedPsi`. -/
theorem wittenKontsevichWeightedPsi_def (g : ℕ) (d : Multiset ℕ) :
    wittenKontsevichWeightedPsi g d =
      (d.map fun k ↦ ((2 * k + 1)‼ : ℚ)).prod * wittenKontsevichPsi g d := by rfl

/-- Nonnegativity of double-factorial-weighted Witten--Kontsevich correlators. -/
theorem wittenKontsevichWeightedPsi_nonneg (g : ℕ) (d : Multiset ℕ) :
    0 ≤ wittenKontsevichWeightedPsi g d := by
  rw [wittenKontsevichWeightedPsi_def]
  exact mul_nonneg (Multiset.prod_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨k, -, rfl⟩; positivity)
    (wittenKontsevichPsi_nonneg g d)

/-- Unstable vanishing for double-factorial-weighted Witten--Kontsevich correlators. -/
@[simp, grind =]
theorem wittenKontsevichWeightedPsi_of_unstable {g : ℕ} {d : Multiset ℕ}
    (h : 2 * g + d.card ≤ 2) : wittenKontsevichWeightedPsi g d = 0 := by
  rw [wittenKontsevichWeightedPsi_def, wittenKontsevichPsi_of_unstable h, mul_zero]

/-- Virtual-dimension selection rule for double-factorial-weighted correlators. -/
@[simp, grind =]
theorem wittenKontsevichWeightedPsi_of_sum_ne {g : ℕ} {d : Multiset ℕ}
    (h : d.sum + 3 ≠ 3 * g + d.card) : wittenKontsevichWeightedPsi g d = 0 := by
  rw [wittenKontsevichWeightedPsi_def, wittenKontsevichPsi_of_sum_ne h, mul_zero]

/-- Genus-zero three-point weighted evaluation `⟨⟨τ_0^3⟩⟩_0 = 1`. -/
@[simp, grind =]
theorem wittenKontsevichWeightedPsi_zero_three :
    wittenKontsevichWeightedPsi 0 (0 ::ₘ 0 ::ₘ {0}) = 1 := by
  rw [wittenKontsevichWeightedPsi_def, wittenKontsevichPsi_zero_three]
  norm_num [Nat.doubleFactorial]

/-- Genus-one one-point weighted evaluation `⟨⟨τ_1⟩⟩_1 = 1 / 8`. -/
@[simp, grind =]
theorem wittenKontsevichWeightedPsi_one_one :
    wittenKontsevichWeightedPsi 1 {1} = 1 / 8 := by
  rw [wittenKontsevichWeightedPsi_def, wittenKontsevichPsi_one_one]
  norm_num [Nat.doubleFactorial]

/-- Weighted higher-genus string ($L_{-1}$) equation: inserting `τ_0` sums `(2k + 1)` times the
correlator with `k ≥ 1` decremented to `k - 1`. -/
theorem wittenKontsevichWeightedPsi_cons_zero {g : ℕ} {d : Multiset ℕ}
    (h : 3 ≤ 2 * g + d.card) :
    wittenKontsevichWeightedPsi g (0 ::ₘ d) =
      (d.map fun (k : ℕ) ↦
        if 1 ≤ k then
          (2 * (k : ℚ) + 1) * wittenKontsevichWeightedPsi g ((d.erase k).cons (k - 1))
        else 0).sum := by
  rw [wittenKontsevichWeightedPsi_def, Multiset.map_cons, Multiset.prod_cons,
    wittenKontsevichPsi_cons_zero h]
  have h0df : ((2 * 0 + 1)‼ : ℚ) = 1 := by norm_num [Nat.doubleFactorial]
  rw [h0df, one_mul, ← Multiset.sum_map_mul_left]
  rw [← Multiset.attach_map_val' d, ← Multiset.attach_map_val' d (fun k : ℕ ↦
    if 1 ≤ k then
      (2 * (k : ℚ) + 1) * wittenKontsevichWeightedPsi g ((d.erase k).cons (k - 1))
    else 0)]
  congr 1
  refine Multiset.map_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with hk1
  · rw [wittenKontsevichWeightedPsi_def, Multiset.map_cons, Multiset.prod_cons]
    have hsplit : (d.map fun j ↦ ((2 * j + 1)‼ : ℚ)).prod =
        ((2 * k + 1)‼ : ℚ) * ((d.erase k).map fun j ↦ ((2 * j + 1)‼ : ℚ)).prod := by
      conv_lhs => rw [← Multiset.cons_erase hk, Multiset.map_cons, Multiset.prod_cons]
    have hstep : ((2 * k + 1)‼ : ℚ) = (2 * (k : ℚ) + 1) * ((2 * (k - 1) + 1)‼ : ℚ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hnat : (2 * (m + 1) + 1)‼ = (2 * (m + 1) + 1) * (2 * m + 1)‼ := by
        simp [Nat.mul_add]
      have hq : ((2 * (m + 1) + 1)‼ : ℚ) =
          (((2 * (m + 1) + 1 : ℕ) : ℚ)) * ((2 * m + 1)‼ : ℚ) := by exact_mod_cast hnat
      rw [hq]; push_cast; ring
    rw [hsplit, hstep]; ring
  · ring

/-- Weighted higher-genus dilaton ($L_0$) equation: inserting `τ_1` multiplies by
`3 * (2 * g - 2 + d.card)`. -/
theorem wittenKontsevichWeightedPsi_cons_one {g : ℕ} {d : Multiset ℕ}
    (h : 3 ≤ 2 * g + d.card) :
    wittenKontsevichWeightedPsi g (1 ::ₘ d) =
      3 * (2 * (g : ℚ) - 2 + (d.card : ℚ)) * wittenKontsevichWeightedPsi g d := by
  rw [wittenKontsevichWeightedPsi_def, wittenKontsevichWeightedPsi_def,
    Multiset.map_cons, Multiset.prod_cons, wittenKontsevichPsi_cons_one h]
  have h1df : ((2 * 1 + 1)‼ : ℚ) = 3 := by norm_num [Nat.doubleFactorial]
  rw [h1df]; ring

/-- Normalized pure-$\psi$ descendant correlator
`C_g(e) = 4^g * (∏_i (2 e_i + 1)‼) / (3^(2g + |e| - 2) * Γ(2g + |e| - 2)) * ⟨τ_e⟩_g ∈ ℝ`. -/
noncomputable def wittenKontsevichNormPsi (g : ℕ) (e : Multiset ℕ) : ℝ :=
  (4 : ℝ) ^ g * (e.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod /
    ((3 : ℝ) ^ (2 * g + e.card - 2) * Real.Gamma ((2 * g + e.card - 2 : ℕ) : ℝ)) *
    (wittenKontsevichPsi g e : ℝ)

/-- Definitional unfolding of `wittenKontsevichNormPsi`. -/
theorem wittenKontsevichNormPsi_def (g : ℕ) (e : Multiset ℕ) :
    wittenKontsevichNormPsi g e =
      (4 : ℝ) ^ g * (e.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod /
        ((3 : ℝ) ^ (2 * g + e.card - 2) * Real.Gamma ((2 * g + e.card - 2 : ℕ) : ℝ)) *
        (wittenKontsevichPsi g e : ℝ) := by rfl

/-- Expression of `wittenKontsevichNormPsi` in terms of `wittenKontsevichWeightedPsi`. -/
theorem wittenKontsevichNormPsi_eq_weighted (g : ℕ) (e : Multiset ℕ) :
    wittenKontsevichNormPsi g e =
      (4 : ℝ) ^ g /
        ((3 : ℝ) ^ (2 * g + e.card - 2) * Real.Gamma ((2 * g + e.card - 2 : ℕ) : ℝ)) *
        (wittenKontsevichWeightedPsi g e : ℝ) := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichWeightedPsi_def]
  have hprod :
      ((e.map fun k ↦ ((2 * k + 1)‼ : ℚ)).prod : ℝ) =
        (e.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod := by
    rw [Rat.cast_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ ?_)
    simp
  rw [Rat.cast_mul, hprod]; ring

/-- Nonnegativity of normalized pure-$\psi$ correlators `C_g(e)`. -/
theorem wittenKontsevichNormPsi_nonneg (g : ℕ) (e : Multiset ℕ) :
    0 ≤ wittenKontsevichNormPsi g e := by
  by_cases hstab : 2 * g + e.card ≤ 2
  · rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_of_unstable hstab]; simp
  · rw [wittenKontsevichNormPsi_eq_weighted]
    have hpos : (0 : ℝ) < ((2 * g + e.card - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * g + e.card - 2)
    have hgam : 0 < Real.Gamma ((2 * g + e.card - 2 : ℕ) : ℝ) := Real.Gamma_pos_of_pos hpos
    have hw : (0 : ℝ) ≤ (wittenKontsevichWeightedPsi g e : ℝ) := by
      exact_mod_cast wittenKontsevichWeightedPsi_nonneg g e
    positivity

/-- Unstable vanishing for normalized pure-$\psi$ correlators. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_of_unstable {g : ℕ} {e : Multiset ℕ}
    (h : 2 * g + e.card ≤ 2) : wittenKontsevichNormPsi g e = 0 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_of_unstable h, Rat.cast_zero, mul_zero]

/-- Virtual-dimension selection rule for normalized pure-$\psi$ correlators. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_of_sum_ne {g : ℕ} {e : Multiset ℕ}
    (h : e.sum + 3 ≠ 3 * g + e.card) : wittenKontsevichNormPsi g e = 0 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_of_sum_ne h, Rat.cast_zero, mul_zero]

/-- Genus-zero three-point normalized evaluation: `C_0(0, 0, 0) = 1 / 3`. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_zero_three :
    wittenKontsevichNormPsi 0 (0 ::ₘ 0 ::ₘ {0}) = 1 / 3 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_zero_three]
  norm_num [Nat.doubleFactorial, Real.Gamma_one]

/-- Genus-one one-point normalized evaluation: `C_1(1) = 1 / 6`. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_one_one :
    wittenKontsevichNormPsi 1 {1} = 1 / 6 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_one_one]
  norm_num [Nat.doubleFactorial, Real.Gamma_one]

/-- Genus-two one-point normalized evaluation: `C_2(4) = 35 / 144`. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_two_four :
    wittenKontsevichNormPsi 2 {4} = 35 / 144 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_two_four]
  have hgam : Real.Gamma ((3 : ℕ) : ℝ) = 2 := by
    have h := Real.Gamma_nat_eq_factorial 2
    norm_num [Nat.factorial] at h ⊢
  norm_num [Nat.doubleFactorial, hgam]

/-- Genus-two three-point normalized evaluation: `C_2(2, 2, 2) = 175 / 648`. -/
@[simp, grind =]
theorem wittenKontsevichNormPsi_two_two_two :
    wittenKontsevichNormPsi 2 (2 ::ₘ 2 ::ₘ {2}) = 175 / 648 := by
  rw [wittenKontsevichNormPsi_def, wittenKontsevichPsi_two_two_two]
  have hgam : Real.Gamma ((5 : ℕ) : ℝ) = 24 := by
    have h := Real.Gamma_nat_eq_factorial 4
    norm_num [Nat.factorial] at h ⊢
  norm_num [Nat.doubleFactorial, hgam]

/-- Finite-type indexed wrapper for normalized pure-$\psi$ correlators `C_g(e)`. -/
noncomputable def wittenKontsevichNormPsiFun {I : Type*} [Fintype I] (g : ℕ) (e : I → ℕ) : ℝ :=
  wittenKontsevichNormPsi g (Finset.univ.val.map e)

/-- Definitional unfolding of `wittenKontsevichNormPsiFun`. -/
theorem wittenKontsevichNormPsiFun_def {I : Type*} [Fintype I] (g : ℕ) (e : I → ℕ) :
    wittenKontsevichNormPsiFun g e = wittenKontsevichNormPsi g (Finset.univ.val.map e) := by rfl

/-- Unstable vanishing for indexed normalized pure-$\psi$ correlators. -/
@[simp, grind =]
theorem wittenKontsevichNormPsiFun_of_unstable {I : Type*} [Fintype I] {g : ℕ}
    (h : 2 * g + Fintype.card I ≤ 2) (e : I → ℕ) : wittenKontsevichNormPsiFun g e = 0 := by
  rw [wittenKontsevichNormPsiFun_def]
  exact wittenKontsevichNormPsi_of_unstable (by simpa using h)

/-- Virtual-dimension selection rule for indexed normalized pure-$\psi$ correlators. -/
@[simp, grind =]
theorem wittenKontsevichNormPsiFun_of_sum_ne {I : Type*} [Fintype I] {g : ℕ} {e : I → ℕ}
    (h : ∑ i, e i + 3 ≠ 3 * g + Fintype.card I) : wittenKontsevichNormPsiFun g e = 0 := by
  rw [wittenKontsevichNormPsiFun_def]
  exact wittenKontsevichNormPsi_of_sum_ne (by simpa using h)

/-- Permutation invariance for indexed normalized pure-$\psi$ correlators. -/
@[simp, grind =]
theorem wittenKontsevichNormPsiFun_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (g : ℕ) (σ : J ≃ I) (e : I → ℕ) :
    wittenKontsevichNormPsiFun g (e ∘ σ) = wittenKontsevichNormPsiFun g e := by
  rw [wittenKontsevichNormPsiFun_def, wittenKontsevichNormPsiFun_def]
  congr 1; rw [← Multiset.map_map]; congr 1
  have hval := congrArg Finset.val (Finset.map_univ_equiv σ)
  rwa [Finset.map_val, Equiv.coe_toEmbedding] at hval

/-! ### 2. Shifted Amplitudes Along General Background Weights -/

/-- Shifted gravitational descendant amplitude `U_{g,n}(d; t, a)` along arbitrary background
weights `t : ℕ → ℝ` (evaluated at `k ≥ 2`) and dilaton parameter `a : ℝ`. For stable `(g, n)`
(`2g + n ≥ 3`) and `d.sum ≤ 3g - 3 + n`, this sums over integer partitions `p : Nat.Partition m`
of the deficit `m = 3g + n - 3 - d.sum`, inserting background markings `k = j + 1 ≥ 2` with
multiplicities `ℓ_k = p.parts.count j`. Vanishes for unstable pairs or `d.sum > 3g - 3 + n`. -/
noncomputable def shiftedPsiAmplitude (t : ℕ → ℝ) (a : ℝ) (g : ℕ) (d : Multiset ℕ) : ℝ :=
  if 2 * g + d.card ≤ 2 then 0
  else if 3 * g + d.card < d.sum + 3 then 0
  else
    let m : ℕ := 3 * g + d.card - 3 - d.sum
    ∑ p : Nat.Partition m,
      (d.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
        (wittenKontsevichPsi g (d + p.parts.map (· + 1)) : ℝ) *
        (∏ k ∈ p.parts.toFinset,
          (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
        a ^ (2 * g + d.card - 2 + p.parts.card)

/-- Definitional unfolding of `shiftedPsiAmplitude`. -/
theorem shiftedPsiAmplitude_def (t : ℕ → ℝ) (a : ℝ) (g : ℕ) (d : Multiset ℕ) :
    shiftedPsiAmplitude t a g d =
      if 2 * g + d.card ≤ 2 then 0
      else if 3 * g + d.card < d.sum + 3 then 0
      else
        let m : ℕ := 3 * g + d.card - 3 - d.sum
        ∑ p : Nat.Partition m,
          (d.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
            (wittenKontsevichPsi g (d + p.parts.map (· + 1)) : ℝ) *
            (∏ k ∈ p.parts.toFinset,
              (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
            a ^ (2 * g + d.card - 2 + p.parts.card) := by rfl

/-- Unstable vanishing for shifted amplitudes. -/
@[simp, grind =]
theorem shiftedPsiAmplitude_of_unstable (t : ℕ → ℝ) (a : ℝ) {g : ℕ} {d : Multiset ℕ}
    (h : 2 * g + d.card ≤ 2) : shiftedPsiAmplitude t a g d = 0 := by
  rw [shiftedPsiAmplitude_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Out-of-dimension vanishing for shifted amplitudes when `d.sum > 3g - 3 + n`. -/
@[simp, grind =]
theorem shiftedPsiAmplitude_of_sum_gt (t : ℕ → ℝ) (a : ℝ) {g : ℕ} {d : Multiset ℕ}
    (h : 3 * g + d.card < d.sum + 3) : shiftedPsiAmplitude t a g d = 0 := by
  rw [shiftedPsiAmplitude_def]
  split_ifs <;> rfl

/-- Nonnegativity of `shiftedPsiAmplitude` for nonnegative background weights and `0 ≤ a`. -/
theorem shiftedPsiAmplitude_nonneg {t : ℕ → ℝ} {a : ℝ} (ht : ∀ k, 2 ≤ k → 0 ≤ t k)
    (ha : 0 ≤ a) (g : ℕ) (d : Multiset ℕ) : 0 ≤ shiftedPsiAmplitude t a g d := by
  rw [shiftedPsiAmplitude_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · refine Finset.sum_nonneg fun p _ ↦
      div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (by positivity)
    · exact Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨k, -, rfl⟩; positivity
    · exact_mod_cast wittenKontsevichPsi_nonneg g (d + p.parts.map (· + 1))
    · refine Finset.prod_nonneg fun k hk ↦ div_nonneg ?_ (by positivity)
      have hk1 : 0 < k := p.parts_pos (Multiset.mem_toFinset.mp hk)
      exact pow_nonneg (ht (k + 1) (by omega)) _

/-- Zero-deficit reduction: on the virtual-dimension hyperplane `d.sum + 3 = 3 * g + d.card`,
the shifted amplitude equals `⟨⟨τ_d⟩⟩_g / a^(2g + n - 2)`. -/
theorem shiftedPsiAmplitude_of_sum_eq (t : ℕ → ℝ) (a : ℝ) {g : ℕ} {d : Multiset ℕ}
    (hstab : 3 ≤ 2 * g + d.card) (hdim : d.sum + 3 = 3 * g + d.card) :
    shiftedPsiAmplitude t a g d =
      (wittenKontsevichWeightedPsi g d : ℝ) / a ^ (2 * g + d.card - 2) := by
  rw [shiftedPsiAmplitude_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]
  have hm : 3 * g + d.card - 3 - d.sum = 0 := by omega
  dsimp only
  rw [show (∑ p : Nat.Partition (3 * g + d.card - 3 - d.sum),
      (d.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
        (wittenKontsevichPsi g (d + p.parts.map (· + 1)) : ℝ) *
        (∏ k ∈ p.parts.toFinset,
          (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
        a ^ (2 * g + d.card - 2 + p.parts.card)) =
      ∑ p : Nat.Partition 0,
        (d.map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
          (wittenKontsevichPsi g (d + p.parts.map (· + 1)) : ℝ) *
          (∏ k ∈ p.parts.toFinset,
            (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
          a ^ (2 * g + d.card - 2 + p.parts.card) from by rw [hm]]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hp : (default : Nat.Partition 0).parts = 0 := Nat.Partition.partition_zero_parts _
  rw [hp, Multiset.map_zero, add_zero, Multiset.toFinset_zero, Finset.prod_empty, mul_one,
    Multiset.card_zero, add_zero, wittenKontsevichWeightedPsi_def, Rat.cast_mul]
  congr 1; congr 1
  rw [Rat.cast_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ by simp)

/-- Genus-zero three-point shifted amplitude evaluation: `U_{0,3}(0, 0, 0; t, a) = 1 / a`. -/
@[simp, grind =]
theorem shiftedPsiAmplitude_zero_three (t : ℕ → ℝ) (a : ℝ) :
    shiftedPsiAmplitude t a 0 (0 ::ₘ 0 ::ₘ {0}) = 1 / a := by
  rw [shiftedPsiAmplitude_of_sum_eq t a (by simp) (by simp),
    wittenKontsevichWeightedPsi_zero_three]
  norm_num

/-- Genus-one one-point degree-`1` shifted amplitude evaluation: `U_{1,1}(1; t, a) = 1 / (8a)`. -/
@[simp, grind =]
theorem shiftedPsiAmplitude_one_one_one (t : ℕ → ℝ) (a : ℝ) :
    shiftedPsiAmplitude t a 1 {1} = 1 / (8 * a) := by
  rw [shiftedPsiAmplitude_of_sum_eq t a (by simp) (by simp),
    wittenKontsevichWeightedPsi_one_one]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Multiset.card_singleton]
  ring

/-- Genus-one one-point degree-`0` shifted amplitude evaluation:
`U_{1,1}(0; t, a) = t 2 / (24 * a^2)`. -/
@[simp, grind =]
theorem shiftedPsiAmplitude_one_one_zero (t : ℕ → ℝ) (a : ℝ) :
    shiftedPsiAmplitude t a 1 {0} = t 2 / (24 * a ^ 2) := by
  rw [shiftedPsiAmplitude_def]
  have h1 : ¬ (2 * 1 + ({0} : Multiset ℕ).card ≤ 2) := by simp
  have h2 : ¬ (3 * 1 + ({0} : Multiset ℕ).card < ({0} : Multiset ℕ).sum + 3) := by simp
  rw [ite_eq_right_iff.mpr (by intro h; exact absurd h h1),
    ite_eq_right_iff.mpr (by intro h; exact absurd h h2)]
  dsimp only
  have hm : 3 * 1 + ({0} : Multiset ℕ).card - 3 - ({0} : Multiset ℕ).sum = 1 := by simp
  rw [show (∑ p : Nat.Partition (3 * 1 + ({0} : Multiset ℕ).card - 3 - ({0} : Multiset ℕ).sum),
      (({0} : Multiset ℕ).map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
        (wittenKontsevichPsi 1 ({0} + p.parts.map (· + 1)) : ℝ) *
        (∏ k ∈ p.parts.toFinset,
          (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
        a ^ (2 * 1 + ({0} : Multiset ℕ).card - 2 + p.parts.card)) =
      ∑ p : Nat.Partition 1,
        (({0} : Multiset ℕ).map fun k ↦ (((2 * k + 1)‼ : ℕ) : ℝ)).prod *
          (wittenKontsevichPsi 1 ({0} + p.parts.map (· + 1)) : ℝ) *
          (∏ k ∈ p.parts.toFinset,
            (t (k + 1)) ^ (p.parts.count k) / ((p.parts.count k).factorial : ℝ)) /
          a ^ (2 * 1 + ({0} : Multiset ℕ).card - 2 + p.parts.card) from by rw [hm]]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hp : (default : Nat.Partition 1).parts = {1} := Nat.Partition.partition_one_parts _
  rw [hp]
  have hadd : ({0} + ({1} : Multiset ℕ).map (· + 1) : Multiset ℕ) = 0 ::ₘ {2} := by decide
  rw [hadd, wittenKontsevichPsi_one_zero_two]
  simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
    Finset.prod_singleton, Multiset.count_singleton_self, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, Multiset.card_singleton, Nat.doubleFactorial]
  push_cast
  ring

/-! ### 3. Positive Kernel Recursion Amplitudes -/

/-- Ordered sublist of `ds : List α` retaining entries at index positions in
`T : Finset (Fin ds.length)` in their original order. -/
def listSubseq {α : Type*} (ds : List α) (T : Finset (Fin ds.length)) : List α :=
  ((List.finRange ds.length).filter (· ∈ T)).map fun i ↦ ds[i.1]'i.2

/-- Definitional unfolding of `listSubseq`. -/
theorem listSubseq_def {α : Type*} (ds : List α) (T : Finset (Fin ds.length)) :
    listSubseq ds T =
      ((List.finRange ds.length).filter (· ∈ T)).map fun i ↦ ds[i.1]'i.2 := by rfl

/-- The length of `listSubseq ds T` equals `T.card`. -/
@[simp, grind =]
theorem length_listSubseq {α : Type*} (ds : List α) (T : Finset (Fin ds.length)) :
    (listSubseq ds T).length = T.card := by
  rw [listSubseq_def, List.length_map]
  have hnd : ((List.finRange ds.length).filter (· ∈ T)).Nodup :=
    (List.nodup_finRange ds.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Selecting the empty index subset gives the empty list. -/
@[simp, grind =]
theorem listSubseq_empty {α : Type*} (ds : List α) : listSubseq ds ∅ = [] := by
  simp [listSubseq_def]

/-- Any subsequence of the empty list is empty. -/
@[simp, grind =]
theorem listSubseq_nil {α : Type*} (T : Finset (Fin ([] : List α).length)) :
    listSubseq ([] : List α) T = [] := by
  simp [listSubseq_def]

/-- Complementary index subsets `T` and `Tᶜ` partition the sum of `ds : List ℕ`. -/
theorem sum_listSubseq_add_compl (ds : List ℕ) (T : Finset (Fin ds.length)) :
    (listSubseq ds T).sum + (listSubseq ds Tᶜ).sum = ds.sum := by
  have hsum (S : Finset (Fin ds.length)) :
      (listSubseq ds S).sum = ∑ i ∈ S, ds[i.1]'i.2 := by
    rw [listSubseq_def]
    let l := (List.finRange ds.length).filter (· ∈ S)
    have hnd : l.Nodup := (List.nodup_finRange ds.length).filter _
    have hto : l.toFinset = S := by ext i; simp [l]
    change (l.map fun i ↦ ds[i.1]'i.2).sum = ∑ i ∈ S, ds[i.1]'i.2
    rw [← hto, List.sum_toFinset _ hnd]
  rw [hsum T, hsum Tᶜ, Finset.sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_getElem]

/-- **Positive kernel recursion amplitudes** `U_{g,n}(d; θ)` for an arbitrary sequence of kernel
coefficients `θ : ℕ → ℝ`, defined by strong recursion on complexity `h = 2g + n - 2`.
At `h = 1`, the initial values are `(0, [0, 0, 0]) ↦ θ 0`, `(1, [1]) ↦ θ 0 / 8`, and
`(1, [0]) ↦ θ 1 / 8`, which match the normalized recursion when `θ 0 = 1` and are strictly
homogeneous of degree `h` in `θ` for general `θ`. Vanishes for unstable pairs (`2g + n ≤ 2`),
empty tuples (`d = []`), or out-of-range degrees (`d.sum > 3g - 3 + n`). -/
noncomputable def posKernelAmplitude (θ : ℕ → ℝ) (g : ℕ) (d : List ℕ) : ℝ :=
  if hstab : 2 * g + d.length ≤ 2 then 0
  else if hdim : 3 * g + d.length < d.sum + 3 then 0
  else
    match d with
    | [] => 0
    | d₁ :: ds =>
      if h1 : 2 * g + (d₁ :: ds).length = 3 then
        if g = 0 ∧ d₁ :: ds = [0, 0, 0] then θ 0
        else if g = 1 ∧ d₁ :: ds = [1] then θ 0 / 8
        else if g = 1 ∧ d₁ :: ds = [0] then θ 1 / 8
        else 0
      else
        let m : ℕ := 3 * g + (d₁ :: ds).length - 3 - (d₁ :: ds).sum
        (∑ j : Fin ds.length,
            ((2 * (ds[j.1]'j.2) + 1 : ℕ) : ℝ) *
              ∑ ℓ ∈ Finset.range (m + 1),
                if 1 ≤ d₁ + ds[j.1]'j.2 + ℓ then
                  have hj_lt : j.1 < ds.length := j.2
                  θ ℓ * posKernelAmplitude θ g
                    ((d₁ + ds[j.1]'j.2 + ℓ - 1) :: ds.eraseIdx j.1)
                else 0) +
          (1 / 2 : ℝ) *
            (∑ ℓ ∈ Finset.range (m + 1),
              θ ℓ *
                if 2 ≤ d₁ + ℓ then
                  ∑ u ∈ Finset.range (d₁ + ℓ - 1),
                    ((if hg : 1 ≤ g then
                        posKernelAmplitude θ (g - 1) (u :: (d₁ + ℓ - 2 - u) :: ds)
                      else 0) +
                      ∑ g₁ ∈ (Finset.range (g + 1)).attach,
                        ∑ T : Finset (Fin ds.length),
                          if hsp : 3 ≤ 2 * g₁.1 + (T.card + 1) ∧
                              3 ≤ 2 * (g - g₁.1) + (Tᶜ.card + 1) then
                            have hTc : T.card + Tᶜ.card = ds.length := by
                              have hadd := Finset.card_add_card_compl T
                              rwa [Fintype.card_fin] at hadd
                            have hg1_lt : g₁.1 < g + 1 := Finset.mem_range.mp g₁.2
                            posKernelAmplitude θ g₁.1 (u :: listSubseq ds T) *
                              posKernelAmplitude θ (g - g₁.1)
                                ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ)
                          else 0)
                else 0)
termination_by 2 * g + d.length - 2
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_eraseIdx, length_listSubseq] at *
    try simp only [Fin.is_lt, ↓reduceIte]
    omega

/-- Unstable vanishing for positive kernel recursion amplitudes. -/
@[simp, grind =]
theorem posKernelAmplitude_of_unstable (θ : ℕ → ℝ) {g : ℕ} {d : List ℕ}
    (h : 2 * g + d.length ≤ 2) : posKernelAmplitude θ g d = 0 := by
  rw [posKernelAmplitude, dite_eq_left h]

/-- Out-of-dimension vanishing for positive kernel recursion amplitudes. -/
@[simp, grind =]
theorem posKernelAmplitude_of_sum_gt (θ : ℕ → ℝ) {g : ℕ} {d : List ℕ}
    (h : 3 * g + d.length < d.sum + 3) : posKernelAmplitude θ g d = 0 := by
  rw [posKernelAmplitude]
  split_ifs <;> rfl

/-- Empty-tuple vanishing for positive kernel recursion amplitudes. -/
@[simp, grind =]
theorem posKernelAmplitude_nil (θ : ℕ → ℝ) (g : ℕ) : posKernelAmplitude θ g [] = 0 := by
  rw [posKernelAmplitude]
  split_ifs <;> rfl

/-- Complexity-`1` base value: `U_{0,3}(0, 0, 0; θ) = θ 0`. -/
@[simp, grind =]
theorem posKernelAmplitude_zero_three (θ : ℕ → ℝ) :
    posKernelAmplitude θ 0 [0, 0, 0] = θ 0 := by
  rw [posKernelAmplitude]; simp

/-- Complexity-`1` base value: `U_{1,1}(1; θ) = θ 0 / 8`. -/
@[simp, grind =]
theorem posKernelAmplitude_one_one (θ : ℕ → ℝ) :
    posKernelAmplitude θ 1 [1] = θ 0 / 8 := by
  rw [posKernelAmplitude]; simp

/-- Complexity-`1` base value: `U_{1,1}(0; θ) = θ 1 / 8`. -/
@[simp, grind =]
theorem posKernelAmplitude_one_zero (θ : ℕ → ℝ) :
    posKernelAmplitude θ 1 [0] = θ 1 / 8 := by
  rw [posKernelAmplitude]; simp

/-- Normalized base value `U_{0,3}(0, 0, 0; θ) = 1` when `θ 0 = 1`. -/
theorem posKernelAmplitude_zero_three_of_zero_eq_one {θ : ℕ → ℝ} (hθ0 : θ 0 = 1) :
    posKernelAmplitude θ 0 [0, 0, 0] = 1 := by
  rw [posKernelAmplitude_zero_three, hθ0]

/-- Normalized base value `U_{1,1}(1; θ) = 1 / 8` when `θ 0 = 1`. -/
theorem posKernelAmplitude_one_one_of_zero_eq_one {θ : ℕ → ℝ} (hθ0 : θ 0 = 1) :
    posKernelAmplitude θ 1 [1] = 1 / 8 := by
  rw [posKernelAmplitude_one_one, hθ0]

/-- Exact unfolded positive kernel recursion for complexity `h = 2g + n - 2 ≥ 2` and
`d.sum ≤ 3g - 3 + n`. -/
theorem posKernelAmplitude_rec (θ : ℕ → ℝ) (g d₁ : ℕ) (ds : List ℕ)
    (hge : 4 ≤ 2 * g + (d₁ :: ds).length)
    (hdim : (d₁ :: ds).sum + 3 ≤ 3 * g + (d₁ :: ds).length) :
    let m : ℕ := 3 * g + (d₁ :: ds).length - 3 - (d₁ :: ds).sum
    posKernelAmplitude θ g (d₁ :: ds) =
      (∑ j : Fin ds.length,
          ((2 * (ds[j.1]'j.2) + 1 : ℕ) : ℝ) *
            ∑ ℓ ∈ Finset.range (m + 1),
              if 1 ≤ d₁ + ds[j.1]'j.2 + ℓ then
                θ ℓ * posKernelAmplitude θ g
                  ((d₁ + ds[j.1]'j.2 + ℓ - 1) :: ds.eraseIdx j.1)
              else 0) +
        (1 / 2 : ℝ) *
          (∑ ℓ ∈ Finset.range (m + 1),
            θ ℓ *
              if 2 ≤ d₁ + ℓ then
                ∑ u ∈ Finset.range (d₁ + ℓ - 1),
                  (if 1 ≤ g then
                    posKernelAmplitude θ (g - 1) (u :: (d₁ + ℓ - 2 - u) :: ds)
                  else 0)
              else 0) +
        (1 / 2 : ℝ) *
          (∑ ℓ ∈ Finset.range (m + 1),
            θ ℓ *
              if 2 ≤ d₁ + ℓ then
                ∑ u ∈ Finset.range (d₁ + ℓ - 1),
                  ∑ g₁ ∈ Finset.range (g + 1),
                    ∑ T : Finset (Fin ds.length),
                      posKernelAmplitude θ g₁ (u :: listSubseq ds T) *
                        posKernelAmplitude θ (g - g₁)
                          ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ)
              else 0) := by
  intro m
  have hnot_stab : ¬ (2 * g + (d₁ :: ds).length ≤ 2) := by omega
  have hnot_dim : ¬ (3 * g + (d₁ :: ds).length < (d₁ :: ds).sum + 3) := by omega
  have hnot_one : 2 * g + (d₁ :: ds).length ≠ 3 := by omega
  rw [posKernelAmplitude, dite_eq_right hnot_stab, dite_eq_right hnot_dim]
  dsimp only
  rw [dite_eq_right hnot_one]
  change _ + (1 / 2 : ℝ) * (∑ ℓ ∈ Finset.range (m + 1), _) = _
  rw [add_assoc]
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← mul_add]
  congr 1
  by_cases h2 : 2 ≤ d₁ + ℓ
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [dite_eq_ite]
    congr 1
    rw [Finset.sum_attach (Finset.range (g + 1)) (fun g₁ ↦
      ∑ T : Finset (Fin ds.length),
        if 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1) then
          posKernelAmplitude θ g₁ (u :: listSubseq ds T) *
            posKernelAmplitude θ (g - g₁) ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ)
        else 0)]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hsp : 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1)
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsp hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsp]
      symm; push Not at hsp
      by_cases hL : 3 ≤ 2 * g₁ + (T.card + 1)
      · have hr0 : posKernelAmplitude θ (g - g₁) ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
          posKernelAmplitude_of_unstable θ (by simp; omega)
        rw [hr0, mul_zero]
      · have hl0 : posKernelAmplitude θ g₁ (u :: listSubseq ds T) = 0 :=
          posKernelAmplitude_of_unstable θ (by simp; omega)
        rw [hl0, zero_mul]
  · simp [h2]

private lemma card_add_card_compl_fin {n : ℕ} (T : Finset (Fin n)) :
    T.card + Tᶜ.card = n := by
  have h := Finset.card_add_card_compl T
  rwa [Fintype.card_fin] at h

private lemma posKernelAmplitude_ind (P : ℕ → List ℕ → Prop)
    (h_unstable : ∀ g d, 2 * g + d.length ≤ 2 → P g d)
    (h_gt : ∀ g d, 3 * g + d.length < d.sum + 3 → P g d)
    (h_nil : ∀ g, P g [])
    (h_03 : P 0 [0, 0, 0])
    (h_11 : P 1 [1])
    (h_10 : P 1 [0])
    (h_step : ∀ g d₁ ds,
      4 ≤ 2 * g + (d₁ :: ds).length →
      (d₁ :: ds).sum + 3 ≤ 3 * g + (d₁ :: ds).length →
      (∀ g' d', 2 * g' + d'.length - 2 < 2 * g + (d₁ :: ds).length - 2 → P g' d') →
      P g (d₁ :: ds)) :
    ∀ g d, P g d := by
  intro g d
  suffices ∀ h : ℕ, ∀ g d, 2 * g + d.length - 2 = h → P g d from
    this (2 * g + d.length - 2) g d rfl
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro g d hh
    by_cases hstab : 2 * g + d.length ≤ 2
    · exact h_unstable g d hstab
    · by_cases hdim : 3 * g + d.length < d.sum + 3
      · exact h_gt g d hdim
      · cases d with
        | nil => exact h_nil g
        | cons d₁ ds =>
          by_cases h1 : 2 * g + (d₁ :: ds).length = 3
          · rcases (by simp at h1; omega : g = 0 ∨ g = 1) with rfl | rfl
            · rcases ds with _ | ⟨d₂, _ | ⟨d₃, _ | ⟨_, _⟩⟩⟩ <;> simp at h1 hdim
              have hd1 : d₁ = 0 := by omega
              have hd2 : d₂ = 0 := by omega
              have hd3 : d₃ = 0 := by omega
              subst hd1 hd2 hd3; exact h_03
            · rcases ds with _ | ⟨_, _⟩
              · simp at hdim
                rcases (by omega : d₁ = 0 ∨ d₁ = 1) with rfl | rfl
                · exact h_10
                · exact h_11
              · simp at h1; omega
          · exact h_step g d₁ ds (by omega) (by omega) fun g' d' hlt ↦
              ih (2 * g' + d'.length - 2) (by omega) g' d' rfl

/-- Nonnegativity of `posKernelAmplitude` when all kernel coefficients satisfy `0 ≤ θ ℓ`. -/
theorem posKernelAmplitude_nonneg {θ : ℕ → ℝ} (hθ : ∀ ℓ, 0 ≤ θ ℓ) (g : ℕ) (d : List ℕ) :
    0 ≤ posKernelAmplitude θ g d := by
  refine posKernelAmplitude_ind (fun g d ↦ 0 ≤ posKernelAmplitude θ g d)
    (fun g d h ↦ by rw [posKernelAmplitude_of_unstable θ h])
    (fun g d h ↦ by rw [posKernelAmplitude_of_sum_gt θ h])
    (fun g ↦ by rw [posKernelAmplitude_nil])
    (by rw [posKernelAmplitude_zero_three]; exact hθ 0)
    (by rw [posKernelAmplitude_one_one]; exact div_nonneg (hθ 0) (by norm_num))
    (by rw [posKernelAmplitude_one_zero]; exact div_nonneg (hθ 1) (by norm_num))
    (fun g d₁ ds hge hdim ih ↦ ?_) g d
  have hlen : (d₁ :: ds).length = ds.length + 1 := rfl
  rw [posKernelAmplitude_rec θ g d₁ ds hge hdim]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun ℓ _ ↦ ?_)
    by_cases h1' : 1 ≤ d₁ + ds[j.1]'j.2 + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1' hc]
      refine mul_nonneg (hθ ℓ) (ih g _ ?_)
      have hj := j.2; simp [List.length_eraseIdx, hj]; omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1']
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hθ ℓ) ?_)
    by_cases h2 : 2 ≤ d₁ + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      by_cases hg1 : 1 ≤ g
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc]
        exact ih (g - 1) _ (by simp; omega)
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hθ ℓ) ?_)
    by_cases h2 : 2 ≤ d₁ + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
      refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun g₁ hg₁ ↦
        Finset.sum_nonneg fun T _ ↦ ?_
      have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
      have hTc := card_add_card_compl_fin T
      by_cases hsp : 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1)
      · exact mul_nonneg (ih g₁ _ (by simp; omega)) (ih (g - g₁) _ (by simp; omega))
      · push Not at hsp
        by_cases hL : 3 ≤ 2 * g₁ + (T.card + 1)
        · have hr0 : posKernelAmplitude θ (g - g₁) ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
            posKernelAmplitude_of_unstable θ (by simp; omega)
          rw [hr0, mul_zero]
        · have hl0 : posKernelAmplitude θ g₁ (u :: listSubseq ds T) = 0 :=
            posKernelAmplitude_of_unstable θ (by simp; omega)
          rw [hl0, zero_mul]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]

/-- Pointwise monotonicity of `posKernelAmplitude` in nonnegative kernel coefficients `θ`. -/
theorem posKernelAmplitude_mono_theta {θ₁ θ₂ : ℕ → ℝ} (hθ₁ : ∀ ℓ, 0 ≤ θ₁ ℓ)
    (hle : ∀ ℓ, θ₁ ℓ ≤ θ₂ ℓ) (g : ℕ) (d : List ℕ) :
    posKernelAmplitude θ₁ g d ≤ posKernelAmplitude θ₂ g d := by
  have hθ₂ : ∀ ℓ, 0 ≤ θ₂ ℓ := fun ℓ ↦ le_trans (hθ₁ ℓ) (hle ℓ)
  refine posKernelAmplitude_ind (fun g d ↦ posKernelAmplitude θ₁ g d ≤ posKernelAmplitude θ₂ g d)
    (fun g d h ↦ by rw [posKernelAmplitude_of_unstable θ₁ h, posKernelAmplitude_of_unstable θ₂ h])
    (fun g d h ↦ by rw [posKernelAmplitude_of_sum_gt θ₁ h, posKernelAmplitude_of_sum_gt θ₂ h])
    (fun g ↦ by rw [posKernelAmplitude_nil, posKernelAmplitude_nil])
    (by rw [posKernelAmplitude_zero_three, posKernelAmplitude_zero_three]; exact hle 0)
    (by
      rw [posKernelAmplitude_one_one, posKernelAmplitude_one_one]
      exact div_le_div_of_nonneg_right (hle 0) (by norm_num))
    (by
      rw [posKernelAmplitude_one_zero, posKernelAmplitude_one_zero]
      exact div_le_div_of_nonneg_right (hle 1) (by norm_num))
    (fun g d₁ ds hge hdim ih ↦ ?_) g d
  have hlen : (d₁ :: ds).length = ds.length + 1 := rfl
  rw [posKernelAmplitude_rec θ₁ g d₁ ds hge hdim, posKernelAmplitude_rec θ₂ g d₁ ds hge hdim]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
    by_cases h1' : 1 ≤ d₁ + ds[j.1]'j.2 + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1' hc, ite_eq_left_iff.mpr fun hc ↦ absurd h1' hc]
      refine mul_le_mul (hle ℓ) (ih g _ ?_) (posKernelAmplitude_nonneg hθ₁ _ _) (hθ₂ ℓ)
      have hj := j.2; simp [List.length_eraseIdx, hj]; omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1', ite_eq_right_iff.mpr fun hc ↦ absurd hc h1']
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by norm_num)
    refine mul_le_mul (hle ℓ) ?_ ?_ (hθ₂ ℓ)
    · by_cases h2 : 2 ≤ d₁ + ℓ
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases hg1 : 1 ≤ g
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc]
          exact ih (g - 1) _ (by simp; omega)
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
    · by_cases h2 : 2 ≤ d₁ + ℓ
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
        refine Finset.sum_nonneg fun u _ ↦ ?_
        by_cases hg1 : 1 ≤ g
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc]
          exact posKernelAmplitude_nonneg hθ₁ _ _
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by norm_num)
    refine mul_le_mul (hle ℓ) ?_ ?_ (hθ₂ ℓ)
    · by_cases h2 : 2 ≤ d₁ + ℓ
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun g₁ hg₁ ↦
          Finset.sum_le_sum fun T _ ↦ ?_
        have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
        have hTc := card_add_card_compl_fin T
        by_cases hsp : 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1)
        · exact mul_le_mul (ih g₁ _ (by simp; omega)) (ih (g - g₁) _ (by simp; omega))
            (posKernelAmplitude_nonneg hθ₁ _ _) (posKernelAmplitude_nonneg hθ₂ _ _)
        · push Not at hsp
          by_cases hL : 3 ≤ 2 * g₁ + (T.card + 1)
          · have hr1 : posKernelAmplitude θ₁ (g - g₁)
                ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
              posKernelAmplitude_of_unstable θ₁ (by simp; omega)
            have hr2 : posKernelAmplitude θ₂ (g - g₁)
                ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
              posKernelAmplitude_of_unstable θ₂ (by simp; omega)
            rw [hr1, hr2, mul_zero, mul_zero]
          · have hl1 : posKernelAmplitude θ₁ g₁ (u :: listSubseq ds T) = 0 :=
              posKernelAmplitude_of_unstable θ₁ (by simp; omega)
            have hl2 : posKernelAmplitude θ₂ g₁ (u :: listSubseq ds T) = 0 :=
              posKernelAmplitude_of_unstable θ₂ (by simp; omega)
            rw [hl1, hl2, zero_mul, zero_mul]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
    · by_cases h2 : 2 ≤ d₁ + ℓ
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
        exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun g₁ _ ↦
          Finset.sum_nonneg fun T _ ↦
            mul_nonneg (posKernelAmplitude_nonneg hθ₁ _ _) (posKernelAmplitude_nonneg hθ₁ _ _)
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]

/-- Exact degree-`h` homogeneity of `posKernelAmplitude` under scaling `θ ↦ c * θ`, where
`h = 2 * g + d.length - 2` is the complexity. -/
theorem posKernelAmplitude_scale_theta (θ : ℕ → ℝ) (c : ℝ) (g : ℕ) (d : List ℕ) :
    posKernelAmplitude (fun ℓ ↦ c * θ ℓ) g d =
      c ^ (2 * g + d.length - 2) * posKernelAmplitude θ g d := by
  refine posKernelAmplitude_ind
    (fun g d ↦ posKernelAmplitude (fun ℓ ↦ c * θ ℓ) g d =
      c ^ (2 * g + d.length - 2) * posKernelAmplitude θ g d)
    (fun g d h ↦ by
      rw [posKernelAmplitude_of_unstable _ h, posKernelAmplitude_of_unstable _ h, mul_zero])
    (fun g d h ↦ by
      rw [posKernelAmplitude_of_sum_gt _ h, posKernelAmplitude_of_sum_gt _ h, mul_zero])
    (fun g ↦ by rw [posKernelAmplitude_nil, posKernelAmplitude_nil, mul_zero])
    (by rw [posKernelAmplitude_zero_three, posKernelAmplitude_zero_three]; simp)
    (by rw [posKernelAmplitude_one_one, posKernelAmplitude_one_one]; simp; ring)
    (by rw [posKernelAmplitude_one_zero, posKernelAmplitude_one_zero]; simp; ring)
    (fun g d₁ ds hge hdim ih ↦ ?_) g d
  have hlen : (d₁ :: ds).length = ds.length + 1 := rfl
  set h : ℕ := 2 * g + (d₁ :: ds).length - 2
  have hpow : c ^ h = c * c ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
  rw [posKernelAmplitude_rec (fun ℓ ↦ c * θ ℓ) g d₁ ds hge hdim,
    posKernelAmplitude_rec θ g d₁ ds hge hdim, hpow, mul_add, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (c * c ^ (h - 1)), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1' : 1 ≤ d₁ + ds[j.1]'j.2 + ℓ
    · have hj := j.2
      have hch : 2 * g + ((d₁ + ds[j.1]'j.2 + ℓ - 1) :: ds.eraseIdx j.1).length - 2 = h - 1 := by
        simp [List.length_eraseIdx, hj]; omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1' hc, ite_eq_left_iff.mpr fun hc ↦ absurd h1' hc,
        ih g _ (by omega), hch]
      ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1',
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h1', mul_zero]
  · rw [← mul_assoc, mul_comm (c * c ^ (h - 1)), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h2 : 2 ≤ d₁ + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
      have hinner :
          (∑ u ∈ Finset.range (d₁ + ℓ - 1),
            if 1 ≤ g then
              posKernelAmplitude (fun ℓ ↦ c * θ ℓ) (g - 1) (u :: (d₁ + ℓ - 2 - u) :: ds)
            else 0) =
          c ^ (h - 1) *
            (∑ u ∈ Finset.range (d₁ + ℓ - 1),
              if 1 ≤ g then posKernelAmplitude θ (g - 1) (u :: (d₁ + ℓ - 2 - u) :: ds) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hg1 : 1 ≤ g
        · have hch : 2 * (g - 1) + (u :: (d₁ + ℓ - 2 - u) :: ds).length - 2 = h - 1 := by
            simp; omega
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd hg1 hc, ih (g - 1) _ (by omega), hch]
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hg1, mul_zero]
      rw [hinner]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]; ring
  · rw [← mul_assoc, mul_comm (c * c ^ (h - 1)), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h2 : 2 ≤ d₁ + ℓ
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
      have hinner :
          (∑ u ∈ Finset.range (d₁ + ℓ - 1),
            ∑ g₁ ∈ Finset.range (g + 1),
              ∑ T : Finset (Fin ds.length),
                posKernelAmplitude (fun ℓ ↦ c * θ ℓ) g₁ (u :: listSubseq ds T) *
                  posKernelAmplitude (fun ℓ ↦ c * θ ℓ) (g - g₁)
                    ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ)) =
          c ^ (h - 1) *
            (∑ u ∈ Finset.range (d₁ + ℓ - 1),
              ∑ g₁ ∈ Finset.range (g + 1),
                ∑ T : Finset (Fin ds.length),
                  posKernelAmplitude θ g₁ (u :: listSubseq ds T) *
                    posKernelAmplitude θ (g - g₁) ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hg1_lt : g₁ < g + 1 := Finset.mem_range.mp hg₁
        have hTc := card_add_card_compl_fin T
        by_cases hsp : 3 ≤ 2 * g₁ + (T.card + 1) ∧ 3 ≤ 2 * (g - g₁) + (Tᶜ.card + 1)
        · have h1l : 2 * g₁ + (u :: listSubseq ds T).length - 2 < h := by simp; omega
          have h2l : 2 * (g - g₁) + ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ).length - 2 < h := by
            simp; omega
          have hsum_h :
              (2 * g₁ + (u :: listSubseq ds T).length - 2) +
                (2 * (g - g₁) + ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ).length - 2) = h - 1 := by
            simp; omega
          rw [ih g₁ _ h1l, ih (g - g₁) _ h2l, ← hsum_h, pow_add]; ring
        · push Not at hsp
          by_cases hL : 3 ≤ 2 * g₁ + (T.card + 1)
          · have hr1 : posKernelAmplitude (fun ℓ ↦ c * θ ℓ) (g - g₁)
                ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
              posKernelAmplitude_of_unstable _ (by simp; omega)
            have hr2 : posKernelAmplitude θ (g - g₁)
                ((d₁ + ℓ - 2 - u) :: listSubseq ds Tᶜ) = 0 :=
              posKernelAmplitude_of_unstable _ (by simp; omega)
            rw [hr1, hr2, mul_zero, mul_zero, mul_zero]
          · have hl1 : posKernelAmplitude (fun ℓ ↦ c * θ ℓ) g₁ (u :: listSubseq ds T) = 0 :=
              posKernelAmplitude_of_unstable _ (by simp; omega)
            have hl2 : posKernelAmplitude θ g₁ (u :: listSubseq ds T) = 0 :=
              posKernelAmplitude_of_unstable _ (by simp; omega)
            rw [hl1, hl2, zero_mul, zero_mul, mul_zero]
      rw [hinner]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]; ring

/-- Complexity-`2` genus-zero evaluation: `U_{0,4}(0, 0, 0, 0; θ) = 3 * θ 0 * θ 1`. -/
theorem posKernelAmplitude_zero_four_zero (θ : ℕ → ℝ) :
    posKernelAmplitude θ 0 [0, 0, 0, 0] = 3 * θ 0 * θ 1 := by
  rw [posKernelAmplitude_rec θ 0 0 [0, 0, 0] (by simp) (by simp)]
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  have hm : (∑ j : Fin 3,
      ((2 * ([0, 0, 0][j.1]'j.2) + 1 : ℕ) : ℝ) *
        ((if 1 ≤ [0, 0, 0][j.1]'j.2 then
            θ 0 * posKernelAmplitude θ 0 (([0, 0, 0][j.1]'j.2 - 1) :: [0, 0, 0].eraseIdx j.1)
          else 0) +
          if 1 ≤ [0, 0, 0][j.1]'j.2 + 1 then
            θ 1 * posKernelAmplitude θ 0 (([0, 0, 0][j.1]'j.2 + 1 - 1) :: [0, 0, 0].eraseIdx j.1)
          else 0)) = 3 * θ 0 * θ 1 := by
    rw [Fin.sum_univ_three]
    simp [posKernelAmplitude_zero_three]
    ring
  simpa using hm

/-- Complexity-`2` genus-one evaluation exercising both merge and nonseparating terms:
`U_{1,2}(2, 0; θ) = (5 / 8) * (θ 0)^2`. -/
theorem posKernelAmplitude_one_two_zero (θ : ℕ → ℝ) :
    posKernelAmplitude θ 1 [2, 0] = 5 / 8 * θ 0 ^ 2 := by
  rw [posKernelAmplitude_rec θ 1 2 [0] (by simp) (by simp)]
  have hm0 : 3 * 1 + ([2, 0] : List ℕ).length - 3 - ([2, 0] : List ℕ).sum = 0 := by decide
  rw [hm0]
  have hsep0 :
      ∑ g₁ ∈ Finset.range (1 + 1),
        ∑ T : Finset (Fin ([0] : List ℕ).length),
          posKernelAmplitude θ g₁ (0 :: listSubseq [0] T) *
            posKernelAmplitude θ (1 - g₁) (0 :: listSubseq [0] Tᶜ) = 0 := by
    refine Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
    have hg1_lt : g₁ < 2 := Finset.mem_range.mp hg₁
    have hTle : T.card ≤ 1 := le_trans (Finset.card_le_univ T) (by decide)
    have hTcle : Tᶜ.card ≤ 1 := le_trans (Finset.card_le_univ Tᶜ) (by decide)
    rcases (by omega : g₁ = 0 ∨ g₁ = 1) with rfl | rfl
    · have hl0 : posKernelAmplitude θ 0 (0 :: listSubseq [0] T) = 0 :=
        posKernelAmplitude_of_unstable θ (by simp; omega)
      rw [hl0, zero_mul]
    · have hr0 : posKernelAmplitude θ (1 - 1) (0 :: listSubseq [0] Tᶜ) = 0 :=
        posKernelAmplitude_of_unstable θ (by simp; omega)
      rw [hr0, mul_zero]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, hsep0, mul_zero, add_zero]
  change (∑ j : Fin 1,
      ((2 * ([0][j.1]'j.2) + 1 : ℕ) : ℝ) *
        if 1 ≤ 2 + [0][j.1]'j.2 then
          θ 0 * posKernelAmplitude θ 1 ((2 + [0][j.1]'j.2 - 1) :: [0].eraseIdx j.1)
        else 0) +
    1 / 2 * (θ 0 * posKernelAmplitude θ 0 [0, 0, 0]) = 5 / 8 * θ 0 ^ 2
  rw [Fin.sum_univ_one]
  simp [posKernelAmplitude_one_one, posKernelAmplitude_zero_three]
  ring

/-! ### 4. Mixed $\kappa_1$--$\psi$ Weil--Petersson Intersection Brackets -/

/-- Mixed $\kappa_1$--$\psi$ Weil--Petersson intersection bracket `[τ_{d_1} ⋯ τ_{d_n}]_{g,n}`
defined via the Kaufmann--Manin--Zagier / Manin--Zograf pure-$\psi$ transform at background
weights `t_k = (-1)^k / (k - 1)!` and dilaton parameter `a = 1`. -/
noncomputable def wpMixedBracket (g : ℕ) (d : Multiset ℕ) : ℝ :=
  (4 : ℝ) ^ d.sum * (2 * Real.pi ^ 2) ^ (3 * g + d.card - 3 - d.sum) *
    shiftedPsiAmplitude (fun k ↦ (-1 : ℝ) ^ k / ((k - 1).factorial : ℝ)) 1 g d

/-- Definitional unfolding of `wpMixedBracket`. -/
theorem wpMixedBracket_def (g : ℕ) (d : Multiset ℕ) :
    wpMixedBracket g d =
      (4 : ℝ) ^ d.sum * (2 * Real.pi ^ 2) ^ (3 * g + d.card - 3 - d.sum) *
        shiftedPsiAmplitude (fun k ↦ (-1 : ℝ) ^ k / ((k - 1).factorial : ℝ)) 1 g d := by rfl

/-- Unstable vanishing for mixed $\kappa_1$--$\psi$ Weil--Petersson brackets. -/
@[simp, grind =]
theorem wpMixedBracket_of_unstable {g : ℕ} {d : Multiset ℕ} (h : 2 * g + d.card ≤ 2) :
    wpMixedBracket g d = 0 := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_of_unstable _ _ h, mul_zero]

/-- Out-of-dimension vanishing for mixed $\kappa_1$--$\psi$ Weil--Petersson brackets. -/
@[simp, grind =]
theorem wpMixedBracket_of_sum_gt {g : ℕ} {d : Multiset ℕ} (h : 3 * g + d.card < d.sum + 3) :
    wpMixedBracket g d = 0 := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_of_sum_gt _ _ h, mul_zero]

/-- Top-degree pure-$\psi$ reduction for mixed $\kappa_1$--$\psi$ brackets when
`d.sum + 3 = 3 * g + d.card`. -/
theorem wpMixedBracket_of_sum_eq {g : ℕ} {d : Multiset ℕ} (hstab : 3 ≤ 2 * g + d.card)
    (hdim : d.sum + 3 = 3 * g + d.card) :
    wpMixedBracket g d = (4 : ℝ) ^ d.sum * (wittenKontsevichWeightedPsi g d : ℝ) := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_of_sum_eq _ _ hstab hdim]
  have hm : 3 * g + d.card - 3 - d.sum = 0 := by omega
  rw [hm, pow_zero, mul_one, one_pow, div_one]

/-- Genus-zero three-point mixed bracket evaluation: `[τ_0^3]_{0,3} = 1`. -/
@[simp, grind =]
theorem wpMixedBracket_zero_three : wpMixedBracket 0 (0 ::ₘ 0 ::ₘ {0}) = 1 := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_zero_three]
  norm_num

/-- Genus-one one-point degree-`1` mixed bracket evaluation: `[τ_1]_{1,1} = 1 / 2`. -/
@[simp, grind =]
theorem wpMixedBracket_one_one_one : wpMixedBracket 1 {1} = 1 / 2 := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_one_one_one]
  norm_num

/-- Genus-one one-point degree-`0` mixed bracket evaluation: `[τ_0]_{1,1} = π^2 / 12`. -/
@[simp, grind =]
theorem wpMixedBracket_one_one_zero : wpMixedBracket 1 {0} = Real.pi ^ 2 / 12 := by
  rw [wpMixedBracket_def, shiftedPsiAmplitude_one_one_zero]
  norm_num [Nat.factorial]
  ring

end PaperLib.AlgebraicGeometry
