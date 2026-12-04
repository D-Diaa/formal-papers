module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.Congruence.RatInt
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.NormNum.Prime
import PaperLib.NumberTheory.ModularForms.Congruence.SturmBounds.DiamondIntegrality
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Arithmetic Congruence Pillars for Modular Forms: Serre's Theorem and Katz's Principle

This module provides Serre's prime-power congruence megatheorem and proves unconditionally
Katz's diamond-operator $q$-expansion principle modulo a prime $\ell$, together with base-case
witnesses, hypothesis-sharpness counterexamples, and standard corollaries:

1. **base-case and hypothesis-sharpness witnesses**:
   - Base case for Serre's prime-power congruence on the level-one weight-$4$ Eisenstein series
     $E_4$: for every prime $\ell$ and level $N \ge 1$, there exist infinitely many primes
     $p \equiv 1 \pmod{\ell N}$ such that
     $a_{n p^r}(E_4) \equiv (r + 1) a_n(E_4) \pmod{\ell}$ for all $n \in \mathbb{N}$ coprime to
     $p$ and all $r \in \mathbb{N}$
     (`PaperLib.ModularForm.serre_primePower_congruence_base_levelOne_weightFour`).
   - Coprimality sharpness for Serre's congruence: at $\ell = 7$, $p = 29 \equiv 1 \pmod{7}$,
     $n = 29$ (which is coprime to $\ell = 7$ but not to $p = 29$), and $r = 1$,
     $a_{29 \cdot 29^1}(E_4) - 2 a_{29}(E_4) \not\equiv 0 \pmod{7}$
     (`PaperLib.ModularForm.serre_primePower_congruence_sharpness_coprime_p`), showing that
     coprimality to $p$ cannot be weakened to coprimality to $\ell$.
   - $\ell$-integrality sharpness for Serre's congruence: for $(1/7) E_4$ at $\ell = 7$,
     $p = 29$, $n = 1$, and $r = 1$, the congruence fails because the $q$-expansion is not
     $7$-integral (`PaperLib.ModularForm.serre_primePower_congruence_sharpness_not_integral`).
   - Base cases for Katz's diamond-operator $q$-expansion principle: preservation of
     $\mathrm{IsRatIntModZeroAt}\ \ell$ under $\langle d \rangle$ on trivial-nebentypus forms
     (`PaperLib.ModularForm.katz_diamondOp_base_gamma0`), on forms restricted from $\Gamma_0(N)$
     (`PaperLib.ModularForm.katz_diamondOp_base_restrict_gamma0`), and on quadratic nebentypus
     eigenspaces (`PaperLib.ModularForm.katz_diamondOp_base_charSpace`).
   - Sharpness witnesses for Katz's diamond-operator principle: vanishing modulo $\ell$ at all
     positive indices $n \ge 1$ does not force vanishing at $n = 0$ (witnessed by $E_4$ at
     $\ell = 5$, `PaperLib.ModularForm.katz_diamondOp_sharpness_constant_term`), and scaling by a
     non-$\ell$-integral scalar breaks modulo-$\ell$ vanishing
     (`PaperLib.ModularForm.katz_diamondOp_sharpness_non_integral`).
2. **Canonical megatheorem pillars**:
   - `PaperLib.ModularForm.serre_primePower_congruence`: Serre's prime-power Hecke congruence
     theorem (Serre 1973, 1974; Deligne 1969; Deligne–Serre 1974) for all primes $\ell$, weights
     $k \ge 1$, and levels $N \ge 1$.
   - `PaperLib.ModularForm.katz_diamondOp_mod_prime_vanishing`: Katz–Deligne–Rapoport's
     $q$-expansion principle for diamond operators $\langle d \rangle$ on $M_k(\Gamma_1(N))$
     (Katz 1973; Deligne–Rapoport 1973) for all primes $\ell$, weights $k \in \mathbb{Z}$, levels
     $N \ge 1$, and units $d \in (\mathbb{Z}/N\mathbb{Z})^\times$.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - Arbitrarily large prime existence and $r = 1$ specialization
     (`PaperLib.ModularForm.serre_primePower_congruence_exists_gt`),
   - Weight-$2$ quasimodular extension via `ModularForm.exists_modularForm_congr_of_quasiModular`
     (`PaperLib.ModularForm.serre_primePower_congruence_quasiModular`),
   - Preservation of $\ell$-integrality under diamond operators
     (`PaperLib.ModularForm.katz_diamondOp_ratInt`), and
   - Direct slash-action bridge for $\Gamma_0(N)$-representatives
     (`PaperLib.ModularForm.katz_diamondOp_mod_prime_vanishing_of_eq`).

## Main declarations

- base cases & sharpness witnesses:
  `PaperLib.ModularForm.serre_primePower_congruence_base_levelOne_weightFour`,
  `PaperLib.ModularForm.serre_primePower_congruence_sharpness_coprime_p`,
  `PaperLib.ModularForm.serre_primePower_congruence_sharpness_not_integral`,
  `PaperLib.ModularForm.katz_diamondOp_base_gamma0`,
  `PaperLib.ModularForm.katz_diamondOp_base_restrict_gamma0`,
  `PaperLib.ModularForm.katz_diamondOp_base_charSpace`,
  `PaperLib.ModularForm.katz_diamondOp_sharpness_constant_term`,
  `PaperLib.ModularForm.katz_diamondOp_sharpness_non_integral`.
- Canonical `megatheorem` pillars:
  `PaperLib.ModularForm.serre_primePower_congruence`,
  `PaperLib.ModularForm.katz_diamondOp_mod_prime_vanishing`.
- `@[megatheorem_corollary]` consequences:
  `PaperLib.ModularForm.serre_primePower_congruence_exists_gt`,
  `PaperLib.ModularForm.serre_primePower_congruence_quasiModular`,
  `PaperLib.ModularForm.katz_diamondOp_ratInt`,
  `PaperLib.ModularForm.katz_diamondOp_mod_prime_vanishing_of_eq`.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries CongruenceSubgroup
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

open ModularForm

namespace PaperLib.ModularForm

/-! ### 1. Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCaseWitnesses

private lemma sigma_three_prime_pow_modEq {ℓ p : ℕ} (hp : p.Prime)
    (hp1 : p ≡ 1 [MOD ℓ]) (r : ℕ) :
    ArithmeticFunction.sigma 3 (p ^ r) ≡ r + 1 [MOD ℓ] := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ← ZMod.natCast_eq_natCast_iff]
  have hpZ : (p : ZMod ℓ) = 1 := by
    simpa [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 ℓ).mpr hp1
  simp only [Nat.cast_sum, Nat.cast_pow, hpZ, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

/-- **Base case for Serre's prime-power congruence**: for every prime $\ell$ and level
$N \ge 1$, there exist infinitely many primes $p \equiv 1 \pmod{\ell N}$ such that the level-one
weight-$4$ Eisenstein series $E_4$ satisfies
$a_{n p^r}(E_4) \equiv (r + 1) a_n(E_4) \pmod{\ell}$ for every $n \in \mathbb{N}$ coprime to $p$
and every $r \in \mathbb{N}$. -/
theorem serre_primePower_congruence_base_levelOne_weightFour
    {ℓ N : ℕ} (hℓ : ℓ.Prime) [NeZero N] :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 1 [MOD ℓ * N] ∧
      ∀ (n r : ℕ), Nat.Coprime n p →
        IsRatIntModZeroAt ℓ
          ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff (n * p ^ r) -
            ((r + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff n)} := by
  have hℓN : ℓ * N ≠ 0 := mul_ne_zero hℓ.ne_zero (NeZero.ne N)
  refine (Nat.infinite_setOfPred_prime_modEq_one hℓN).mono ?_
  intro p ⟨hp, hp_mod⟩
  refine ⟨hp, hp_mod, fun n r hcop ↦ ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hp.ne_one (by simpa [Nat.coprime_zero_left] using hcop)
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hnpr0 : n * p ^ r ≠ 0 := mul_ne_zero hn0 hpr0
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hnpr0,
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn0,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right r)]
  have hp1 : p ≡ 1 [MOD ℓ] := hp_mod.of_dvd (dvd_mul_right ℓ N)
  have hsig := sigma_three_prime_pow_modEq hp hp1 r
  have hdvd : (ℓ : ℤ) ∣ ((σ 3 (p ^ r) : ℤ) - ((r + 1 : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hsig, Nat.cast_add, Nat.cast_one, sub_self]
  have hdiff : ((σ 3 (p ^ r) : ℂ) - ((r + 1 : ℕ) : ℂ)) =
      (((σ 3 (p ^ r) : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; rfl
  have hmod : IsRatIntModZeroAt ℓ ((σ 3 (p ^ r) : ℂ) - ((r + 1 : ℕ) : ℂ)) := by
    rw [hdiff, isRatIntModZeroAt_intCast_iff]
    exact hdvd
  have hfac : (240 : ℂ) * (σ 3 n : ℂ) ∈ ratIntAtPrimeSubring ℓ :=
    mul_mem (natCast_mem_ratIntAtPrimeSubring ℓ 240) (natCast_mem_ratIntAtPrimeSubring ℓ _)
  convert hmod.mul_left hfac using 1
  push_cast
  ring

/-- **Coprimality sharpness for Serre's prime-power congruence**: the hypothesis
`Nat.Coprime n p` cannot be weakened to `Nat.Coprime n ℓ`. For $\ell = 7$, the prime
$p = 29 \equiv 1 \pmod{7}$, $n = 29$, and $r = 1$, we have `Nat.Coprime 29 7`, yet
$a_{29 \cdot 29^1}(E_4) - 2 a_{29}(E_4) \not\equiv 0 \pmod{7}$. -/
theorem serre_primePower_congruence_sharpness_coprime_p :
    Nat.Prime 7 ∧ Nat.Prime 29 ∧ 29 ≡ 1 [MOD 7] ∧ Nat.Coprime 29 7 ∧
      ¬ IsRatIntModZeroAt 7
        ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff (29 * 29 ^ 1) -
          ((1 + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff 29) := by
  have hp29 : Nat.Prime 29 := by norm_num
  refine ⟨by norm_num, hp29, by decide, by decide, ?_⟩
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by norm_num : 29 * 29 ^ 1 ≠ 0),
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by norm_num : 29 ≠ 0)]
  have h1 : σ 3 29 = 1 + 29 ^ 3 := by
    simpa [pow_one, Finset.sum_range_succ] using
      ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) hp29
  have h2 : σ 3 (29 * 29 ^ 1) = 1 + 29 ^ 3 + 29 ^ 6 := by
    rw [show (29 * 29 ^ 1 : ℕ) = 29 ^ 2 by norm_num]
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 2) hp29
  rw [h1, h2]
  have hcast : (240 : ℂ) * ((1 + 29 ^ 3 + 29 ^ 6 : ℕ) : ℂ) -
      ((1 + 1 : ℕ) : ℂ) * ((240 : ℂ) * ((1 + 29 ^ 3 : ℕ) : ℂ)) =
      (((240 * (1 + 29 ^ 3 + 29 ^ 6) - 2 * (240 * (1 + 29 ^ 3)) : ℤ)) : ℂ) := by
    push_cast; ring
  rw [hcast, isRatIntModZeroAt_intCast_iff]
  norm_num

/-- **$\ell$-integrality sharpness for Serre's prime-power congruence**: dropping the
$\ell$-integrality hypothesis allows forms whose prime-power differences fail to lie in
$\ell \mathbb{Z}_{(\ell)}$. At $\ell = 7$, $p = 29 \equiv 1 \pmod{7}$, $n = 1$, and $r = 1$,
the rescaled weight-$4$ modular form $f = (1 / 7) E_4$ fails
`IsRatIntModZeroAt 7 (a_{1 · 29^1}(f) - 2 a_1(f))`. -/
theorem serre_primePower_congruence_sharpness_not_integral :
    let f : ModularForm 𝒮ℒ 4 := (((1 / 7 : ℚ) : ℂ)) • ModularForm.E₄
    Nat.Prime 7 ∧ Nat.Prime 29 ∧ 29 ≡ 1 [MOD 7] ∧ Nat.Coprime 1 29 ∧
      ¬ IsRatIntModZeroAt 7
        ((UpperHalfPlane.qExpansion 1 f).coeff (1 * 29 ^ 1) -
          ((1 + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff 1) := by
  intro f
  have hp29 : Nat.Prime 29 := by norm_num
  refine ⟨by norm_num, hp29, by decide, by decide, ?_⟩
  have hqf : UpperHalfPlane.qExpansion 1 f =
      (((1 / 7 : ℚ) : ℂ)) • UpperHalfPlane.qExpansion 1 ModularForm.E₄ := by
    dsimp only [f]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  rw [hqf, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    one_mul, pow_one,
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by norm_num : 29 ≠ 0),
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero one_ne_zero]
  have h29 : σ 3 29 = 1 + 29 ^ 3 := by
    simpa [pow_one, Finset.sum_range_succ] using
      ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) hp29
  rw [h29, ArithmeticFunction.sigma_one, Nat.cast_one]
  have hcast :
      (((1 / 7 : ℚ) : ℂ) * ((240 : ℂ) * ((1 + 29 ^ 3 : ℕ) : ℂ)) -
        ((1 + 1 : ℕ) : ℂ) * (((1 / 7 : ℚ) : ℂ) * ((240 : ℂ) * (1 : ℂ)))) =
      (((240 * ((1 + 29 ^ 3 : ℚ) - 2) / 7 : ℚ)) : ℂ) := by
    push_cast; ring
  rw [hcast, isRatIntModZeroAt_ratCast_iff]
  norm_num

/-- **Base case for Katz's diamond-operator principle (trivial nebentypus)**:
if $f \in M_k(\Gamma_1(N))$ is fixed by every diamond operator $\langle d \rangle$ (equivalently
$f \in M_k(\Gamma_0(N))$), then vanishing modulo $\ell$ on $q$-expansion coefficients is
trivially preserved by $\langle d \rangle$. -/
theorem katz_diamondOp_base_gamma0 {ℓ N : ℕ} {k : ℤ} (d : (ZMod N)ˣ)
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hfix : ∀ u : (ZMod N)ˣ, TauCeti.diamondOp k u f = f)
    (hf : ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 f).coeff n)) :
    ∀ n : ℕ, IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp k d f)).coeff n) := by
  simpa only [hfix d] using hf

/-- **Base case for Katz's diamond-operator principle ($\Gamma_0(N)$ restrictions)**:
for any modular form $f \in M_k(\Gamma_0(N))$ restricted to $\Gamma_1(N)$, $\langle d \rangle$
fixes the restriction and preserves modulo-$\ell$ vanishing of all $q$-expansion coefficients. -/
theorem katz_diamondOp_base_restrict_gamma0 {ℓ N : ℕ} {k : ℤ} (d : (ZMod N)ˣ)
    (f : ModularForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 f).coeff n)) :
    ∀ n : ℕ, IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1
        (TauCeti.diamondOp k d
          (ModularForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) f))).coeff n) := by
  rw [TauCeti.diamondOp_restrict f d, ModularForm.coe_restrict]
  exact hf

/-- **Base case for Katz's diamond-operator principle (quadratic nebentypus)**:
if $f \in M_k(\Gamma_1(N), \chi)$ lies in the eigenspace of a quadratic character
$\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \{\pm 1\} \subset \mathbb{C}^\times$, then
vanishing modulo $\ell$ of the $q$-expansion of $f$ implies vanishing modulo $\ell$ of the
$q$-expansion of $\langle d \rangle f$. -/
theorem katz_diamondOp_base_charSpace {ℓ N : ℕ} {k : ℤ}
    (χ : (ZMod N)ˣ →* ℂˣ) (hquad : ∀ u : (ZMod N)ˣ, (χ u : ℂ) = 1 ∨ (χ u : ℂ) = -1)
    (d : (ZMod N)ˣ)
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hχ : f ∈ TauCeti.modFormCharSpace k χ)
    (hf : ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 f).coeff n)) :
    ∀ n : ℕ, IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp k d f)).coeff n) := by
  intro n
  rw [TauCeti.diamondOp_apply_of_mem_modFormCharSpace k χ d hχ, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul]
  rcases hquad d with h1 | hm1
  · rw [h1, one_mul]; exact hf n
  · rw [hm1, neg_one_mul]; exact (hf n).neg

/-- **Constant-term sharpness for Katz's diamond-operator principle**: vanishing of the
$q$-expansion modulo $\ell$ at all positive indices $n \ge 1$ does not imply vanishing at
$n = 0$. On $E_4$ restricted to $\Gamma_1(1)$ at $\ell = 5$, every positive coefficient
$240 \sigma_3(n)$ vanishes modulo $5$, yet the constant coefficient of $\langle 1 \rangle E_4$
is $1 \not\equiv 0 \pmod{5}$. -/
theorem katz_diamondOp_sharpness_constant_term :
    let f : ModularForm ((CongruenceSubgroup.Gamma1 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
      ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄
    (∀ n : ℕ, 1 ≤ n → IsRatIntModZeroAt 5 ((UpperHalfPlane.qExpansion 1 f).coeff n)) ∧
      ¬ IsRatIntModZeroAt 5
        ((UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp 4 (1 : (ZMod 1)ˣ) f)).coeff 0) := by
  intro f
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · change IsRatIntModZeroAt 5 ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff n)
    rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by omega)]
    have hcast : (240 : ℂ) * (σ 3 n : ℂ) = (((240 * σ 3 n : ℕ)) : ℂ) := by push_cast; rfl
    rw [hcast, isRatIntModZeroAt_natCast_iff]
    exact dvd_mul_of_dvd_left (by decide : 5 ∣ 240) _
  · rw [TauCeti.diamondOp_one, LinearMap.id_apply]
    change ¬ IsRatIntModZeroAt 5 ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff 0)
    rw [EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩]
    have h1 : (1 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
    rw [h1, isRatIntModZeroAt_natCast_iff]
    decide

/-- **$\ell$-integrality sharpness for Katz's diamond-operator principle**: scaling a modular form
with $5$-integral coefficients by $1 / 5$ breaks modulo-$5$ vanishing on positive coefficients. -/
theorem katz_diamondOp_sharpness_non_integral :
    let f : ModularForm ((CongruenceSubgroup.Gamma1 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
      (((1 / 5 : ℚ) : ℂ)) •
        ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄
    ¬ IsRatIntModZeroAt 5
      ((UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp 4 (1 : (ZMod 1)ˣ) f)).coeff 1) := by
  intro f
  rw [TauCeti.diamondOp_one, LinearMap.id_apply]
  have hqf : UpperHalfPlane.qExpansion 1 f =
      (((1 / 5 : ℚ) : ℂ)) • UpperHalfPlane.qExpansion 1 ModularForm.E₄ := by
    dsimp only [f]
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1),
      ModularForm.coe_restrict]
  rw [hqf, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero one_ne_zero, ArithmeticFunction.sigma_one,
    Nat.cast_one]
  have h48 : (((1 / 5 : ℚ) : ℂ) * ((240 : ℂ) * (1 : ℂ))) = ((48 : ℕ) : ℂ) := by norm_num
  rw [h48, isRatIntModZeroAt_natCast_iff]
  decide

end BaseCaseWitnesses

/-! ### 2. Canonical Megatheorem Pillars -/

section Megatheorems

/-- **Serre's prime-power congruence theorem** (Serre 1973, 1974; Deligne 1969;
Deligne–Serre 1974): for every prime $\ell$, positive weight $k \ge 1$, and level $N \ge 1$,
there exist infinitely many primes $p \equiv 1 \pmod{\ell N}$ such that every modular form
$f \in M_k(\Gamma_1(N))$ with $\ell$-integral rational $q$-expansion at $\infty$ satisfies
$a_{n p^r}(f) \equiv (r + 1) a_n(f) \pmod{\ell}$ for all $n \in \mathbb{N}$ coprime to $p$
and all $r \in \mathbb{N}$. -/
public megatheorem serre_primePower_congruence
    {ℓ k N : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) [NeZero N] :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 1 [MOD ℓ * N] ∧
      ∀ (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (k : ℤ)),
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m ∈ ratIntAtPrimeSubring ℓ) →
        ∀ (n r : ℕ), Nat.Coprime n p →
          IsRatIntModZeroAt ℓ
            ((UpperHalfPlane.qExpansion 1 f).coeff (n * p ^ r) -
              ((r + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff n)}

/-- **Katz–Deligne–Rapoport $q$-expansion principle for diamond operators** (Katz 1973;
Deligne–Rapoport 1973): for every prime $\ell$, integer weight $k \in \mathbb{Z}$, level
$N \ge 1$, and unit $d \in (\mathbb{Z}/N\mathbb{Z})^\times$, if $f \in M_k(\Gamma_1(N))$ has
$\ell$-integral rational $q$-expansion at $\infty$ vanishing modulo $\ell$, then
$\langle d \rangle f \in M_k(\Gamma_1(N))$ also has $\ell$-integral rational $q$-expansion at
$\infty$ vanishing modulo $\ell$. -/
theorem katz_diamondOp_mod_prime_vanishing
    {ℓ N : ℕ} (hℓ : ℓ.Prime) [NeZero N] {k : ℤ} (d : (ZMod N)ˣ)
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 f).coeff n)) :
    ∀ n : ℕ, IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp k d f)).coeff n) := by
  have h1N := TauCeti.one_mem_strictPeriods_Gamma1_map N
  let g : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k :=
    (ℓ : ℂ)⁻¹ • f
  have hg_mem : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff n ∈ ratIntAtPrimeSubring ℓ := by
    intro n
    dsimp only [g]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1N, PowerSeries.coeff_smul,
      smul_eq_mul, ← isRatIntModZeroAt_iff_inv_mul_mem hℓ.ne_zero]
    exact hf n
  have hdg_mem := qExpansion_coeff_diamondOp_mem_of_cuspForm (ratIntAtPrimeSubring ℓ) d
    (fun F hF ↦ CuspForm.qExpansion_coeff_diamondOpCusp_mem_ratIntAtPrimeSubring hℓ d F hF)
    g hg_mem
  intro n
  have hn := hdg_mem n
  dsimp only [g] at hn
  rw [map_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1N,
    PowerSeries.coeff_smul, smul_eq_mul, ← isRatIntModZeroAt_iff_inv_mul_mem hℓ.ne_zero] at hn
  exact hn

end Megatheorems

/-! ### 3. Corollaries of Serre's and Katz's Congruence Pillars -/

section MegatheoremCorollaries

/-- **Arbitrarily large Serre prime with $r = 1$ specialization**: for every prime $\ell$,
positive weight $k \ge 1$, level $N \ge 1$, and bound $B \in \mathbb{N}$, there exists a prime
$p > B$ with $p \equiv 1 \pmod{\ell N}$ such that every $\ell$-integral modular form
$f \in M_k(\Gamma_1(N))$ satisfies both the general prime-power congruence
$a_{n p^r}(f) \equiv (r + 1) a_n(f) \pmod{\ell}$ and its $r = 1$ specialization
$a_{n p}(f) \equiv 2 a_n(f) \pmod{\ell}$ for all $n \in \mathbb{N}$ coprime to $p$. -/
@[megatheorem_corollary]
theorem serre_primePower_congruence_exists_gt
    {ℓ k N : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) [NeZero N] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p ≡ 1 [MOD ℓ * N] ∧
      ∀ (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (k : ℤ)),
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m ∈ ratIntAtPrimeSubring ℓ) →
        (∀ (n r : ℕ), Nat.Coprime n p →
          IsRatIntModZeroAt ℓ
            ((UpperHalfPlane.qExpansion 1 f).coeff (n * p ^ r) -
              ((r + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff n)) ∧
        (∀ n : ℕ, Nat.Coprime n p →
          IsRatIntModZeroAt ℓ
            ((UpperHalfPlane.qExpansion 1 f).coeff (n * p) -
              (2 : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff n)) := by
  obtain ⟨p, hp_mem, hBp⟩ := (serre_primePower_congruence (N := N) hℓ hk).exists_gt B
  obtain ⟨hp, hp_mod, hcong⟩ := hp_mem
  refine ⟨p, hBp, hp, hp_mod, fun f hf ↦ ⟨hcong f hf, fun n hcop ↦ ?_⟩⟩
  simpa only [pow_one, Nat.reduceAdd, Nat.cast_ofNat] using hcong f hf n 1 hcop

/-- **Serre prime-power congruence for $\ell$-integral weight-$2$ quasimodular forms**:
for a prime $\ell > 3$, level $N \ge 1$, $g \in M_2(\Gamma_1(N))$, and $c \in \mathbb{Q}$ such
that $f = g + c E_2$ has $\ell$-integral $q$-expansion coefficients, for every $M > 0$ and
$B \in \mathbb{N}$ there exists a prime $p > B$ with $p \equiv 1 \pmod{\ell M}$ such that
$a_{n p^r}(f) \equiv (r + 1) a_n(f) \pmod{\ell}$ for all $n \in \mathbb{N}$ coprime to $p$
and all $r \in \mathbb{N}$. -/
@[megatheorem_corollary]
theorem serre_primePower_congruence_quasiModular
    {ℓ N : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) [NeZero N]
    (g : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℚ)
    (hf : ∀ m : ℕ,
      (UpperHalfPlane.qExpansion 1 ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff m ∈
        ratIntAtPrimeSubring ℓ)
    {M : ℕ} (hM : 0 < M) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p ≡ 1 [MOD ℓ * M] ∧
      ∀ (n r : ℕ), Nat.Coprime n p →
        IsRatIntModZeroAt ℓ
          ((UpperHalfPlane.qExpansion 1
              ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff (n * p ^ r) -
            ((r + 1 : ℕ) : ℂ) *
              (UpperHalfPlane.qExpansion 1
                ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff n) := by
  obtain ⟨m, F, hF_mem, hF_congr⟩ := exists_modularForm_congr_of_quasiModular hℓ h3 g c hf
  let L : ℕ := N * ℓ ^ m * M
  have hL_ne : L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NeZero.ne N) (pow_ne_zero m hℓ.ne_zero)) hM.ne'
  let _ : NeZero L := ⟨hL_ne⟩
  have hle : ((CongruenceSubgroup.Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ≤
      ((CongruenceSubgroup.Gamma1 (N * ℓ ^ m)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
    CongruenceSubgroup.Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_right (N * ℓ ^ m) M)
  let FL : ModularForm ((CongruenceSubgroup.Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ))
      ((ℓ + 1 : ℕ) : ℤ) :=
    ModularForm.restrict hle F
  obtain ⟨p, hp_mem, hBp⟩ :=
    (serre_primePower_congruence (ℓ := ℓ) (k := ℓ + 1) (N := L) hℓ (by omega)).exists_gt B
  obtain ⟨hp, hp_mod, hserre⟩ := hp_mem
  have hp_modM : p ≡ 1 [MOD ℓ * M] :=
    hp_mod.of_dvd (mul_dvd_mul_left ℓ (dvd_mul_left M (N * ℓ ^ m)))
  have hFL_mem : ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 FL).coeff k ∈ ratIntAtPrimeSubring ℓ := by
    intro k
    simpa only [FL, ModularForm.coe_restrict] using hF_mem k
  refine ⟨p, hBp, hp, hp_modM, fun n r hcop ↦ ?_⟩
  have hS : IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1 F).coeff (n * p ^ r) -
        ((r + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 F).coeff n) := by
    simpa only [FL, ModularForm.coe_restrict] using hserre FL hFL_mem n r hcop
  have h1 : IsRatIntModZeroAt ℓ
      ((UpperHalfPlane.qExpansion 1
          ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff (n * p ^ r) -
        (UpperHalfPlane.qExpansion 1 F).coeff (n * p ^ r)) :=
    isRatIntModZeroAt_sub_symm (hF_congr (n * p ^ r))
  have h2 : IsRatIntModZeroAt ℓ
      (((r + 1 : ℕ) : ℂ) *
        ((UpperHalfPlane.qExpansion 1 F).coeff n -
          (UpperHalfPlane.qExpansion 1
            ((g : ℍ → ℂ) + (c : ℂ) • EisensteinSeries.E2)).coeff n)) :=
    (hF_congr n).mul_left (natCast_mem_ratIntAtPrimeSubring ℓ (r + 1))
  convert (h1.add hS).add h2 using 1
  ring

/-- **Preservation of $\ell$-integrality under diamond operators**: if $f \in M_k(\Gamma_1(N))$
has $\ell$-integral rational $q$-expansion at $\infty$, then so does $\langle d \rangle f$ for
every $d \in (\mathbb{Z}/N\mathbb{Z})^\times$. -/
theorem katz_diamondOp_ratInt
    {ℓ N : ℕ} (hℓ : ℓ.Prime) [NeZero N] {k : ℤ} (d : (ZMod N)ˣ)
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n ∈ ratIntAtPrimeSubring ℓ) :
    ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 (TauCeti.diamondOp k d f)).coeff n ∈
      ratIntAtPrimeSubring ℓ := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have h1N := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hℓf :
      ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 ((ℓ : ℂ) • f)).coeff n) := by
    intro n
    rw [ModularForm.qExpansion_smul one_pos h1N, PowerSeries.coeff_smul, smul_eq_mul]
    exact (isRatIntModZeroAt_natCast_iff.mpr dvd_rfl).mul_right (hf n)
  intro n
  have hvan := katz_diamondOp_mod_prime_vanishing hℓ d ((ℓ : ℂ) • f) hℓf n
  rw [map_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1N, PowerSeries.coeff_smul,
    smul_eq_mul, isRatIntModZeroAt_iff_inv_mul_mem hℓ.ne_zero, inv_mul_cancel_left₀ hℓC] at hvan
  exact hvan

/-- **Slash-action bridge for Katz's diamond-operator principle**: if
$f, g \in M_k(\Gamma_1(N))$, $f$ has $\ell$-integral $q$-expansion vanishing modulo $\ell$, and
$g(\tau) = f(\gamma \cdot \tau) (c_\gamma \tau + d_\gamma)^{-k}$ for some $\gamma \in \Gamma_0(N)$,
then $g$ also has $\ell$-integral $q$-expansion vanishing modulo $\ell$. -/
theorem katz_diamondOp_mod_prime_vanishing_of_eq
    {ℓ N : ℕ} (hℓ : ℓ.Prime) [NeZero N] {k : ℤ}
    (f g : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 f).coeff n))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (hg : ∀ τ : ℍ, (g : ℍ → ℂ) τ = (f : ℍ → ℂ) (γ • τ) * UpperHalfPlane.denom γ τ ^ (-k)) :
    ∀ n : ℕ, IsRatIntModZeroAt ℓ ((UpperHalfPlane.qExpansion 1 g).coeff n) := by
  let d : (ZMod N)ˣ := (CongruenceSubgroup.Gamma0Map N).toHomUnits ⟨γ, hγ⟩
  have hge : (g : ℍ → ℂ) = (TauCeti.diamondOp k d f : ℍ → ℂ) := by
    rw [TauCeti.coe_diamondOp k d ⟨γ, hγ⟩ rfl f]
    ext τ
    exact (hg τ).trans (ModularForm.SL_slash_apply (f := (f : ℍ → ℂ)) (k := k) γ τ).symm
  simpa only [hge] using katz_diamondOp_mod_prime_vanishing hℓ d f hf

end MegatheoremCorollaries

end PaperLib.ModularForm

end
