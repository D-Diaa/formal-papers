module

public import PaperLib.Analysis.Asymptotics.OmegaBound
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Modified Dirichlet Characters, Partial Sum Bounds, and Omega Conjecture

An arithmetic function `f : ArithmeticFunction ℂ` is a *modified Dirichlet character* of a
Dirichlet character `χ : DirichletCharacter ℂ q` at a finite set of primes `S : Finset ℕ` if `f` is
completely multiplicative and `S` is precisely the set of primes `p` at which `f p ≠ χ p`.

Following Aymone (*J. Number Theory* 212 (2020), 113–121) and Klurman–Mangerel–Pohoata–Teräväinen
(*Trans. Amer. Math. Soc.* 374 (2021), 7967–7990), we establish basic structural properties of
modified characters, Aymone's explicit partial-sum bound `O((log x)^|S|)` when `χ ≠ 1` and
`‖f p‖ ≤ 1` for `p ∈ S`, the canonical open-conjecture predicate
`DirichletCharacter.ModifiedCharacterOmegaConjecture`, an unconditional `Ω(1)` witness for `S = ∅`,
and an explicit nonprimitive counterexample showing why `χ.IsPrimitive` is essential in the omega
conjecture.

## Main declarations

- `ArithmeticFunction.IsModifiedCharacter`, `ArithmeticFunction.isModifiedCharacter_def`,
  `ArithmeticFunction.isModifiedCharacter_iff`: predicate asserting that `f` is completely
  multiplicative and differs from `χ` on primes precisely at `S`.
- `ArithmeticFunction.IsModifiedCharacter.isCompletelyMultiplicative`,
  `ArithmeticFunction.IsModifiedCharacter.prime_of_mem`,
  `ArithmeticFunction.IsModifiedCharacter.ne_of_mem`,
  `ArithmeticFunction.IsModifiedCharacter.eq_of_not_mem`,
  `ArithmeticFunction.IsModifiedCharacter.norm_le_one`,
  `ArithmeticFunction.IsModifiedCharacter.norm_eq_one_of_coprime`: prime-wise and global norm
  bounds for modified characters.
- `ArithmeticFunction.IsModifiedCharacter.norm_sum_Icc_le`,
  `ArithmeticFunction.IsModifiedCharacter.sum_Icc_isBigO_log_pow`: Aymone's explicit upper bound
  and `O((log x)^|S|)` asymptotic bound for partial sums of modified nonprincipal characters.
- `ArithmeticFunction.IsModifiedCharacter.isOmega_one_of_empty`: unconditional `Ω(1)` lower bound
  in the unmodified case `S = ∅`.
- `DirichletCharacter.ModifiedCharacterOmegaConjecture`,
  `DirichletCharacter.modifiedCharacterOmegaConjecture_def`,
  `DirichletCharacter.modifiedCharacterOmegaConjecture_iff`: the open omega conjecture of
  Klurman–Mangerel–Pohoata–Teräväinen for modified primitive Dirichlet characters.
- `DirichletCharacter.exists_nonprimitive_counterexample_modifiedCharacterOmega`: explicit
  nonprimitive modulo `6` witness showing that `χ.IsPrimitive` cannot be omitted.
-/

open Finset Filter
open scoped Asymptotics

namespace ArithmeticFunction

public section

/-- An arithmetic function `f : ArithmeticFunction ℂ` is a *modified Dirichlet character* of
`χ : DirichletCharacter ℂ q` at a finite set of primes `S : Finset ℕ` if `f` is completely
multiplicative and `S` consists precisely of those primes `p` where `f p ≠ χ p`. -/
def IsModifiedCharacter {q : ℕ} (f : ArithmeticFunction ℂ) (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) : Prop :=
  f.IsCompletelyMultiplicative ∧ ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ f p ≠ χ p

/-- Definitional unfolding of `ArithmeticFunction.IsModifiedCharacter`. -/
theorem isModifiedCharacter_def {q : ℕ} (f : ArithmeticFunction ℂ) (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) :
    f.IsModifiedCharacter χ S =
      (f.IsCompletelyMultiplicative ∧ ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ f p ≠ χ p) := by
  rfl

/-- Characterization of `ArithmeticFunction.IsModifiedCharacter`. -/
theorem isModifiedCharacter_iff {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} :
    f.IsModifiedCharacter χ S ↔
      f.IsCompletelyMultiplicative ∧ ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ f p ≠ χ p := by
  rfl

namespace IsModifiedCharacter

/-- A modified Dirichlet character is completely multiplicative. -/
theorem isCompletelyMultiplicative {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) : f.IsCompletelyMultiplicative :=
  hf.1

/-- Every element of the modification set `S` is prime. -/
theorem prime_of_mem {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) {p : ℕ} (hp : p ∈ S) : p.Prime :=
  ((hf.2 p).mp hp).1

/-- At every prime `p ∈ S`, a modified character differs from `χ`. -/
theorem ne_of_mem {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) {p : ℕ} (hp : p ∈ S) : f p ≠ χ p :=
  ((hf.2 p).mp hp).2

/-- At every prime `p ∉ S`, a modified character agrees with `χ`. -/
theorem eq_of_not_mem {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    f p = χ p := by
  by_contra hne
  exact hpS ((hf.2 p).mpr ⟨hp, hne⟩)

/-- If `f` is a modified Dirichlet character of `χ` at `S` satisfying `‖f p‖ ≤ 1` for all
`p ∈ S`, then `‖f n‖ ≤ 1` for all `n : ℕ`. -/
theorem norm_le_one {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) (hbdd : ∀ p ∈ S, ‖f p‖ ≤ 1) (n : ℕ) :
    ‖f n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hprod : f n = ∏ p ∈ n.primeFactors, f p ^ n.factorization p := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn]
    rw [hf.isCompletelyMultiplicative.map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ hf.isCompletelyMultiplicative.map_pow p _
  rw [hprod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  by_cases hpS : p ∈ S
  · exact hbdd p hpS
  · rw [hf.eq_of_not_mem (Nat.prime_of_mem_primeFactors hp) hpS]
    exact χ.norm_le_one p

/-- If `f` is a modified Dirichlet character of `χ` at `S` satisfying `‖f p‖ = 1` for all
`p ∈ S`, then `‖f n‖ = 1` for every positive integer `n` coprime to `q`. -/
theorem norm_eq_one_of_coprime {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S) (hbdd : ∀ p ∈ S, ‖f p‖ = 1) {n : ℕ}
    (hcop : n.Coprime q) (hn : 1 ≤ n) : ‖f n‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hprod : f n = ∏ p ∈ n.primeFactors, f p ^ n.factorization p := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn0]
    rw [hf.isCompletelyMultiplicative.map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ hf.isCompletelyMultiplicative.map_pow p _
  rw [hprod, norm_prod]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [norm_pow]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_cop : p.Coprime q := hcop.coprime_dvd_left hp_dvd
  have hfp_norm : ‖f p‖ = 1 := by
    by_cases hpS : p ∈ S
    · exact hbdd p hpS
    · rw [hf.eq_of_not_mem hp_prime hpS]
      simpa [ZMod.coe_unitOfCoprime] using χ.unit_norm_eq_one (ZMod.unitOfCoprime p hp_cop)
  rw [hfp_norm, one_pow]

end IsModifiedCharacter

private lemma telescoping_prime_power_sum (a b : ℂ) (r : ℕ) :
    b ^ r + ∑ k ∈ Finset.range r, (a - b) * a ^ k * b ^ (r - 1 - k) = a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ k ∈ Finset.range r, (a - b) * a ^ k * b ^ (r - k) =
          b * ∑ k ∈ Finset.range r, (a - b) * a ^ k * b ^ (r - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hpow : b ^ (r - k) = b * b ^ (r - 1 - k) := by
        rw [← pow_succ', show r - 1 - k + 1 = r - k by omega]
      rw [hpow]
      ring
    rw [hshift]
    calc
      b ^ (r + 1) + (b * ∑ k ∈ Finset.range r, (a - b) * a ^ k * b ^ (r - 1 - k) +
          (a - b) * a ^ r)
        = b * (b ^ r + ∑ k ∈ Finset.range r, (a - b) * a ^ k * b ^ (r - 1 - k)) +
            (a - b) * a ^ r := by ring
      _ = b * a ^ r + (a - b) * a ^ r := by rw [ih]
      _ = a ^ (r + 1) := by ring

private noncomputable def replacePrimeValue (f : ArithmeticFunction ℂ) (p₀ : ℕ) (c : ℂ) :
    ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else c ^ (n.factorization p₀) * f (n / p₀ ^ n.factorization p₀)
  map_zero' := by simp

private lemma replacePrimeValue_apply (f : ArithmeticFunction ℂ) (p₀ : ℕ) (c : ℂ) (n : ℕ) :
    replacePrimeValue f p₀ c n =
      if n = 0 then 0 else c ^ (n.factorization p₀) * f (n / p₀ ^ n.factorization p₀) := by
  rfl

private lemma isCompletelyMultiplicative_replacePrimeValue {f : ArithmeticFunction ℂ}
    (hf : f.IsCompletelyMultiplicative) (p₀ : ℕ) (c : ℂ) :
    (replacePrimeValue f p₀ c).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · simp [replacePrimeValue_apply, hf.map_one]
  · simp only [replacePrimeValue_apply, mul_ne_zero hm hn, ↓reduceIte, hm, hn]
    rw [Nat.ordCompl_mul, Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add, hf.map_mul]
    ring

private lemma replacePrimeValue_self {f : ArithmeticFunction ℂ}
    (hf : f.IsCompletelyMultiplicative) {p₀ : ℕ} (hp0 : p₀.Prime) (c : ℂ) :
    replacePrimeValue f p₀ c p₀ = c := by
  simp [replacePrimeValue_apply, hp0.ne_zero, hp0.factorization_self, Nat.div_self hp0.pos,
    hf.map_one]

private lemma replacePrimeValue_prime_ne {f : ArithmeticFunction ℂ} {p₀ p : ℕ} (hp0 : p₀.Prime)
    (hp : p.Prime) (hne : p ≠ p₀) (c : ℂ) :
    replacePrimeValue f p₀ c p = f p := by
  have hndvd : ¬ p₀ ∣ p := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp0 hp).mp h).symm
  have hfac : p.factorization p₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  simp [replacePrimeValue_apply, hp.ne_zero, hfac]

private lemma replacePrimeValue_div_pow {f : ArithmeticFunction ℂ} {p₀ k n : ℕ} (hp0 : p₀.Prime)
    (hn : n ≠ 0) (hk : p₀ ^ k ∣ n) (c : ℂ) :
    replacePrimeValue f p₀ c (n / p₀ ^ k) =
      c ^ (n.factorization p₀ - k) * f (n / p₀ ^ n.factorization p₀) := by
  have hdiv_ne : n / p₀ ^ k ≠ 0 := by
    intro h0
    have hmul := Nat.mul_div_cancel' hk
    rw [h0, mul_zero] at hmul
    exact hn hmul.symm
  have hfac_eq : n.factorization p₀ = k + (n / p₀ ^ k).factorization p₀ := by
    have hmul := Nat.mul_div_cancel' hk
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul (pow_ne_zero k hp0.ne_zero) hdiv_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp0.factorization_self, mul_one]
  rw [replacePrimeValue_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hdiv_ne,
    Nat.ordCompl_div_pow_of_dvd k hp0 hk, hfac_eq, Nat.add_sub_cancel_left]

private lemma telescoping_div_pow {f : ArithmeticFunction ℂ} (hf : f.IsCompletelyMultiplicative)
    {p₀ N n : ℕ} (hp0 : p₀.Prime) (hn : 1 ≤ n) (hnN : n ≤ N) (c : ℂ) :
    f n = ∑ k ∈ Finset.range (Nat.log p₀ N + 1),
      if p₀ ^ k ∣ n then
        (if k = 0 then (1 : ℂ) else (f p₀ - c) * f p₀ ^ (k - 1)) *
          replacePrimeValue f p₀ c (n / p₀ ^ k)
      else 0 := by
  set r := n.factorization p₀
  have hn0 : n ≠ 0 := by omega
  have hr_dvd : p₀ ^ r ∣ n := Nat.ordProj_dvd n p₀
  have hr_le_N : p₀ ^ r ≤ N := (Nat.le_of_dvd (by omega) hr_dvd).trans hnN
  have hr_le_log : r ≤ Nat.log p₀ N := (Nat.le_log_iff_pow_le hp0.one_lt (by omega)).mpr hr_le_N
  have hsub :
      ∑ k ∈ Finset.range (Nat.log p₀ N + 1),
          (if p₀ ^ k ∣ n then
            (if k = 0 then (1 : ℂ) else (f p₀ - c) * f p₀ ^ (k - 1)) *
              replacePrimeValue f p₀ c (n / p₀ ^ k)
          else 0) =
        ∑ k ∈ Finset.range (r + 1),
          (if k = 0 then (1 : ℂ) else (f p₀ - c) * f p₀ ^ (k - 1)) *
            replacePrimeValue f p₀ c (n / p₀ ^ k) := by
    rw [← Finset.sum_filter]
    have hfil :
        (Finset.range (Nat.log p₀ N + 1)).filter (fun k ↦ p₀ ^ k ∣ n) = Finset.range (r + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, hp0.pow_dvd_iff_le_factorization hn0]
      omega
    rw [hfil]
  rw [hsub, Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero, Nat.div_one,
    Nat.add_sub_cancel]
  have h0 : replacePrimeValue f p₀ c n = c ^ r * f (n / p₀ ^ r) := by
    simpa only [pow_zero, Nat.div_one, Nat.sub_zero] using
      replacePrimeValue_div_pow (f := f) hp0 hn0 (by simp : p₀ ^ 0 ∣ n) c
  have hsum :
      ∑ k ∈ Finset.range r,
          (f p₀ - c) * f p₀ ^ k * replacePrimeValue f p₀ c (n / p₀ ^ (k + 1)) =
        (∑ k ∈ Finset.range r, (f p₀ - c) * f p₀ ^ k * c ^ (r - 1 - k)) *
          f (n / p₀ ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    have hkdvd : p₀ ^ (k + 1) ∣ n := (hp0.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    rw [replacePrimeValue_div_pow hp0 hn0 hkdvd c, show r - (k + 1) = r - 1 - k by omega]
    ring
  rw [h0, hsum, one_mul, add_comm]
  have hcombine :
      c ^ r * f (n / p₀ ^ r) +
          (∑ k ∈ Finset.range r, (f p₀ - c) * f p₀ ^ k * c ^ (r - 1 - k)) * f (n / p₀ ^ r) =
        f p₀ ^ r * f (n / p₀ ^ r) := by
    rw [← add_mul, telescoping_prime_power_sum]
  rw [hcombine]
  nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self n p₀]
  rw [hf.map_mul, hf.map_pow]

namespace IsModifiedCharacter

/-- Aymone's explicit partial-sum bound for a modified nonprincipal Dirichlet character: if
`[NeZero q]`, `χ ≠ 1`, `f.IsModifiedCharacter χ S`, and `‖f p‖ ≤ 1` for all `p ∈ S`, then for
every `x ≥ 1`,
`‖∑ n ∈ Icc 1 ⌊x⌋₊, f n‖ ≤ q * (1 + 2 / log 2)^|S| * (max 1 (log x))^|S|`. -/
theorem norm_sum_Icc_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {f : ArithmeticFunction ℂ} {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S)
    (hbdd : ∀ p ∈ S, ‖f p‖ ≤ 1) (x : ℝ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      (q : ℝ) * (1 + 2 / Real.log 2) ^ S.card * (max 1 (Real.log x)) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing f x with
  | empty =>
    have heq : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, f n = χ n := by
      intro n hn
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hprod_f : f n = ∏ p ∈ n.primeFactors, f p ^ n.factorization p := by
        nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn0]
        rw [hf.isCompletelyMultiplicative.map_prod]
        exact Finset.prod_congr rfl fun p _ ↦ hf.isCompletelyMultiplicative.map_pow p _
      have hχ_cm := χ.isCompletelyMultiplicative_toArithmeticFunction
      have hprod_χ : χ n = ∏ p ∈ n.primeFactors, χ p ^ n.factorization p := by
        rw [χ.apply_eq_toArithmeticFunction_apply hn0]
        nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn0]
        rw [hχ_cm.map_prod]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [hχ_cm.map_pow, ← χ.apply_eq_toArithmeticFunction_apply
          (Nat.prime_of_mem_primeFactors hp).ne_zero]
      rw [hprod_f, hprod_χ]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [hf.eq_of_not_mem (Nat.prime_of_mem_primeFactors hp) (Finset.notMem_empty p)]
    rw [Finset.sum_congr rfl heq]
    simpa only [Finset.card_empty, pow_zero, mul_one] using χ.norm_sum_Icc_le_level hχ ⌊x⌋₊
  | @insert p₀ T hp₀T ih =>
    have hp0 : p₀.Prime := hf.prime_of_mem (Finset.mem_insert_self p₀ T)
    let g : ArithmeticFunction ℂ := replacePrimeValue f p₀ (χ p₀)
    have hg_cm : g.IsCompletelyMultiplicative :=
      isCompletelyMultiplicative_replacePrimeValue hf.isCompletelyMultiplicative p₀ (χ p₀)
    have hg_mod : g.IsModifiedCharacter χ T := by
      refine ⟨hg_cm, fun p ↦ ?_⟩
      by_cases hpp0 : p = p₀
      · subst hpp0
        simp [hp₀T, g, replacePrimeValue_self hf.isCompletelyMultiplicative hp0 (χ p)]
      · have hmem : p ∈ T ↔ p ∈ insert p₀ T := by simp [hpp0]
        rw [hmem, hf.2 p]
        refine and_congr_right fun hp ↦ ?_
        rw [replacePrimeValue_prime_ne hp0 hp hpp0]
    have hg_bdd : ∀ p ∈ T, ‖g p‖ ≤ 1 := by
      intro p hpT
      have hne : p ≠ p₀ := fun h ↦ hp₀T (h ▸ hpT)
      have hp_prime : p.Prime := hf.prime_of_mem (Finset.mem_insert_of_mem hpT)
      rw [replacePrimeValue_prime_ne hp0 hp_prime hne]
      exact hbdd p (Finset.mem_insert_of_mem hpT)
    set N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    set K : ℕ := Nat.log p₀ N
    let coeff : ℕ → ℂ := fun k ↦ if k = 0 then 1 else (f p₀ - χ p₀) * f p₀ ^ (k - 1)
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 N, f n =
          ∑ k ∈ Finset.range (K + 1), coeff k * ∑ m ∈ Finset.Icc 1 (N / p₀ ^ k), g m := by
      have hstep1 :
          ∑ n ∈ Finset.Icc 1 N, f n =
            ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range (K + 1),
              if p₀ ^ k ∣ n then coeff k * g (n / p₀ ^ k) else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_mem := Finset.mem_Icc.mp hn
        exact telescoping_div_pow hf.isCompletelyMultiplicative hp0 hn_mem.1 hn_mem.2 (χ p₀)
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_nbij' (fun n ↦ n / p₀ ^ k) (fun m ↦ p₀ ^ k * m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        have hn_fil := Finset.mem_filter.mp hn
        have hn_mem := Finset.mem_Icc.mp hn_fil.1
        have hdiv_pos : 1 ≤ n / p₀ ^ k := by
          rcases hn_fil.2 with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this
            omega
          rwa [hm, Nat.mul_div_cancel_left _ (pow_pos hp0.pos k)]
        exact Finset.mem_Icc.mpr ⟨hdiv_pos, Nat.div_le_div_right hn_mem.2⟩
      · intro m hm
        have hm_mem := Finset.mem_Icc.mp hm
        have hpk_pos : 1 ≤ p₀ ^ k := Nat.one_le_pow k p₀ hp0.pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
        · exact Nat.mul_pos hpk_pos hm_mem.1
        · exact (mul_comm (p₀ ^ k) m).trans_le ((Nat.le_div_iff_mul_le hpk_pos).mp hm_mem.2)
      · intro n hn
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro m _
        exact Nat.mul_div_cancel_left m (pow_pos hp0.pos k)
      · intro _ _
        rfl
    set M : ℝ := (q : ℝ) * (1 + 2 / Real.log 2) ^ T.card * (max 1 (Real.log x)) ^ T.card
    have hM_nonneg : 0 ≤ M := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hinner : ∀ k ∈ Finset.range (K + 1), ‖∑ m ∈ Finset.Icc 1 (N / p₀ ^ k), g m‖ ≤ M := by
      intro k hk
      have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpk_le : p₀ ^ k ≤ N := Nat.pow_le_of_le_log (by omega) hk_le
      have hm_ge1 : 1 ≤ ((N / p₀ ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos hpk_le (pow_pos hp0.pos k)
      have hm_le_x : ((N / p₀ ^ k : ℕ) : ℝ) ≤ x := by
        have hnat : N / p₀ ^ k ≤ N := Nat.div_le_self N (p₀ ^ k)
        exact ((Nat.cast_le (α := ℝ)).mpr hnat).trans hNx
      have hlog_le : Real.log ((N / p₀ ^ k : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log (by linarith) hm_le_x
      have hmax_le : max 1 (Real.log ((N / p₀ ^ k : ℕ) : ℝ)) ≤ max 1 (Real.log x) :=
        max_le_max_left 1 hlog_le
      have hih := ih hg_mod hg_bdd ((N / p₀ ^ k : ℕ) : ℝ) hm_ge1
      rw [Nat.floor_natCast] at hih
      refine hih.trans ?_
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_le :
          (max 1 (Real.log ((N / p₀ ^ k : ℕ) : ℝ))) ^ T.card ≤ (max 1 (Real.log x)) ^ T.card :=
        pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hmax_le T.card
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hbound_sum : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (1 + 2 * (K : ℝ)) * M := by
      rw [hsum_eq]
      calc
        ‖∑ k ∈ Finset.range (K + 1), coeff k * ∑ m ∈ Finset.Icc 1 (N / p₀ ^ k), g m‖
          ≤ ∑ k ∈ Finset.range (K + 1),
              ‖coeff k‖ * ‖∑ m ∈ Finset.Icc 1 (N / p₀ ^ k), g m‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1), ‖coeff k‖ * M := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact mul_le_mul_of_nonneg_left (hinner k hk) (norm_nonneg _)
        _ = M + ∑ k ∈ Finset.range K, ‖coeff (k + 1)‖ * M := by
            rw [Finset.sum_range_succ']
            simp [coeff, add_comm]
        _ ≤ M + ∑ _k ∈ Finset.range K, 2 * M := by
            refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) M
            refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
            have hfp_le : ‖f p₀‖ ≤ 1 := hbdd p₀ (Finset.mem_insert_self p₀ T)
            have hχp_le : ‖χ p₀‖ ≤ 1 := χ.norm_le_one p₀
            have hdiff_le : ‖f p₀ - χ p₀‖ ≤ 2 :=
              (norm_sub_le (f p₀) (χ p₀)).trans (by linarith)
            have hpow_le : ‖f p₀‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hfp_le
            simp only [coeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, norm_mul, norm_pow]
            calc
              ‖f p₀ - χ p₀‖ * ‖f p₀‖ ^ k ≤ 2 * 1 :=
                mul_le_mul hdiff_le hpow_le (pow_nonneg (norm_nonneg _) k) (by positivity)
              _ = 2 := mul_one 2
        _ = (1 + 2 * (K : ℝ)) * M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hK_bound : (K : ℝ) ≤ Real.log x / Real.log 2 := by
      have h2K_nat : 2 ^ K ≤ N := by
        calc
          2 ^ K ≤ p₀ ^ K := Nat.pow_le_pow_left hp0.two_le K
          _ ≤ N := Nat.pow_log_le_self p₀ (by omega)
      have h2K_real : (2 : ℝ) ^ K ≤ x := by
        have hcast : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2K_nat
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast.trans hNx
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_pow : (K : ℝ) * Real.log 2 ≤ Real.log x := by
        simpa only [Real.log_pow] using Real.log_le_log (by positivity) h2K_real
      exact (le_div_iff₀ hlog2).mpr hlog_pow
    have h1_le_max : 1 ≤ max 1 (Real.log x) := le_max_left 1 _
    have hlog_le_max : Real.log x ≤ max 1 (Real.log x) := le_max_right 1 _
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfac_bound : 1 + 2 * (K : ℝ) ≤ (1 + 2 / Real.log 2) * max 1 (Real.log x) := by
      have hK_max : (K : ℝ) ≤ max 1 (Real.log x) / Real.log 2 :=
        hK_bound.trans (div_le_div_of_nonneg_right hlog_le_max hlog2.le)
      calc
        1 + 2 * (K : ℝ) ≤ max 1 (Real.log x) + 2 * (max 1 (Real.log x) / Real.log 2) := by
          linarith
        _ = (1 + 2 / Real.log 2) * max 1 (Real.log x) := by ring
    calc
      ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (1 + 2 * (K : ℝ)) * M := hbound_sum
      _ ≤ ((1 + 2 / Real.log 2) * max 1 (Real.log x)) * M :=
        mul_le_mul_of_nonneg_right hfac_bound hM_nonneg
      _ = (q : ℝ) * (1 + 2 / Real.log 2) ^ (insert p₀ T).card *
            (max 1 (Real.log x)) ^ (insert p₀ T).card := by
        rw [Finset.card_insert_of_notMem hp₀T, pow_succ, pow_succ]
        dsimp only [M]
        ring

/-- For a modified nonprincipal Dirichlet character `f` at `S` satisfying `‖f p‖ ≤ 1` on `S`,
the partial sums `∑ n ∈ Icc 1 ⌊x⌋₊, f n` are `O((log x)^|S|)` as `x → ∞`. -/
theorem sum_Icc_isBigO_log_pow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {f : ArithmeticFunction ℂ} {S : Finset ℕ} (hf : f.IsModifiedCharacter χ S)
    (hbdd : ∀ p ∈ S, ‖f p‖ ≤ 1) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =O[Filter.atTop]
      (fun x : ℝ ↦ (Real.log x) ^ S.card) := by
  refine Asymptotics.IsBigO.of_bound ((q : ℝ) * (1 + 2 / Real.log 2) ^ S.card) ?_
  refine Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx ↦ ?_⟩
  have h1_le_exp : 1 ≤ Real.exp 1 := le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hx1 : 1 ≤ x := h1_le_exp.trans hx
  have h1_le_log : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
  have hmax : max 1 (Real.log x) = Real.log x := max_eq_right h1_le_log
  have hnorm : ‖(Real.log x) ^ S.card‖ = (Real.log x) ^ S.card := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans h1_le_log) S.card)]
  simpa only [hmax, hnorm] using hf.norm_sum_Icc_le hχ hbdd x hx1

/-- Unconditional base-case witness: when `S = ∅` (so `f` agrees with `χ` on all primes), the
partial sums `∑ n ∈ Icc 1 ⌊x⌋₊, f n` satisfy `=Ω(1)` as `x → ∞`. -/
theorem isOmega_one_of_empty {q : ℕ} {f : ArithmeticFunction ℂ} {χ : DirichletCharacter ℂ q}
    (hf : f.IsModifiedCharacter χ ∅) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  by_cases hq : q = 0
  · subst hq
    have hconst : ∀ᶠ x : ℝ in Filter.atTop, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n = (1 : ℂ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ :=
        Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)⟩
      rw [Finset.sum_eq_single 1]
      · exact hf.isCompletelyMultiplicative.map_one
      · intro n hn hn1
        have hn2 : 2 ≤ n := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hfp : f p = χ p := hf.eq_of_not_mem hp (Finset.notMem_empty p)
        have hχp : χ p = 0 := by
          rw [← Int.cast_natCast p, DirichletCharacter.apply_eq_zero_iff]
          intro hcop
          rw [Nat.cast_zero, isCoprime_zero_right] at hcop
          have hp1 := Int.natAbs_eq_iff.mp (Int.isUnit_iff_natAbs_eq.mp hcop)
          have hp_ge2 := hp.two_le
          omega
        obtain ⟨m, hm⟩ := Nat.minFac_dvd n
        rw [hm, hf.isCompletelyMultiplicative.map_mul, hfp, hχp, zero_mul]
      · exact fun hnot ↦ absurd h1 hnot
    exact ((Asymptotics.isOmega_const_const_iff (l := Filter.atTop) (d := (1 : ℂ))
      (c := (1 : ℝ))).mpr one_ne_zero).congr'
      (hconst.mono fun _ h ↦ h.symm) Filter.EventuallyEq.rfl
  · refine Asymptotics.IsOmega.of_frequently ⟨(1 / 4 : ℝ), by norm_num, ?_⟩
    rw [Filter.frequently_atTop]
    intro M
    let k : ℕ := ⌊max M 0⌋₊ + 1
    have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hM_le_k : M ≤ (k : ℝ) := by
      have hlt : max M 0 < (k : ℝ) := by
        simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max M 0)
      exact (le_max_left M 0).trans hlt.le
    have hkq_pos : 1 ≤ k * q := Nat.mul_pos hk_pos (Nat.pos_of_ne_zero hq)
    have hk_le_kq : (k : ℝ) ≤ (k * q : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hq)
    have hM_le_kq : M ≤ ((k * q : ℕ) : ℝ) := hM_le_k.trans hk_le_kq
    have hM_le_kq1 : M ≤ ((k * q + 1 : ℕ) : ℝ) :=
      hM_le_kq.trans (by exact_mod_cast Nat.le_succ (k * q))
    have hsplit :
        ∑ n ∈ Finset.Icc 1 (k * q + 1), f n =
          (∑ n ∈ Finset.Icc 1 (k * q), f n) + f (k * q + 1) :=
      Finset.sum_Icc_succ_top (by omega) f
    have hcop : (k * q + 1).Coprime q := by
      simp [Nat.Coprime]
    have hnorm1 : ‖f (k * q + 1)‖ = 1 :=
      hf.norm_eq_one_of_coprime (fun _ hp ↦ (Finset.notMem_empty _ hp).elim) hcop (by omega)
    have hsub :
        ‖∑ n ∈ Finset.Icc 1 (k * q + 1), f n‖ + ‖∑ n ∈ Finset.Icc 1 (k * q), f n‖ ≥ 1 := by
      have hdiff :
          (∑ n ∈ Finset.Icc 1 (k * q + 1), f n) - (∑ n ∈ Finset.Icc 1 (k * q), f n) =
            f (k * q + 1) := by
        rw [hsplit, add_sub_cancel_left]
      calc
        1 = ‖f (k * q + 1)‖ := hnorm1.symm
        _ = ‖(∑ n ∈ Finset.Icc 1 (k * q + 1), f n) - (∑ n ∈ Finset.Icc 1 (k * q), f n)‖ := by
          rw [hdiff]
        _ ≤ ‖∑ n ∈ Finset.Icc 1 (k * q + 1), f n‖ + ‖∑ n ∈ Finset.Icc 1 (k * q), f n‖ :=
          norm_sub_le _ _
    by_cases h1 : (1 / 2 : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 (k * q + 1), f n‖
    · refine ⟨((k * q + 1 : ℕ) : ℝ), hM_le_kq1, ?_⟩
      rw [Nat.floor_natCast, norm_one, mul_one]
      linarith
    · have h2 : (1 / 2 : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 (k * q), f n‖ := by linarith
      refine ⟨((k * q : ℕ) : ℝ), hM_le_kq, ?_⟩
      rw [Nat.floor_natCast, norm_one, mul_one]
      linarith

end IsModifiedCharacter

end

end ArithmeticFunction

namespace DirichletCharacter

public section

/-- The Klurman–Mangerel–Pohoata–Teräväinen conjecture for modified primitive Dirichlet
characters: if `χ` is a primitive Dirichlet character modulo `q ≥ 1` and `f` is a modified
character of `χ` at a finite set of primes `S` with `‖f p‖ = 1` for all `p ∈ S`, then the
partial sums `∑ n ∈ Icc 1 ⌊x⌋₊, f n` satisfy `=Ω((log x)^|S|)` as `x → ∞`. -/
def ModifiedCharacterOmegaConjecture : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (f : ArithmeticFunction ℂ) (S : Finset ℕ),
      f.IsModifiedCharacter χ S →
      (∀ p ∈ S, ‖f p‖ = 1) →
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop]
        (fun x : ℝ ↦ (Real.log x) ^ S.card)

/-- Definitional unfolding of `DirichletCharacter.ModifiedCharacterOmegaConjecture`. -/
theorem modifiedCharacterOmegaConjecture_def :
    ModifiedCharacterOmegaConjecture =
      (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ (f : ArithmeticFunction ℂ) (S : Finset ℕ),
          f.IsModifiedCharacter χ S →
          (∀ p ∈ S, ‖f p‖ = 1) →
          (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop]
            (fun x : ℝ ↦ (Real.log x) ^ S.card)) := by
  rfl

/-- Characterization of `DirichletCharacter.ModifiedCharacterOmegaConjecture`. -/
theorem modifiedCharacterOmegaConjecture_iff :
    ModifiedCharacterOmegaConjecture ↔
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ (f : ArithmeticFunction ℂ) (S : Finset ℕ),
          f.IsModifiedCharacter χ S →
          (∀ p ∈ S, ‖f p‖ = 1) →
          (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop]
            (fun x : ℝ ↦ (Real.log x) ^ S.card) := by
  rfl

private noncomputable def unitHomModThree : (ZMod 3)ˣ →* ℂˣ where
  toFun u := if (u : ZMod 3) = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have hcases : ∀ w : (ZMod 3)ˣ, (w : ZMod 3) = 1 ∨ (w : ZMod 3) = 2 := by
      intro w
      have hne : (w : ZMod 3) ≠ 0 := w.isUnit.ne_zero
      have hval : (w : ZMod 3).val < 3 := ZMod.val_lt _
      have h0 : (w : ZMod 3).val ≠ 0 := by
        intro h
        apply hne
        rw [← ZMod.natCast_zmod_val (w : ZMod 3), h]
        rfl
      have h12 : (w : ZMod 3).val = 1 ∨ (w : ZMod 3).val = 2 := by omega
      rcases h12 with h1 | h2
      · left; rw [← ZMod.natCast_zmod_val (w : ZMod 3), h1]; rfl
      · right; rw [← ZMod.natCast_zmod_val (w : ZMod 3), h2]; rfl
    rcases hcases u with hu | hu <;> rcases hcases v with hv | hv
    · simp [Units.val_mul, hu, hv]
    · have huv : (2 : ZMod 3) ≠ 1 := by decide
      simp [Units.val_mul, hu, hv, huv]
    · have huv : (2 : ZMod 3) ≠ 1 := by decide
      simp [Units.val_mul, hu, hv, huv]
    · have huv : (2 : ZMod 3) * 2 = 1 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp [Units.val_mul, hu, hv, huv, h21]

private noncomputable def chiModThree : DirichletCharacter ℂ 3 :=
  MulChar.ofUnitHom unitHomModThree

private lemma chiModThree_apply_two : chiModThree 2 = -1 := by
  have h2u : (2 : ZMod 3) = (ZMod.unitOfCoprime (n := 3) 2 (by decide) : ZMod 3) := by
    simp
  have h21 : ((ZMod.unitOfCoprime (n := 3) 2 (by decide) : (ZMod 3)ˣ) : ZMod 3) ≠ 1 := by
    simp only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    decide
  rw [chiModThree, h2u, MulChar.ofUnitHom_coe]
  simp only [unitHomModThree, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right_iff.mpr fun h ↦
    absurd h h21, Units.val_neg, Units.val_one]

/-- Sharpness witness for the primitivity assumption: there exist a nonprincipal, nonprimitive
complex Dirichlet character `χ` modulo `6`, a finite set `S = {2}`, and a modified character
`f` of `χ` at `S` with `‖f p‖ = 1` on `S` whose partial sums are bounded by `3` and therefore
fail to be `Ω((log x)^|S|)`. -/
theorem exists_nonprimitive_counterexample_modifiedCharacterOmega :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q)
      (f : ArithmeticFunction ℂ) (S : Finset ℕ),
      χ ≠ 1 ∧ ¬ χ.IsPrimitive ∧ f.IsModifiedCharacter χ S ∧ (∀ p ∈ S, ‖f p‖ = 1) ∧
        ¬ ((fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop]
            (fun x : ℝ ↦ (Real.log x) ^ S.card)) := by
  have h36 : 3 ∣ 6 := by decide
  let χ : DirichletCharacter ℂ 6 := changeLevel h36 chiModThree
  let f : ArithmeticFunction ℂ := toArithmeticFunction (chiModThree ·)
  let S : Finset ℕ := {2}
  have hchi3_ne : chiModThree ≠ 1 := by
    intro h1
    have h2 := DFunLike.congr_fun h1 (2 : ZMod 3)
    have hunit : IsUnit (2 : ZMod 3) := (ZMod.unitOfCoprime (n := 3) 2 (by decide)).isUnit
    have h12 : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 := MulChar.one_apply hunit
    rw [chiModThree_apply_two, h12] at h2
    norm_num at h2
  have hχ_ne : χ ≠ 1 := by
    simpa [χ, changeLevel_eq_one_iff h36] using hchi3_ne
  have hχ_not_prim : ¬ χ.IsPrimitive := by
    intro hp
    have hcond : χ.conductor = 6 := (isPrimitive_def χ).mp hp
    have hle : chiModThree.conductor ≤ 3 :=
      Nat.le_of_dvd (by decide) chiModThree.conductor_dvd_level
    have hchg : χ.conductor = chiModThree.conductor := conductor_changeLevel chiModThree h36
    omega
  have hf_mod : f.IsModifiedCharacter χ S := by
    refine ⟨chiModThree.isCompletelyMultiplicative_toArithmeticFunction, fun p ↦ ?_⟩
    simp only [S, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨Nat.prime_two, ?_⟩
      have hf2 : f 2 = -1 := by
        rw [← chiModThree.apply_eq_toArithmeticFunction_apply (by decide)]
        simpa only [Nat.cast_ofNat] using chiModThree_apply_two
      have hχ2 : χ (2 : ℕ) = 0 := by
        have h2z : ((2 : ℕ) : ZMod 6) = ((2 : ℤ) : ZMod 6) := rfl
        rw [h2z, apply_eq_zero_iff]
        intro hcop
        have hcop_nat : Nat.Coprime 2 6 := by simpa using Nat.isCoprime_iff_coprime.mp hcop
        norm_num at hcop_nat
      rw [hf2, hχ2]
      norm_num
    · rintro ⟨hp, hne⟩
      by_contra hp2
      by_cases hp3 : p = 3
      · subst hp3
        have hf3 : f 3 = 0 := by
          have h3z : ((3 : ℕ) : ZMod 3) = ((3 : ℤ) : ZMod 3) := rfl
          rw [← chiModThree.apply_eq_toArithmeticFunction_apply (by decide), h3z,
            apply_eq_zero_iff]
          intro hcop
          have hcop_nat : Nat.Coprime 3 3 := by simpa using Nat.isCoprime_iff_coprime.mp hcop
          norm_num at hcop_nat
        have hχ3 : χ (3 : ℕ) = 0 := by
          have h3z : ((3 : ℕ) : ZMod 6) = ((3 : ℤ) : ZMod 6) := rfl
          rw [h3z, apply_eq_zero_iff]
          intro hcop
          have hcop_nat : Nat.Coprime 3 6 := by simpa using Nat.isCoprime_iff_coprime.mp hcop
          norm_num at hcop_nat
        exact hne (hf3.trans hχ3.symm)
      · have hcop2 : p.Coprime 2 :=
          hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        have hcop3 : p.Coprime 3 :=
          hp.coprime_iff_not_dvd.mpr fun h ↦
            hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
        have hcop6 : p.Coprime 6 := hcop2.mul_right hcop3
        have hcop_int : IsCoprime (p : ℤ) (6 : ℕ) := by
          simpa using Nat.isCoprime_iff_coprime.mpr hcop6
        have heq : f p = χ p := by
          rw [← chiModThree.apply_eq_toArithmeticFunction_apply hp.ne_zero]
          simpa only [χ, Int.cast_natCast] using
            (changeLevel_eq_cast_of_dvd' chiModThree h36 hcop_int).symm
        exact hne heq
  have hf_norm : ∀ p ∈ S, ‖f p‖ = 1 := by
    intro p hp
    rw [Finset.mem_singleton.mp hp, ← chiModThree.apply_eq_toArithmeticFunction_apply (by decide)]
    simpa only [Nat.cast_ofNat, norm_neg, norm_one] using congrArg norm chiModThree_apply_two
  have hnot_omega :
      ¬ ((fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =Ω[Filter.atTop]
          (fun x : ℝ ↦ (Real.log x) ^ S.card)) := by
    rw [Asymptotics.isOmega_iff_not_isLittleO, not_not]
    have hO :
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun x ↦ ?_)
      have heq_sum :
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, chiModThree n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        exact (chiModThree.apply_eq_toArithmeticFunction_apply hn0).symm
      rw [heq_sum, norm_one, mul_one]
      exact chiModThree.norm_sum_Icc_le_level hchi3_ne ⌊x⌋₊
    have ho :
        (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ (Real.log x) ^ S.card) := by
      have ho_base : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] Real.log :=
        (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto Real.tendsto_log_atTop
      exact ho_base.congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun x ↦ by simp [S])
    exact hO.trans_isLittleO ho
  exact ⟨6, ⟨by decide⟩, χ, f, S, hχ_ne, hχ_not_prim, hf_mod, hf_norm, hnot_omega⟩

end

end DirichletCharacter
