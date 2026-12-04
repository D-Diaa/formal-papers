/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Atkin--Li $p$-Twist-Minimal Decomposition and Arithmetic Classification

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module establishes
the unconditional Atkin--Li $p$-twist-minimal decomposition and exact $3$-way bad-prime
arithmetic classification for every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$
and every prime $p$:

1. **Prime-to-$p$ Level Invariance under $p$-Power Twists**
   (`primitiveTwistLevel_primePow_factorization_eq_of_ne`,
   `primitiveTwistLevel_primePow_ordCompl_eq`,
   `primitiveTwistLevel_primePow_dvd_iff`,
   `primitiveTwistLevel_primePow_le_iff`):
   - For every prime $p$, $r \in \mathbb{N}$, and Dirichlet character $\psi \pmod{p^r}$, twisting
     $f$ by $\psi$ preserves $v_q(N)$ for every prime $q \ne p$, hence preserves the prime-to-$p$
     level `ordCompl[p] N` identically.
   - Consequently, comparing two $p$-power twists by $v_p$-valuation, by divisibility, or by
     natural-number order on their levels are all equivalent.
2. **Primitive Reduction of $p$-Power Characters**
   (`exists_primitive_primePow_character`):
   - Every Dirichlet character $\chi \pmod{p^r}$ factors uniquely through a primitive character
     $\chi_0 \pmod{p^{r_0}}$ ($r_0 \le r$, $\mathrm{cond}\,\chi_0 = p^{r_0}$) inducing the exact
     same primitive twist `g.primitiveTwist χ_0` of the exact same level.
3. **Unconditional Atkin--Li $p$-Twist-Minimal Decomposition**
   (`IsPTwistMinimal`, `exists_pTwistMinimal_decomposition`):
   - Defines `IsPTwistMinimal p f`: $v_p(N) \le v_p(\mathrm{level}(f \otimes \psi))$ for every
     $r \in \mathbb{N}$ and $\psi : \mathrm{DirichletCharacter}\,\mathbb{C}\,(p^r)$.
   - Proves that every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ decomposes as
     $f = g \otimes \chi_p$ (`N = g.primitiveTwistLevel χ_p` and
     `⇑f.toCuspForm = ⇑(g.primitiveTwist χ_p).toCuspForm`) for a $p$-twist-minimal newform
     $g \in S_k^{\mathrm{new}}(\Gamma_1(N_g))$ with $N_g \mid N$, $\mathrm{ordCompl}_p(N_g) =
     \mathrm{ordCompl}_p(N)$, and a primitive $p$-power character $\chi_p \pmod{p^r}$
     ($\mathrm{cond}\,\chi_p = p^r$).
   - Proves that every good-level newform ($p \nmid N_g$) is $p$-twist-minimal, that any
     $p$-twist-minimal representative of a $p$-power twist of a good-level newform has good level,
     and that if $p \mid N$ while $p \nmid N_g$, then $\chi_p$ is necessarily nontrivial of
     conductor $p^r \ge 3$.
4. **Exact $3$-Way Arithmetic Classification of $p$-Twist-Minimal Newforms**
   (`pTwistMinimal_arithmetic_trichotomy`,
   `pTwistMinimal_arithmetic_trichotomy_exclusive`,
   `exists_pTwistMinimal_decomposition_trichotomy`):
   - Classifies every $p$-twist-minimal newform $g$ into three mutually exclusive and exhaustive
     arithmetic regimes at $p$:
     * **Case 1 (Good reduction)**: $p \nmid N_g$;
     * **Case 2 (Steinberg / Deligne--Rapoport nodal)**: $v_p(N_g) = 1$,
       $v_p(\mathrm{cond}\,\chi_g) = 0$, $a_p(g)^2 = \chi_g^{(p)}(p)\,p^{k - 2} \ne 0$;
     * **Case 3 (Ramified principal series or supercuspidal)**:
       $v_p(N_g) \ge 2 \lor v_p(\mathrm{cond}\,\chi_g) \ge 1$, splitting sharply into Li Regime 2
       ($1 \le v_p(\mathrm{cond}\,\chi_g) = v_p(N_g)$, $\|a_p(g)\| = (\sqrt{p})^{k - 1} \ne 0$)
       and Li Regime 3 ($2 \le v_p(N_g)$, $v_p(\mathrm{cond}\,\chi_g) < v_p(N_g)$, $a_p(g) = 0$).

## Main declarations

* `primitiveTwistLevel_primePow_factorization_eq_of_ne`,
  `primitiveTwistLevel_primePow_ordCompl_eq`,
  `primitiveTwistLevel_primePow_dvd_iff`, `primitiveTwistLevel_primePow_le_iff`
* `exists_primitive_primePow_character`
* `IsPTwistMinimal`, `isPTwistMinimal_iff_level_dvd`, `isPTwistMinimal_iff_level_le`,
  `isPTwistMinimal_of_not_dvd`, `exists_pTwistMinimal_decomposition`,
  `not_dvd_of_isPTwistMinimal_of_eq_primitiveTwist_good`,
  `primitive_primePow_nontrivial_of_bad_from_good`
* `PTwistMinimalArithmeticCase`, `pTwistMinimal_arithmetic_trichotomy`,
  `pTwistMinimal_arithmetic_trichotomy_exclusive`,
  `exists_pTwistMinimal_decomposition_trichotomy`
-/

public section
noncomputable section

open HeckeRing.GL2 TauCeti UpperHalfPlane

namespace PaperLib.NumberTheory.EulerSystems.Kato.NewformTwistDescent

/-! ### 1. Prime-to-$p$ Level Invariance under $p$-Power Twists -/

section PrimeToPLevelInvariance

private theorem prime_pow_factorization_eq_zero_of_ne {p r q : ℕ} (hp : p.Prime) (hq : q ≠ p) :
    (p ^ r).factorization q = 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
    Finsupp.single_eq_of_ne hq, smul_zero]

/-- **Prime-to-$p$ Valuation Invariance under $p$-Power Twists**:
for any cuspidal newform $f$ of level $N$, prime $p$, exponent $r$, and Dirichlet character
$\psi \pmod{p^r}$, the primitive twist $f \otimes \psi$ has the exact same $q$-adic valuation
at every $q \ne p$: $v_q(\mathrm{level}(f \otimes \psi)) = v_q(N)$. -/
theorem primitiveTwistLevel_primePow_factorization_eq_of_ne
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) {q : ℕ} (hq : q ≠ p) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    (f.primitiveTwistLevel ψ).factorization q = N.factorization q := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set N' := f.primitiveTwistLevel ψ
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN'_ne : N' ≠ 0 := NeZero.ne N'
  have hpr_fac : (p ^ r).factorization q = 0 := prime_pow_factorization_eq_zero_of_ne hp hq
  have hdvd1 : N' ∣ N * p ^ r * p ^ r :=
    f.primitiveTwistLevel_dvd ψ (dvd_mul_right _ _) ⟨N, by ring⟩
  have hdvd2 : N ∣ N' * p ^ r * p ^ r := by
    have hinv : (f.primitiveTwist ψ).primitiveTwistLevel ψ⁻¹ = N :=
      f.primitiveTwistLevel_primitiveTwist_inv ψ
    rw [← hinv]
    exact (f.primitiveTwist ψ).primitiveTwistLevel_dvd ψ⁻¹ (dvd_mul_right _ _) ⟨N', by ring⟩
  have hle1 : N'.factorization q ≤ N.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hN'_ne
      (mul_ne_zero (mul_ne_zero hN_ne hpr_ne) hpr_ne)).mpr hdvd1 q
    rwa [Nat.factorization_mul (mul_ne_zero hN_ne hpr_ne) hpr_ne,
      Nat.factorization_mul hN_ne hpr_ne, Finsupp.add_apply, Finsupp.add_apply,
      hpr_fac, add_zero, add_zero] at h
  have hle2 : N.factorization q ≤ N'.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hN_ne
      (mul_ne_zero (mul_ne_zero hN'_ne hpr_ne) hpr_ne)).mpr hdvd2 q
    rwa [Nat.factorization_mul (mul_ne_zero hN'_ne hpr_ne) hpr_ne,
      Nat.factorization_mul hN'_ne hpr_ne, Finsupp.add_apply, Finsupp.add_apply,
      hpr_fac, add_zero, add_zero] at h
  exact le_antisymm hle1 hle2

/-- **Prime-to-$p$ Level Invariance**:
twisting a newform of level $N$ by any Dirichlet character of $p$-power modulus preserves
`ordCompl[p] N` identically. -/
theorem primitiveTwistLevel_primePow_ordCompl_eq
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    ordCompl[p] (f.primitiveTwistLevel ψ) = ordCompl[p] N := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set N' := f.primitiveTwistLevel ψ
  have h1_ne : ordCompl[p] N' ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne N')).ne'
  have h2_ne : ordCompl[p] N ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne N)).ne'
  apply Nat.eq_of_factorization_eq h1_ne h2_ne
  intro q
  by_cases hqp : q = p
  · subst hqp
    have hc1 : ¬ q ∣ ordCompl[q] N' :=
      (hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp (NeZero.ne N')))
    have hc2 : ¬ q ∣ ordCompl[q] N :=
      (hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp (NeZero.ne N)))
    rw [Nat.factorization_eq_zero_of_not_dvd hc1, Nat.factorization_eq_zero_of_not_dvd hc2]
  · have hproj : ∀ (M : ℕ) [NeZero M], (ordCompl[p] M).factorization q = M.factorization q := by
      intro M _
      have hmul := Nat.ordProj_mul_ordCompl_eq_self M p
      have hfac := congrArg (fun n ↦ n.factorization q) hmul
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (Nat.ordCompl_pos p (NeZero.ne M)).ne', Finsupp.add_apply,
        prime_pow_factorization_eq_zero_of_ne hp hqp, zero_add] at hfac
      exact hfac
    rw [hproj N', hproj N]
    exact primitiveTwistLevel_primePow_factorization_eq_of_ne hp f ψ hqp

/-- **Prime-to-$p$ Divisibility Preservation**:
for any prime $q \ne p$, $q \mid \mathrm{level}(f \otimes \psi) \iff q \mid N$. -/
theorem dvd_primitiveTwistLevel_primePow_iff_of_ne
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    q ∣ f.primitiveTwistLevel ψ ↔ q ∣ N := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [hq.dvd_iff_one_le_factorization (NeZero.ne _), hq.dvd_iff_one_le_factorization (NeZero.ne _),
    primitiveTwistLevel_primePow_factorization_eq_of_ne hp f ψ hqp]

/-- **Divisibility Comparison for $p$-Power Twists**:
$\mathrm{level}(f \otimes \psi) \mid N \iff v_p(\mathrm{level}(f \otimes \psi)) \le v_p(N)$. -/
theorem primitiveTwistLevel_primePow_dvd_iff
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    f.primitiveTwistLevel ψ ∣ N ↔
      (f.primitiveTwistLevel ψ).factorization p ≤ N.factorization p := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set N' := f.primitiveTwistLevel ψ
  constructor
  · intro hdvd
    exact (Nat.factorization_le_iff_dvd (NeZero.ne N') (NeZero.ne N)).mpr hdvd p
  · intro hle
    have h1 : N' = p ^ N'.factorization p * ordCompl[p] N' :=
      (Nat.ordProj_mul_ordCompl_eq_self N' p).symm
    have h2 : N = p ^ N.factorization p * ordCompl[p] N :=
      (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    have hord : ordCompl[p] N' = ordCompl[p] N :=
      primitiveTwistLevel_primePow_ordCompl_eq hp f ψ
    rw [h1, h2, hord]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p hle) _

/-- **Order Comparison for $p$-Power Twists**:
$\mathrm{level}(f \otimes \psi) \le N \iff v_p(\mathrm{level}(f \otimes \psi)) \le v_p(N)$. -/
theorem primitiveTwistLevel_primePow_le_iff
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    f.primitiveTwistLevel ψ ≤ N ↔
      (f.primitiveTwistLevel ψ).factorization p ≤ N.factorization p := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set N' := f.primitiveTwistLevel ψ
  constructor
  · intro hle
    have hord : ordCompl[p] N' = ordCompl[p] N :=
      primitiveTwistLevel_primePow_ordCompl_eq hp f ψ
    have hmul : p ^ N'.factorization p * ordCompl[p] N ≤ p ^ N.factorization p * ordCompl[p] N := by
      calc p ^ N'.factorization p * ordCompl[p] N
          = p ^ N'.factorization p * ordCompl[p] N' := by rw [hord]
        _ = N' := Nat.ordProj_mul_ordCompl_eq_self N' p
        _ ≤ N := hle
        _ = p ^ N.factorization p * ordCompl[p] N := (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    have hpow := Nat.le_of_mul_le_mul_right hmul (Nat.ordCompl_pos p (NeZero.ne N))
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow
  · intro hle
    exact Nat.le_of_dvd (NeZero.pos N)
      ((primitiveTwistLevel_primePow_dvd_iff hp f ψ).mpr hle)

/-- **Reverse Divisibility Comparison**:
$N \mid \mathrm{level}(f \otimes \psi) \iff v_p(N) \le v_p(\mathrm{level}(f \otimes \psi))$. -/
theorem dvd_primitiveTwistLevel_primePow_iff
    {p N r : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (f : Newform N k)
    (ψ : DirichletCharacter ℂ (p ^ r)) :
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    N ∣ f.primitiveTwistLevel ψ ↔
      N.factorization p ≤ (f.primitiveTwistLevel ψ).factorization p := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set N' := f.primitiveTwistLevel ψ
  constructor
  · intro hdvd
    exact (Nat.factorization_le_iff_dvd (NeZero.ne N) (NeZero.ne N')).mpr hdvd p
  · intro hle
    have h1 : N = p ^ N.factorization p * ordCompl[p] N :=
      (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    have h2 : N' = p ^ N'.factorization p * ordCompl[p] N' :=
      (Nat.ordProj_mul_ordCompl_eq_self N' p).symm
    have hord : ordCompl[p] N' = ordCompl[p] N :=
      primitiveTwistLevel_primePow_ordCompl_eq hp f ψ
    rw [h1, h2, hord]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p hle) _

end PrimeToPLevelInvariance

/-! ### 2. Primitive Reduction of $p$-Power Dirichlet Characters -/

section PrimitivePrimePowReduction

/-- **Primitive Reduction of a $p$-Power Dirichlet Character**:
every Dirichlet character $\chi \pmod{p^r}$ factors through a primitive character
$\chi_0 \pmod{p^{r_0}}$ with $r_0 \le r$, exact conductor $\mathrm{cond}\,\chi_0 = p^{r_0}$,
and $\chi_0.\mathrm{changeLevel}\,(p^{r_0} \mid p^r) = \chi$. In particular, twisting any
newform by $\chi$ produces the exact same level and cusp form as twisting by $\chi_0$. -/
theorem exists_primitive_primePow_character {p r : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ r)) :
    ∃ (r₀ : ℕ) (hr₀ : r₀ ≤ r) (χ₀ : DirichletCharacter ℂ (p ^ r₀)),
      χ₀.conductor = p ^ r₀ ∧
      χ₀.changeLevel (Nat.pow_dvd_pow p hr₀) = χ := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  obtain ⟨r₀, hr₀, hcond⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  have : NeZero (p ^ r₀) := ⟨pow_ne_zero r₀ hp.ne_zero⟩
  let χ₀ : DirichletCharacter ℂ (p ^ r₀) := χ.primitiveCharacter.changeLevel hcond.dvd
  have hchange : χ₀.changeLevel (Nat.pow_dvd_pow p hr₀) = χ := by
    dsimp only [χ₀]
    rw [← DirichletCharacter.changeLevel_trans]
    exact DirichletCharacter.changeLevel_primitiveCharacter χ
  refine ⟨r₀, hr₀, χ₀, ?_, hchange⟩
  have hcond_eq : χ₀.conductor = (χ₀.changeLevel (Nat.pow_dvd_pow p hr₀)).conductor :=
    (DirichletCharacter.conductor_changeLevel χ₀ (Nat.pow_dvd_pow p hr₀)).symm
  rw [hcond_eq, hchange, hcond]

end PrimitivePrimePowReduction

/-! ### 3. Unconditional Atkin--Li $p$-Twist-Minimal Decomposition -/

section AtkinLiTwistMinimalDecomposition

/-- **$p$-Twist-Minimality Predicate (Atkin--Li 1978)**:
a cuspidal newform $g \in S_k^{\mathrm{new}}(\Gamma_1(N_g))$ is **$p$-twist-minimal** if its
$p$-adic level valuation $v_p(N_g)$ cannot be strictly lowered by twisting $g$ by any Dirichlet
character of $p$-power modulus. -/
def IsPTwistMinimal (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℤ}
    (g : Newform N k) : Prop :=
  ∀ (r : ℕ) (ψ : DirichletCharacter ℂ (p ^ r)),
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    N.factorization p ≤ (g.primitiveTwistLevel ψ).factorization p

/-- Equivalent divisibility characterization of `IsPTwistMinimal`:
$g$ is $p$-twist-minimal iff $N \mid \mathrm{level}(g \otimes \psi)$ for every $p$-power
character $\psi$. -/
theorem isPTwistMinimal_iff_level_dvd (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℤ}
    (g : Newform N k) :
    IsPTwistMinimal p g ↔
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ (p ^ r)),
        haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
        N ∣ g.primitiveTwistLevel ψ := by
  refine ⟨fun h r ψ ↦ ?_, fun h r ψ ↦ ?_⟩
  · exact (dvd_primitiveTwistLevel_primePow_iff hp.out g ψ).mpr (h r ψ)
  · exact (dvd_primitiveTwistLevel_primePow_iff hp.out g ψ).mp (h r ψ)

/-- Equivalent order characterization of `IsPTwistMinimal`:
$g$ is $p$-twist-minimal iff $N \le \mathrm{level}(g \otimes \psi)$ for every $p$-power
character $\psi$. -/
theorem isPTwistMinimal_iff_level_le (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℤ}
    (g : Newform N k) :
    IsPTwistMinimal p g ↔
      ∀ (r : ℕ) (ψ : DirichletCharacter ℂ (p ^ r)),
        haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
        N ≤ g.primitiveTwistLevel ψ := by
  refine ⟨fun h r ψ ↦ ?_, fun h r ψ ↦ ?_⟩
  · have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    exact Nat.le_of_dvd (NeZero.pos _) ((isPTwistMinimal_iff_level_dvd p g).mp h r ψ)
  · have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    have hmul : p ^ N.factorization p * ordCompl[p] N ≤
        p ^ (g.primitiveTwistLevel ψ).factorization p * ordCompl[p] N := by
      have hord := primitiveTwistLevel_primePow_ordCompl_eq hp.out g ψ
      calc p ^ N.factorization p * ordCompl[p] N
          = N := Nat.ordProj_mul_ordCompl_eq_self N p
        _ ≤ g.primitiveTwistLevel ψ := h r ψ
        _ = p ^ (g.primitiveTwistLevel ψ).factorization p *
              ordCompl[p] (g.primitiveTwistLevel ψ) :=
            (Nat.ordProj_mul_ordCompl_eq_self _ p).symm
        _ = p ^ (g.primitiveTwistLevel ψ).factorization p * ordCompl[p] N := by rw [hord]
    have hpow := Nat.le_of_mul_le_mul_right hmul (Nat.ordCompl_pos p (NeZero.ne N))
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hpow

/-- Every good-level newform ($p \nmid N_g$) is automatically $p$-twist-minimal ($v_p(N_g) = 0$). -/
theorem isPTwistMinimal_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {N_g : ℕ} [NeZero N_g] {k : ℤ}
    (g : Newform N_g k) (hpNg : ¬ p ∣ N_g) :
    IsPTwistMinimal p g := by
  intro r ψ
  rw [Nat.factorization_eq_zero_of_not_dvd hpNg]
  exact Nat.zero_le _

/-- **Unconditional Atkin--Li $p$-Twist-Minimal Decomposition**:
for EVERY cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ (any weight $k \in \mathbb{Z}$,
any level $N \ge 1$) and EVERY prime $p$, there exist a $p$-twist-minimal newform
$g \in S_k^{\mathrm{new}}(\Gamma_1(N_g))$ and a primitive $p$-power Dirichlet character
$\chi_p \pmod{p^r}$ ($\mathrm{cond}\,\chi_p = p^r$) such that:
1. $N = g.\mathrm{primitiveTwistLevel}\,\chi_p$ and
   `⇑f.toCuspForm = ⇑(g.primitiveTwist χ_p).toCuspForm`;
2. `IsPTwistMinimal p g`;
3. $N_g \mid N$, $\mathrm{ordCompl}_p(N_g) = \mathrm{ordCompl}_p(N)$, and
   $v_p(N_g) \le v_p(N)$ (and $v_p(N_g) \le v_p(\mathrm{level}(f \otimes \psi))$ for every
   $p$-power character $\psi$). -/
theorem exists_pTwistMinimal_decomposition (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℤ}
    (f : Newform N k) :
    ∃ (N_g : ℕ) (_ : NeZero N_g) (g : Newform N_g k) (r : ℕ)
      (χ_p : DirichletCharacter ℂ (p ^ r)),
      haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
      χ_p.conductor = p ^ r ∧
      N = g.primitiveTwistLevel χ_p ∧
      ⇑f.toCuspForm = ⇑(g.primitiveTwist χ_p).toCuspForm ∧
      IsPTwistMinimal p g ∧
      N_g ∣ N ∧
      ordCompl[p] N_g = ordCompl[p] N ∧
      (∀ (r' : ℕ) (ψ : DirichletCharacter ℂ (p ^ r')),
        haveI : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.out.ne_zero⟩
        N_g.factorization p ≤ (f.primitiveTwistLevel ψ).factorization p) := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ (r₁ : ℕ) (ψ₁ : DirichletCharacter ℂ (p ^ r₁)),
      haveI : NeZero (p ^ r₁) := ⟨pow_ne_zero r₁ hp.out.ne_zero⟩
      (f.primitiveTwistLevel ψ₁).factorization p = m
  have hex : ∃ m, P m := by
    refine ⟨N.factorization p, 0, (1 : DirichletCharacter ℂ (p ^ 0)), ?_⟩
    have : NeZero (p ^ 0) := ⟨pow_ne_zero 0 hp.out.ne_zero⟩
    rw [Newform.primitiveTwistLevel_one]
  let m₀ : ℕ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  have hmin : ∀ m, P m → m₀ ≤ m := fun m hm ↦ Nat.find_min' hex hm
  obtain ⟨r₁, ψ₁, hfac_m₀⟩ := hm₀
  have : NeZero (p ^ r₁) := ⟨pow_ne_zero r₁ hp.out.ne_zero⟩
  set N_g : ℕ := f.primitiveTwistLevel ψ₁
  set g : Newform N_g k := f.primitiveTwist ψ₁
  obtain ⟨r, hr_le, χ_p, hχ_cond, hχ_change⟩ :=
    exists_primitive_primePow_character hp.out ψ₁⁻¹
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hN_eq : N = g.primitiveTwistLevel χ_p := by
    have h1 := f.primitiveTwistLevel_primitiveTwist_inv ψ₁
    rw [← hχ_change, Newform.primitiveTwistLevel_changeLevel] at h1
    exact h1.symm
  have hf_eq : ⇑f.toCuspForm = ⇑(g.primitiveTwist χ_p).toCuspForm := by
    have h1 := f.coe_primitiveTwist_primitiveTwist_inv ψ₁
    rw [← hχ_change, Newform.coe_primitiveTwist_changeLevel] at h1
    exact h1.symm
  have hmin_f : ∀ (r' : ℕ) (ψ : DirichletCharacter ℂ (p ^ r')),
      haveI : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.out.ne_zero⟩
      N_g.factorization p ≤ (f.primitiveTwistLevel ψ).factorization p := by
    intro r' ψ
    have : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.out.ne_zero⟩
    rw [hfac_m₀]
    exact hmin _ ⟨r', ψ, rfl⟩
  have hmin_g : IsPTwistMinimal p g := by
    intro r' η
    have : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.out.ne_zero⟩
    set s := max r₁ r'
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
    have hd1 : p ^ r₁ ∣ p ^ s := Nat.pow_dvd_pow p (le_max_left r₁ r')
    have hd2 : p ^ r' ∣ p ^ s := Nat.pow_dvd_pow p (le_max_right r₁ r')
    rw [show g.primitiveTwistLevel η =
        f.primitiveTwistLevel (ψ₁.changeLevel hd1 * η.changeLevel hd2) from
      f.primitiveTwistLevel_primitiveTwist_of_dvd ψ₁ η hd1 hd2]
    exact hmin_f s (ψ₁.changeLevel hd1 * η.changeLevel hd2)
  have hNg_dvd : N_g ∣ N := by
    refine (primitiveTwistLevel_primePow_dvd_iff hp.out f ψ₁).mpr ?_
    have h1 := hmin_f 0 (1 : DirichletCharacter ℂ (p ^ 0))
    simpa only [Newform.primitiveTwistLevel_one] using h1
  have hord : ordCompl[p] N_g = ordCompl[p] N :=
    primitiveTwistLevel_primePow_ordCompl_eq hp.out f ψ₁
  exact ⟨N_g, inferInstance, g, r, χ_p, hχ_cond, hN_eq, hf_eq, hmin_g, hNg_dvd, hord, hmin_f⟩

private theorem primitiveTwistLevel_eq_of_level_eq_and_coe_eq {N₁ N₂ M : ℕ} [NeZero N₁]
    [NeZero N₂] [NeZero M] {k : ℤ} {f₁ : Newform N₁ k} {f₂ : Newform N₂ k}
    (hL : N₁ = N₂) (hC : ⇑f₁.toCuspForm = ⇑f₂.toCuspForm) (ψ : DirichletCharacter ℂ M) :
    f₁.primitiveTwistLevel ψ = f₂.primitiveTwistLevel ψ := by
  subst hL
  have h : f₁ = f₂ := Newform.ext (DFunLike.ext' hC)
  rw [h]

/-- **Good-Level Stability for $p$-Twist-Minimal Representatives**:
if $f$ is a $p$-power twist of a good-level newform $g_0$ ($p \nmid N_0$), then ANY
$p$-twist-minimal representative $g$ of $f$ also has good level ($p \nmid N_g$). -/
theorem not_dvd_of_isPTwistMinimal_of_eq_primitiveTwist_good
    (p : ℕ) [hp : Fact p.Prime] {N N_0 N_g r₀ r : ℕ} [NeZero N] [NeZero N_0] [NeZero N_g]
    {k : ℤ} (f : Newform N k) (g₀ : Newform N_0 k) (hpN0 : ¬ p ∣ N_0)
    (χ₀ : DirichletCharacter ℂ (p ^ r₀))
    (hf0 : ⇑f.toCuspForm = ⇑(g₀.primitiveTwist χ₀).toCuspForm)
    (hf0_lvl : N = g₀.primitiveTwistLevel χ₀)
    (g : Newform N_g k) (hg_min : IsPTwistMinimal p g)
    (χ : DirichletCharacter ℂ (p ^ r))
    (hf : ⇑f.toCuspForm = ⇑(g.primitiveTwist χ).toCuspForm)
    (hf_lvl : N = g.primitiveTwistLevel χ) :
    ¬ p ∣ N_g := by
  have : NeZero (p ^ r₀) := ⟨pow_ne_zero r₀ hp.out.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hsame : g.primitiveTwistLevel χ = g₀.primitiveTwistLevel χ₀ :=
    hf_lvl.symm.trans hf0_lvl
  have hcoe_same : ⇑(g.primitiveTwist χ).toCuspForm = ⇑(g₀.primitiveTwist χ₀).toCuspForm :=
    hf.symm.trans hf0
  set s := max r r₀
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
  have hdr : p ^ r ∣ p ^ s := Nat.pow_dvd_pow p (le_max_left r r₀)
  have hdr0 : p ^ r₀ ∣ p ^ s := Nat.pow_dvd_pow p (le_max_right r r₀)
  have htw_lvl : (g.primitiveTwist χ).primitiveTwistLevel χ₀⁻¹ = N_0 := by
    rw [primitiveTwistLevel_eq_of_level_eq_and_coe_eq hsame hcoe_same χ₀⁻¹]
    exact g₀.primitiveTwistLevel_primitiveTwist_inv χ₀
  have hle0 : N_g.factorization p ≤ N_0.factorization p := by
    rw [← htw_lvl, g.primitiveTwistLevel_primitiveTwist_of_dvd χ χ₀⁻¹ hdr hdr0]
    exact hg_min s (χ.changeLevel hdr * χ₀⁻¹.changeLevel hdr0)
  rw [Nat.factorization_eq_zero_of_not_dvd hpN0] at hle0
  intro hpNg
  have hpos := hp.out.factorization_pos_of_dvd (NeZero.ne N_g) hpNg
  omega

/-- **Nontriviality of the Twisting Character when Descending from Bad to Good Level**:
if $f = g \otimes \chi_p$ has bad level ($p \mid N$) while $g$ has good level ($p \nmid N_g$),
then $\chi_p$ is necessarily nonprincipal ($\chi_p \ne 1$), $1 \le r$, and $3 \le p^r$. -/
theorem primitive_primePow_nontrivial_of_bad_from_good
    (p : ℕ) [hp : Fact p.Prime] {N N_g r : ℕ} [NeZero N_g] {k : ℤ}
    (hpN : p ∣ N) (hpNg : ¬ p ∣ N_g)
    (g : Newform N_g k) (χ_p : DirichletCharacter ℂ (p ^ r))
    (hf_lvl : N = g.primitiveTwistLevel χ_p) :
    χ_p ≠ 1 ∧ 1 ≤ r ∧ 3 ≤ p ^ r := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hne1 : χ_p ≠ 1 := by
    intro h1
    rw [h1, Newform.primitiveTwistLevel_one] at hf_lvl
    exact hpNg (hf_lvl ▸ hpN)
  have h3 : 3 ≤ p ^ r := DirichletCharacter.three_le_level_of_ne_one hne1
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at h3
    omega
  exact ⟨hne1, hr, h3⟩

end AtkinLiTwistMinimalDecomposition

/-! ### 4. Exact $3$-Way Arithmetic Classification of $p$-Twist-Minimal Newforms -/

section ArithmeticTrichotomy

/-- **Three-Way Arithmetic Classification of a $p$-Twist-Minimal Newform** at a prime $p$:
1. `good`: $p \nmid N_g$ (good reduction at $p$);
2. `steinbergNodal`: $v_p(N_g) = 1$, $v_p(\mathrm{cond}\,\chi_g) = 0$, and
   $a_p(g)^2 = \chi_g^{(p)}(p)\,p^{k - 2} \ne 0$ (Deligne--Rapoport nodal / Steinberg regime);
3. `ramifiedPrincipalSeriesOrSupercuspidal`: $v_p(N_g) \ge 2 \lor v_p(\mathrm{cond}\,\chi_g) \ge 1$
   (splitting cleanly into Li Regime 2 ramified principal series and Li Regime 3 supercuspidal). -/
inductive PTwistMinimalArithmeticCase (p : ℕ) {N_g : ℕ} [NeZero N_g] {k : ℤ}
    (g : Newform N_g k) : Prop where
  /-- Case 1: Good reduction ($p \nmid N_g$). -/
  | good (hpNg : ¬ p ∣ N_g)
  /-- Case 2: Steinberg / Deligne--Rapoport nodal ($v_p(N_g) = 1$,
  $v_p(\mathrm{cond}\,\chi_g) = 0$). -/
  | steinbergNodal
      (hN1 : N_g.factorization p = 1)
      (hc0 : g.dirichletLift.conductor.factorization p = 0)
      (hap_sq : (qExpansion 1 g.toCuspForm).coeff p ^ 2 =
        primeToPart p g.dirichletLift p * (p : ℂ) ^ (k - 2))
      (hap_ne : (qExpansion 1 g.toCuspForm).coeff p ≠ 0)
  /-- Case 3: Ramified principal series ($c = v \ge 1$) or higher-conductor / supercuspidal
  ($v \ge 2$, $c < v$). -/
  | ramifiedPrincipalSeriesOrSupercuspidal
      (hbad : 2 ≤ N_g.factorization p ∨ 1 ≤ g.dirichletLift.conductor.factorization p)
      (hli :
        (1 ≤ N_g.factorization p ∧
          g.dirichletLift.conductor.factorization p = N_g.factorization p ∧
          ‖(qExpansion 1 g.toCuspForm).coeff p‖ = Real.sqrt p ^ (k - 1) ∧
          (qExpansion 1 g.toCuspForm).coeff p ≠ 0) ∨
        (2 ≤ N_g.factorization p ∧
          g.dirichletLift.conductor.factorization p < N_g.factorization p ∧
          (qExpansion 1 g.toCuspForm).coeff p = 0))

/-- **Exact $3$-Way Arithmetic Classification of Every Newform at $p$** (and in particular every
$p$-twist-minimal newform):
1. Good ($p \nmid N_g$);
2. Steinberg / Deligne--Rapoport nodal ($v_p(N_g) = 1$, $v_p(\mathrm{cond}\,\chi_g) = 0$,
   $a_p(g)^2 = \chi_g^{(p)}(p)\,p^{k - 2} \ne 0$);
3. Ramified principal series ($v = c \ge 1$, $\|a_p(g)\| = (\sqrt{p})^{k - 1} \ne 0$) or
   higher-conductor / supercuspidal ($v \ge 2$, $c < v$, $a_p(g) = 0$). -/
theorem pTwistMinimal_arithmetic_trichotomy {p N_g : ℕ} [NeZero N_g] {k : ℤ}
    (hp : p.Prime) (g : Newform N_g k) :
    PTwistMinimalArithmeticCase p g := by
  by_cases hpNg : p ∣ N_g
  · have hv_pos : 1 ≤ N_g.factorization p := hp.factorization_pos_of_dvd (NeZero.ne N_g) hpNg
    have hle : g.dirichletLift.conductor.factorization p ≤ N_g.factorization p :=
      (Nat.factorization_le_iff_dvd g.dirichletLift.conductor_ne_zero (NeZero.ne N_g)).mpr
        g.dirichletLift.conductor_dvd_level p
    rcases hle.lt_or_eq with hlt | heq
    · by_cases hv1 : N_g.factorization p = 1
      · have hc0 : g.dirichletLift.conductor.factorization p = 0 := by omega
        have hsq := g.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hv1 hc0
        have hne : (qExpansion 1 g.toCuspForm).coeff p ≠ 0 :=
          (g.qExpansion_coeff_prime_ne_zero_iff hp hpNg).mpr (by omega)
        exact .steinbergNodal hv1 hc0 hsq hne
      · have hv2 : 2 ≤ N_g.factorization p := by omega
        exact .ramifiedPrincipalSeriesOrSupercuspidal (Or.inl hv2)
          (Or.inr ⟨hv2, hlt,
            g.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hv2 hlt⟩)
    · have hc_pos : 1 ≤ g.dirichletLift.conductor.factorization p := by omega
      have hnorm := g.norm_qExpansion_coeff_prime_of_factorization_conductor_eq hp hpNg heq
      have hne : (qExpansion 1 g.toCuspForm).coeff p ≠ 0 :=
        (g.qExpansion_coeff_prime_ne_zero_iff hp hpNg).mpr (by omega)
      exact .ramifiedPrincipalSeriesOrSupercuspidal (Or.inr hc_pos)
        (Or.inl ⟨hv_pos, heq, hnorm, hne⟩)
  · exact .good hpNg

/-- **Mutual Exclusivity of the Three Arithmetic Regimes**:
the three arithmetic conditions (`¬ p ∣ N_g`, `v_p(N_g) = 1 ∧ v_p(cond χ_g) = 0`, and
`2 ≤ v_p(N_g) ∨ 1 ≤ v_p(cond χ_g)`) are pairwise disjoint. -/
theorem pTwistMinimal_arithmetic_trichotomy_exclusive {p N_g : ℕ} [NeZero N_g] {k : ℤ}
    (g : Newform N_g k) :
    ¬ (¬ p ∣ N_g ∧ N_g.factorization p = 1 ∧ g.dirichletLift.conductor.factorization p = 0) ∧
    ¬ (¬ p ∣ N_g ∧ (2 ≤ N_g.factorization p ∨ 1 ≤ g.dirichletLift.conductor.factorization p)) ∧
    ¬ ((N_g.factorization p = 1 ∧ g.dirichletLift.conductor.factorization p = 0) ∧
      (2 ≤ N_g.factorization p ∨ 1 ≤ g.dirichletLift.conductor.factorization p)) := by
  have hle : g.dirichletLift.conductor.factorization p ≤ N_g.factorization p :=
    (Nat.factorization_le_iff_dvd g.dirichletLift.conductor_ne_zero (NeZero.ne N_g)).mpr
      g.dirichletLift.conductor_dvd_level p
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hndvd, hv1, -⟩
    have h0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    omega
  · rintro ⟨hndvd, hbad⟩
    have h0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    omega
  · rintro ⟨⟨hv1, hc0⟩, hbad⟩
    omega

/-- **Combined Unconditional Atkin--Li Decomposition + $3$-Way Arithmetic Classification**:
every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ decomposes as $f = g \otimes \chi_p$
for a $p$-twist-minimal newform $g$ of level $N_g \mid N$ and a primitive $p$-power character
$\chi_p \pmod{p^r}$, with $g$ falling into one of the three exact mutually exclusive regimes:
1. Good reduction ($p \nmid N_g$);
2. Steinberg / Deligne--Rapoport nodal ($v_p(N_g) = 1$, $v_p(\mathrm{cond}\,\chi_g) = 0$,
   $a_p(g)^2 = \chi_g^{(p)}(p)\,p^{k - 2} \ne 0$);
3. Ramified principal series or supercuspidal
   ($v_p(N_g) \ge 2 \lor v_p(\mathrm{cond}\,\chi_g) \ge 1$). -/
theorem exists_pTwistMinimal_decomposition_trichotomy (p : ℕ) [hp : Fact p.Prime] {N : ℕ}
    [NeZero N] {k : ℤ} (f : Newform N k) :
    ∃ (N_g : ℕ) (_ : NeZero N_g) (g : Newform N_g k) (r : ℕ)
      (χ_p : DirichletCharacter ℂ (p ^ r)),
      haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
      χ_p.conductor = p ^ r ∧
      N = g.primitiveTwistLevel χ_p ∧
      ⇑f.toCuspForm = ⇑(g.primitiveTwist χ_p).toCuspForm ∧
      IsPTwistMinimal p g ∧
      N_g ∣ N ∧
      ordCompl[p] N_g = ordCompl[p] N ∧
      PTwistMinimalArithmeticCase p g := by
  obtain ⟨N_g, hNe, g, r, χ_p, hcond, hN, hcoe, hmin, hdvd, hord, -⟩ :=
    exists_pTwistMinimal_decomposition p f
  exact ⟨N_g, hNe, g, r, χ_p, hcond, hN, hcoe, hmin, hdvd, hord,
    pTwistMinimal_arithmetic_trichotomy hp.out g⟩

end ArithmeticTrichotomy

end PaperLib.NumberTheory.EulerSystems.Kato.NewformTwistDescent
end
