module

public import PaperLib.NumberTheory.Padics.LacunaryPhi.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Minimal Modular Polynomials and Minimal-Degree Conjecture for $\Phi_p$

This module defines monic annihilating polynomials and minimal monic polynomials for the
lacunary prime-power series $\Phi_p(X) = \sum_{k \ge 0} X^{p^k}$ modulo prime powers $p^\gamma$,
along with the canonical open conjecture predicting the minimal $t$-degree
$d^{(\gamma)} = \min \{d \in \mathbb{N} : v_p(d!) \ge \gamma\}$.

## Main declarations

- `PaperLib.PowerSeries.IsLacunaryPhiAnnihilator`: predicate asserting that a monic polynomial
  $A(z, t) \in (\mathbb{Z}[z])[t]$ satisfies $A(z, \Phi_p(z)) \equiv 0 \pmod{p^\gamma}$, with
  closure under lowering $\gamma$, multiplication, and powers.
- `PaperLib.PowerSeries.isLacunaryPhiAnnihilator_artinSchreier_pow`: $(t^p - t + z)^\gamma$
  annihilates $\Phi_p(z)$ modulo $p^\gamma$.
- `PaperLib.PowerSeries.IsLacunaryPhiMinPoly`: predicate for minimal-degree monic annihilating
  polynomials modulo $p^\gamma$, with `PaperLib.PowerSeries.exists_isLacunaryPhiMinPoly`.
- `PaperLib.PowerSeries.lacunaryPhiMinDegBound`: the lower-bound degree
  $d^{(\gamma)} = \min \{d \in \mathbb{N} : \gamma \le v_p(d!)\}$, with base cases and minimality.
- `PaperLib.PowerSeries.LacunaryPhiMinDegAt`, `PaperLib.PowerSeries.LacunaryPhiMinDegConjecture`:
  the open conjecture (Kauers--Krattenthaler--Müller 2012 for $p = 2$; Krattenthaler--Müller 2015
  for arbitrary primes $p$) that every minimal monic polynomial modulo $p^\gamma$ has $t$-degree
  $d^{(\gamma)}$.
- `PaperLib.PowerSeries.isLacunaryPhiMinPoly_two_one`,
  `PaperLib.PowerSeries.lacunaryPhiMinDegAt_two_one`: concrete verification that $t^2 - t + z$ is
  minimal for $p = 2$, $\gamma = 1$ with degree $2 = d^{(1)}$.
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section MinDegConjecture

open Polynomial

/-- A monic polynomial $A(z, t) \in (\mathbb{Z}[z])[t]$ is an annihilator for $\Phi_p(z)$
modulo $p^\gamma$ if $A$ is monic in $t$ and $A(z, \Phi_p(z)) = 0$ in
$(\mathbb{Z}/p^\gamma\mathbb{Z})\llbracket z \rrbracket$. -/
@[expose] def IsLacunaryPhiAnnihilator (p γ : ℕ) (A : Polynomial (Polynomial ℤ)) : Prop :=
  A.Monic ∧
    A.eval₂
      (Polynomial.coeToPowerSeries.ringHom.comp
        (Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ γ)))))
      (lacunaryPhi p (ZMod (p ^ γ))) = 0

/-- Unfolding lemma for `PaperLib.PowerSeries.IsLacunaryPhiAnnihilator`. -/
theorem isLacunaryPhiAnnihilator_def (p γ : ℕ) (A : Polynomial (Polynomial ℤ)) :
    IsLacunaryPhiAnnihilator p γ A =
      (A.Monic ∧
        A.eval₂ (Polynomial.coeToPowerSeries.ringHom.comp
          (Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ γ)))))
          (lacunaryPhi p (ZMod (p ^ γ))) = 0) :=
  rfl

/-- Characterization of `PaperLib.PowerSeries.IsLacunaryPhiAnnihilator`. -/
@[simp, grind =]
theorem isLacunaryPhiAnnihilator_iff {p γ : ℕ} {A : Polynomial (Polynomial ℤ)} :
    IsLacunaryPhiAnnihilator p γ A ↔
      A.Monic ∧
        A.eval₂ (Polynomial.coeToPowerSeries.ringHom.comp
          (Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ γ)))))
          (lacunaryPhi p (ZMod (p ^ γ))) = 0 :=
  Iff.rfl

/-- Accessor for the monicity of an annihilating polynomial. -/
theorem IsLacunaryPhiAnnihilator.monic {p γ : ℕ} {A : Polynomial (Polynomial ℤ)}
    (hA : IsLacunaryPhiAnnihilator p γ A) : A.Monic :=
  hA.1

/-- Accessor for the vanishing evaluation of an annihilating polynomial modulo $p^\gamma$. -/
theorem IsLacunaryPhiAnnihilator.eval_eq_zero {p γ : ℕ} {A : Polynomial (Polynomial ℤ)}
    (hA : IsLacunaryPhiAnnihilator p γ A) :
    A.eval₂ (Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ γ)))))
      (lacunaryPhi p (ZMod (p ^ γ))) = 0 :=
  hA.2

/-- The Artin--Schreier power $(t^p - t + z)^\gamma \in (\mathbb{Z}[z])[t]$ is a monic
annihilator for $\Phi_p(z)$ modulo $p^\gamma$ whenever $p$ is prime. -/
theorem isLacunaryPhiAnnihilator_artinSchreier_pow (p γ : ℕ) [hp : Fact p.Prime] :
    IsLacunaryPhiAnnihilator p γ
      ((Polynomial.X ^ p - Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ γ) := by
  rw [isLacunaryPhiAnnihilator_iff]
  refine ⟨?_, ?_⟩
  · have hmon :
        (Polynomial.X ^ p - Polynomial.X +
          Polynomial.C (Polynomial.X : Polynomial ℤ)).Monic := by
      refine Polynomial.Monic.add_of_left ?_ ?_
      · refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p) ?_
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hp.1.one_lt
      · rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact lt_of_le_of_lt Polynomial.degree_C_le
            (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_pos.mpr hp.1.pos)
        · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact WithBot.coe_lt_coe.mpr hp.1.one_lt
    exact hmon.pow γ
  · simp only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hzx :
        Polynomial.coeToPowerSeries.ringHom
          (Polynomial.map (Int.castRingHom (ZMod (p ^ γ)))
            (Polynomial.X : Polynomial ℤ)) =
          (PowerSeries.X : (ZMod (p ^ γ))⟦X⟧) := by
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, hzx]
    exact lacunaryPhi_pow_sub_add_X_pow_eq_zero γ

/-- Predicate stating that $A(z, t) \in (\mathbb{Z}[z])[t]$ is a minimal monic annihilating
polynomial for $\Phi_p(z)$ modulo $p^\gamma$. -/
@[expose] def IsLacunaryPhiMinPoly (p γ : ℕ) (A : Polynomial (Polynomial ℤ)) : Prop :=
  IsLacunaryPhiAnnihilator p γ A ∧
    ∀ B : Polynomial (Polynomial ℤ), IsLacunaryPhiAnnihilator p γ B → A.natDegree ≤ B.natDegree

/-- Unfolding lemma for `PaperLib.PowerSeries.IsLacunaryPhiMinPoly`. -/
theorem isLacunaryPhiMinPoly_def (p γ : ℕ) (A : Polynomial (Polynomial ℤ)) :
    IsLacunaryPhiMinPoly p γ A =
      (IsLacunaryPhiAnnihilator p γ A ∧
        ∀ B : Polynomial (Polynomial ℤ), IsLacunaryPhiAnnihilator p γ B →
          A.natDegree ≤ B.natDegree) :=
  rfl

/-- Characterization of `PaperLib.PowerSeries.IsLacunaryPhiMinPoly`. -/
@[grind =]
theorem isLacunaryPhiMinPoly_iff {p γ : ℕ} {A : Polynomial (Polynomial ℤ)} :
    IsLacunaryPhiMinPoly p γ A ↔
      IsLacunaryPhiAnnihilator p γ A ∧
        ∀ B : Polynomial (Polynomial ℤ), IsLacunaryPhiAnnihilator p γ B →
          A.natDegree ≤ B.natDegree :=
  Iff.rfl

/-- Every prime $p$ and exponent $\gamma \in \mathbb{N}$ admit a minimal monic polynomial
for $\Phi_p(z)$ modulo $p^\gamma$. -/
theorem exists_isLacunaryPhiMinPoly (p γ : ℕ) [Fact p.Prime] :
    ∃ A : Polynomial (Polynomial ℤ), IsLacunaryPhiMinPoly p γ A := by
  classical
  let S : Set ℕ := {d : ℕ | ∃ B : Polynomial (Polynomial ℤ),
    IsLacunaryPhiAnnihilator p γ B ∧ B.natDegree = d}
  have hS : S.Nonempty := by
    let B₀ := (Polynomial.X ^ p - Polynomial.X +
      Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ γ
    exact ⟨B₀.natDegree, B₀, isLacunaryPhiAnnihilator_artinSchreier_pow p γ, rfl⟩
  obtain ⟨A, hA_ann, hA_deg⟩ := Nat.sInf_mem hS
  refine ⟨A, hA_ann, fun B hB ↦ ?_⟩
  rw [hA_deg]
  exact Nat.sInf_le ⟨B, hB, rfl⟩

/-- The minimal degree bound $d^{(\gamma)} := \min \{d \in \mathbb{N} : \gamma \le v_p(d!)\}$
conjectured to equal the $t$-degree of any minimal monic polynomial for $\Phi_p$ modulo
$p^\gamma$. -/
@[expose] noncomputable def lacunaryPhiMinDegBound (p γ : ℕ) : ℕ :=
  sInf {d : ℕ | γ ≤ padicValNat p d.factorial}

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryPhiMinDegBound`. -/
theorem lacunaryPhiMinDegBound_def (p γ : ℕ) :
    lacunaryPhiMinDegBound p γ = sInf {d : ℕ | γ ≤ padicValNat p d.factorial} :=
  rfl

private lemma exists_le_padicValNat_factorial (p γ : ℕ) [hp : Fact p.Prime] :
    ∃ d : ℕ, γ ≤ padicValNat p d.factorial := by
  refine ⟨p * γ, ?_⟩
  rw [Nat.padicValNat_def, multiplicity_factorial_mul γ]
  exact Nat.le_add_left γ _

/-- For every prime $p$ and exponent $\gamma \in \mathbb{N}$, the lower-bound degree
$d^{(\gamma)}$ satisfies $\gamma \le v_p((d^{(\gamma)})!)$. -/
theorem le_padicValNat_factorial_lacunaryPhiMinDegBound (p γ : ℕ) [Fact p.Prime] :
    γ ≤ padicValNat p (lacunaryPhiMinDegBound p γ).factorial := by
  rw [lacunaryPhiMinDegBound_def]
  exact Nat.sInf_mem (s := {d : ℕ | γ ≤ padicValNat p d.factorial})
    (exists_le_padicValNat_factorial p γ)

/-- Minimality property of `lacunaryPhiMinDegBound`: if $\gamma \le v_p(d!)$ then
$d^{(\gamma)} \le d$. -/
theorem lacunaryPhiMinDegBound_le {p γ d : ℕ} (hd : γ ≤ padicValNat p d.factorial) :
    lacunaryPhiMinDegBound p γ ≤ d := by
  rw [lacunaryPhiMinDegBound_def]
  exact Nat.sInf_le hd

/-- At $\gamma = 0$, the minimal degree bound is $d^{(0)} = 0$. -/
@[simp]
theorem lacunaryPhiMinDegBound_zero (p : ℕ) :
    lacunaryPhiMinDegBound p 0 = 0 := by
  rw [lacunaryPhiMinDegBound_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (Nat.zero_le _))

private lemma prime_dvd_factorial_le {p d : ℕ} (hp : p.Prime) (h : p ∣ d.factorial) :
    p ≤ d := by
  induction d with
  | zero => exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | succ k ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with hk | hk
    · exact Nat.le_of_dvd (Nat.succ_pos k) hk
    · exact Nat.le_succ_of_le (ih hk)

/-- At $\gamma = 1$ for any prime $p$, the minimal degree bound is $d^{(1)} = p$. -/
theorem lacunaryPhiMinDegBound_one (p : ℕ) [hp : Fact p.Prime] :
    lacunaryPhiMinDegBound p 1 = p := by
  refine le_antisymm ?_ ?_
  · apply lacunaryPhiMinDegBound_le
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (Nat.factorial_ne_zero p)
      (Nat.dvd_factorial hp.1.pos le_rfl)
  · by_contra hlt
    have hlt' : lacunaryPhiMinDegBound p 1 < p := lt_of_not_ge hlt
    have h1 := le_padicValNat_factorial_lacunaryPhiMinDegBound p 1
    rw [Nat.padicValNat_def] at h1
    have hdvd : p ∣ (lacunaryPhiMinDegBound p 1).factorial := dvd_of_one_le_multiplicity h1
    exact absurd (prime_dvd_factorial_le hp.1 hdvd) (not_le_of_gt hlt')

private lemma eval_polyZModPowerSeriesHom_eq_map (p M : ℕ) (A : Polynomial (Polynomial ℤ)) :
    A.eval₂
      (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod M))))
      (lacunaryPhi p (ZMod M)) =
      (A.eval₂ Polynomial.coeToPowerSeries.ringHom (lacunaryPhi p ℤ)).map
        (Int.castRingHom (ZMod M)) := by
  induction A using Polynomial.induction_on' with
  | add A B ihA ihB =>
    simp only [Polynomial.eval₂_add, map_add, ihA, ihB]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_lacunaryPhi, RingHom.comp_apply,
      Polynomial.coe_mapRingHom]
    congr 1
    ext k
    simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- Characterization of annihilating $\Phi_p(z)$ modulo $p^\gamma$: evaluation modulo $p^\gamma$
vanishes if and only if every power-series coefficient of $A(z, \Phi_p(z))$ over $\mathbb{Z}$ is
divisible by $p^\gamma$. -/
theorem isLacunaryPhiAnnihilator_iff_dvd {p γ : ℕ} {A : Polynomial (Polynomial ℤ)} :
    IsLacunaryPhiAnnihilator p γ A ↔
      A.Monic ∧ ∀ n : ℕ, ((p ^ γ : ℕ) : ℤ) ∣
        PowerSeries.coeff n (A.eval₂ Polynomial.coeToPowerSeries.ringHom (lacunaryPhi p ℤ)) := by
  rw [isLacunaryPhiAnnihilator_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [eval_polyZModPowerSeriesHom_eq_map, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [PowerSeries.coeff_map, map_zero, Int.coe_castRingHom]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ γ)

/-- Lowering the prime-power modulus preserves annihilators of $\Phi_p(z)$. -/
theorem IsLacunaryPhiAnnihilator.of_le {p γ₁ γ₂ : ℕ} {A : Polynomial (Polynomial ℤ)}
    (h : IsLacunaryPhiAnnihilator p γ₂ A) (hle : γ₁ ≤ γ₂) :
    IsLacunaryPhiAnnihilator p γ₁ A := by
  rw [isLacunaryPhiAnnihilator_iff_dvd] at h ⊢
  refine ⟨h.1, fun n ↦ dvd_trans ?_ (h.2 n)⟩
  exact_mod_cast pow_dvd_pow p hle

/-- The product of annihilators modulo $p^{\gamma_1}$ and $p^{\gamma_2}$ annihilates $\Phi_p(z)$
modulo $p^{\gamma_1 + \gamma_2}$. -/
theorem IsLacunaryPhiAnnihilator.mul {p γ₁ γ₂ : ℕ} {A B : Polynomial (Polynomial ℤ)}
    (hA : IsLacunaryPhiAnnihilator p γ₁ A) (hB : IsLacunaryPhiAnnihilator p γ₂ B) :
    IsLacunaryPhiAnnihilator p (γ₁ + γ₂) (A * B) := by
  rw [isLacunaryPhiAnnihilator_iff_dvd] at hA hB ⊢
  refine ⟨hA.1.mul hB.1, fun n ↦ ?_⟩
  simp only [Polynomial.eval₂_mul, PowerSeries.coeff_mul, pow_add]
  refine Finset.dvd_sum fun ij _ ↦ ?_
  exact mul_dvd_mul (mod_cast hA.2 ij.1) (mod_cast hB.2 ij.2)

/-- Raising an annihilator modulo $p^\gamma$ to the $k$-th power produces an annihilator modulo
$p^{k\gamma}$. -/
theorem IsLacunaryPhiAnnihilator.pow {p γ k : ℕ} {A : Polynomial (Polynomial ℤ)}
    (hA : IsLacunaryPhiAnnihilator p γ A) :
    IsLacunaryPhiAnnihilator p (k * γ) (A ^ k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, pow_zero, isLacunaryPhiAnnihilator_iff_dvd]
    exact ⟨Polynomial.monic_one, fun n ↦ by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hA

/-- Predicate asserting that every minimal monic annihilating polynomial for $\Phi_p(z)$ modulo
$p^\gamma$ has $t$-degree equal to $d^{(\gamma)} = \min \{d \in \mathbb{N} : \gamma \le v_p(d!)\}$.
-/
@[expose] def LacunaryPhiMinDegAt (p γ : ℕ) : Prop :=
  ∀ A : Polynomial (Polynomial ℤ), IsLacunaryPhiMinPoly p γ A →
    A.natDegree = lacunaryPhiMinDegBound p γ

/-- Unfolding lemma for `PaperLib.PowerSeries.LacunaryPhiMinDegAt`. -/
theorem lacunaryPhiMinDegAt_def (p γ : ℕ) :
    LacunaryPhiMinDegAt p γ =
      (∀ A : Polynomial (Polynomial ℤ), IsLacunaryPhiMinPoly p γ A →
        A.natDegree = lacunaryPhiMinDegBound p γ) :=
  rfl

/-- Characterization of `PaperLib.PowerSeries.LacunaryPhiMinDegAt`. -/
@[grind =]
theorem lacunaryPhiMinDegAt_iff {p γ : ℕ} :
    LacunaryPhiMinDegAt p γ ↔
      ∀ A : Polynomial (Polynomial ℤ), IsLacunaryPhiMinPoly p γ A →
        A.natDegree = lacunaryPhiMinDegBound p γ :=
  Iff.rfl

/-- At $\gamma = 0$, every minimal polynomial modulo $p^0 = 1$ has degree $0 = d^{(0)}$. -/
theorem lacunaryPhiMinDegAt_zero (p : ℕ) : LacunaryPhiMinDegAt p 0 := by
  intro A hA
  rw [lacunaryPhiMinDegBound_zero]
  have h1 : IsLacunaryPhiAnnihilator p 0 1 := by
    rw [isLacunaryPhiAnnihilator_iff_dvd]
    exact ⟨Polynomial.monic_one, fun n ↦ by simp⟩
  exact Nat.eq_zero_of_le_zero ((hA.2 1 h1).trans (by simp))

/-- Open minimal-degree conjecture for minimal modular polynomials of $\Phi_p(z)$
(Kauers--Krattenthaler--Müller 2012 for $p = 2$; Krattenthaler--Müller 2015 for arbitrary primes
$p$): for every prime $p$ and integer $\gamma \ge 1$, every minimal monic polynomial modulo
$p^\gamma$ has $t$-degree equal to $d^{(\gamma)} = \min \{d \in \mathbb{N} : \gamma \le v_p(d!)\}$.
-/
@[expose] def LacunaryPhiMinDegConjecture : Prop :=
  ∀ p γ : ℕ, p.Prime → 1 ≤ γ → LacunaryPhiMinDegAt p γ

/-- Unfolding lemma for `PaperLib.PowerSeries.LacunaryPhiMinDegConjecture`. -/
theorem lacunaryPhiMinDegConjecture_def :
    LacunaryPhiMinDegConjecture =
      (∀ p γ : ℕ, p.Prime → 1 ≤ γ → LacunaryPhiMinDegAt p γ) :=
  rfl

/-- Characterization of `PaperLib.PowerSeries.LacunaryPhiMinDegConjecture`. -/
@[grind =]
theorem lacunaryPhiMinDegConjecture_iff :
    LacunaryPhiMinDegConjecture ↔
      ∀ p γ : ℕ, p.Prime → 1 ≤ γ → LacunaryPhiMinDegAt p γ :=
  Iff.rfl

private lemma artinSchreier_two_natDegree :
    (Polynomial.X ^ 2 - Polynomial.X +
      Polynomial.C (Polynomial.X : Polynomial ℤ)).natDegree = 2 := by
  have hsub_deg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (Polynomial ℤ)).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hsub_deg
  · rw [hsub_deg, Polynomial.natDegree_C]
    exact by decide

/-- Base-case verification: $t^2 - t + z$ is a minimal monic polynomial for $\Phi_2(z)$ modulo
$2^1 = 2$, and has $t$-degree $2 = d^{(1)}$. -/
theorem isLacunaryPhiMinPoly_two_one :
    IsLacunaryPhiMinPoly 2 1
      (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℤ)) := by
  have hann :
      IsLacunaryPhiAnnihilator 2 1
        (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℤ)) := by
    simpa using isLacunaryPhiAnnihilator_artinSchreier_pow 2 1
  refine ⟨hann, fun B hB ↦ ?_⟩
  by_contra hlt
  have hdeg_le : B.natDegree ≤ 1 := by
    have hnat := artinSchreier_two_natDegree
    omega
  have h1 : B.natDegree = 0 ∨ B.natDegree = 1 := by omega
  rcases h1 with h0 | h1
  · have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB.monic h0
    have hev := hB.eval_eq_zero
    rw [hB1, Polynomial.eval₂_one] at hev
    have hconst := congr_arg PowerSeries.constantCoeff hev
    rw [map_one, map_zero] at hconst
    exact absurd hconst (by decide)
  · have heq : B = Polynomial.X + Polynomial.C (B.coeff 0) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rcases n with _ | _ | n
      · simp
      · have hlc := hB.monic.leadingCoeff
        rw [Polynomial.leadingCoeff, h1] at hlc
        simp [hlc]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1),
          Polynomial.coeff_C_succ, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hev := hB.eval_eq_zero
    rw [heq, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] at hev
    let N := (B.coeff 0).natDegree + 1
    have hcoeff := congr_arg (PowerSeries.coeff (2 ^ N)) hev
    rw [map_add, (map_zero (PowerSeries.coeff (2 ^ N)))] at hcoeff
    have hphi : PowerSeries.coeff (2 ^ N) (lacunaryPhi 2 (ZMod (2 ^ 1))) =
        (1 : ZMod (2 ^ 1)) :=
      coeff_pow_lacunaryPhi 2 N (ZMod (2 ^ 1))
    have hpoly :
        PowerSeries.coeff (2 ^ N) ((Polynomial.coeToPowerSeries.ringHom.comp
          (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ 1))))) (B.coeff 0)) = 0 := by
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_map]
      have hgt : (B.coeff 0).natDegree < 2 ^ N := by
        have : N < 2 ^ N := Nat.lt_pow_self (by decide : 1 < 2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [hphi, hpoly, add_zero] at hcoeff
    exact absurd hcoeff (by decide)

/-- Base-case verification: $d^{(1)} = 2$ and the conjecture holds at $p = 2$, $\gamma = 1$. -/
theorem lacunaryPhiMinDegAt_two_one : LacunaryPhiMinDegAt 2 1 := by
  intro A hA
  rw [lacunaryPhiMinDegBound_one 2]
  have hle : A.natDegree ≤ 2 :=
    (hA.2 _ isLacunaryPhiMinPoly_two_one.1).trans_eq artinSchreier_two_natDegree
  have hge : 2 ≤ A.natDegree :=
    artinSchreier_two_natDegree ▸ isLacunaryPhiMinPoly_two_one.2 A hA.1
  omega

end MinDegConjecture

end PaperLib.PowerSeries
