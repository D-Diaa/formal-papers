module

public import PaperLib.FieldTheory.FunctionField.ZetaBaseChange

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.Normal.Closure

/-!
# Bombieri's Elementary Twisted-Frobenius Upper and Lower Bounds for Function Fields

This module proves Bombieri's elementary upper bound on $\sigma$-Frobenius places of an algebraic
function field over a square finite field $\mathbb{F}_{Q^2}$ (without hyperderivatives or
intersection theory), and derives via Galois closure and Frobenius partitioning a two-sided
asymptotic bound on rational-place counts over an infinite arithmetic progression of constant-field
extensions:

$$\bigl|(q^{M t} + 1) - N_{M t}(F/k)\bigr| \le C \cdot q^{(M / 2) t} \qquad (t \ge 1).$$

## Main definitions

- `PaperLib.FunctionField.IsFrobeniusPlace`: predicate characterizing places $P$ of $E'/k'$ at
  which a $k'$-automorphism $\sigma \in \mathrm{Aut}_{k'}(E')$ preserves $\mathcal{O}_P$ and
  induces the $q'$-th power Frobenius map on $E'_P$.

## Main results

- `PaperLib.FunctionField.sum_degree_isFrobeniusPlace_le`: Bombieri's twisted-Frobenius upper
  bound $\sum_{P \in S} \deg P \le Q^2 + (2g + 1) Q + 1$ for any finite set $S$ of
  $\sigma$-Frobenius places when $|k'| = Q^2$ and $Q > (g + 1)^2$.
- `PaperLib.FunctionField.natCard_rationalPlaces_le_bombieri`: specializing $\sigma = \mathrm{id}$
  gives $N_1(F'/k') \le Q^2 + (2g + 1) Q + 1$.
- `PaperLib.FunctionField.exists_even_step_abs_rationalPlaceCountOver_sub_le`: for any algebraic
  function field $F/k$ over a finite exact constant field $k$, there exist an even integer
  $M \ge 2$ and a real constant $C \ge 0$ such that for all $t \ge 1$,
  $|(q^{M t} + 1) - N_{M t}(F/k)| \le C \cdot (\sqrt{q}^M)^t$.

## References

- E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
  Bourbaki 430 (1972/73), Lecture Notes in Math. 383, Springer, 1974, 234–241.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 5 (Section 5.2).
-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField

namespace PaperLib.FunctionField

section BombieriUpper

/-- A place $P$ of $E'/k'$ is a **$\sigma$-Frobenius place** for a $k'$-automorphism
$\sigma : E' \simeq_{k'} E'$ and exponent $q'$ if $\sigma$ preserves $\mathcal{O}_P$ and induces
the $q'$-th power map on the residue field $E'_P$. -/
def IsFrobeniusPlace {k' E' : Type*} [Field k'] [Field E'] [Algebra k' E']
    (q' : ℕ) (σ : E' ≃ₐ[k'] E') (P : TauCeti.Place k' E') : Prop :=
  ∀ z : E', (hz : z ∈ P.integers) →
    ∃ hσ : σ z ∈ P.integers,
      IsLocalRing.residue P.integers ⟨σ z, hσ⟩ = (IsLocalRing.residue P.integers ⟨z, hz⟩) ^ q'

/-- Every degree-$1$ place over a finite field $k'$ is an $\mathrm{id}$-Frobenius place for
$q' = |k'|$. -/
theorem isFrobeniusPlace_refl_of_degree_eq_one {k' E' : Type*} [Field k'] [Finite k'] [Field E']
    [Algebra k' E'] {P : TauCeti.Place k' E'} (hP : P.degree = 1) :
    IsFrobeniusPlace (Nat.card k') (AlgEquiv.refl : E' ≃ₐ[k'] E') P := by
  classical
  have : Fintype k' := Fintype.ofFinite k'
  intro z hz
  refine ⟨hz, ?_⟩
  have hsurj : Function.Surjective (algebraMap k' P.ResidueField) :=
    P.degree_eq_one_iff_algebraMap_surjective.mp hP
  obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue P.integers ⟨z, hz⟩)
  rw [← hc, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  exact hc.symm

/-- **Bombieri's twisted-Frobenius upper bound**: if $E'/k'$ is a function field of genus $g$ over
a finite exact constant field $k'$ with $|k'| = Q^2$ ($Q$ a power of $\mathrm{char}(k')$ satisfying
$(g + 1)^2 < Q$), admitting a degree-$1$ place $P_0$, then for every
$\sigma \in \mathrm{Aut}_{k'}(E')$
and every finite set $S$ of $\sigma$-Frobenius places (for exponent $Q^2$),
$$\sum_{P \in S} \deg P \le Q^2 + (2 g + 1) Q + 1.$$ -/
theorem sum_degree_isFrobeniusPlace_le {k' E' : Type*} [Field k'] [Finite k'] [Field E']
    [Algebra k' E'] (hE' : TauCeti.IsFunctionField k' E') (hex' : IsIntegrallyClosedIn k' E')
    {Q : ℕ} (hQ_card : Nat.card k' = Q ^ 2)
    (hQ_gt : (TauCeti.genus k' E' + 1) ^ 2 < Q)
    (P₀ : TauCeti.Place k' E') (hP₀ : P₀.degree = 1)
    (σ : E' ≃ₐ[k'] E') (S : Finset (TauCeti.Place k' E'))
    (hS : ∀ P ∈ S, IsFrobeniusPlace (Q ^ 2) σ P) :
    ∑ P ∈ S, P.degree ≤ Q ^ 2 + (2 * TauCeti.genus k' E' + 1) * Q + 1 := by
  classical
  have : Fintype k' := Fintype.ofFinite k'
  set g := TauCeti.genus k' E'
  have hQ_pos : 1 < Q := by
    have h1 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g)
    omega
  -- Extract `Q = p ^ s` where `p = ringChar k'`.
  let p := ringChar k'
  have hp_prime : p.Prime := CharP.char_is_prime k' p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP k' p := ringChar.charP k'
  obtain ⟨r, _, hr⟩ := FiniteField.card k' p
  have hr_even : ∃ s : ℕ, (r : ℕ) = 2 * s ∧ Q = p ^ s := by
    have hpow : Q ^ 2 = p ^ (r : ℕ) := by rw [← hQ_card, Nat.card_eq_fintype_card, hr]
    have hpp : IsPrimePow Q := by
      rw [isPrimePow_iff_unique_prime_dvd]
      refine ⟨p, ?_, fun q ⟨hq, hqQ⟩ ↦ ?_⟩
      · have : p ∣ Q ^ 2 := hpow ▸ dvd_pow_self p r.pos.ne'
        exact ⟨hp_prime, hp_prime.dvd_of_dvd_pow this⟩
      · have hq_dvd : q ∣ p ^ (r : ℕ) := hpow ▸ dvd_trans hqQ (dvd_pow_self Q (by norm_num))
        exact (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hq_dvd)
    obtain ⟨q₀, s, hq₀, _, hQ_eq⟩ := (isPrimePow_nat_iff Q).mp hpp
    have hq₀p : q₀ = p := by
      have : q₀ ∣ p ^ (r : ℕ) := hpow ▸ hQ_eq ▸
        dvd_trans (dvd_pow_self q₀ (by omega)) (dvd_pow_self _ (by norm_num))
      exact (Nat.prime_dvd_prime_iff_eq hq₀ hp_prime).mp (hq₀.dvd_of_dvd_pow this)
    subst hq₀p
    have h2s : p ^ (2 * s) = p ^ (r : ℕ) := by
      rw [← hpow, ← hQ_eq, ← pow_mul, mul_comm]
    exact ⟨s, (Nat.pow_right_injective hp_prime.one_lt h2s).symm, hQ_eq.symm⟩
  obtain ⟨s, _, hQ_pow⟩ := hr_even
  -- Step 1: Pole-jump index set `I ⊆ {0, ..., a}` with `a = Q - 1`, `b = Q + 2 * g`.
  set a : ℕ := Q - 1
  set b : ℕ := Q + 2 * g
  let L : ℕ → Submodule k' E' := fun n ↦
    TauCeti.riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀)
  let I : Finset ℕ := (Finset.range (a + 1)).filter fun d ↦
    d = 0 ∨ TauCeti.Divisor.dim (((d - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
      TauCeti.Divisor.dim ((d : ℤ) • WeilDivisor.ofPoint P₀)
  have hI_card : I.card = TauCeti.Divisor.dim ((a : ℤ) • WeilDivisor.ofPoint P₀) := by
    suffices ∀ m : ℕ,
        ((Finset.range (m + 1)).filter fun d ↦
          d = 0 ∨ TauCeti.Divisor.dim (((d - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
            TauCeti.Divisor.dim ((d : ℤ) • WeilDivisor.ofPoint P₀)).card =
        TauCeti.Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀) from this a
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.filter_singleton, true_or, ↓reduceIte,
        Finset.card_singleton, Nat.cast_zero, zero_smul,
        TauCeti.Divisor.dim_zero_of_isIntegrallyClosedIn hE' hex']
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hle : ((m : ℤ) • WeilDivisor.ofPoint P₀) ≤
          (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
        intro P
        change WeilDivisor.coeff ((m : ℤ) • WeilDivisor.ofPoint P₀) P ≤
          WeilDivisor.coeff (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) P
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
        by_cases hP : P = P₀
        · subst hP; rw [WeilDivisor.coeff_ofPoint_self]; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hP]; simp
      have hmono : TauCeti.Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀) ≤
          TauCeti.Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) :=
        TauCeti.Divisor.dim_mono hE' hle
      have hstep : (TauCeti.Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) ≤
          TauCeti.Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀) + 1 := by
        have h := TauCeti.Divisor.dim_le_dim_add_degree_sub hE' hle
        rw [map_zsmul, map_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀] at h
        simp only [smul_eq_mul, Nat.cast_one, mul_one] at h
        push_cast at h ⊢; omega
      have hnotmem : m + 1 ∉ (Finset.range (m + 1)).filter fun d ↦
          d = 0 ∨ TauCeti.Divisor.dim (((d - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
            TauCeti.Divisor.dim ((d : ℤ) • WeilDivisor.ofPoint P₀) := by
        simp
      by_cases hlt : TauCeti.Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀) <
          TauCeti.Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀)
      · have hcond :
            m + 1 = 0 ∨
              TauCeti.Divisor.dim (((m + 1 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
            TauCeti.Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) :=
          Or.inr (by simpa using hlt)
        simp only [hcond, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, ih]
        omega
      · have hcond : ¬(m + 1 = 0 ∨
            TauCeti.Divisor.dim (((m + 1 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
              TauCeti.Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀)) := by
          rintro (h0 | hlt')
          · exact Nat.succ_ne_zero m h0
          · exact hlt (by simpa using hlt')
        simp only [hcond, ↓reduceIte, ih]
        omega
  -- Riemann–Roch lower bound for `dim (n • P₀)` and exact value for `n > 2g - 2`.
  obtain ⟨W, hW⟩ := TauCeti.exists_isRiemannRochDivisor hE' hex'
  have hdegW : TauCeti.Divisor.degree W = 2 * (g : ℤ) - 2 := hW.degree_eq hE' hex'
  have hRR_ge : ∀ n : ℕ, (n : ℤ) + 1 - (g : ℤ) ≤
      (TauCeti.Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) := fun n ↦ by
    have hRR := TauCeti.Divisor.isRiemannRochDivisor_iff.mp hW ((n : ℤ) • WeilDivisor.ofPoint P₀)
    rw [map_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, smul_eq_mul, Nat.cast_one, mul_one] at hRR
    omega
  have hRR_eq : ∀ n : ℕ, 2 * (g : ℤ) - 2 < (n : ℤ) →
      (TauCeti.Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) = (n : ℤ) + 1 - (g : ℤ) := by
    intro n hn
    have hRR := TauCeti.Divisor.isRiemannRochDivisor_iff.mp hW ((n : ℤ) • WeilDivisor.ofPoint P₀)
    have hWD : TauCeti.Divisor.dim (W - (n : ℤ) • WeilDivisor.ofPoint P₀) = 0 :=
      TauCeti.Divisor.dim_eq_zero_of_degree_neg hE' (by
        rw [map_sub, hdegW, map_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, smul_eq_mul,
          Nat.cast_one, mul_one]; omega)
    rw [hWD, Nat.cast_zero, add_zero, map_zsmul, TauCeti.Divisor.degree_ofPoint, hP₀, smul_eq_mul,
      Nat.cast_one, mul_one] at hRR
    exact hRR
  -- Choose `u : I → E'` with `u d ≠ 0`, `P₀.ord (u d) = -d`, and `∀ P ≠ P₀, 0 ≤ P.ord (u d)`.
  have hu_ex : ∀ d : I, ∃ x : E', x ≠ 0 ∧ P₀.ord x = -(d.1 : ℤ) ∧
      ∀ P : TauCeti.Place k' E', P ≠ P₀ → 0 ≤ P.ord x := fun ⟨d, hd⟩ ↦ by
    rw [Finset.mem_filter] at hd
    rcases hd.2 with rfl | hlt
    · exact ⟨1, one_ne_zero, by simp, fun P _ ↦ by simp⟩
    · exact TauCeti.Place.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt P₀ hlt
  choose u hu_ne hu_ord hu_reg using hu_ex
  -- Step 2: Linear map `h : (I → L b) →ₗ[k'] L (a * Q + b)` has nontrivial kernel.
  have : FiniteDimensional k' (L b) := TauCeti.finiteDimensional_riemannRochSpace hE' _
  have : FiniteDimensional k' (L (a * Q + b)) := TauCeti.finiteDimensional_riemannRochSpace hE' _
  have hmem_term : ∀ (d : I) (w : L b), (u d) ^ Q * (w : E') ∈ L (a * Q + b) := fun d w ↦ by
    by_cases hw : (w : E') = 0
    · rw [hw, mul_zero]; exact (L (a * Q + b)).zero_mem
    · rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero (pow_ne_zero Q (hu_ne d)) hw)]
      have hw_ord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hw).mp w.2
      intro P
      rw [P.ord_mul (pow_ne_zero Q (hu_ne d)) hw, P.ord_pow]
      have hP_w := hw_ord P
      rw [WeilDivisor.coeff_zsmul] at hP_w ⊢
      by_cases hP : P = P₀
      · subst hP
        have hd_le : d.1 ≤ a := by
          have := (Finset.mem_filter.mp d.2).1
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
        rw [WeilDivisor.coeff_ofPoint_self, mul_one] at hP_w ⊢
        rw [hu_ord d]
        have hmul : (Q : ℤ) * (d.1 : ℤ) ≤ (Q : ℤ) * (a : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le) (Int.natCast_nonneg Q)
        push_cast; linarith
      · rw [WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, neg_zero] at hP_w ⊢
        have hreg := hu_reg d P hP
        nlinarith
  let hLin : (I → L b) →ₗ[k'] L (a * Q + b) :=
    { toFun := fun v ↦ ⟨∑ d : I, (u d) ^ Q * (v d : E'),
        Submodule.sum_mem _ fun d _ ↦ hmem_term d (v d)⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by
        simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib])
      map_smul' := fun c v ↦ Subtype.ext (by
        simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, mul_smul_comm,
          Finset.smul_sum]) }
  have hdim_lt : Module.finrank k' (L (a * Q + b)) < Module.finrank k' (I → L b) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, hI_card, ← TauCeti.Divisor.dim_def, ← TauCeti.Divisor.dim_def]
    have hdim_a : (Q : ℤ) - (g : ℤ) ≤
        (TauCeti.Divisor.dim ((a : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) := by
      have h := hRR_ge a
      have ha_cast : (a : ℤ) = (Q : ℤ) - 1 := by omega
      linarith
    have hdim_b : (Q : ℤ) + (g : ℤ) + 1 ≤
        (TauCeti.Divisor.dim ((b : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) := by
      have h := hRR_ge b
      have hb_cast : (b : ℤ) = (Q : ℤ) + 2 * (g : ℤ) := by omega
      linarith
    have hdim_ab : (TauCeti.Divisor.dim (((a * Q + b : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) =
        (Q : ℤ) ^ 2 + (g : ℤ) + 1 := by
      have hab_eq : (a * Q + b : ℕ) = Q ^ 2 + 2 * g := by
        dsimp only [a, b]
        zify [show 1 ≤ Q by omega]; ring
      have h := hRR_eq (a * Q + b) (by rw [hab_eq]; push_cast; nlinarith)
      rw [hab_eq] at h ⊢
      push_cast at h ⊢; linarith
    have hQ_gt_Z : ((g : ℤ) + 1) ^ 2 < (Q : ℤ) := by exact_mod_cast hQ_gt
    have hQg : 0 ≤ (Q : ℤ) - (g : ℤ) := by nlinarith
    have hprod_ge : ((Q : ℤ) - (g : ℤ)) * ((Q : ℤ) + (g : ℤ) + 1) ≤
        (TauCeti.Divisor.dim ((a : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) *
          (TauCeti.Divisor.dim ((b : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) :=
      mul_le_mul hdim_a hdim_b (by linarith) (Int.natCast_nonneg _)
    suffices (TauCeti.Divisor.dim (((a * Q + b : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) <
        (TauCeti.Divisor.dim ((a : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) *
          (TauCeti.Divisor.dim ((b : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) by exact_mod_cast this
    nlinarith
  have hnot_inj : ¬ Function.Injective hLin := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hdim_lt
  obtain ⟨v, hv_ker, hv_ne⟩ : ∃ v : I → L b, hLin v = 0 ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot_inj ((LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ h x hx))
  have hv_sum_zero : ∑ d : I, (u d) ^ Q * (v d : E') = 0 := congrArg Subtype.val hv_ker
  -- Step 3: Form Bombieri's twisted function `fσ := ∑ d : I, σ (u d) * (v d) ^ Q`.
  let fσ : E' := ∑ d : I, σ (u d) * (v d : E') ^ Q
  let Q₀ : TauCeti.Place k' E' := σ • P₀
  -- Prove `fσ ≠ 0` using distinct `Q₀`-orders mod `Q` (`sum_ne_zero_of_ord_eq_mul_add_natCast`).
  have hfσ_ne : fσ ≠ 0 := by
    let eNeg : Fin Q ≃ Fin Q :=
      { toFun := fun j ↦ if h : j.1 = 0 then ⟨0, by omega⟩ else ⟨Q - j.1, by omega⟩
        invFun := fun j ↦ if h : j.1 = 0 then ⟨0, by omega⟩ else ⟨Q - j.1, by omega⟩
        left_inv := fun j ↦ by
          ext; have hj := j.2; by_cases h : j.1 = 0
          · simp [h]
          · simp [h, show Q - j.1 ≠ 0 by omega]; omega
        right_inv := fun j ↦ by
          ext; have hj := j.2; by_cases h : j.1 = 0
          · simp [h]
          · simp [h, show Q - j.1 ≠ 0 by omega]; omega }
    let A : Fin Q → E' := fun j ↦
      if hj : j.1 ∈ I then σ (u ⟨j.1, hj⟩) * (v ⟨j.1, hj⟩ : E') ^ Q else 0
    let B : Fin Q → E' := fun j ↦ A (eNeg j)
    have hsumB : ∑ j : Fin Q, B j = fσ := by
      rw [Equiv.sum_comp eNeg A]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin Q ↦ j.1 ∈ I)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin Q ↦ j.1 ∉ I), A j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [A, (Finset.mem_filter.mp hj).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun (j : Fin Q) (hj : j ∈ Finset.univ.filter fun j : Fin Q ↦ j.1 ∈ I) ↦
          (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : I))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
        (fun d _ ↦ ⟨⟨d.1, by
            have := Finset.mem_range.mp (Finset.mem_filter.mp d.2).1; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩, rfl⟩)
        (fun j hj ↦ by simp [A, (Finset.mem_filter.mp hj).2])
    obtain ⟨d₀, hd₀_ne⟩ : ∃ d₀ : I, (v d₀ : E') ≠ 0 := by
      by_contra h; push Not at h
      exact hv_ne (funext fun d ↦ Subtype.ext (h d))
    have hd₀_lt : d₀.1 < Q := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp d₀.2).1; omega
    let j₁ : Fin Q := eNeg.symm ⟨d₀.1, hd₀_lt⟩
    have hBj₁_ne : B j₁ ≠ 0 := by
      simp only [B, j₁, Equiv.apply_symm_apply, A, d₀.2, ↓reduceDIte]
      exact mul_ne_zero ((map_ne_zero σ).mpr (hu_ne d₀)) (pow_ne_zero Q hd₀_ne)
    have hBord : ∀ j : Fin Q, B j ≠ 0 → ∃ m : ℤ, Q₀.ord (B j) = (Q : ℤ) * m + (j.1 : ℕ) := by
      intro j hBj
      dsimp only [B, A] at hBj ⊢
      split_ifs at hBj ⊢ with hj
      · have hvj_ne : (v ⟨(eNeg j).1, hj⟩ : E') ≠ 0 := fun h0 ↦
          hBj (by rw [h0, zero_pow (by omega : Q ≠ 0), mul_zero])
        rw [Q₀.ord_mul ((map_ne_zero σ).mpr (hu_ne _)) (pow_ne_zero Q hvj_ne),
          Q₀.ord_pow, show Q₀.ord (σ (u ⟨(eNeg j).1, hj⟩)) = P₀.ord (u ⟨(eNeg j).1, hj⟩)
            from TauCeti.Place.ord_smul_apply σ P₀ _, hu_ord]
        by_cases hj0 : j.1 = 0
        · refine ⟨Q₀.ord (v ⟨(eNeg j).1, hj⟩ : E'), ?_⟩
          have he0 : ((⟨(eNeg j).1, hj⟩ : I).1 : ℤ) = 0 := by
            change ((eNeg j).1 : ℤ) = 0; simp [eNeg, hj0]
          rw [he0, hj0]; simp
        · refine ⟨Q₀.ord (v ⟨(eNeg j).1, hj⟩ : E') - 1, ?_⟩
          have hej : ((⟨(eNeg j).1, hj⟩ : I).1 : ℤ) = (Q : ℤ) - (j.1 : ℤ) := by
            change ((eNeg j).1 : ℤ) = (Q : ℤ) - (j.1 : ℤ)
            have hlt : j.1 < Q := j.2
            have he : (eNeg j).1 = Q - j.1 := by simp [eNeg, hj0]
            rw [he]; zify [show j.1 ≤ Q by omega]
          rw [hej]; ring
      · exact absurd rfl hBj
    rw [← hsumB]
    exact TauCeti.Place.sum_ne_zero_of_ord_eq_mul_add_natCast Q₀ B hBord hBj₁_ne
  -- Step 4: Pole bound `fσ ∈ riemannRochSpace (a • Q₀ + (b * Q) • P₀)`.
  let D_pole : TauCeti.Divisor k' E' :=
    (a : ℤ) • WeilDivisor.ofPoint Q₀ + ((b * Q : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
  have hfσ_pole : ∀ P : TauCeti.Place k' E', -D_pole.coeff P ≤ P.ord fσ := by
    rw [← TauCeti.mem_riemannRochSpace_iff_neg_le_ord hfσ_ne]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    by_cases hv0 : (v d : E') = 0
    · rw [hv0, zero_pow (by omega : Q ≠ 0), mul_zero]
      exact (TauCeti.riemannRochSpace D_pole).zero_mem
    · rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord
        (mul_ne_zero ((map_ne_zero σ).mpr (hu_ne d)) (pow_ne_zero Q hv0))]
      intro P
      rw [P.ord_mul ((map_ne_zero σ).mpr (hu_ne d)) (pow_ne_zero Q hv0), P.ord_pow]
      have hP1 : -((a : ℤ) • WeilDivisor.ofPoint Q₀).coeff P ≤ P.ord (σ (u d)) := by
        rw [WeilDivisor.coeff_zsmul]
        by_cases hPQ : P = Q₀
        · subst hPQ
          rw [WeilDivisor.coeff_ofPoint_self, mul_one, TauCeti.Place.ord_smul_apply, hu_ord d]
          have hd_le : d.1 ≤ a :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp d.2).1)
          omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero, neg_zero]
          have hneq : σ.symm • P ≠ P₀ := fun h ↦ hPQ (by
            have hinv : σ * σ.symm = 1 := mul_inv_cancel σ
            calc P = (1 : E' ≃ₐ[k'] E') • P := (one_smul _ P).symm
              _ = (σ * σ.symm) • P := by rw [hinv]
              _ = σ • (σ.symm • P) := mul_smul _ _ _
              _ = Q₀ := by rw [h])
          have hord_eq : P.ord (σ (u d)) = (σ.symm • P).ord (u d) := by
            rw [TauCeti.Place.ord_smul, AlgEquiv.symm_symm]
          rw [hord_eq]
          exact hu_reg d _ hneq
      have hP2 : -(((b * Q : ℕ) : ℤ) • WeilDivisor.ofPoint P₀).coeff P ≤
          (Q : ℤ) * P.ord (v d : E') := by
        have hw := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hv0).mp (v d).2 P
        rw [WeilDivisor.coeff_zsmul] at hw ⊢
        by_cases hPP₀ : P = P₀
        · subst hPP₀
          rw [WeilDivisor.coeff_ofPoint_self, mul_one] at hw ⊢
          push_cast; nlinarith
        · rw [WeilDivisor.coeff_ofPoint_of_ne hPP₀, mul_zero, neg_zero] at hw ⊢
          nlinarith
      have hcoeff : D_pole.coeff P = ((a : ℤ) • WeilDivisor.ofPoint Q₀).coeff P +
          (((b * Q : ℕ) : ℤ) • WeilDivisor.ofPoint P₀).coeff P := WeilDivisor.coeff_add _ _ P
      rw [hcoeff]; linarith
  -- Step 5: Every `P ∈ S \ {P₀, Q₀}` is a zero of `fσ` (`1 ≤ P.ord fσ`).
  let S' : Finset (TauCeti.Place k' E') := S.filter fun P ↦ P ≠ P₀ ∧ P ≠ Q₀
  have hfσ_zero : ∀ P ∈ S', 1 ≤ P.ord fσ := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hPS, hne_P₀, hne_Q₀⟩ := hP
    have hP_frob : IsFrobeniusPlace (Q ^ 2) σ P := hS P hPS
    have hu_int : ∀ d : I, u d ∈ P.integers := fun d ↦
      P.mem_integers_iff_ord_nonneg.mpr (hu_reg d P hne_P₀)
    have hv_int : ∀ d : I, (v d : E') ∈ P.integers := fun d ↦ by
      by_cases hv0 : (v d : E') = 0
      · rw [hv0]; exact P.integers.zero_mem
      · rw [P.mem_integers_iff_ord_nonneg]
        have hw := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hv0).mp (v d).2 P
        rwa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne_P₀, mul_zero,
          neg_zero] at hw
    have hσu_int : ∀ d : I, σ (u d) ∈ P.integers := fun d ↦ (hP_frob (u d) (hu_int d)).1
    have hfσ_int : fσ ∈ P.integers :=
      sum_mem fun d _ ↦ mul_mem (hσu_int d) (pow_mem (hv_int d) Q)
    have hres_zero : IsLocalRing.residue P.integers ⟨fσ, hfσ_int⟩ = 0 := by
      have : CharP P.ResidueField p :=
        charP_of_injective_algebraMap (algebraMap k' P.ResidueField).injective p
      let FrobQ : P.ResidueField →+* P.ResidueField := iterateFrobenius P.ResidueField p s
      have hFrobQ : ∀ y : P.ResidueField, FrobQ y = y ^ Q := fun y ↦ by
        rw [iterateFrobenius_def, hQ_pow]
      have h1 : (⟨fσ, hfσ_int⟩ : P.integers) =
          ∑ d : I,
            (⟨σ (u d), hσu_int d⟩ : P.integers) *
              (⟨(v d : E'), hv_int d⟩ : P.integers) ^ Q :=
        Subtype.ext (by simp [fσ])
      rw [h1, map_sum]
      have hterm : ∀ d : I,
          IsLocalRing.residue P.integers
            ((⟨σ (u d), hσu_int d⟩ : P.integers) * (⟨(v d : E'), hv_int d⟩ : P.integers) ^ Q) =
          FrobQ (IsLocalRing.residue P.integers
            ((⟨u d, hu_int d⟩ : P.integers) ^ Q * (⟨(v d : E'), hv_int d⟩ : P.integers))) := by
        intro d
        rw [map_mul, map_pow, (hP_frob (u d) (hu_int d)).2, hFrobQ, map_mul, map_pow, mul_pow,
          ← pow_mul, sq]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, ← map_sum, ← map_sum]
      have hsum0 : ∑ d : I, (⟨u d, hu_int d⟩ : P.integers) ^ Q *
          (⟨(v d : E'), hv_int d⟩ : P.integers) = 0 := Subtype.ext (by simpa using hv_sum_zero)
      rw [hsum0, map_zero, map_zero]
    have hord_pos : 0 < P.ord fσ :=
      (TauCeti.Place.residue_eq_zero_iff_ord_pos P (f := ⟨fσ, hfσ_int⟩) hfσ_ne).mp hres_zero
    omega
  -- Step 6: Apply the product formula `Divisor.degree (principal fσ) = 0`.
  let u_f : E'ˣ := Units.mk0 fσ hfσ_ne
  have hdeg0 : TauCeti.Divisor.degree (TauCeti.Divisor.principal hE' u_f) = 0 :=
    TauCeti.Divisor.degree_principal hE' u_f
  let U : Finset (TauCeti.Place k' E') :=
    (TauCeti.Divisor.principal hE' u_f).support ∪ S' ∪ {P₀, Q₀}
  have hsum_U : ∑ P ∈ U, P.ord fσ * (P.degree : ℤ) = 0 := by
    rw [← hdeg0, TauCeti.Divisor.degree_eq_sum_support]
    have hsub : (TauCeti.Divisor.principal hE' u_f).support ⊆ U :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun P _ ↦ by
        have hc : (TauCeti.Divisor.principal hE' u_f).coeff P = P.ord fσ :=
          TauCeti.Divisor.coeff_principal hE' u_f P
        change P.ord fσ * (P.degree : ℤ) = (TauCeti.Divisor.principal hE' u_f).coeff P * P.degree
        rw [hc]
    · intro P _ hPnot
      have h0 : (TauCeti.Divisor.principal hE' u_f).coeff P = 0 :=
        Finsupp.notMem_support_iff.mp hPnot
      rw [TauCeti.Divisor.coeff_principal] at h0
      change P.ord fσ = 0 at h0
      change P.ord fσ * (P.degree : ℤ) = 0
      rw [h0, zero_mul]
  have hS'_sub : S' ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hterm_ge : ∀ P ∈ U,
      (if P ∈ S' then (P.degree : ℤ) else -D_pole.coeff P * (P.degree : ℤ)) ≤
        P.ord fσ * (P.degree : ℤ) := by
    intro P _
    split_ifs with hPS'
    · exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (hfσ_zero P hPS') (Int.natCast_nonneg _))
    · exact mul_le_mul_of_nonneg_right (hfσ_pole P) (Int.natCast_nonneg _)
  have hineq : ∑ P ∈ U, (if P ∈ S' then (P.degree : ℤ) else -D_pole.coeff P * (P.degree : ℤ)) ≤ 0 :=
    (Finset.sum_le_sum hterm_ge).trans_eq hsum_U
  have hsplit_sum :
      ∑ P ∈ U, (if P ∈ S' then (P.degree : ℤ) else -D_pole.coeff P * (P.degree : ℤ)) =
        (∑ P ∈ S', (P.degree : ℤ)) -
          ∑ P ∈ U \ S', D_pole.coeff P * (P.degree : ℤ) := by
    rw [← Finset.sum_sdiff hS'_sub]
    have h1 : ∑ P ∈ S', (if P ∈ S' then (P.degree : ℤ) else -D_pole.coeff P * (P.degree : ℤ)) =
        ∑ P ∈ S', (P.degree : ℤ) := Finset.sum_congr rfl fun P hP ↦ by simp [hP]
    have h2 : ∑ P ∈ U \ S',
          (if P ∈ S' then (P.degree : ℤ) else -D_pole.coeff P * (P.degree : ℤ)) =
        -∑ P ∈ U \ S', D_pole.coeff P * (P.degree : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      simp [(Finset.mem_sdiff.mp hP).2]
    rw [h1, h2]; ring
  rw [hsplit_sum] at hineq
  have hD_pole_nonneg : ∀ P, 0 ≤ D_pole.coeff P := fun P ↦ by
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    have h1 : 0 ≤ (WeilDivisor.ofPoint Q₀).coeff P := WeilDivisor.coeff_nonneg
      (WeilDivisor.ofPoint_nonneg Q₀) P
    have h2 : 0 ≤ (WeilDivisor.ofPoint P₀).coeff P := WeilDivisor.coeff_nonneg
      (WeilDivisor.ofPoint_nonneg P₀) P
    positivity
  have hD_pole_supp : D_pole.support ⊆ U := fun P hP ↦ by
    rw [Finsupp.mem_support_iff] at hP
    have hmem : P = P₀ ∨ P = Q₀ := by
      by_contra h
      push Not at h
      apply hP
      change D_pole.coeff P = 0
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne h.2, WeilDivisor.coeff_ofPoint_of_ne h.1]
      simp
    refine Finset.mem_union_right _ ?_
    rcases hmem with rfl | rfl <;> simp
  have hpole_le : ∑ P ∈ U \ S', D_pole.coeff P * (P.degree : ℤ) ≤ (a : ℤ) + (b * Q : ℕ) := by
    have h1 : ∑ P ∈ U \ S', D_pole.coeff P * (P.degree : ℤ) ≤
        ∑ P ∈ U, D_pole.coeff P * (P.degree : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun P _ _ ↦
        mul_nonneg (hD_pole_nonneg P) (Int.natCast_nonneg _)
    have h2 : ∑ P ∈ U, D_pole.coeff P * (P.degree : ℤ) = TauCeti.Divisor.degree D_pole := by
      rw [TauCeti.Divisor.degree_eq_sum_support, ← Finset.sum_subset hD_pole_supp]
      · refine Finset.sum_congr rfl fun _ _ ↦ rfl
      · intro P _ hPnot
        rw [show D_pole.coeff P = 0 from Finsupp.notMem_support_iff.mp hPnot, zero_mul]
    have h3 : TauCeti.Divisor.degree D_pole = (a : ℤ) + (b * Q : ℕ) := by
      rw [map_add, map_zsmul, map_zsmul, TauCeti.Divisor.degree_ofPoint,
        TauCeti.Divisor.degree_ofPoint,
        show Q₀.degree = 1 from by rw [TauCeti.Place.degree_smul, hP₀], hP₀]
      simp
    linarith
  have hS'_le : ∑ P ∈ S', P.degree ≤ a + b * Q := by
    have hZ : (∑ P ∈ S', (P.degree : ℤ)) ≤ (a : ℤ) + (b * Q : ℕ) := by linarith
    exact_mod_cast hZ
  -- Add back at most `{P₀, Q₀}` (each of degree `1`, so total extra degree `≤ 2`).
  have hS_le : ∑ P ∈ S, P.degree ≤ ∑ P ∈ S', P.degree + 2 := by
    have hpart : ∑ P ∈ S, P.degree =
        ∑ P ∈ S', P.degree + ∑ P ∈ S.filter (fun P ↦ ¬(P ≠ P₀ ∧ P ≠ Q₀)), P.degree :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    rw [hpart]
    gcongr
    have hsub2 : S.filter (fun P ↦ ¬(P ≠ P₀ ∧ P ≠ Q₀)) ⊆ {P₀, Q₀} := fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      have : P = P₀ ∨ P = Q₀ := by tauto
      rcases this with rfl | rfl <;> simp
    calc ∑ P ∈ S.filter (fun P ↦ ¬(P ≠ P₀ ∧ P ≠ Q₀)), P.degree
        ≤ ∑ P ∈ ({P₀, Q₀} : Finset (TauCeti.Place k' E')), P.degree :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ Nat.zero_le _
      _ ≤ ({P₀, Q₀} : Finset (TauCeti.Place k' E')).card * 1 := by
          rw [mul_one, Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun P hP ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl
          · exact le_of_eq hP₀
          · exact le_of_eq (by rw [TauCeti.Place.degree_smul, hP₀])
      _ ≤ 2 := by rw [mul_one]; exact Finset.card_le_two
  have hab_arith : a + b * Q + 2 = Q ^ 2 + (2 * g + 1) * Q + 1 := by
    have h1 : (Q - 1) + (Q + 2 * g) * Q + 2 = Q ^ 2 + (2 * g + 1) * Q + 1 := by
      zify [show 1 ≤ Q by omega]; ring
    exact h1
  omega

/-- **Bombieri's upper bound on degree-$1$ places**: if $|k'| = Q^2$ with $(g + 1)^2 < Q$, then
$$\#\{P \text{ of } F'/k' \mid \deg P = 1\} \le Q^2 + (2 g + 1) Q + 1.$$ -/
theorem natCard_rationalPlaces_le_bombieri {k' F' : Type*} [Field k'] [Finite k'] [Field F']
    [Algebra k' F'] (hF' : TauCeti.IsFunctionField k' F') (hex' : IsIntegrallyClosedIn k' F')
    {Q : ℕ} (hQ_card : Nat.card k' = Q ^ 2)
    (hQ_gt : (TauCeti.genus k' F' + 1) ^ 2 < Q) :
    Nat.card {P : TauCeti.Place k' F' // P.degree = 1} ≤
      Q ^ 2 + (2 * TauCeti.genus k' F' + 1) * Q + 1 := by
  classical
  by_cases hne : Nonempty {P : TauCeti.Place k' F' // P.degree = 1}
  · obtain ⟨⟨P₀, hP₀⟩⟩ := hne
    let S : Finset (TauCeti.Place k' F') :=
      ((finite_places_degree_le hF' 1).subset (t := {P | P.degree = 1})
        fun P hP ↦ le_of_eq hP).toFinset
    have hS_mem : ∀ P : TauCeti.Place k' F', P ∈ S ↔ P.degree = 1 := fun P ↦ by simp [S]
    have hcard : Nat.card {P : TauCeti.Place k' F' // P.degree = 1} = ∑ P ∈ S, P.degree := by
      have heq : {P : TauCeti.Place k' F' // P.degree = 1} ≃ ↥S :=
        Equiv.subtypeEquivRight fun P ↦ (hS_mem P).symm
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun P hP ↦ ((hS_mem P).mp hP).symm
    rw [hcard]
    exact sum_degree_isFrobeniusPlace_le hF' hex' hQ_card hQ_gt P₀ hP₀ AlgEquiv.refl S
      fun P hP ↦ hQ_card ▸ isFrobeniusPlace_refl_of_degree_eq_one ((hS_mem P).mp hP)
  · have : IsEmpty {P : TauCeti.Place k' F' // P.degree = 1} := not_nonempty_iff.mp hne
    have : Fintype {P : TauCeti.Place k' F' // P.degree = 1} := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

end BombieriUpper

/-! ### Galois Twisted-Frobenius Lower Bound over Constant Extensions -/

section BombieriLower

/-- For a finite separable extension $E / K$ of function fields over a finite field $k$, only
finitely many places of $K/k$ ramify in $E/K$. -/
private theorem finite_ramified_places_below {k K E : Type*} [Field k] [Field K]
    [Field E] [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (hK : TauCeti.IsFunctionField k K) [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ S : Finset (TauCeti.Place k K),
      ∀ P : TauCeti.Place k E, P.restrict k K ∉ S → TauCeti.Place.ramificationIdx K P = 1 := by
  classical
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element K E
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let p : K[X] := minpoly K α
  have hp_mon : p.Monic := minpoly.monic hα_int
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable K α
  let pb : PowerBasis K E :=
    (IntermediateField.adjoin.powerBasis hα_int).map
      ((IntermediateField.equivOfEq hα_gen).trans IntermediateField.topEquiv)
  have hpb_gen : pb.gen = α := rfl
  let d : K := Algebra.discr K pb.basis
  have hd_ne : d ≠ 0 := Algebra.discr_not_zero_of_basis K pb.basis
  -- Exclude poles of coefficients of `p` and zeros/poles of `d`.
  let S_coeff : Finset (TauCeti.Place k K) :=
    (Finset.range (p.natDegree + 1)).biUnion fun i ↦
      if hi : p.coeff i = 0 then ∅
      else (TauCeti.Divisor.principal hK (Units.mk0 (p.coeff i) hi)).support
  let S_discr : Finset (TauCeti.Place k K) :=
    (TauCeti.Divisor.principal hK (Units.mk0 d hd_ne)).support
  refine ⟨S_coeff ∪ S_discr, fun P hP_not ↦ ?_⟩
  set R := P.restrict k K
  have hR_not_coeff : R ∉ S_coeff := fun h ↦ hP_not (Finset.mem_union_left _ h)
  have hR_not_discr : R ∉ S_discr := fun h ↦ hP_not (Finset.mem_union_right _ h)
  have hd_ord : R.ord d = 0 := by
    have h0 : (TauCeti.Divisor.principal hK (Units.mk0 d hd_ne)).coeff R = 0 :=
      Finsupp.notMem_support_iff.mp hR_not_discr
    rwa [TauCeti.Divisor.coeff_principal] at h0
  have hp_int : ∀ i, p.coeff i ∈ R.integers := fun i ↦ by
    by_cases hi : p.coeff i = 0
    · rw [hi]; exact R.integers.zero_mem
    · have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hi
      have hnot : R ∉ (TauCeti.Divisor.principal hK (Units.mk0 (p.coeff i) hi)).support := fun h ↦
        hR_not_coeff (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp [hi, h]⟩)
      have h0 : (TauCeti.Divisor.principal hK (Units.mk0 (p.coeff i) hi)).coeff R = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      rw [TauCeti.Divisor.coeff_principal] at h0
      exact R.mem_integers_iff_ord_nonneg.mpr (le_of_eq h0.symm)
  have hα_int_R : IsIntegral R.integers α := by
    let pR : R.integers[X] :=
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i ⟨p.coeff i, hp_int i⟩
    have hpR_map : pR.map (algebraMap R.integers K) = p := by
      ext i; rw [Polynomial.coeff_map]
      have hcoeff : pR.coeff i = if h : i ≤ p.natDegree then ⟨p.coeff i, hp_int i⟩ else 0 := by
        change (Polynomial.lcoeff R.integers i) pR = _; dsimp only [pR]; rw [map_sum]
        have hterm : ∀ b : ℕ, (Polynomial.lcoeff R.integers i)
            (Polynomial.monomial b ⟨p.coeff b, hp_int b⟩) =
            if b = i then ⟨p.coeff b, hp_int b⟩ else 0 := fun b ↦ by
          simp [Polynomial.coeff_monomial, Finsupp.single_apply]
        simp_rw [hterm]
        by_cases hi : i ≤ p.natDegree
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_single i (fun b _ hbi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbi)
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_zero fun b hb ↦
            ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hb; omega]
      rw [hcoeff]
      split_ifs with hi
      · rfl
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hpR_mon : pR.Monic := by
      have hdeg : pR.natDegree = p.natDegree := by
        rw [← hpR_map, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
      apply Subtype.ext; change (algebraMap R.integers K) (pR.coeff pR.natDegree) = 1
      rw [hdeg, ← Polynomial.coeff_map, hpR_map, hp_mon.coeff_natDegree]
    refine ⟨pR, hpR_mon, ?_⟩
    have hev := Polynomial.eval₂_map (algebraMap R.integers K) (algebraMap K E) α (p := pR)
    rw [hpR_map] at hev
    change Polynomial.eval₂ ((algebraMap K E).comp (algebraMap R.integers K)) α pR = 0
    rw [← hev]; exact minpoly.aeval K α
  have hb_int : ∀ i : Fin pb.dim, IsIntegral R.integers (pb.basis i) := fun i ↦ by
    rw [PowerBasis.coe_basis, hpb_gen]; exact hα_int_R.pow i.1
  have hdiff0 := TauCeti.Place.differentExponent_eq_zero_of_ord_discr_eq_zero k K P hb_int hd_ord
  have hle := TauCeti.Place.ramificationIdx_le_differentExponent_add_one k K P
  have hpos := TauCeti.Place.ramificationIdx_pos K P
  omega

private theorem bombieri_galois_lower_bound {k_t K_t F_t E_t : Type*} [Field k_t] [Finite k_t]
    [Field K_t] [Field F_t] [Field E_t] [Algebra k_t K_t] [Algebra k_t F_t] [Algebra k_t E_t]
    [Algebra K_t F_t] [Algebra K_t E_t] [Algebra F_t E_t]
    [IsScalarTower k_t K_t E_t] [IsScalarTower k_t F_t E_t]
    [IsScalarTower K_t F_t E_t] [FiniteDimensional K_t E_t] [IsGalois K_t E_t]
    [FiniteDimensional F_t E_t] [IsGalois F_t E_t] [FiniteDimensional K_t F_t]
    (hF_t_ff : TauCeti.IsFunctionField k_t F_t) (hE_t_ff : TauCeti.IsFunctionField k_t E_t)
    (hex_E_t : IsIntegrallyClosedIn k_t E_t) {Q_t D B_ram g_E N_Ft : ℕ}
    (hcard_kt : Nat.card k_t = Q_t ^ 2) (hQt_gt : (g_E + 1) ^ 2 < Q_t)
    (hgenus_Et : TauCeti.genus k_t E_t = g_E) (hrank_Et_le : Module.finrank K_t E_t ≤ D)
    (hN_Ft : Nat.card {Q' : TauCeti.Place k_t F_t // Q'.degree = 1} = N_Ft)
    (P₀ : TauCeti.Place k_t E_t) (hP₀_deg : P₀.degree = 1)
    (R_unram : Finset (TauCeti.Place k_t K_t))
    (hR_unram_deg : ∀ R ∈ R_unram, R.degree = 1)
    (hR_unram_ge : Q_t ^ 2 + 1 ≤ R_unram.card + B_ram)
    (hunram_over : ∀ P' : TauCeti.Place k_t E_t, P'.restrict k_t K_t ∈ R_unram →
      P'.ramificationIdx K_t = 1) :
    ((Q_t ^ 2 + 1 : ℕ) : ℤ) - (N_Ft : ℤ) ≤
      ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ) := by
  classical
  have : Fintype k_t := Fintype.ofFinite k_t
  let S_unram : Finset (TauCeti.Place k_t E_t) :=
    R_unram.biUnion fun R ↦
      (TauCeti.Place.finite_setOf_restrict_eq (k' := k_t) (F' := E_t) k_t K_t R).toFinset
  have hS_unram_mem : ∀ P' : TauCeti.Place k_t E_t,
      P' ∈ S_unram ↔ P'.restrict k_t K_t ∈ R_unram := fun P' ↦ by
    simp only [S_unram, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨R, hR, hres⟩ ↦ hres ▸ hR, fun h ↦ ⟨P'.restrict k_t K_t, h, rfl⟩⟩
  have hdeg_eq_rel : ∀ P' : TauCeti.Place k_t E_t, (P'.restrict k_t K_t).degree = 1 →
      P'.degree = TauCeti.Place.relativeDegree k_t K_t P' := fun P' hR1 ↦ by
    have h := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
      (k := k_t) (k' := k_t) (F := K_t) (F' := E_t) P'
    rw [Module.finrank_self, one_mul, hR1, mul_one] at h
    exact h
  have hsum_Sunram : ∑ P' ∈ S_unram, P'.degree = Module.finrank K_t E_t * R_unram.card := by
    have hmaps : ∀ P' ∈ S_unram, P'.restrict k_t K_t ∈ R_unram :=
      fun P' hP' ↦ (hS_unram_mem P').mp hP'
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ R ∈ R_unram,
        ∑ P' ∈ S_unram.filter (fun P' ↦ P'.restrict k_t K_t = R), P'.degree =
          Module.finrank K_t E_t := fun R hR ↦ by
      have hR1 : R.degree = 1 := hR_unram_deg R hR
      have hsf_eq : ∀ P' : TauCeti.Place k_t E_t,
          P' ∈ S_unram.filter (fun P' ↦ P'.restrict k_t K_t = R) ↔ P'.restrict k_t K_t = R := by
        intro P'; simp only [Finset.mem_filter, hS_unram_mem]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hR, h⟩⟩
      have hfund := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
        (k := k_t) (k' := k_t) (F := K_t) (F' := E_t) R hsf_eq
      rw [← hfund]
      refine Finset.sum_congr rfl fun P' hP' ↦ ?_
      have hres : P'.restrict k_t K_t = R := (hsf_eq P').mp hP'
      rw [hunram_over P' (hres ▸ hR), one_mul, hdeg_eq_rel P' (hres ▸ hR1)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfrob_ex : ∀ P' : TauCeti.Place k_t E_t, P' ∈ S_unram →
      ∃ σ : E_t ≃ₐ[K_t] E_t, IsFrobeniusPlace (Q_t ^ 2) (σ.restrictScalars k_t) P' := by
    intro P' hP'
    have hR1 : (P'.restrict k_t K_t).degree = 1 := hR_unram_deg _ ((hS_unram_mem P').mp hP')
    have : FiniteDimensional k_t P'.ResidueField := P'.finiteDimensional_residueField hE_t_ff
    have : Finite P'.ResidueField := Module.finite_of_finite k_t
    have : Fintype P'.ResidueField := Fintype.ofFinite _
    let p := ringChar k_t
    have hp_prime : p.Prime := CharP.char_is_prime k_t p
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP k_t p := ringChar.charP k_t
    have : CharP P'.ResidueField p :=
      charP_of_injective_algebraMap (algebraMap k_t P'.ResidueField).injective p
    obtain ⟨r_t, _, hr_t⟩ := FiniteField.card k_t p
    let φ_ring : P'.ResidueField ≃+* P'.ResidueField :=
      iterateFrobeniusEquiv P'.ResidueField p r_t
    have hφ_apply : ∀ y : P'.ResidueField, φ_ring y = y ^ (Q_t ^ 2) := fun y ↦ by
      rw [iterateFrobeniusEquiv_def, ← hr_t, ← Nat.card_eq_fintype_card, hcard_kt]
    have hφ_comm : ∀ a : (P'.restrict k_t K_t).ResidueField,
        φ_ring (algebraMap (P'.restrict k_t K_t).ResidueField P'.ResidueField a) =
          algebraMap (P'.restrict k_t K_t).ResidueField P'.ResidueField a := fun a ↦ by
      obtain ⟨c, rfl⟩ := (P'.restrict k_t K_t).degree_eq_one_iff_algebraMap_surjective.mp hR1 a
      simp only [hφ_apply, ← map_pow, TauCeti.Place.algebraMap_residueField_algebraMap,
        ← hcard_kt, Nat.card_eq_fintype_card, FiniteField.pow_card]
    let φ : P'.ResidueField ≃ₐ[(P'.restrict k_t K_t).ResidueField] P'.ResidueField :=
      AlgEquiv.ofRingEquiv (f := φ_ring) hφ_comm
    obtain ⟨g, hg⟩ := TauCeti.Place.residueAut_surjective (k := k_t) (F := K_t) (F' := E_t) P' φ
    refine ⟨(g : E_t ≃ₐ[K_t] E_t), fun z hz ↦ ?_⟩
    have hgz : (g : E_t ≃ₐ[K_t] E_t) z ∈ P'.integers :=
      (TauCeti.Place.mem_integers_decompositionSubgroup_apply K_t P' g).mpr hz
    refine ⟨hgz, ?_⟩
    have hres := TauCeti.Place.residueAut_residue K_t P' g ⟨z, hz⟩
    rw [hg] at hres
    exact hres.symm.trans (hφ_apply _)
  let frobOf : TauCeti.Place k_t E_t → (E_t ≃ₐ[K_t] E_t) := fun P' ↦
    if hP' : P' ∈ S_unram then (hfrob_ex P' hP').choose else 1
  have hfrobOf_spec : ∀ P' ∈ S_unram,
      IsFrobeniusPlace (Q_t ^ 2) ((frobOf P').restrictScalars k_t) P' := fun P' hP' ↦ by
    dsimp only [frobOf]; simp only [hP', ↓reduceDIte]; exact (hfrob_ex P' hP').choose_spec
  let G_t := E_t ≃ₐ[K_t] E_t
  let H_t : Subgroup G_t :=
    (AlgEquiv.restrictScalarsHom K_t : (E_t ≃ₐ[F_t] E_t) →* G_t).range
  have hG_t_card : Nat.card G_t = Module.finrank K_t E_t := IsGalois.card_aut_eq_finrank K_t E_t
  have hH_t_card : Nat.card H_t = Module.finrank F_t E_t := by
    have hinj : Function.Injective (AlgEquiv.restrictScalarsHom K_t : (E_t ≃ₐ[F_t] E_t) →* G_t) :=
      fun σ₁ σ₂ h ↦ AlgEquiv.ext fun z ↦ DFunLike.congr_fun h z
    have heq : ↥H_t ≃ (E_t ≃ₐ[F_t] E_t) := (Equiv.ofInjective _ hinj).symm
    rw [Nat.card_congr heq, IsGalois.card_aut_eq_finrank F_t E_t]
  let S_H := S_unram.filter fun P' ↦ frobOf P' ∈ H_t
  let S_out := S_unram.filter fun P' ↦ frobOf P' ∉ H_t
  have hpart_S : ∑ P' ∈ S_unram, P'.degree = (∑ P' ∈ S_H, P'.degree) + ∑ P' ∈ S_out, P'.degree :=
    (Finset.sum_filter_add_sum_filter_not S_unram _ _).symm
  let Q_all : Finset (TauCeti.Place k_t F_t) :=
    ((finite_places_degree_le hF_t_ff 1).subset (t := {Q | Q.degree = 1})
      fun Q hQ ↦ le_of_eq hQ).toFinset
  have hQ_all_mem : ∀ Q : TauCeti.Place k_t F_t, Q ∈ Q_all ↔ Q.degree = 1 := fun Q ↦ by simp [Q_all]
  have hQ_all_card : Q_all.card = N_Ft := by
    have heq : {Q : TauCeti.Place k_t F_t // Q.degree = 1} ≃ ↥Q_all :=
      Equiv.subtypeEquivRight fun Q ↦ (hQ_all_mem Q).symm
    rw [← hN_Ft, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hSH_deg1 : ∀ P' ∈ S_H, (P'.restrict k_t F_t).degree = 1 := by
    intro P' hP'
    obtain ⟨hP'_unram, hσ_H⟩ := Finset.mem_filter.mp hP'
    obtain ⟨τ, hτ⟩ := hσ_H
    have hfrob_P' := hfrobOf_spec P' hP'_unram
    set Q' := P'.restrict k_t F_t
    have : FiniteDimensional k_t Q'.ResidueField := Q'.finiteDimensional_residueField hF_t_ff
    have : Finite Q'.ResidueField := Module.finite_of_finite k_t
    have : Fintype Q'.ResidueField := Fintype.ofFinite _
    have hfix : ∀ y : Q'.ResidueField, y ^ (Q_t ^ 2) = y := fun y ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := Q'.integers) y
      have hr_int : algebraMap F_t E_t (r : F_t) ∈ P'.integers :=
        (TauCeti.Place.mem_integers_restrict_iff k_t F_t P' (r : F_t)).mp r.2
      have hfix_r : frobOf P' (algebraMap F_t E_t (r : F_t)) = algebraMap F_t E_t (r : F_t) := by
        rw [← hτ]; exact τ.commutes (r : F_t)
      have hres := (hfrob_P' (algebraMap F_t E_t (r : F_t)) hr_int).2
      have hcoe_eq : (⟨(frobOf P').restrictScalars k_t (algebraMap F_t E_t (r : F_t)),
          (hfrob_P' (algebraMap F_t E_t (r : F_t)) hr_int).1⟩ : P'.integers) =
          ⟨algebraMap F_t E_t (r : F_t), hr_int⟩ := Subtype.ext hfix_r
      rw [hcoe_eq] at hres
      have hmap_r : algebraMap Q'.ResidueField P'.ResidueField
          (IsLocalRing.residue Q'.integers r) =
          IsLocalRing.residue P'.integers ⟨algebraMap F_t E_t (r : F_t), hr_int⟩ := by
        rw [IsLocalRing.ResidueField.algebraMap_residue]; rfl
      apply (algebraMap Q'.ResidueField P'.ResidueField).injective
      rw [map_pow, hmap_r, ← hres]
    have hQt2_gt : 1 < Q_t ^ 2 := by nlinarith
    let g : Q'.ResidueField[X] := Polynomial.X ^ (Q_t ^ 2) - Polynomial.X
    have hg_deg : g.natDegree = Q_t ^ 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hQt2_gt
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      have := congrArg Polynomial.natDegree h0
      rw [hg_deg, Polynomial.natDegree_zero] at this
      omega
    have hcard_le : Fintype.card Q'.ResidueField ≤ Q_t ^ 2 := by
      have hsub : (Finset.univ : Finset Q'.ResidueField) ⊆ g.roots.toFinset := fun y _ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
        simp [g, hfix y]
      calc Fintype.card Q'.ResidueField = (Finset.univ : Finset Q'.ResidueField).card := rfl
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ = Q_t ^ 2 := hg_deg
    have hcard_pow : (Q_t ^ 2) ^ Q'.degree ≤ (Q_t ^ 2) ^ 1 := by
      rw [pow_one, ← hcard_kt, Nat.card_eq_fintype_card, TauCeti.Place.degree_eq_finrank,
        ← Module.card_eq_pow_finrank (K := k_t)]
      exact hcard_le.trans (by rw [← hcard_kt, Nat.card_eq_fintype_card])
    have hdeg_le : Q'.degree ≤ 1 := (Nat.pow_le_pow_iff_right hQt2_gt).mp hcard_pow
    exact le_antisymm hdeg_le (Q'.one_le_degree_of_isFunctionField hF_t_ff)
  have hsum_SH_le : ∑ P' ∈ S_H, P'.degree ≤ Module.finrank F_t E_t * N_Ft := by
    have hmaps : ∀ P' ∈ S_H, P'.restrict k_t F_t ∈ Q_all :=
      fun P' hP' ↦ (hQ_all_mem _).mpr (hSH_deg1 P' hP')
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hQ_all_card]
    calc ∑ Q ∈ Q_all, ∑ P' ∈ S_H.filter (fun P' ↦ P'.restrict k_t F_t = Q), P'.degree
        ≤ ∑ _Q ∈ Q_all, Module.finrank F_t E_t := by
          refine Finset.sum_le_sum fun Q hQ ↦ ?_
          have hQ1 : Q.degree = 1 := (hQ_all_mem Q).mp hQ
          let fib : Finset (TauCeti.Place k_t E_t) :=
            (TauCeti.Place.finite_setOf_restrict_eq (k' := k_t) (F' := E_t) k_t F_t Q).toFinset
          have hsub : S_H.filter (fun P' ↦ P'.restrict k_t F_t = Q) ⊆ fib := fun P' hP' ↦ by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact (Finset.mem_filter.mp hP').2
          have hfund :=
            TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
              (k := k_t) (k' := k_t) (F := F_t) (F' := E_t) Q (s := fib) (fun P' ↦ by simp [fib])
          rw [← hfund]
          calc ∑ P' ∈ S_H.filter (fun P' ↦ P'.restrict k_t F_t = Q), P'.degree
              ≤ ∑ P' ∈ fib, P'.degree :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
            _ ≤ ∑ P' ∈ fib, TauCeti.Place.ramificationIdx F_t P' *
                  TauCeti.Place.relativeDegree k_t F_t P' := by
                refine Finset.sum_le_sum fun P' hP' ↦ ?_
                have hres : P'.restrict k_t F_t = Q := by simpa [fib] using hP'
                have hdeg : P'.degree = TauCeti.Place.relativeDegree k_t F_t P' := by
                  have h := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
                    (k := k_t) (k' := k_t) (F := F_t) (F' := E_t) P'
                  rw [Module.finrank_self, one_mul, hres, hQ1, mul_one] at h; exact h
                rw [hdeg]
                exact Nat.le_mul_of_pos_left _ (TauCeti.Place.ramificationIdx_pos F_t P')
      _ = Module.finrank F_t E_t * Q_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have : Fintype G_t := Fintype.ofFinite G_t
  let G_out : Finset G_t := Finset.univ.filter fun σ ↦ σ ∉ H_t
  have hG_out_card : G_out.card = Module.finrank K_t E_t - Module.finrank F_t E_t := by
    have hH_fin : (Finset.univ.filter fun σ : G_t ↦ σ ∈ H_t).card = Module.finrank F_t E_t := by
      have heq : ↥H_t ≃ ↥(Finset.univ.filter fun σ : G_t ↦ σ ∈ H_t) :=
        Equiv.subtypeEquivRight fun σ ↦ by simp
      rw [← hH_t_card, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G_t))
      (fun σ : G_t ↦ σ ∈ H_t)
    rw [hH_fin, Finset.card_univ, ← Nat.card_eq_fintype_card, hG_t_card] at hpart
    dsimp only [G_out]
    omega
  have hsum_Sout_le : ∑ P' ∈ S_out, P'.degree ≤
      (Module.finrank K_t E_t - Module.finrank F_t E_t) * (Q_t ^ 2 + (2 * g_E + 1) * Q_t + 1) := by
    have hmaps : ∀ P' ∈ S_out, frobOf P' ∈ G_out := fun P' hP' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP').2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hG_out_card]
    calc ∑ σ ∈ G_out, ∑ P' ∈ S_out.filter (fun P' ↦ frobOf P' = σ), P'.degree
        ≤ ∑ _σ ∈ G_out, (Q_t ^ 2 + (2 * g_E + 1) * Q_t + 1) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have h := sum_degree_isFrobeniusPlace_le hE_t_ff hex_E_t hcard_kt
            (by rwa [hgenus_Et]) P₀ hP₀_deg (σ.restrictScalars k_t)
            (S_out.filter fun P' ↦ frobOf P' = σ) fun P' hP' ↦ by
              obtain ⟨hP'_out, hσ_eq⟩ := Finset.mem_filter.mp hP'
              rw [← hσ_eq]
              exact hfrobOf_spec P' (Finset.mem_filter.mp hP'_out).1
          rwa [hgenus_Et] at h
      _ = G_out.card * (Q_t ^ 2 + (2 * g_E + 1) * Q_t + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hH_le_G : Module.finrank F_t E_t ≤ Module.finrank K_t E_t := by
    have hmul := Module.finrank_mul_finrank K_t F_t E_t
    have hpos : 0 < Module.finrank K_t F_t := Module.finrank_pos
    calc Module.finrank F_t E_t = 1 * Module.finrank F_t E_t := (one_mul _).symm
      _ ≤ Module.finrank K_t F_t * Module.finrank F_t E_t := Nat.mul_le_mul_right _ hpos
      _ = Module.finrank K_t E_t := hmul
  have hH_pos : 0 < Module.finrank F_t E_t := Module.finrank_pos
  have hmain_nat :
      Module.finrank K_t E_t * (Q_t ^ 2 + 1) ≤
        Module.finrank F_t E_t * N_Ft +
          (Module.finrank K_t E_t - Module.finrank F_t E_t) *
            (Q_t ^ 2 + (2 * g_E + 1) * Q_t + 1) +
          Module.finrank K_t E_t * B_ram := by
    have h1 : Module.finrank K_t E_t * (Q_t ^ 2 + 1) ≤
        Module.finrank K_t E_t * R_unram.card + Module.finrank K_t E_t * B_ram := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hR_unram_ge
    linarith [hsum_Sunram, hpart_S, hsum_SH_le, hsum_Sout_le]
  have hZ : (Module.finrank F_t E_t : ℤ) * (((Q_t ^ 2 + 1 : ℕ) : ℤ) - (N_Ft : ℤ)) ≤
      (Module.finrank F_t E_t : ℤ) * (((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ)) := by
    have h1 : ((Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ)) *
          ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) +
        (Module.finrank K_t E_t : ℤ) * (B_ram : ℤ) ≤
        (Module.finrank F_t E_t : ℤ) * (((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ)) := by
      have hG_le_D : (Module.finrank K_t E_t : ℤ) ≤ (D : ℤ) := by exact_mod_cast hrank_Et_le
      have h1_le_H : (1 : ℤ) ≤ (Module.finrank F_t E_t : ℤ) := by exact_mod_cast hH_pos
      have h1_le_Qt : (1 : ℤ) ≤ (Q_t : ℤ) := by
        have : 1 ≤ Q_t := by nlinarith
        exact_mod_cast this
      have hdiff_le : (Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ) ≤ (D : ℤ) := by
        omega
      have ha : ((Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ)) *
          ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) ≤
          (D : ℤ) * ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hdiff_le (by positivity)
      have hb : (Module.finrank K_t E_t : ℤ) * (B_ram : ℤ) ≤
          (D : ℤ) * (B_ram : ℤ) * (Q_t : ℤ) := by
        calc (Module.finrank K_t E_t : ℤ) * (B_ram : ℤ)
            ≤ (D : ℤ) * (B_ram : ℤ) := mul_le_mul_of_nonneg_right hG_le_D (Nat.cast_nonneg _)
          _ = (D : ℤ) * (B_ram : ℤ) * 1 := (mul_one _).symm
          _ ≤ (D : ℤ) * (B_ram : ℤ) * (Q_t : ℤ) :=
              mul_le_mul_of_nonneg_left h1_le_Qt (by positivity)
      have hsum : (D : ℤ) * ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) +
          (D : ℤ) * (B_ram : ℤ) * (Q_t : ℤ) =
          ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ) := by push_cast; ring
      have hmul1 : ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ) ≤
          (Module.finrank F_t E_t : ℤ) * (((D * (2 * g_E + 1 + B_ram) : ℕ) : ℤ) * (Q_t : ℤ)) :=
        le_mul_of_one_le_left (by positivity) h1_le_H
      linarith
    have hmain_Z : (Module.finrank K_t E_t : ℤ) * ((Q_t : ℤ) ^ 2 + 1) ≤
        (Module.finrank F_t E_t : ℤ) * (N_Ft : ℤ) +
          ((Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ)) *
            ((Q_t : ℤ) ^ 2 + ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) + 1) +
          (Module.finrank K_t E_t : ℤ) * (B_ram : ℤ) := by
      zify [hH_le_G] at hmain_nat
      push_cast; linarith
    have hrew : (Module.finrank F_t E_t : ℤ) * (((Q_t ^ 2 + 1 : ℕ) : ℤ) - (N_Ft : ℤ)) =
        (Module.finrank K_t E_t : ℤ) * ((Q_t : ℤ) ^ 2 + 1) -
          (Module.finrank F_t E_t : ℤ) * (N_Ft : ℤ) -
          ((Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ)) *
            ((Q_t : ℤ) ^ 2 + ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) + 1) +
          ((Module.finrank K_t E_t : ℤ) - (Module.finrank F_t E_t : ℤ)) *
            ((2 * g_E + 1 : ℕ) : ℤ) * (Q_t : ℤ) := by push_cast; ring
    linarith
  exact le_of_mul_le_mul_left hZ (by exact_mod_cast hH_pos)

private theorem two_sided_bounds_of_subfields {k K₀ F E k_E E_t k_t K_t F_t : Type*}
    [Field k] [Finite k] [Field K₀] [Field F] [Field E] [Field k_E] [Field E_t] [Field k_t]
    [Field K_t] [Field F_t] [Algebra k K₀] [Algebra k F]
    [Algebra k E] [Algebra K₀ E] [IsScalarTower k K₀ E]
    [Algebra k k_E] [Algebra k_E E] [IsScalarTower k k_E E]
    [Algebra k_E E_t] [Algebra k_E k_t] [Algebra E E_t] [Algebra k_t E_t]
    [IsScalarTower k_E E E_t] [IsScalarTower k_E k_t E_t] [Algebra k k_t] [Algebra k E_t]
    [Algebra K₀ E_t] [Algebra k K_t] [Algebra k_t K_t] [Algebra K₀ K_t]
    [Algebra K_t E_t] [Algebra k F_t] [Algebra k_t F_t] [Algebra F F_t] [Algebra F_t E_t]
    [Algebra K_t F_t] [IsScalarTower k k_t E_t]
    [IsScalarTower k K₀ E_t] [IsScalarTower K₀ E E_t]
    [IsScalarTower k k_t K_t] [IsScalarTower k K₀ K_t]
    [IsScalarTower k_t K_t E_t] [IsScalarTower K₀ K_t E_t] [IsScalarTower k k_t F_t]
    [IsScalarTower k F F_t] [IsScalarTower k_t F_t E_t]
    [IsScalarTower K_t F_t E_t] [FiniteDimensional K₀ E]
    [IsGalois K₀ E] [FiniteDimensional k k_E] [Finite k_E] [FiniteDimensional k_E k_t]
    [Algebra.IsSeparable k_E k_t] [Finite k_t] [FiniteDimensional k k_t]
    [Algebra.IsSeparable k k_t] (x_K₀ : K₀) (hx_K₀_trans : Transcendental k x_K₀)
    (hK₀_gen : IntermediateField.adjoin k ({x_K₀} : Set K₀) = ⊤)
    (hK₀_ff : TauCeti.IsFunctionField k K₀) (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hE_kE : TauCeti.IsFunctionField k_E E)
    (hex_E : IsIntegrallyClosedIn k_E E) (Q_E : TauCeti.Place k_E E)
    (S_ram : Finset (TauCeti.Place k K₀))
    (hS_ram : ∀ P : TauCeti.Place k E, P.restrict k K₀ ∉ S_ram → P.ramificationIdx K₀ = 1)
    {Q_t m : ℕ} (hcard_kt : Nat.card k_t = Q_t ^ 2) (hrank_k_kt : Module.finrank k k_t = m)
    (hd_dvd : Q_E.degree ∣ Module.finrank k_E k_t)
    (hQt_E : (TauCeti.genus k_E E + 1) ^ 2 < Q_t) (hQt_F : (TauCeti.genus k F + 1) ^ 2 < Q_t)
    (hcomp_E : TauCeti.constantCompositum E k_t E_t = ⊤)
    (hcomp_F : TauCeti.constantCompositum F k_t F_t = ⊤)
    (hcomp_K : TauCeti.constantCompositum K₀ k_t K_t = ⊤)
    (hE_t_ff : TauCeti.IsFunctionField k_t E_t) (hex_E_t : IsIntegrallyClosedIn k_t E_t) :
    rationalPlaceCountOver hF m ≤ Q_t ^ 2 + (2 * TauCeti.genus k F + 1) * Q_t + 1 ∧
      ((Q_t ^ 2 + 1 : ℕ) : ℤ) - (rationalPlaceCountOver hF m : ℤ) ≤
        ((Module.finrank K₀ E *
          (2 * TauCeti.genus k_E E + 1 + ∑ R₀ ∈ S_ram, R₀.degree) : ℕ) : ℤ) * (Q_t : ℤ) := by
  classical
  let g_E : ℕ := TauCeti.genus k_E E
  let g_F : ℕ := TauCeti.genus k F
  let D : ℕ := Module.finrank K₀ E
  let B_ram : ℕ := ∑ R₀ ∈ S_ram, R₀.degree
  have hd_E_pos : 1 ≤ Q_E.degree := Q_E.one_le_degree_of_isFunctionField hE_kE
  have hF_t_ff : TauCeti.IsFunctionField k_t F_t := hF.of_constantCompositum_eq_top hcomp_F
  have hex_F_t : IsIntegrallyClosedIn k_t F_t :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp_F
  have hK_t_ff : TauCeti.IsFunctionField k_t K_t := hK₀_ff.of_constantCompositum_eq_top hcomp_K
  have hN_Ft : Nat.card {Q' : TauCeti.Place k_t F_t // Q'.degree = 1} =
      rationalPlaceCountOver hF m := by
    rw [natCard_rationalPlaces_constantExtension hF hex hcomp_F, hrank_k_kt]
  have hgenus_Ft : TauCeti.genus k_t F_t = g_F :=
    TauCeti.genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp_F
  have hupper : rationalPlaceCountOver hF m ≤ Q_t ^ 2 + (2 * g_F + 1) * Q_t + 1 := by
    rw [← hN_Ft]
    have h := natCard_rationalPlaces_le_bombieri hF_t_ff hex_F_t hcard_kt (by rwa [hgenus_Ft])
    rwa [hgenus_Ft] at h
  have hN_Kt : Nat.card {R : TauCeti.Place k_t K_t // R.degree = 1} = Q_t ^ 2 + 1 := by
    let x_Kt : K_t := algebraMap K₀ K_t x_K₀
    have hx_Kt_trans : Transcendental k_t x_Kt :=
      (Algebra.IsAlgebraic.transcendental_iff k k_t).mp
        ((transcendental_algebraMap_iff (algebraMap K₀ K_t).injective).mpr hx_K₀_trans)
    have hK_t_gen : k_t⟮x_Kt⟯ = ⊤ := by
      simpa [Set.image_singleton, x_Kt] using
        TauCeti.adjoin_image_eq_top_of_constantCompositum_eq_top hK₀_gen hcomp_K
    let eRat : RatFunc k_t ≃ₐ[k_t] K_t :=
      (RatFunc.algEquivOfTranscendental x_Kt hx_Kt_trans).trans
        ((IntermediateField.equivOfEq hK_t_gen).trans IntermediateField.topEquiv)
    let ePl : TauCeti.Place k_t (RatFunc k_t) ≃ TauCeti.Place k_t K_t :=
      TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k_t) eRat.toRingEquiv
        (fun c ↦ eRat.commutes c)
    have hdeg_ePl : ∀ R, (ePl R).degree = R.degree :=
      TauCeti.Place.degree_equivOfRingEquiv _ _ _
    let eSub : {R : TauCeti.Place k_t (RatFunc k_t) // R.degree = 1} ≃
        {R : TauCeti.Place k_t K_t // R.degree = 1} :=
      Equiv.subtypeEquiv ePl fun R ↦ by rw [hdeg_ePl R]
    rw [← Nat.card_congr eSub, ratFunc_natCard_rationalPlaces, hcard_kt]
  have hEt_galois : FiniteDimensional K_t E_t ∧ IsGalois K_t E_t ∧
      Module.finrank K_t E_t ≤ D := by
    obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element K₀ E
    have hα_int : IsIntegral K₀ α := Algebra.IsIntegral.isIntegral α
    let p : K₀[X] := minpoly K₀ α
    have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable K₀ α
    have hp_split : (p.map (algebraMap K₀ E)).Splits :=
      Normal.splits (F := K₀) (K := E) inferInstance α
    let α_t : E_t := algebraMap E E_t α
    have hgen_t : K_t⟮α_t⟯ = ⊤ := by
      have hE_mem : ∀ y : E, algebraMap E E_t y ∈ K_t⟮α_t⟯ := by
        let M : IntermediateField K₀ E :=
          ((K_t⟮α_t⟯).toSubfield.comap (algebraMap E E_t)).toIntermediateField fun a ↦ by
            change algebraMap E E_t (algebraMap K₀ E a) ∈ K_t⟮α_t⟯
            rw [← IsScalarTower.algebraMap_apply K₀ E E_t,
              IsScalarTower.algebraMap_apply K₀ K_t E_t]
            exact (K_t⟮α_t⟯).algebraMap_mem _
        have hle : K₀⟮α⟯ ≤ M := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ rfl; exact IntermediateField.subset_adjoin K_t _ rfl)
        intro y; exact hle (hα_gen ▸ IntermediateField.mem_top)
      let L : IntermediateField E E_t := (K_t⟮α_t⟯).toSubfield.toIntermediateField hE_mem
      have htop : TauCeti.constantCompositum E k_t E_t ≤ L :=
        (TauCeti.constantCompositum_le_iff E k_t E_t).mpr fun c ↦ by
          change algebraMap k_t E_t c ∈ K_t⟮α_t⟯
          rw [IsScalarTower.algebraMap_apply k_t K_t E_t]
          exact (K_t⟮α_t⟯).algebraMap_mem _
      exact eq_top_iff.mpr fun z _ ↦ htop (hcomp_E ▸ IntermediateField.mem_top)
    let p_t : K_t[X] := p.map (algebraMap K₀ K_t)
    have hp_t_ne : p_t ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hα_int)
    have hp_t_split : (p_t.map (algebraMap K_t E_t)).Splits := by
      have hmap : p_t.map (algebraMap K_t E_t) =
          (p.map (algebraMap K₀ E)).map (algebraMap E E_t) := by
        rw [Polynomial.map_map, Polynomial.map_map]; congr 1
        ext a
        change algebraMap K_t E_t (algebraMap K₀ K_t a) =
          algebraMap E E_t (algebraMap K₀ E a)
        rw [← IsScalarTower.algebraMap_apply K₀ K_t E_t, ← IsScalarTower.algebraMap_apply K₀ E E_t]
      rw [hmap]; exact hp_split.map (algebraMap E E_t)
    have hα_t_aeval : Polynomial.aeval α_t p_t = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₀ E E_t) α p
      rw [minpoly.aeval, map_zero] at h; exact h
    have : Module.IsTorsionFree K_t E_t :=
      Module.IsTorsionFree.of_smul_eq_zero fun r m h ↦
        (mul_eq_zero.mp (by rwa [Algebra.smul_def] at h)).imp_left fun hr ↦
          (algebraMap K_t E_t).injective (hr.trans (map_zero _).symm)
    have hα_t_root : α_t ∈ p_t.rootSet E_t :=
      (Polynomial.mem_rootSet_of_ne hp_t_ne).mpr hα_t_aeval
    have hα_t_int : IsIntegral K_t α_t := ⟨p_t, (minpoly.monic hα_int).map _, hα_t_aeval⟩
    have : Polynomial.IsSplittingField K_t E_t p_t :=
      { splits' := hp_t_split
        adjoin_rootSet' := by
          rw [eq_top_iff]
          have h1 : (K_t⟮α_t⟯).toSubalgebra = ⊤ := by rw [hgen_t]; rfl
          rw [← h1,
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_t_int.isAlgebraic]
          exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_t_root) }
    have : FiniteDimensional K_t E_t := Polynomial.IsSplittingField.finiteDimensional E_t p_t
    have : Normal K_t E_t := Normal.of_isSplittingField p_t
    have hp_t_sep : p_t.Separable := hp_sep.map
    have : Algebra.IsSeparable K_t E_t :=
      Algebra.isSeparable_of_separable_splitting_field K_t E_t hp_t_sep
    have hrank_le : Module.finrank K_t E_t ≤ D := by
      have h1 : Module.finrank K_t E_t = (minpoly K_t α_t).natDegree := by
        rw [← IntermediateField.topEquiv.toLinearEquiv.finrank_eq, ← hgen_t,
          IntermediateField.adjoin.finrank hα_t_int]
      have h2 : (minpoly K_t α_t).natDegree ≤ p_t.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd K_t α_t hα_t_aeval) hp_t_ne
      have h3 : p_t.natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap K₀ K_t).injective p
      have h4 : p.natDegree = D := by
        rw [← IntermediateField.adjoin.finrank hα_int, hα_gen,
          IntermediateField.topEquiv.toLinearEquiv.finrank_eq]
      omega
    exact ⟨inferInstance, ⟨⟩, hrank_le⟩
  have : FiniteDimensional K_t E_t := hEt_galois.1
  have : IsGalois K_t E_t := hEt_galois.2.1
  have hrank_Et_le : Module.finrank K_t E_t ≤ D := hEt_galois.2.2
  have : FiniteDimensional F_t E_t := Module.Finite.of_restrictScalars_finite K_t F_t E_t
  have : IsGalois F_t E_t := IsGalois.tower_top_of_isGalois K_t F_t E_t
  have : FiniteDimensional K_t F_t := Module.Finite.left K_t F_t E_t
  have hgenus_Et : TauCeti.genus k_t E_t = g_E :=
    TauCeti.genus_eq_genus_of_constantCompositum_eq_top hE_kE hex_E hcomp_E
  have : Algebra.IsAlgebraic E E_t :=
    TauCeti.isAlgebraic_of_constantCompositum_eq_top (k := k_E) (k' := k_t) hcomp_E
  have : Algebra.IsIntegral E E_t :=
    ⟨fun z ↦ (Algebra.IsAlgebraic.isAlgebraic (R := E) z).isIntegral⟩
  obtain ⟨P₀, hP₀_res⟩ := TauCeti.Place.restrict_surjective (k := k_E) (F := E) hE_t_ff Q_E
  have hP₀_deg : P₀.degree = 1 := by
    have hdeg := degree_eq_div_gcd_of_constantCompositum_eq_top hE_kE hex_E hcomp_E P₀
    dsimp only at hP₀_res; rw [hP₀_res, Nat.gcd_eq_right hd_dvd, Nat.div_self hd_E_pos] at hdeg
    exact hdeg
  have : Algebra.IsAlgebraic K₀ K_t :=
    TauCeti.isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k_t) hcomp_K
  have hram_eq : ∀ P' : TauCeti.Place k_t E_t,
      P'.ramificationIdx K_t = (P'.restrict k_E E).ramificationIdx K₀ := fun P' ↦ by
    have h1 : P'.ramificationIdx K₀ =
        P'.ramificationIdx K_t * (P'.restrict k_t K_t).ramificationIdx K₀ :=
      TauCeti.Place.ramificationIdx_restrict_mul P'
    have h2 : P'.ramificationIdx K₀ =
        P'.ramificationIdx E * (P'.restrict k_E E).ramificationIdx K₀ :=
      TauCeti.Place.ramificationIdx_restrict_mul P'
    have he1 : (P'.restrict k_t K_t).ramificationIdx K₀ = 1 :=
      TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp_K _
    have he2 : P'.ramificationIdx E = 1 :=
      TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k_E) hcomp_E P'
    rw [he1, mul_one] at h1; rw [he2, one_mul] at h2; exact h1.symm.trans h2
  let R_all : Finset (TauCeti.Place k_t K_t) :=
    ((finite_places_degree_le hK_t_ff 1).subset (t := {R | R.degree = 1})
      fun R hR ↦ le_of_eq hR).toFinset
  have hR_all_mem : ∀ R : TauCeti.Place k_t K_t, R ∈ R_all ↔ R.degree = 1 := fun R ↦ by simp [R_all]
  have hR_all_card : R_all.card = Q_t ^ 2 + 1 := by
    have heq : {R : TauCeti.Place k_t K_t // R.degree = 1} ≃ ↥R_all :=
      Equiv.subtypeEquivRight fun R ↦ (hR_all_mem R).symm
    rw [← hN_Kt, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  let R_unram : Finset (TauCeti.Place k_t K_t) := R_all.filter fun R ↦ R.restrict k K₀ ∉ S_ram
  have hR_ram_le : (R_all.filter fun R ↦ R.restrict k K₀ ∈ S_ram).card ≤ B_ram := by
    have hmaps : ∀ R ∈ R_all.filter (fun R ↦ R.restrict k K₀ ∈ S_ram), R.restrict k K₀ ∈ S_ram :=
      fun R hR ↦ (Finset.mem_filter.mp hR).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun R₀ _ ↦
      TauCeti.Place.card_le_degree_of_constantCompositum_eq_top hK₀_ff hcomp_K R₀ _
        fun R hR ↦ (Finset.mem_filter.mp hR).2
  have hR_unram_ge : Q_t ^ 2 + 1 ≤ R_unram.card + B_ram := by
    have hpart := Finset.card_filter_add_card_filter_not (s := R_all)
      (fun R : TauCeti.Place k_t K_t ↦ R.restrict k K₀ ∈ S_ram)
    rw [hR_all_card] at hpart; dsimp only [R_unram]; omega
  have hunram_over : ∀ P' : TauCeti.Place k_t E_t, P'.restrict k_t K_t ∈ R_unram →
      P'.ramificationIdx K_t = 1 := fun P' hP' ↦ by
    rw [hram_eq P']
    have hres_eq : (P'.restrict k_E E).restrict k K₀ = (P'.restrict k_t K_t).restrict k K₀ := by
      rw [TauCeti.Place.restrict_restrict, TauCeti.Place.restrict_restrict]
    have hnot : (P'.restrict k_E E).restrict k K₀ ∉ S_ram := by
      rw [hres_eq]; exact (Finset.mem_filter.mp hP').2
    let P_E : TauCeti.Place k E :=
      (TauCeti.Place.constantsEquiv k k_E E).symm (P'.restrict k_E E)
    have hPE_res : P_E.restrict k K₀ = (P'.restrict k_E E).restrict k K₀ := by
      rw [TauCeti.Place.restrict_eq_iff_isEquiv_comap, TauCeti.Place.valuation_constantsEquiv_symm]
      exact (TauCeti.Place.restrict_eq_iff_isEquiv_comap k K₀ _ _).mp rfl
    have hPE_ram : P_E.ramificationIdx K₀ = (P'.restrict k_E E).ramificationIdx K₀ := by
      rw [TauCeti.Place.ramificationIdx_def, TauCeti.Place.ramificationIdx_def,
        TauCeti.Place.valuation_constantsEquiv_symm]
    rw [← hPE_ram]; exact hS_ram P_E (hPE_res.symm ▸ hnot)
  exact ⟨hupper, bombieri_galois_lower_bound hF_t_ff hE_t_ff hex_E_t hcard_kt hQt_E hgenus_Et
    hrank_Et_le hN_Ft P₀ hP₀_deg R_unram
    (fun R hR ↦ (hR_all_mem R).mp (Finset.mem_filter.mp hR).1) hR_unram_ge hunram_over⟩

private theorem abs_rationalPlaceCountOver_sub_le_of_constantExtension
    {k K₀ F E k_E E_t k_t : Type*} [Field k] [Finite k] [Field K₀] [Field F] [Field E]
    [Field k_E] [Field E_t] [Field k_t]
    [Algebra k K₀] [Algebra k F] [Algebra K₀ F]
    [Algebra k E] [Algebra K₀ E] [Algebra F E]
    [IsScalarTower k K₀ E] [IsScalarTower k F E] [IsScalarTower K₀ F E]
    [Algebra k k_E] [Algebra k_E E] [IsScalarTower k k_E E]
    [Algebra k_E E_t] [Algebra k_E k_t] [Algebra E E_t] [Algebra k_t E_t]
    [IsScalarTower k_E E E_t] [IsScalarTower k_E k_t E_t]
    [FiniteDimensional K₀ E] [IsGalois K₀ E] [FiniteDimensional k k_E] [Finite k_E]
    [FiniteDimensional k_E k_t] [Algebra.IsSeparable k_E k_t]
    (x_K₀ : K₀) (hx_K₀_trans : Transcendental k x_K₀)
    (hK₀_gen : IntermediateField.adjoin k ({x_K₀} : Set K₀) = ⊤)
    (hK₀_ff : TauCeti.IsFunctionField k K₀) (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hE_kE : TauCeti.IsFunctionField k_E E)
    (hex_E : IsIntegrallyClosedIn k_E E) (Q_E : TauCeti.Place k_E E)
    (S_ram : Finset (TauCeti.Place k K₀))
    (hS_ram : ∀ P : TauCeti.Place k E, P.restrict k K₀ ∉ S_ram → P.ramificationIdx K₀ = 1)
    (s t : ℕ) (ht : 1 ≤ t)
    (hs_gt : max ((TauCeti.genus k_E E + 1) ^ 2) ((TauCeti.genus k F + 1) ^ 2) + 1 < s)
    (hk_t_rank : Module.finrank k_E k_t = (2 * Q_E.degree * s) * t)
    (hk_t_card : Nat.card k_t = Nat.card k_E ^ ((2 * Q_E.degree * s) * t))
    (hcomp_E : TauCeti.constantCompositum E k_t E_t = ⊤)
    (hE_t_ff : TauCeti.IsFunctionField k_t E_t) (hex_E_t : IsIntegrallyClosedIn k_t E_t) :
    ‖((Nat.card k : ℂ) ^ ((Module.finrank k k_E * (2 * Q_E.degree * s)) * t) + 1) -
        (rationalPlaceCountOver hF
          ((Module.finrank k k_E * (2 * Q_E.degree * s)) * t) : ℂ)‖ ≤
      ((Module.finrank K₀ E * (2 * TauCeti.genus k_E E + 1 + ∑ R₀ ∈ S_ram, R₀.degree) +
          (2 * TauCeti.genus k F + 2) : ℕ) : ℝ) *
        (Real.sqrt (Nat.card k) ^ (Module.finrank k k_E * (2 * Q_E.degree * s))) ^ t := by
  classical
  have : Fintype k := Fintype.ofFinite k
  let q : ℕ := Nat.card k
  have hq_gt : 1 < q := Finite.one_lt_card
  let c : ℕ := Module.finrank k k_E
  have hc_pos : 1 ≤ c := Module.finrank_pos
  let d_E : ℕ := Q_E.degree
  have hd_E_pos : 1 ≤ d_E := Q_E.one_le_degree_of_isFunctionField hE_kE
  let g_E : ℕ := TauCeti.genus k_E E
  let g_F : ℕ := TauCeti.genus k F
  let D : ℕ := Module.finrank K₀ E
  let B_ram : ℕ := ∑ R₀ ∈ S_ram, R₀.degree
  let thresh : ℕ := max ((g_E + 1) ^ 2) ((g_F + 1) ^ 2) + 1
  let m₀ : ℕ := 2 * d_E * s
  let M : ℕ := c * m₀
  have hM_even : M = 2 * (c * d_E * s) := by dsimp only [M, m₀]; ring
  let C : ℝ := ((D * (2 * g_E + 1 + B_ram) + (2 * g_F + 2) : ℕ) : ℝ)
  have : Finite k_t := Module.finite_of_finite k_E
  have : Fintype k_t := Fintype.ofFinite k_t
  -- Establish scalar towers from `k` to `k_t` and `E_t`.
  let : Algebra k E_t := ((algebraMap E E_t).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k_E E_t := .of_algebraMap_eq fun c ↦ by
    change algebraMap E E_t (algebraMap k E c) = algebraMap k_E E_t (algebraMap k k_E c)
    rw [IsScalarTower.algebraMap_apply k k_E E, ← IsScalarTower.algebraMap_apply k_E E E_t]
  let : Algebra k k_t := ((algebraMap k_E k_t).comp (algebraMap k k_E)).toAlgebra
  have : IsScalarTower k k_E k_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k_t E_t := .of_algebraMap_eq fun c ↦ by
    change algebraMap E E_t (algebraMap k E c) =
      algebraMap k_t E_t (algebraMap k_E k_t (algebraMap k k_E c))
    rw [← IsScalarTower.algebraMap_apply k_E k_t E_t, IsScalarTower.algebraMap_apply k_E E E_t,
      ← IsScalarTower.algebraMap_apply k k_E E]
  have : FiniteDimensional k k_t := Module.Finite.trans k_E (R := k) (M := k_t)
  have : Algebra.IsSeparable k k_t := Algebra.IsSeparable.trans k k_E k_t
  have hrank_k_kt : Module.finrank k k_t = M * t := by
    rw [← Module.finrank_mul_finrank k k_E k_t, hk_t_rank]
    dsimp only [c, M]; ring
  let Q_t : ℕ := q ^ (c * d_E * s * t)
  have hcard_kt : Nat.card k_t = Q_t ^ 2 := by
    have hcard_kE : Nat.card k_E = q ^ c := by
      have : Fintype k_E := Fintype.ofFinite k_E
      dsimp only [q, c]
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
    rw [hk_t_card, hcard_kE, ← pow_mul]
    dsimp only [Q_t, m₀]
    rw [← pow_mul]
    congr 1; ring
  have hQt_sq : Q_t ^ 2 = q ^ (M * t) := by
    dsimp only [Q_t]; rw [← pow_mul, hM_even]; congr 1; ring
  have hQt_gt_thresh : thresh < Q_t := by
    have hexp : thresh < c * d_E * s * t := by
      have h1 : 1 ≤ c * d_E := Nat.mul_pos hc_pos hd_E_pos
      have h2 : s ≤ (c * d_E) * s := Nat.le_mul_of_pos_left s h1
      have h3 : (c * d_E) * s ≤ (c * d_E * s) * t := Nat.le_mul_of_pos_right _ ht
      dsimp only [thresh, g_E, g_F] at *
      omega
    calc thresh < c * d_E * s * t := hexp
      _ < 2 ^ (c * d_E * s * t) := Nat.lt_two_pow_self
      _ ≤ q ^ (c * d_E * s * t) := Nat.pow_le_pow_left hq_gt _
  let : Algebra F E_t := ((algebraMap E E_t).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F E_t := .of_algebraMap_eq fun c ↦
    congrArg (algebraMap E E_t) (IsScalarTower.algebraMap_apply k F E c)
  let : Algebra K₀ E_t := ((algebraMap E E_t).comp (algebraMap K₀ E)).toAlgebra
  have : IsScalarTower K₀ E E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K₀ F E_t := .of_algebraMap_eq fun a ↦
    congrArg (algebraMap E E_t) (IsScalarTower.algebraMap_apply K₀ F E a)
  have : IsScalarTower k K₀ E_t := .of_algebraMap_eq fun c ↦
    congrArg (algebraMap E E_t) (IsScalarTower.algebraMap_apply k K₀ E c)
  let F_t : IntermediateField F E_t := TauCeti.constantCompositum F k_t E_t
  let K_t : IntermediateField K₀ E_t := TauCeti.constantCompositum K₀ k_t E_t
  have hkt_K_t : ∀ a : k_t, algebraMap k_t E_t a ∈ K_t :=
    TauCeti.algebraMap_mem_constantCompositum K₀ k_t E_t
  have hkt_F_t : ∀ a : k_t, algebraMap k_t E_t a ∈ F_t :=
    TauCeti.algebraMap_mem_constantCompositum F k_t E_t
  have hK_t_le_F_t : ∀ z : K_t, (z : E_t) ∈ F_t := by
    let F_tK : IntermediateField K₀ E_t := F_t.toSubfield.toIntermediateField fun a ↦ by
      change algebraMap K₀ E_t a ∈ F_t
      rw [IsScalarTower.algebraMap_apply K₀ F E_t]; exact F_t.algebraMap_mem _
    have hle : K_t ≤ F_tK := (TauCeti.constantCompositum_le_iff K₀ k_t E_t).mpr hkt_F_t
    exact fun z ↦ hle z.2
  let : Algebra k_t K_t := ((algebraMap k_t E_t).codRestrict K_t.toSubfield hkt_K_t).toAlgebra
  let : Algebra k_t F_t := ((algebraMap k_t E_t).codRestrict F_t.toSubfield hkt_F_t).toAlgebra
  let : Algebra K_t F_t := ((algebraMap K_t E_t).codRestrict F_t.toSubfield hK_t_le_F_t).toAlgebra
  let : Algebra k K_t := ((algebraMap k_t K_t).comp (algebraMap k k_t)).toAlgebra
  let : Algebra k F_t := ((algebraMap k_t F_t).comp (algebraMap k k_t)).toAlgebra
  have : IsScalarTower k k_t K_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k_t F_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K₀ K_t := .of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap k_t E_t (algebraMap k k_t c) = algebraMap K₀ E_t (algebraMap k K₀ c)
    rw [← IsScalarTower.algebraMap_apply k k_t E_t, ← IsScalarTower.algebraMap_apply k K₀ E_t])
  have : IsScalarTower k F F_t := .of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap k_t E_t (algebraMap k k_t c) = algebraMap F E_t (algebraMap k F c)
    rw [← IsScalarTower.algebraMap_apply k k_t E_t, ← IsScalarTower.algebraMap_apply k F E_t])
  have : IsScalarTower k_t K_t E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k_t F_t E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k_t K_t F_t := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : IsScalarTower K_t F_t E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K₀ K_t E_t := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F F_t E_t := .of_algebraMap_eq fun _ ↦ rfl
  have hcomp_F : TauCeti.constantCompositum F k_t F_t = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hle : F_t ≤ (TauCeti.constantCompositum F k_t F_t).map F_t.val :=
      (TauCeti.constantCompositum_le_iff F k_t E_t).mpr fun a ↦
        ⟨algebraMap k_t F_t a, TauCeti.algebraMap_mem_constantCompositum F k_t F_t a, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hle z.2; exact (Subtype.ext hwx) ▸ hw
  have hcomp_K : TauCeti.constantCompositum K₀ k_t K_t = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hle : K_t ≤ (TauCeti.constantCompositum K₀ k_t K_t).map K_t.val :=
      (TauCeti.constantCompositum_le_iff K₀ k_t E_t).mpr fun a ↦
        ⟨algebraMap k_t K_t a, TauCeti.algebraMap_mem_constantCompositum K₀ k_t K_t a, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hle z.2; exact (Subtype.ext hwx) ▸ hw
  have hQt_E : (TauCeti.genus k_E E + 1) ^ 2 < Q_t := by
    have := le_max_left ((g_E + 1) ^ 2) ((g_F + 1) ^ 2); dsimp only [thresh, g_E, g_F] at *; omega
  have hQt_F : (TauCeti.genus k F + 1) ^ 2 < Q_t := by
    have := le_max_right ((g_E + 1) ^ 2) ((g_F + 1) ^ 2); dsimp only [thresh, g_E, g_F] at *; omega
  obtain ⟨hupper, hlower_Z⟩ := two_sided_bounds_of_subfields x_K₀ hx_K₀_trans hK₀_gen hK₀_ff hF hex
    hE_kE hex_E Q_E S_ram hS_ram hcard_kt hrank_k_kt ⟨2 * s * t, by rw [hk_t_rank]; ring⟩
    hQt_E hQt_F hcomp_E hcomp_F hcomp_K hE_t_ff hex_E_t
  have hupper_Z :
      (rationalPlaceCountOver hF (M * t) : ℤ) - ((Q_t ^ 2 + 1 : ℕ) : ℤ) ≤
        ((2 * g_F + 2 : ℕ) : ℤ) * (Q_t : ℤ) := by
    have hQt0 : (0 : ℤ) ≤ (Q_t : ℤ) := Nat.cast_nonneg _
    zify at hupper
    push_cast; linarith
  have hQt_real : (Q_t : ℝ) = (Real.sqrt (Nat.card k) ^ M) ^ t := by
    have hsq : Real.sqrt (Nat.card k) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    calc (Q_t : ℝ) = (q : ℝ) ^ (c * d_E * s * t) := by dsimp only [Q_t]; push_cast; rfl
      _ = (Real.sqrt (Nat.card k) ^ 2) ^ (c * d_E * s * t) := by rw [hsq]
      _ = Real.sqrt (Nat.card k) ^ (2 * (c * d_E * s * t)) := by rw [← pow_mul]
      _ = Real.sqrt (Nat.card k) ^ (M * t) := by rw [hM_even]; congr 1; ring
      _ = (Real.sqrt (Nat.card k) ^ M) ^ t := pow_mul _ _ _
  -- Convert the two-sided integer bound to a complex norm bound.
  set diff : ℝ := ((q ^ (M * t) + 1 : ℕ) : ℝ) - (rationalPlaceCountOver hF (M * t) : ℝ)
  have hdiff_cast : ((Nat.card k : ℂ) ^ (M * t) + 1) - (rationalPlaceCountOver hF (M * t) : ℂ) =
      (diff : ℂ) := by
    dsimp only [diff, q]; push_cast; rfl
  rw [hdiff_cast, Complex.norm_real, Real.norm_eq_abs, ← hQt_real]
  rw [abs_le]
  have hQt_sq_R : ((q ^ (M * t) + 1 : ℕ) : ℝ) = ((Q_t ^ 2 + 1 : ℕ) : ℝ) := by
    rw [hQt_sq]
  have hlow_R : diff ≤ ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℝ) * (Q_t : ℝ) := by
    dsimp only [diff]; rw [hQt_sq_R]; exact_mod_cast hlower_Z
  have hup_R : -diff ≤ ((2 * g_F + 2 : ℕ) : ℝ) * (Q_t : ℝ) := by
    have h : -diff = (rationalPlaceCountOver hF (M * t) : ℝ) - ((Q_t ^ 2 + 1 : ℕ) : ℝ) := by
      dsimp only [diff]; rw [hQt_sq_R]; ring
    rw [h]; exact_mod_cast hupper_Z
  have h1 : (0 : ℝ) ≤ ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℝ) * (Q_t : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ((2 * g_F + 2 : ℕ) : ℝ) * (Q_t : ℝ) := by positivity
  have hC : C * (Q_t : ℝ) = ((D * (2 * g_E + 1 + B_ram) : ℕ) : ℝ) * (Q_t : ℝ) +
      ((2 * g_F + 2 : ℕ) : ℝ) * (Q_t : ℝ) := by dsimp only [C]; push_cast; ring
  constructor <;> linarith

private theorem exists_even_step_of_galoisClosure {k K₀ F E k_E : Type*} [Field k] [Finite k]
    [Field K₀] [Field F] [Field E] [Field k_E]
    [Algebra k K₀] [Algebra k F] [Algebra K₀ F]
    [Algebra k E] [Algebra K₀ E] [Algebra F E]
    [IsScalarTower k K₀ E] [IsScalarTower k F E] [IsScalarTower K₀ F E]
    [Algebra k k_E] [Algebra k_E E] [IsScalarTower k k_E E]
    [FiniteDimensional K₀ E] [IsGalois K₀ E] [FiniteDimensional k k_E] [Finite k_E]
    (x_K₀ : K₀) (hx_K₀_trans : Transcendental k x_K₀)
    (hK₀_gen : IntermediateField.adjoin k ({x_K₀} : Set K₀) = ⊤)
    (hK₀_ff : TauCeti.IsFunctionField k K₀) (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hE_kE : TauCeti.IsFunctionField k_E E)
    (hex_E : IsIntegrallyClosedIn k_E E) :
    ∃ (M : ℕ) (C : ℝ), 1 ≤ M ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        ‖((Nat.card k : ℂ) ^ (M * t) + 1) - (rationalPlaceCountOver hF (M * t) : ℂ)‖ ≤
          C * (Real.sqrt (Nat.card k) ^ M) ^ t := by
  classical
  let c : ℕ := Module.finrank k k_E
  have hc_pos : 1 ≤ c := Module.finrank_pos
  obtain ⟨Q_E⟩ := exists_place_of_isFunctionField hE_kE
  let d_E : ℕ := Q_E.degree
  have hd_E_pos : 1 ≤ d_E := Q_E.one_le_degree_of_isFunctionField hE_kE
  let g_E : ℕ := TauCeti.genus k_E E
  let g_F : ℕ := TauCeti.genus k F
  let D : ℕ := Module.finrank K₀ E
  obtain ⟨S_ram, hS_ram⟩ := finite_ramified_places_below hK₀_ff (E := E)
  let B_ram : ℕ := ∑ R₀ ∈ S_ram, R₀.degree
  let thresh : ℕ := max ((g_E + 1) ^ 2) ((g_F + 1) ^ 2) + 1
  let s : ℕ := thresh + 1
  have hs_pos : 0 < s := by omega
  let m₀ : ℕ := 2 * d_E * s
  have hm₀_pos : 0 < m₀ := Nat.mul_pos (Nat.mul_pos (by omega) hd_E_pos) hs_pos
  let M : ℕ := c * m₀
  have hM_pos : 1 ≤ M := Nat.mul_pos hc_pos hm₀_pos
  let C : ℝ := ((D * (2 * g_E + 1 + B_ram) + (2 * g_F + 2) : ℕ) : ℝ)
  refine ⟨M, C, hM_pos, Nat.cast_nonneg _, fun t ht ↦ ?_⟩
  have hm_pos : 1 ≤ m₀ * t := Nat.mul_pos hm₀_pos ht
  obtain ⟨E_t, k_t, hk_t_fin, _, hk_t_sep, hk_t_rank, hk_t_card,
      hcomp_E, hE_t_ff, hex_E_t⟩ :=
    exists_constantExtension_of_finrank k_E E hE_kE hex_E hm_pos
  have : FiniteDimensional k_E k_t := hk_t_fin
  have : Algebra.IsSeparable k_E k_t := hk_t_sep
  exact abs_rationalPlaceCountOver_sub_le_of_constantExtension x_K₀ hx_K₀_trans hK₀_gen hK₀_ff hF
    hex hE_kE hex_E Q_E S_ram hS_ram s t ht (by dsimp only [s, thresh, g_E, g_F]; omega)
    hk_t_rank hk_t_card hcomp_E hE_t_ff hex_E_t

/-- **Two-sided Bombieri asymptotic bound along an even arithmetic progression of constant
extensions**: for every algebraic function field $F/k$ over a finite exact constant field $k$ of
cardinality $q = |k|$, there exist an even positive integer $M \ge 2$ and a real constant
$C \ge 0$ such that for every $t \ge 1$,
$$\Bigl|\bigl((q : \mathbb{C})^{M t} + 1\bigr) - \bigl(N_{M t}(F/k) : \mathbb{C}\bigr)\Bigr|
  \le C \cdot \bigl((\sqrt{q})^M\bigr)^t.$$ -/
theorem exists_even_step_abs_rationalPlaceCountOver_sub_le {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (M : ℕ) (C : ℝ), 1 ≤ M ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        ‖((Nat.card k : ℂ) ^ (M * t) + 1) - (rationalPlaceCountOver hF (M * t) : ℂ)‖ ≤
          C * (Real.sqrt (Nat.card k) ^ M) ^ t := by
  classical
  obtain ⟨x, hx_trans, hx_sep⟩ :=
    TauCeti.IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF
  let K₀ : IntermediateField k F := k⟮x⟯
  have : FiniteDimensional K₀ F := hF.finiteDimensional_adjoin hx_trans
  have : Algebra.IsSeparable K₀ F := hx_sep
  have hK₀_ff : TauCeti.IsFunctionField k K₀ := hx_trans.isFunctionField_adjoin
  let x_K₀ : K₀ := IntermediateField.AdjoinSimple.gen k x
  have hx_K₀_trans : Transcendental k x_K₀ :=
    (transcendental_algebraMap_iff K₀.val.injective).mp hx_trans
  have hK₀_gen : IntermediateField.adjoin k ({x_K₀} : Set K₀) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F) ∈ IntermediateField.adjoin k ({x} : Set F) := y.2
    have hmap : IntermediateField.adjoin k ({x} : Set F) ≤
        (IntermediateField.adjoin k ({x_K₀} : Set K₀)).map K₀.val := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ rfl
      exact ⟨x_K₀, IntermediateField.subset_adjoin k _ rfl, rfl⟩
    obtain ⟨w, hw, hwy⟩ := hmap hy
    exact (Subtype.ext hwy) ▸ hw
  let Ω := AlgebraicClosure F
  have : IsAlgClosed Ω := inferInstanceAs (IsAlgClosed (AlgebraicClosure F))
  let : Algebra K₀ Ω :=
    { algebraMap := (algebraMap F Ω).comp K₀.val.toRingHom
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun r x ↦ Algebra.smul_def (r : F) x }
  have : IsScalarTower K₀ F Ω := ⟨fun r x y ↦ mul_smul (r : F) x y⟩
  have : IsScalarTower k K₀ Ω := ⟨fun c r y ↦ by
    change ((c • r : K₀) : F) • y = c • ((r : F) • y)
    exact smul_assoc c (r : F) y⟩
  let E : IntermediateField K₀ Ω := IntermediateField.normalClosure K₀ F Ω
  have : Module.Finite K₀ E := normalClosure.is_finiteDimensional K₀ F Ω
  have : IsGalois K₀ E := TauCeti.isGalois_normalClosure_of_isAlgClosed (F := K₀) (K := F) (E := Ω)
  let : Algebra F E :=
    inferInstanceAs (Algebra F (IntermediateField.normalClosure K₀ F Ω))
  have : IsScalarTower K₀ F E :=
    inferInstanceAs (IsScalarTower K₀ F (IntermediateField.normalClosure K₀ F Ω))
  have : IsScalarTower k F E := .of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k F Ω c).symm
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K₀ F E
  have hE_ff : TauCeti.IsFunctionField k E := hF.finite_extension
  let k_E : IntermediateField k E := _root_.algebraicClosure k E
  have : FiniteDimensional k k_E := hE_ff.finiteDimensional_algebraicClosure
  have : Finite k_E := Module.finite_of_finite k
  have hE_kE : TauCeti.IsFunctionField k_E E := hE_ff.of_isAlgebraic
  have hex_E : IsIntegrallyClosedIn k_E E :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (algebraicClosure.algebraicClosure_eq_bot k E)
  exact exists_even_step_of_galoisClosure x_K₀ hx_K₀_trans hK₀_gen hK₀_ff hF hex hE_kE hex_E

end BombieriLower

end PaperLib.FunctionField
