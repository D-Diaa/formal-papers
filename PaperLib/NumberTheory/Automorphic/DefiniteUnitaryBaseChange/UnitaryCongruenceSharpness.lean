/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DefiniteClassNumber
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceIndex

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Inert-Prime Sharpness and Congruence Double-Coset Mass Scaling

Establishes sharp lower bounds and exact evaluations for principal congruence indices of definite
unitary groups over $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ at inert primes
$p \equiv 3 \pmod 4$, together with congruence-level finiteness and Siegel–Gross mass scaling,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Every prime $p \equiv 3 \pmod 4$ is inert in $\mathbb{Q}(i)$.
* For any finite set $S$ of primes $p \equiv 3 \pmod 4$,
  $\prod_{p \in S} (p + 1) \le [K(1) : K(\prod_{p \in S} p)]$ in rank $n = 1$ ($J = I_1$),
  and $[K(1) : K(p)] = p + 1 > p$ (disproving $[K(1) : K(N)] \le C N^{n^2}$ over all $N \ge 1$).
* Explicit witnesses $[K(1) : K(3)] = 4$ and $[K(1) : K(21)] \ge 32$.
* Finiteness of $\Gamma \backslash \mathrm{U}(J)(\mathbb{A}_{E, f}) / K(N)$ and
  $\mathrm{Mass}(\Gamma, K(N)) = [K(1) : K(N)] \cdot \mathrm{Mass}(\Gamma, K(1))$.

## References
* G. Shimura, *Arithmetic of Unitary Groups*, Ann. of Math. (2) **79** (1964), 369–409.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* L. C. Grove, *Classical Groups and Geometric Algebra*, GSM **39**, AMS, 2002, Ch. 10–11.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/

public noncomputable section

open Complex Function IsDedekindDomain Matrix NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension BigOperators ComplexConjugate FiniteAdeleExtension
open scoped MatrixGroups NumberField RestrictedProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

section SharpnessAndMassCorollaries

private lemma card_unitCircle_finiteField {k : Type*} [Field k] [Fintype k] [StarRing k] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) :
    Nat.card {u : k // u * star u = 1} = q + 1 :=
  (finiteField_star_props hq hcard hstar).2.2.2

private lemma hilbert90_finiteField {k : Type*} [Field k] [Fintype k] [StarRing k] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q)
    {u : k} (hu : u * star u = 1) : ∃ z : kˣ, (z : k) = u * star (z : k) := by
  classical
  let h90 : kˣ →* kˣ :=
    ⟨⟨fun z ↦ z * (Units.mk0 (star z.1) (by rw [hstar]; exact pow_ne_zero q z.ne_zero))⁻¹,
      Units.ext (by simp)⟩, fun _ _ ↦ Units.ext <| by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, star_mul, mul_inv]; ring⟩
  have h90_ker : Fintype.card h90.ker = q - 1 := by
    have hF0 := (finiteField_star_props hq hcard hstar).1; rw [Nat.card_eq_fintype_card] at hF0
    have he : Fintype.card h90.ker = Fintype.card {x : k // star x = x ∧ x ≠ 0} :=
      Fintype.card_congr
        ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, (eq_of_mul_inv_eq_one (congrArg Units.val hz)).symm, z.ne_zero⟩,
         fun ⟨x, hx, hx0⟩ ↦ ⟨Units.mk0 x hx0, Units.ext <| by
           change x * (star x)⁻¹ = 1; rw [hx, mul_inv_cancel₀ hx0]⟩,
         fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ Subtype.ext rfl⟩
    have hsp : Fintype.card {x : k // star x = x} =
        Fintype.card {x : k // star x = x ∧ x ≠ 0} + 1 := by
      rw [Fintype.card_subtype, Fintype.card_subtype,
        ← Finset.card_erase_add_one (show (0 : k) ∈ Finset.univ.filter (fun x : k ↦ star x = x) by
          simp)]; congr 1; apply congrArg Finset.card; ext x; simp [and_comm]
    omega
  have h90_rng : Fintype.card h90.range = q + 1 := by
    have hmul : Fintype.card h90.range * Fintype.card h90.ker = q ^ 2 - 1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivRange h90).toEquiv, mul_comm]
      change Nat.card h90.ker * h90.ker.index = _
      rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [h90_ker, hq2, mul_comm (Fintype.card h90.range) (q - 1)] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
  have h90_inj : Function.Injective (fun y : h90.range ↦
      (⟨y.1.1, by
        obtain ⟨z, hz⟩ := y.2; have hv : z.1 * (star z.1)⁻¹ = y.1.1 := congrArg Units.val hz
        have hsz : star z.1 ≠ 0 := by rw [hstar]; exact pow_ne_zero q z.ne_zero
        rw [← hv, star_mul, star_inv₀, star_star]; field_simp [z.ne_zero, hsz]⟩ :
        {x : k // x * star x = 1})) := fun _ _ h ↦ Subtype.ext (Units.ext (Subtype.mk.inj h))
  obtain ⟨⟨_, ⟨z, hz⟩⟩, hy⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h90_inj, by rw [h90_rng, ← Nat.card_eq_fintype_card,
      card_unitCircle_finiteField hq hcard hstar]⟩).2 ⟨u, hu⟩
  have hz_hit : z.1 * (star z.1)⁻¹ = u := (congrArg Units.val hz).trans (congrArg Subtype.val hy)
  have hsz : star z.1 ≠ 0 := by rw [hstar]; exact pow_ne_zero q z.ne_zero
  exact ⟨z, by rw [← hz_hit, mul_assoc, inv_mul_cancel₀ hsz, mul_one]⟩

private lemma card_range_le_succ_of_unitary_one {G k : Type*} [Group G] [Field k] [Fintype k]
    [StarRing k] {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card k = q ^ 2)
    (hstar : ∀ x : k, star x = x ^ q) (φ : G →* GL (Fin 1) k)
    (hmem : ∀ g, (φ g).val 0 0 * star ((φ g).val 0 0) = 1) : Nat.card φ.range ≤ q + 1 := by
  have hinj : Function.Injective (fun x : φ.range ↦
      (⟨x.1.val 0 0, by obtain ⟨g, hg⟩ := x.2; exact hg ▸ hmem g⟩ : {u : k // u * star u = 1})) :=
    fun _ _ h ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; exact Subtype.mk.inj h
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (card_unitCircle_finiteField hq hcard hstar)

private lemma mem_finiteAdelicUnitary_one_of_mul_star {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (a a_inv : FiniteAdeleRing (𝓞 E) E)
    (hmul : a * a_inv = 1) (hstar : a * (cmFiniteAdeleStarRing E).star a = 1) :
    (⟨Matrix.of fun _ _ ↦ a, Matrix.of fun _ _ ↦ a_inv,
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply, hmul],
      Matrix.ext fun i j ↦ by
        fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm a_inv, hmul]⟩ :
      GL (Fin 1) (FiniteAdeleRing (𝓞 E) E)) ∈
        finiteAdelicUnitary E (1 : Matrix (Fin 1) (Fin 1) E) := by
  rw [mem_finiteAdelicUnitary_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
  change ∑ _k : Fin 1, a * (cmFiniteAdeleStarRing E).star a = 1
  rw [Fin.sum_univ_one]; exact hstar

private lemma inertLocalUnitLift {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {p : ℕ} (hp : p.Prime) {w : HeightOneSpectrum (𝓞 K)} (hwc : conjPrime K w = w)
    (hmult : multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1)
    (hmax : (Ideal.span {(p : w.adicCompletionIntegers K)}).IsMaximal)
    (hst : StarRing (localQuotientRing K w p))
    (hcard : Nat.card (localQuotientRing K w p) = p ^ 2)
    (hpow : ∀ x : localQuotientRing K w p, hst.star x = x ^ p)
    (hmk : ∀ x : w.adicCompletionIntegers K,
      hst.star (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (inertLocalIntAut hwc x))
    (u : localQuotientRing K w p) (hu : u * hst.star u = 1) :
    ∃ a_p : (w.adicCompletionIntegers K)ˣ,
      a_p.1 * inertLocalIntAut hwc a_p.1 = 1 ∧
      Ideal.Quotient.mk (Ideal.span {(p : w.adicCompletionIntegers K)}) a_p.1 = u := by
  let k := localQuotientRing K w p
  have _ : Finite k := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hp.pos 2).ne')
  obtain ⟨instFk⟩ := nonempty_fintype k
  obtain ⟨z, hz_hit⟩ := @hilbert90_finiteField k (Ideal.Quotient.field _) instFk hst p
    hp.two_le (by rw [← Nat.card_eq_fintype_card, hcard]) hpow u hu
  obtain ⟨z_int, hz_int⟩ := Ideal.Quotient.mk_surjective z.1
  have hspan_max : Ideal.span {(p : w.adicCompletionIntegers K)} =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) := by
    rw [span_natCast_adicCompletionIntegers_eq_pow K w hp.pos, hmult, pow_one]
  have hz_unit : IsUnit z_int := IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
    z.isUnit.ne_zero (hz_int.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hspan_max ▸ hm)))
  let uz := hz_unit.unit
  let σuz := Units.map (inertLocalIntAut hwc).toMonoidHom uz
  refine ⟨uz * σuz⁻¹, ?_, ?_⟩
  · have h1 : inertLocalIntAut hwc
        ((σuz⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K) =
        ((uz⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K) :=
      mul_left_cancel₀ (show (uz : w.adicCompletionIntegers K) ≠ 0 from uz.ne_zero) <| by
        calc (uz : _) * inertLocalIntAut hwc ((σuz⁻¹ : (w.adicCompletionIntegers K)ˣ) : _)
            = inertLocalIntAut hwc
                ((σuz : _) * ((σuz⁻¹ : (w.adicCompletionIntegers K)ˣ) : _)) := by
              rw [map_mul, show inertLocalIntAut hwc (σuz : _) = uz from
                inertLocalIntAut_involutive hwc uz.1]
          _ = (uz : _) * ((uz⁻¹ : (w.adicCompletionIntegers K)ˣ) : _) := by
              rw [Units.mul_inv, map_one, Units.mul_inv]
    rw [show inertLocalIntAut hwc ((uz * σuz⁻¹ : _) : _) = (σuz * uz⁻¹ : _) from by
      rw [Units.val_mul, map_mul, h1]; rfl, ← Units.val_mul,
      show (uz * σuz⁻¹) * (σuz * uz⁻¹) = 1 by group]; rfl
  · let q_p := Ideal.Quotient.mk (Ideal.span {(p : w.adicCompletionIntegers K)})
    refine (σuz.isUnit.map q_p).mul_right_cancel ?_
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel_right]
    change q_p z_int = u * q_p (inertLocalIntAut hwc z_int)
    rw [hz_int, ← hmk, hz_int]; exact hz_hit

/-- Every prime $p \equiv 3 \pmod 4$ is inert in $\mathbb{Q}(i) =
\mathrm{CyclotomicField}\,4\,\mathbb{Q}$: unique prime $w \mid p$, $\bar{w} = w$,
$N(w) = p^2$, $e_w(p) = 1$. -/
theorem inert_of_prime_mod_four_eq_three_gaussianRat {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∃ w ∈ primesDividing (CyclotomicField 4 ℚ) p,
      conjPrime (CyclotomicField 4 ℚ) w = w ∧ w.asIdeal.absNorm = p ^ 2 ∧
      multiplicity w.asIdeal (Ideal.span {(p : 𝓞 (CyclotomicField 4 ℚ))}) = 1 := by
  classical
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ
  obtain ⟨ζ, hζ_sq, _, hζ_conj, hζ_norm⟩ := gaussianRat_zeta_props; have hp2 : p ≠ 2 := by omega
  obtain ⟨w, hw⟩ : (primesDividing K p).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hprod := prod_absNorm_primesDividing_prime finrank_gaussianRat hp
    rw [hempty, Finset.prod_empty] at hprod; nlinarith [hp.two_le]
  have hwc : conjPrime K w = w := by
    by_contra hsplit
    obtain ⟨_, hwnorm, _⟩ := split_prime_info finrank_gaussianRat hp hw (Ne.symm hsplit)
    let R := 𝓞 K ⧸ w.asIdeal; let _ : Field R := Ideal.Quotient.field w.asIdeal
    have hcard_w : Nat.card R = p := by rw [← Ideal.absNorm_eq_natCard, hwnorm]
    have _ : Finite R := Nat.finite_of_card_ne_zero (by rw [hcard_w]; exact hp.ne_zero)
    obtain ⟨_⟩ := nonempty_fintype R
    let zbar : R := Ideal.Quotient.mk w.asIdeal ζ
    have hzsq : zbar ^ 2 = -1 := by dsimp only [zbar]; rw [← map_pow, hζ_sq, map_neg, map_one]
    have hzne : zbar ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by norm_num)] at hzsq; exact zero_ne_one (neg_eq_zero.mp hzsq.symm).symm
    let u : Rˣ := Units.mk0 zbar hzne
    have hu4 : u ^ 4 = 1 := Units.ext <| by
      change zbar ^ 4 = 1; calc zbar ^ 4 = (zbar ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hzsq]; ring
    have hu2 : u ^ 2 ≠ 1 := fun h1 ↦ by
      have h2z : (2 : R) = 0 := by
        have h2 : (-1 : R) = 1 := hzsq.symm.trans (congrArg Units.val h1); linear_combination -h2
      exact not_mem_asIdeal_of_coprime K w ((mem_primesDividing_iff K hp.pos w).mp hw)
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, Nat.cast_ofNat]; exact h2z))
    have hord : orderOf u = 4 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hu4; have hpos := orderOf_pos u
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hne1 : orderOf u ≠ 1 := fun h ↦ hu2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf u ≠ 2 := fun h ↦ hu2 (by rw [← h, pow_orderOf_eq_one])
      have hne3 : orderOf u ≠ 3 := fun h ↦ by rw [h] at hdvd; norm_num at hdvd
      omega
    have hdiv : 4 ∣ p - 1 := by
      rw [← hord, show p - 1 = Fintype.card Rˣ by
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_w]]; exact orderOf_dvd_card
    omega
  obtain ⟨_, hwnorm, hmult1, _⟩ := inert_residue_field_data finrank_gaussianRat hζ_conj hp hp2
    (by rw [hζ_norm]; exact hp.not_dvd_one) hw hwc
  exact ⟨w, hw, hwc, hwnorm, hmult1⟩

/-- **Inert-Prime Product Sharpness Lower Bound**: for $n = 1$, $K = \mathbb{Q}(i)$, $J = I_1$,
and any finite set $S$ of primes $p \equiv 3 \pmod 4$,
$\prod_{p \in S} (p + 1) \le [K(1) : K(\prod_{p \in S} p)]$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prod_ge (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∏ p ∈ S, (p + 1) ≤
      (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
          (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) (∏ p ∈ S, p)).relIndex
        (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
          (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))) := by
  classical
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ; let J : Matrix (Fin 1) (Fin 1) K := 1; let N := ∏ p ∈ S, p
  obtain ⟨ζ, _, _, hζ_conj, hζ_norm⟩ := gaussianRat_zeta_props
  let wOf (p : S) :=
    (inert_of_prime_mod_four_eq_three_gaussianRat (hS p.1 p.2).1 (hS p.1 p.2).2).choose
  have hw_spec : ∀ p : S, wOf p ∈ primesDividing K p.1 ∧ conjPrime K (wOf p) = wOf p ∧
      (wOf p).asIdeal.absNorm = p.1 ^ 2 ∧
      multiplicity (wOf p).asIdeal (Ideal.span {(p.1 : 𝓞 K)}) = 1 := fun p ↦
    (inert_of_prime_mod_four_eq_three_gaussianRat (hS p.1 p.2).1 (hS p.1 p.2).2).choose_spec
  have hw_inj : Function.Injective wOf := fun p q heq ↦ Subtype.ext <| by
    by_contra hne
    exact not_mem_asIdeal_of_coprime K (wOf p)
      ((mem_primesDividing_iff K (hS p.1 p.2).1.pos _).mp (hw_spec p).1)
      ((Nat.coprime_primes (hS p.1 p.2).1 (hS q.1 q.2).1).mpr hne)
      (heq ▸ (mem_primesDividing_iff K (hS q.1 q.2).1.pos _).mp (hw_spec q).1)
  have hres : ∀ p : S, (Ideal.span {(p.1 : (wOf p).adicCompletionIntegers K)}).IsMaximal ∧
      ∃ (hst : StarRing (localQuotientRing K (wOf p) p.1)),
        Nat.card (localQuotientRing K (wOf p) p.1) = p.1 ^ 2 ∧ (∀ x, hst.star x = x ^ p.1) ∧
        (∀ x, hst.star (Ideal.Quotient.mk _ x) =
          Ideal.Quotient.mk _ (inertLocalIntAut (hw_spec p).2.1 x)) := fun p ↦
    (inert_residue_field_data finrank_gaussianRat hζ_conj (hS p.1 p.2).1
      (by have := (hS p.1 p.2).2; omega) (by rw [hζ_norm]; exact (hS p.1 p.2).1.not_dvd_one)
      (hw_spec p).1 (hw_spec p).2.1).2.2.2
  let U1 (p : S) := {u : localQuotientRing K (wOf p) p.1 // u * (hres p).2.choose.star u = 1}
  have hU1_card : ∀ p : S, Nat.card (U1 p) = p.1 + 1 := fun p ↦ by
    have _ := (hres p).1
    have _ : Finite (localQuotientRing K (wOf p) p.1) := Nat.finite_of_card_ne_zero
      (by rw [(hres p).2.choose_spec.1]; exact (pow_pos (hS p.1 p.2).1.pos 2).ne')
    obtain ⟨instFp⟩ := nonempty_fintype (localQuotientRing K (wOf p) p.1)
    exact @card_unitCircle_finiteField (localQuotientRing K (wOf p) p.1)
      (Ideal.Quotient.field _) instFp (hres p).2.choose p.1 (hS p.1 p.2).1.two_le
      (by rw [← Nat.card_eq_fintype_card, (hres p).2.choose_spec.1]) (hres p).2.choose_spec.2.1
  let red1 : unitaryLevelOneSubgroup K J → ∀ p : S, U1 p := fun g p ↦
    ⟨Ideal.Quotient.mk _ ((localIntGL K J (wOf p) g).val 0 0), by
      rw [(hres p).2.choose_spec.2.2, ← map_mul]
      have h1 : (localIntGL K J (wOf p) g).val 0 0 *
          inertLocalIntAut (hw_spec p).2.1 ((localIntGL K J (wOf p) g).val 0 0) = 1 :=
        Subtype.ext <| by
          have hgU := congrArg (evalFiniteAdele K (wOf p))
            (congrFun (congrFun ((mem_finiteAdelicUnitary_iff K J g.1.1).mp g.1.2) 0) 0)
          simpa [J, Matrix.mul_apply, Matrix.conjTranspose_apply, localIntGL_val_apply,
            inertLocalIntAut_coe (hw_spec p).2.1,
            ← cmFiniteAdeleStarRing_apply_inert (hw_spec p).2.1] using hgU
      rw [h1, map_one]⟩
  have hwell : ∀ g₁ g₂ : unitaryLevelOneSubgroup K J,
      QuotientGroup.leftRel ((unitaryPrincipalCongruence K J N).subgroupOf
        (unitaryLevelOneSubgroup K J)) g₁ g₂ → red1 g₁ = red1 g₂ := fun g₁ g₂ hrel ↦ by
    funext p; apply Subtype.ext
    have hmem_p := unitaryPrincipalCongruence_anti K J (Finset.dvd_prod_of_mem _ p.2)
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel))
    have hker : g₁⁻¹ * g₂ ∈ (localReductionAt K J p.1 (wOf p)).ker :=
      (mem_ker_localReductionAt_iff K J p.1 (wOf p) _).mpr
        fun i j ↦ ((mem_unitaryPrincipalCongruence_iff K J p.1 _).mp hmem_p).2 i j (wOf p)
    have heq : localReductionAt K J p.1 (wOf p) g₁ = localReductionAt K J p.1 (wOf p) g₂ := by
      rw [MonoidHom.mem_ker, map_mul, map_inv] at hker; exact inv_mul_eq_one.mp hker
    have hval : (localReductionAt K J p.1 (wOf p) g₁).val =
        (localReductionAt K J p.1 (wOf p) g₂).val := congrArg Units.val heq
    have h00 := congrFun (congrFun hval 0) 0
    rw [localReductionAt_val, localReductionAt_val] at h00
    simpa only [Matrix.map_apply, red1] using h00
  let Φ := Quotient.lift red1 hwell
  have hsurj : Function.Surjective Φ := fun target ↦ by
    have hloc_lift : ∀ p : S, ∃ a_p : ((wOf p).adicCompletionIntegers K)ˣ,
        a_p.1 * inertLocalIntAut (hw_spec p).2.1 a_p.1 = 1 ∧
        Ideal.Quotient.mk (Ideal.span {(p.1 : (wOf p).adicCompletionIntegers K)}) a_p.1 =
          (target p).1 := fun p ↦
      inertLocalUnitLift (hS p.1 p.2).1 (hw_spec p).2.1 (hw_spec p).2.2.2 (hres p).1
        (hres p).2.choose (hres p).2.choose_spec.1 (hres p).2.choose_spec.2.1
        (hres p).2.choose_spec.2.2 (target p).1 (target p).2
    let a_comp (p : S) := (hloc_lift p).choose
    let a_adele : FiniteAdeleRing (𝓞 K) K :=
      ∏ p : S, (RestrictedProduct.mulSingle (fun u : HeightOneSpectrum (𝓞 K) ↦
        u.adicCompletionIntegers K) (wOf p) (a_comp p).1.1 : FiniteAdeleRing (𝓞 K) K)
    let a_inv : FiniteAdeleRing (𝓞 K) K :=
      ∏ p : S, (RestrictedProduct.mulSingle (fun u : HeightOneSpectrum (𝓞 K) ↦
        u.adicCompletionIntegers K) (wOf p) ((a_comp p)⁻¹).1.1 : FiniteAdeleRing (𝓞 K) K)
    have hprod_eval : ∀ (f : S → FiniteAdeleRing (𝓞 K) K) (u : HeightOneSpectrum (𝓞 K)),
        (∏ p : S, f p) u = ∏ p : S, f p u := fun f u ↦ by
      rw [← evalFiniteAdele_apply K u, map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ evalFiniteAdele_apply K u _
    have ha_eval : ∀ u, a_adele u = ∏ p : S, Pi.mulSingle (wOf p) (a_comp p).1.1 u :=
      hprod_eval _
    have hainv_eval : ∀ u, a_inv u = ∏ p : S, Pi.mulSingle (wOf p) ((a_comp p)⁻¹).1.1 u :=
      hprod_eval _
    have ha_at : ∀ p : S, a_adele (wOf p) = (a_comp p).1.1 := fun p ↦ by
      rw [ha_eval, Finset.prod_eq_single p]
      · exact Pi.mulSingle_eq_same _ _
      · intro q _ hqp; exact Pi.mulSingle_eq_of_ne (fun h ↦ hqp (hw_inj h.symm)) _
      · intro h; exact absurd (Finset.mem_univ p) h
    have ha_mul_inv : a_adele * a_inv = 1 := by
      apply RestrictedProduct.ext; intro u; change a_adele u * a_inv u = 1
      rw [ha_eval, hainv_eval, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun p _ ↦ by
        by_cases hu : u = wOf p
        · subst hu; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
          exact congrArg Subtype.val (Units.mul_inv (a_comp p))
        · rw [Pi.mulSingle_eq_of_ne hu, Pi.mulSingle_eq_of_ne hu, one_mul]
    have ha_star : a_adele * (cmFiniteAdeleStarRing K).star a_adele = 1 := by
      apply RestrictedProduct.ext; intro u
      change a_adele u * ((cmFiniteAdeleStarRing K).star a_adele) u = 1
      by_cases hu : ∃ p : S, u = wOf p
      · obtain ⟨p, rfl⟩ := hu
        rw [cmFiniteAdeleStarRing_apply_inert (hw_spec p).2.1, ha_at p]
        simpa [a_comp, inertLocalIntAut_coe (hw_spec p).2.1] using
          congrArg Subtype.val (hloc_lift p).choose_spec.1
      · push Not at hu
        have hau : a_adele u = 1 := by
          rw [ha_eval]; exact Finset.prod_eq_one fun p _ ↦ Pi.mulSingle_eq_of_ne (hu p) _
        have hauc : a_adele (conjPrime K u) = 1 := by
          rw [ha_eval]
          refine Finset.prod_eq_one fun p _ ↦ Pi.mulSingle_eq_of_ne (fun h ↦ hu p ?_) _
          have := congrArg (conjPrime K) h; rwa [conjPrime_conjPrime, (hw_spec p).2.1] at this
        rw [hau, one_mul, cmFiniteAdeleStarRing_apply, hauc, map_one]
    let g_gl : GL (Fin 1) (FiniteAdeleRing (𝓞 K) K) :=
      ⟨Matrix.of fun _ _ ↦ a_adele, Matrix.of fun _ _ ↦ a_inv,
       Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply, ha_mul_inv],
       Matrix.ext fun i j ↦ by
         fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm a_inv, ha_mul_inv]⟩
    have hg_U : g_gl ∈ finiteAdelicUnitary K J :=
      mem_finiteAdelicUnitary_one_of_mul_star a_adele a_inv ha_mul_inv ha_star
    have hg_K1 : (⟨g_gl, hg_U⟩ : finiteAdelicUnitary K J) ∈ unitaryLevelOneSubgroup K J :=
      (mem_unitaryLevelOneSubgroup_iff K J _).mpr
        ⟨fun _ _ u ↦ by
            rw [show g_gl.val _ _ u = a_adele u from rfl, ha_eval]
            refine prod_mem fun p _ ↦ ?_
            by_cases h : u = wOf p
            · subst h; rw [Pi.mulSingle_eq_same]; exact (a_comp p).1.2
            · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _,
         fun _ _ u ↦ by
            rw [show (g_gl⁻¹).val _ _ u = a_inv u from rfl, hainv_eval]
            refine prod_mem fun p _ ↦ ?_
            by_cases h : u = wOf p
            · subst h; rw [Pi.mulSingle_eq_same]; exact ((a_comp p)⁻¹).1.2
            · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _⟩
    refine ⟨QuotientGroup.mk ⟨⟨g_gl, hg_U⟩, hg_K1⟩, funext fun p ↦ Subtype.ext ?_⟩
    change Ideal.Quotient.mk _ ((localIntGL K J (wOf p) ⟨⟨g_gl, hg_U⟩, hg_K1⟩).val 0 0) =
      (target p).1
    rw [show (localIntGL K J (wOf p) ⟨⟨g_gl, hg_U⟩, hg_K1⟩).val 0 0 = (a_comp p).1 from
      Subtype.ext ((localIntGL_val_apply K J (wOf p) ⟨⟨g_gl, hg_U⟩, hg_K1⟩ 0 0).trans (ha_at p))]
    exact (hloc_lift p).choose_spec.2
  have _ : Finite (unitaryLevelOneSubgroup K J ⧸
      (unitaryPrincipalCongruence K J N).subgroupOf (unitaryLevelOneSubgroup K J)) :=
    Subgroup.index_ne_zero_iff_finite.mp
      (relIndex_unitaryPrincipalCongruence_le_universal K J
        (Finset.prod_pos fun p hp ↦ (hS p hp).1.pos)).2
  have hcard_target : Nat.card (∀ p : S, U1 p) = ∏ p ∈ S, (p + 1) := by
    have _ : ∀ p : S, Finite (U1 p) := fun p ↦
      Nat.finite_of_card_ne_zero (by rw [hU1_card p]; omega)
    rw [Nat.card_pi, (Finset.prod_coe_sort S (fun p ↦ p + 1)).symm]
    exact Finset.prod_congr rfl fun p _ ↦ hU1_card p
  exact hcard_target ▸ Nat.card_le_card_of_surjective Φ hsurj

/-- **Exact Inert-Prime Index in Rank $1$**: for $n = 1$, $K = \mathbb{Q}(i)$, $J = I_1$, and
every prime $p \equiv 3 \pmod 4$, $[K(1) : K(p)] = p + 1 > p$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prime {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) p).relIndex
      (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))) = p + 1 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ; let J : Matrix (Fin 1) (Fin 1) K := 1
  have hge : p + 1 ≤ (unitaryPrincipalCongruence K J p).relIndex (unitaryLevelOneSubgroup K J) := by
    simpa using relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prod_ge {p}
      (fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ ⟨hp, hp4⟩)
  obtain ⟨ζ, _, _, hζ_conj, hζ_norm⟩ := gaussianRat_zeta_props
  obtain ⟨w, hw, hwc, _, _⟩ := inert_of_prime_mod_four_eq_three_gaussianRat hp hp4
  obtain ⟨huniq, _, _, hmax, hst, hcard_loc, hσ_pow, hσ_mk⟩ :=
    inert_residue_field_data finrank_gaussianRat hζ_conj hp (by omega)
      (by rw [hζ_norm]; exact hp.not_dvd_one) hw hwc
  have _ : Finite (localQuotientRing K w p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_loc]; exact (pow_pos hp.pos 2).ne')
  obtain ⟨instF⟩ := nonempty_fintype (localQuotientRing K w p)
  have hle : (unitaryPrincipalCongruence K J p).relIndex (unitaryLevelOneSubgroup K J) ≤ p + 1 := by
    have hrel : (unitaryPrincipalCongruence K J p).relIndex (unitaryLevelOneSubgroup K J) =
        Nat.card (localReductionAt K J p w).range := by
      rw [Subgroup.relIndex, ← ker_localReductionAt_eq_of_unique_prime K J hp.pos hw
        (fun u hu ↦ (huniq u).mp hu)]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    exact hrel ▸ @card_range_le_succ_of_unitary_one _ (localQuotientRing K w p) _
      (Ideal.Quotient.field _) instF hst p hp.two_le
      (by rw [← Nat.card_eq_fintype_card, hcard_loc]) hσ_pow (localReductionAt K J p w) fun g ↦ by
        rw [localReductionAt_val, Matrix.map_apply]
        change Ideal.Quotient.mk _ _ * hst.star (Ideal.Quotient.mk _ _) = 1
        rw [hσ_mk, ← map_mul]
        have hgU := congrArg (evalFiniteAdele K w)
          (congrFun (congrFun ((mem_finiteAdelicUnitary_iff K J g.1.1).mp g.1.2) 0) 0)
        have h1 : (localIntGL K J w g).val 0 0 *
            inertLocalIntAut hwc ((localIntGL K J w g).val 0 0) = 1 := Subtype.ext <| by
          simpa [J, Matrix.mul_apply, Matrix.conjTranspose_apply, localIntGL_val_apply,
            inertLocalIntAut_coe hwc, ← cmFiniteAdeleStarRing_apply_inert hwc] using hgU
        rw [h1, map_one]
  exact le_antisymm hle hge

/-- **Explicit Sharpness Witness at $p = 3$**: for $n = 1$, $K = \mathbb{Q}(i)$, $J = I_1$,
$[K(1) : K(3)] = 4 > 3$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_three :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) 3).relIndex
      (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))) = 4 :=
  relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prime (by norm_num) (by norm_num)

/-- **Explicit Product Sharpness Witness at $N = 21 = 3 \cdot 7$**: for $n = 1$,
$K = \mathbb{Q}(i)$, $J = I_1$, $[K(1) : K(21)] \ge 32 > 21$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_twentyOne :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    32 ≤ (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) 21).relIndex
      (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  have h := relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prod_ge ({3, 7} : Finset ℕ)
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | h7
      · exact ⟨by norm_num, by norm_num⟩
      · rw [Finset.mem_singleton.mp h7]; exact ⟨by norm_num, by norm_num⟩)
  simpa [Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 7)] using h

/-- **Finite Double-Coset Quotient at Congruence Levels**: whenever $\Gamma \backslash
\mathrm{U}(J)(\mathbb{A}_{E, f}) / K(1)$ is finite, $\Gamma \backslash
\mathrm{U}(J)(\mathbb{A}_{E, f}) / K(N)$ is finite for every $0 < N$. -/
theorem finite_doubleCosetQuotient_unitaryPrincipalCongruence {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (Γ : Subgroup (finiteAdelicUnitary E J)) {N : ℕ} (hN : 0 < N)
    (hfin : Finite (DoubleCosetQuotient Γ (unitaryLevelOneSubgroup E J))) :
    Finite (DoubleCosetQuotient Γ (unitaryPrincipalCongruence E J N)) :=
  finite_doubleCosetQuotient_of_relIndex_ne_zero Γ (unitaryPrincipalCongruence_le_levelOne E J N)
    (relIndex_unitaryPrincipalCongruence_le_universal E J hN).2 hfin

/-- **Siegel–Gross Mass Scaling at Congruence Levels**: for every $0 < N$,
$\mathrm{Mass}(\Gamma, K(N)) = [K(1) : K(N)] \cdot \mathrm{Mass}(\Gamma, K(1))$. -/
theorem doubleCosetMass_unitaryPrincipalCongruence {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (Γ : Subgroup (finiteAdelicUnitary E J)) {N : ℕ} (hN : 0 < N)
    [Fintype (DoubleCosetQuotient Γ (unitaryLevelOneSubgroup E J))]
    [Fintype (DoubleCosetQuotient Γ (unitaryPrincipalCongruence E J N))]
    (hstab : ∀ g : finiteAdelicUnitary E J,
      Finite (doubleCosetStabilizer Γ (unitaryLevelOneSubgroup E J) g)) :
    doubleCosetMass Γ (unitaryPrincipalCongruence E J N) =
      ((unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) : ℝ) *
        doubleCosetMass Γ (unitaryLevelOneSubgroup E J) :=
  doubleCosetMass_level_index Γ (unitaryPrincipalCongruence_le_levelOne E J N)
    (relIndex_unitaryPrincipalCongruence_le_universal E J hN).2 hstab

end SharpnessAndMassCorollaries

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
