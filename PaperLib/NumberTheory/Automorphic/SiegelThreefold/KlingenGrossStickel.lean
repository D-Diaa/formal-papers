/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossBase

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stickelberger Prime-Ideal Factorization of Gauss Sums in Cyclotomic Fields

Textbook proof of Stickelberger's prime-ideal factorization theorem for Gauss sums in cyclotomic
rings of integers $\mathcal{O}_E$, deduced unconditionally from the Gross--Koblitz formula in
`KlingenGrossBase` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral Gauss-Sum Powers via Jacobi Sums**: $\gamma_m(\chi) = \chi(-1) p
   \prod_{j = 1}^{m - 2} J(\chi, \chi^j) \in \mathcal{O}_E$ (`gkGaussPow`, `gkGaussPow_two`,
   `gkGaussPow_map_eq_gaussSum_pow`).
2. **Stickelberger Prime-Ideal Factorization**: for an odd prime $p$, $m \ge 2$ dividing $p - 1$,
   and the $m$-th cyclotomic field $E / \mathbb{Q}$,
   $\mathrm{Ideal.span}\{\gamma_m(\chi)\} = \prod_{t \in (\mathbb{Z}/m\mathbb{Z})^\times}
   \mathfrak{p}_t^{t.\mathrm{val}}$ (`gkStickelberger_prime_ideal_factorization`).

## References

* L. Stickelberger, *Ueber eine Verallgemeinerung der Kreistheilung*, Math. Ann. **37** (1890),
  321--367.
* B. H. Gross and N. Koblitz, *Gauss sums and the $p$-adic $\Gamma$-function*, Ann. of Math.
  **109** (1979), 569--581.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 6 and Chapter 14.
* S. Lang, *Cyclotomic Fields I and II*, 2nd ed., GTM **121**, Springer, 1990, Chapter 1.
-/

public section

noncomputable section

open Finset NumberField
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Character Order and Norm Helpers -/

section Helpers

private lemma kgk_norm_padicInt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ = ‖x‖ := by
  rw [norm_algebraMap', PadicInt.norm_coe]

private lemma kgk_norm_pi {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {π : K} (hπ : π ^ (p - 1) = -(p : K)) :
    ‖π‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow :
      ‖π‖ ^ (p - 1) = ((p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
    rw [← norm_pow, hπ, norm_neg, show (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) by simp,
      norm_algebraMap', Padic.norm_p, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp1.ne'), Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg π) (Real.rpow_nonneg (by positivity) _) hp1.ne').mp hpow


private lemma kgk_teich_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) : klTeichmuller p (a.val : ℤ_[p]) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 := ((klTeichmuller_props hp2).1 (a.val : ℤ_[p])).1
  have hnz : klTeichmuller p (a.val : ℤ_[p]) ≠ 0 := by
    rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1, PadicInt.norm_natCast_lt_one_iff]
    intro hd
    exact ha (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val p).mpr hd])
  exact mul_left_cancel₀ hnz (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])

private lemma kgk_teich_toZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    PadicInt.toZMod (klTeichmuller p (a.val : ℤ_[p])) = a := by
  have hp : p.Prime := Fact.out
  have hmem : klTeichmuller p (a.val : ℤ_[p]) - (a.val : ℤ_[p]) ∈
      RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd]
    exact ((klTeichmuller_props hp2).1 _).2.trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem
  exact hmem

private lemma kgk_teich_orderOf {p m t : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hmdvd : m ∣ p - 1) (ht : Nat.Coprime t m) :
    orderOf ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^ (t * ((p - 1) / m))) = m := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set b := t * ((p - 1) / m)
  have hω_pow :
      ∀ a : (ZMod p)ˣ, (gkTeichChar p hp2 ℂ_[p] (a : ZMod p)) ^ (p - 1) = 1 := fun a ↦ by
    rw [gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow,
      kgk_teich_pow_pred hp2 a.ne_zero, PadicInt.coe_one, map_one]
  have hinv_eq : ∀ a : (ZMod p)ˣ,
      ((gkTeichChar p hp2 ℂ_[p])⁻¹ (a : ZMod p)) =
        (gkTeichChar p hp2 ℂ_[p] (a : ZMod p))⁻¹ :=
    fun a ↦ eq_inv_of_mul_eq_one_left (by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit])
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun q hq hqm ↦ ?_
  · ext a
    rw [MulChar.pow_apply_coe, MulChar.pow_apply_coe, ← pow_mul, hinv_eq a, inv_pow,
      MulChar.one_apply a.isUnit, inv_eq_one,
      show b * m = (p - 1) * t by
        dsimp only [b]; rw [mul_assoc, Nat.div_mul_cancel hmdvd, mul_comm],
      pow_mul, hω_pow a, one_pow]
  · intro htriv
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have h1g := congrArg (fun η : MulChar (ZMod p) ℂ_[p] ↦ η (g : ZMod p)) htriv
    rw [MulChar.pow_apply_coe, MulChar.pow_apply_coe, ← pow_mul, hinv_eq g, inv_pow,
      MulChar.one_apply g.isUnit, inv_eq_one, gkTeichChar_apply] at h1g
    have hz1 : klTeichmuller p ((g : ZMod p).val : ℤ_[p]) ^ (b * (m / q)) = 1 := by
      apply Subtype.val_injective; apply (algebraMap ℚ_[p] ℂ_[p]).injective
      simpa [map_pow, PadicInt.coe_pow] using h1g
    have hg_pow : g ^ (b * (m / q)) = 1 := Units.ext (by
      have := congrArg PadicInt.toZMod hz1
      rw [map_pow, map_one, kgk_teich_toZMod hp2] at this; simpa using this)
    have hdvd := orderOf_dvd_of_pow_eq_one hg_pow; rw [hord_g] at hdvd
    set F : ℕ := (p - 1) / m * (m / q)
    have hbm : (p - 1) ∣ t * F := by simpa [b, F, mul_assoc] using hdvd
    obtain ⟨k, hk⟩ := hbm
    have hq_mul : q * F = p - 1 := by
      dsimp only [F]; rw [mul_left_comm, Nat.mul_div_cancel' hqm, Nat.div_mul_cancel hmdvd]
    have hpos_f : 0 < F :=
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hp1 hmdvd) (by omega))
        (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq.pos)
    have htk : t = q * k := Nat.eq_of_mul_eq_mul_right hpos_f (by
      rw [hk, ← hq_mul]; ring)
    exact hq.not_dvd_one (ht.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, htk⟩ hqm)


private lemma kgk_prime_dvd_finset_prod {R ι : Type*} [CommMonoidWithZero R] {q : R} (hq : Prime q)
    {s : Finset ι} {f : ι → R} (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hq.not_dvd_one
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_or_dvd h with h1 | h2
    · exact ⟨a, mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hid⟩

private lemma kgk_ideal_pow_le {R : Type*} [CommSemiring R] {I J : Ideal R} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact Ideal.mul_mono (kgk_ideal_pow_le h n) h

private lemma kgk_multiset_prod_count {M : Type*} [CommMonoid M] [DecidableEq M] (s : Multiset M) :
    s.prod = ∏ x ∈ s.toFinset, x ^ s.count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
        ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (mem_erase.mp hx).1]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha hx)]

end Helpers

/-! ### 1. Stickelberger Prime-Ideal Factorization in Cyclotomic Rings of Integers -/

section StickelbergerFactorization

/-- The $m$-th power of the Gauss sum realized directly inside the ring of integers
$\mathcal{O}_E$ via Jacobi sums:
$$\gamma_m(\chi) = \chi(-1) \cdot p \cdot \prod_{j = 1}^{m - 2} J(\chi, \chi^j) \in \mathcal{O}_E.$$
For any ring homomorphism $f : \mathcal{O}_E \to K$ into a field $K$ and primitive additive
character $\psi : \mathbb{Z}/p\mathbb{Z} \to K^\times$,
$f(\gamma_m(\chi)) = \mathrm{gaussSum}(\chi \circ f, \psi)^m$. -/
def gkGaussPow {R : Type*} [CommRing R] (p m : ℕ) [NeZero p] (χ : MulChar (ZMod p) R) : R :=
  χ (-1) * (p : R) * ∏ j ∈ Ico 1 (m - 1), jacobiSum χ (χ ^ j)

/-- For quadratic characters ($m = 2$), $\gamma_2(\chi) = \chi(-1) \cdot p$. -/
@[simp] theorem gkGaussPow_two {R : Type*} [CommRing R] (p : ℕ) [NeZero p]
    (χ : MulChar (ZMod p) R) :
    gkGaussPow p 2 χ = χ (-1) * (p : R) := by
  unfold gkGaussPow; simp

/-- Under any ring homomorphism $f : R \to K$ into a field $K$ and any primitive additive character
$\psi$, `f (gkGaussPow p m χ) = gaussSum (χ.ringHomComp f) ψ ^ m` whenever `χ.ringHomComp f` has
exact order $m \ge 2$. -/
theorem gkGaussPow_map_eq_gaussSum_pow {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (χ : MulChar (ZMod p) R)
    (hord : orderOf (χ.ringHomComp f) = m) {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) :
    f (gkGaussPow p m χ) = gaussSum (χ.ringHomComp f) ψ ^ m := by
  set η : MulChar (ZMod p) K := χ.ringHomComp f
  have hη_ne1 : η ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
      gaussSum (η ^ k) ψ * ∏ j ∈ Ico 1 k, jacobiSum η (η ^ j) = gaussSum η ψ ^ k := by
    intro k hk1 hkm
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    induction r with
    | zero => simp
    | succ u ih =>
      have hne : η * η ^ (u + 1) ≠ 1 := by
        rw [← pow_succ']; intro h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      rw [show Ico 1 (u + 2) = insert (u + 1) (Ico 1 (u + 1)) by
          ext t; simp only [mem_Ico, mem_insert]; omega,
        Finset.prod_insert (by simp), ← mul_assoc,
        show η ^ (u + 2) = η * η ^ (u + 1) by rw [pow_succ'],
        jacobiSum_mul_nontrivial hne ψ, mul_assoc, ih (by omega) (by omega), ← pow_succ']
  have hprod_map : f (gkGaussPow p m χ) =
      (η (-1) * (Fintype.card (ZMod p) : K)) * ∏ j ∈ Ico 1 (m - 1), jacobiSum η (η ^ j) := by
    unfold gkGaussPow; simp only [map_mul, map_natCast, map_prod, ZMod.card]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← jacobiSum_ringHomComp]; congr 1
    ext x
    rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe, MulChar.pow_apply_coe, map_pow,
      MulChar.ringHomComp_apply]
  have hg_pair :
      gaussSum η ψ * gaussSum (η ^ (m - 1)) ψ = η (-1) * (Fintype.card (ZMod p) : K) :=
    by simpa [hord] using gaussSum_mul_gaussSum_pow_orderOf_sub_one hη_ne1 hψ
  rw [hprod_map, ← hg_pair, mul_assoc, hrec (m - 1) (by omega) le_rfl, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ m)]

/-- **Stickelberger Prime-Ideal Factorization in Cyclotomic Rings of Integers**:
for an odd prime $p$, $m \ge 2$ dividing $p - 1$, a cyclotomic number field $E / \mathbb{Q}$ of
order $m$, a character $\chi : (\mathbb{Z}/p\mathbb{Z}) \to \mathcal{O}_E$ and embedding
$\iota_1 : \mathcal{O}_E \to \mathbb{Z}_p$ satisfying
$\iota_1(\chi(a)) = \omega_p(a)^{-(p - 1)/m}$ on $(\mathbb{Z}/p\mathbb{Z})^\times$, let
$\iota_t = \iota_1 \circ \sigma_t$ and $\mathfrak{p}_t = \ker(\mathrm{toZMod} \circ \iota_t)$
for $t \in (\mathbb{Z}/m\mathbb{Z})^\times$. Then:
1. each $\mathfrak{p}_t$ is a maximal ideal of norm $p$, pairwise distinct, with
   $\prod_t \mathfrak{p}_t = (p)$;
2. $\|\iota_t(\gamma_m(\chi))\|_p = p^{-t.\mathrm{val}}$ for every $t$;
3. $\mathrm{Ideal.span}\{\gamma_m(\chi)\} = \prod_{t \in (\mathbb{Z}/m\mathbb{Z})^\times}
   \mathfrak{p}_t^{t.\mathrm{val}}$ in $\mathcal{O}_E$. -/
theorem gkStickelberger_prime_ideal_factorization {p m : ℕ} [Fact p.Prime] [NeZero m]
    (hp2 : p ≠ 2) (hm : 2 ≤ m) (hmdvd : m ∣ p - 1) (E : Type*) [Field E] [NumberField E]
    [IsCyclotomicExtension {m} ℚ E]
    (χ : MulChar (ZMod p) (𝓞 E)) (ι₁ : 𝓞 E →+* ℤ_[p])
    (hχ_emb : ∀ a : (ZMod p)ˣ,
      ι₁ (χ (a : ZMod p)) *
        (klTeichmuller p ((a : ZMod p).val : ℤ_[p])) ^ ((p - 1) / m) = 1) :
    let hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by omega)
    let ι : (ZMod m)ˣ → (𝓞 E →+* ℤ_[p]) := fun t ↦
      ι₁.comp (NumberField.RingOfIntegers.mapRingHom
        ((IsCyclotomicExtension.autEquivPow E hirr).symm t : E →+* E))
    let 𝔭 : (ZMod m)ˣ → Ideal (𝓞 E) := fun t ↦ RingHom.ker (PadicInt.toZMod.comp (ι t))
    (∀ t, (𝔭 t).IsMaximal ∧ Ideal.absNorm (𝔭 t) = p) ∧
    Function.Injective 𝔭 ∧
    (∏ t : (ZMod m)ˣ, 𝔭 t) = Ideal.span {(p : 𝓞 E)} ∧
    (∀ t : (ZMod m)ˣ,
      ‖ι t (gkGaussPow p m χ)‖ = (p : ℝ) ^ (-((t : ZMod m).val : ℤ))) ∧
    Ideal.span {gkGaussPow p m χ} = ∏ t : (ZMod m)ˣ, 𝔭 t ^ (t : ZMod m).val := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  set hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  set σ : (ZMod m)ˣ → (𝓞 E →+* 𝓞 E) := fun t ↦
    NumberField.RingOfIntegers.mapRingHom
      ((IsCyclotomicExtension.autEquivPow E hirr).symm t : E →+* E)
  set ι : (ZMod m)ˣ → (𝓞 E →+* ℤ_[p]) := fun t ↦ ι₁.comp (σ t)
  set 𝔭 : (ZMod m)ˣ → Ideal (𝓞 E) := fun t ↦ RingHom.ker (PadicInt.toZMod.comp (ι t))
  have hι₁_inj : Function.Injective ι₁ := by
    rw [RingHom.injective_iff_ker_eq_bot]; by_contra hne
    have hpos : 0 < Ideal.absNorm (RingHom.ker ι₁) :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hne)
    have hmem : ((Ideal.absNorm (RingHom.ker ι₁) : ℕ) : 𝓞 E) ∈ RingHom.ker ι₁ :=
      Ideal.absNorm_mem (RingHom.ker ι₁)
    rw [RingHom.mem_ker, map_natCast] at hmem
    exact hpos.ne' (Nat.cast_eq_zero.mp hmem)
  have hχ_pow : ∀ a : (ZMod p)ˣ, χ (a : ZMod p) ^ m = 1 := fun a ↦ by
    apply hι₁_inj; rw [map_pow, map_one]
    have hmul := congrArg (· ^ m) (hχ_emb a)
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hmdvd, kgk_teich_pow_pred hp2 a.ne_zero,
      mul_one, one_pow] at hmul
    exact hmul
  have hστ_χ :
      ∀ (t : (ZMod m)ˣ) (a : ZMod p), σ t (χ a) = χ a ^ (t : ZMod m).val := fun t a ↦ by
    by_cases ha : a = 0
    · subst ha
      have htv : 0 < (t : ZMod m).val := Nat.pos_of_ne_zero fun h0 ↦
        t.ne_zero (by rw [← ZMod.natCast_zmod_val (t : ZMod m), h0, Nat.cast_zero])
      rw [MulChar.map_zero, map_zero, zero_pow htv.ne']
    · set u := (Ne.isUnit ha).unit
      have h1 : ((χ (u : ZMod p) : 𝓞 E) : E) ^ m = 1 := by rw [← map_pow, hχ_pow u, map_one]
      apply Subtype.ext
      change ((IsCyclotomicExtension.autEquivPow E hirr).symm t) (χ a : E) =
        ((χ a ^ (t : ZMod m).val : 𝓞 E) : E)
      have h2 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E hirr
        ((IsCyclotomicExtension.autEquivPow E hirr).symm t) h1
      rw [MulEquiv.apply_symm_apply] at h2; simpa [u] using h2
  have hmax_norm :
      ∀ t : (ZMod m)ˣ, (𝔭 t).IsMaximal ∧ Ideal.absNorm (𝔭 t) = p := fun t ↦ by
    have hsurj : Function.Surjective (PadicInt.toZMod.comp (ι t)) := fun y ↦
      ⟨(y.val : 𝓞 E), by simp⟩
    refine ⟨RingHom.ker_isMaximal_of_surjective _ hsurj, ?_⟩
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ E
  have hζ_int : hζ.toInteger ^ m = 1 := Subtype.ext (by
    change algebraMap (𝓞 E) E (hζ.toInteger ^ m) = algebraMap (𝓞 E) E 1
    rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have hζ_prim_zp : IsPrimitiveRoot (ι₁ hζ.toInteger) m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← map_pow, hζ_int, map_one], fun l hl ↦ ?_⟩
    have h1 : hζ.toInteger ^ l = 1 := hι₁_inj (by rw [map_pow, map_one, hl])
    exact hζ.dvd_of_pow_eq_one l (by
      have hv := congrArg (algebraMap (𝓞 E) E) h1
      rw [map_pow, map_one] at hv; exact hv)
  have hζ_prim_fp : IsPrimitiveRoot (PadicInt.toZMod (ι₁ hζ.toInteger)) m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← map_pow, hζ_prim_zp.pow_eq_one, map_one], fun l hl ↦ ?_⟩
    by_contra hnd
    have hne1 : (ι₁ hζ.toInteger) ^ l ≠ 1 :=
      fun h1 ↦ hnd (hζ_prim_zp.dvd_of_pow_eq_one l h1)
    set v : ℤ_[p] := (ι₁ hζ.toInteger) ^ l
    have hvm : v ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_prim_zp.pow_eq_one, one_pow]
    have hvlt : ‖v - 1‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
        ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_sub, map_one, map_pow, hl, sub_self]
    have hv_ne0 : v - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have hbin : (m : ℤ_[p]) * (v - 1) +
        ∑ j ∈ Ico 2 (m + 1), (m.choose j : ℤ_[p]) * (v - 1) ^ j = 0 := by
      have h1 := add_pow (v - 1) (1 : ℤ_[p]) m
      rw [sub_add_cancel, hvm, show range (m + 1) = insert 0 (insert 1 (Ico 2 (m + 1))) by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h1
      simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one] at h1
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm ((v - 1) ^ j) (m.choose j : ℤ_[p])] at h1
      linear_combination -h1
    have hpm_nd : ¬p ∣ m := fun hd ↦ hp.not_dvd_one
      ((Nat.dvd_sub_iff_right hp.one_le dvd_rfl).mp (dvd_trans hd hmdvd))
    have hm1 : ‖(m : ℤ_[p]) * (v - 1)‖ = ‖v - 1‖ := by
      rw [norm_mul, PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpm_nd),
        one_mul]
    have htail :
        ‖∑ j ∈ Ico 2 (m + 1), (m.choose j : ℤ_[p]) * (v - 1) ^ j‖ < ‖v - 1‖ := by
      have hpos : 0 < ‖v - 1‖ := norm_pos_iff.mpr hv_ne0
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _)
        fun j hj ↦ ?_).trans_lt (by nlinarith : ‖v - 1‖ ^ 2 < ‖v - 1‖)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hvlt.le (mem_Ico.mp hj).1)
    have h0 := congrArg norm hbin
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hm1]; exact htail.ne'),
      hm1, max_eq_left htail.le, norm_zero] at h0
    exact hv_ne0 (norm_eq_zero.mp h0)
  have h𝔭_inj : Function.Injective 𝔭 := fun t₁ t₂ heq ↦ by
    have hact :
        ∀ t : (ZMod m)ˣ, σ t hζ.toInteger = hζ.toInteger ^ (t : ZMod m).val := fun t ↦ by
      apply Subtype.ext
      change ((IsCyclotomicExtension.autEquivPow E hirr).symm t) (hζ.toInteger : E) =
        algebraMap (𝓞 E) E (hζ.toInteger ^ (t : ZMod m).val)
      have := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E hirr
        ((IsCyclotomicExtension.autEquivPow E hirr).symm t)
        (show (hζ.toInteger : E) ^ m = 1 from hζ.pow_eq_one)
      rw [MulEquiv.apply_symm_apply] at this
      rw [map_pow]; exact this
    set c : ℕ := (PadicInt.toZMod (ι t₁ hζ.toInteger)).val
    have hmem1 : hζ.toInteger - (c : 𝓞 E) ∈ 𝔭 t₁ := by
      change (PadicInt.toZMod.comp (ι t₁)) (hζ.toInteger - (c : 𝓞 E)) = 0
      rw [RingHom.comp_apply, map_sub, map_natCast, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rw [heq] at hmem1
    simp only [𝔭, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_natCast,
      sub_eq_zero] at hmem1
    have hmod_eq :
        PadicInt.toZMod (ι t₂ hζ.toInteger) = PadicInt.toZMod (ι t₁ hζ.toInteger) := by
      rw [hmem1, ZMod.natCast_zmod_val]
    simp only [ι, RingHom.comp_apply, hact, map_pow] at hmod_eq
    exact Units.ext (ZMod.val_injective m ((hζ_prim_fp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _))
      hmod_eq).symm)
  have hprod_p : (∏ t : (ZMod m)ˣ, 𝔭 t) = Ideal.span {(p : 𝓞 E)} := by
    have hle : Ideal.span {(p : 𝓞 E)} ≤ ∏ t : (ZMod m)ˣ, 𝔭 t := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun t₁ _ t₂ _ hne ↦
        Ideal.isCoprime_iff_sup_eq.mpr ((hmax_norm t₁).1.coprime_of_ne (hmax_norm t₂).1
          (fun h ↦ hne (h𝔭_inj h)))), Ideal.span_singleton_le_iff_mem, Submodule.mem_iInf]
      intro t; simp [𝔭]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hnorm_eq : Ideal.absNorm (Ideal.span {(p : 𝓞 E)}) =
        Ideal.absNorm (∏ t : (ZMod m)ˣ, 𝔭 t) := by
      rw [Ideal.absNorm_span_natCast, map_prod,
        Finset.prod_congr rfl (fun t _ ↦ (hmax_norm t).2), Finset.prod_const,
        Finset.card_univ, ZMod.card_units_eq_totient m]
      congr 1
      rw [Module.finrank_eq_card_basis hζ.integralPowerBasis.basis, Fintype.card_fin,
        IsPrimitiveRoot.integralPowerBasis_dim hζ]
    have hJnorm : Ideal.absNorm J = 1 := by
      have h1 := congrArg Ideal.absNorm hJ; rw [map_mul, hnorm_eq] at h1
      have hpos : 0 < Ideal.absNorm (∏ t : (ZMod m)ˣ, 𝔭 t) := by
        rw [map_prod]; exact Finset.prod_pos fun t _ ↦ by rw [(hmax_norm t).2]; exact hp.pos
      exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using h1.symm)
    rw [hJ, Ideal.absNorm_eq_one_iff.mp hJnorm, Ideal.mul_top]
  have hchar_t : ∀ t : (ZMod m)ˣ,
      χ.ringHomComp ((algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι t))) =
        (gkTeichChar p hp2 ℂ_[p])⁻¹ ^ ((t : ZMod m).val * ((p - 1) / m)) := fun t ↦ by
    ext a
    have h1 : ι t (χ (a : ZMod p)) *
        (klTeichmuller p ((a : ZMod p).val : ℤ_[p])) ^ ((t : ZMod m).val * ((p - 1) / m)) =
        1 := by
      simp only [ι, RingHom.comp_apply, hστ_χ, map_pow]
      rw [mul_comm ((t : ZMod m).val), pow_mul, ← mul_pow, hχ_emb a, one_pow]
    have h2 := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])) h1
    simp only [map_mul, map_pow, map_one, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_one] at h2
    have hinv_a : (gkTeichChar p hp2 ℂ_[p])⁻¹ (a : ZMod p) =
        (gkTeichChar p hp2 ℂ_[p] (a : ZMod p))⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit])
    rw [MulChar.pow_apply_coe, hinv_a, inv_pow]
    change algebraMap ℚ_[p] ℂ_[p] (ι t (χ (a : ZMod p)) : ℚ_[p]) = _
    exact eq_inv_of_mul_eq_one_left (by simpa [gkTeichChar_apply, mul_comm] using h2)
  have hnorm_γ : ∀ t : (ZMod m)ˣ,
      ‖ι t (gkGaussPow p m χ)‖ = (p : ℝ) ^ (-((t : ZMod m).val : ℤ)) :=
    fun t ↦ by
      obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
      set f : 𝓞 E →+* ℂ_[p] :=
        (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι t))
      set b : ℕ := (t : ZMod m).val * ((p - 1) / m)
      have hb_le : b ≤ p - 2 := by
        have h1 : b ≤ (m - 1) * ((p - 1) / m) :=
          Nat.mul_le_mul_right _ (by have := ZMod.val_lt (t : ZMod m); omega)
        have h2 : m * ((p - 1) / m) = p - 1 := Nat.mul_div_cancel' hmdvd
        have h3 : 1 ≤ (p - 1) / m := Nat.div_pos (Nat.le_of_dvd hp1 hmdvd) (by omega)
        have h4 : (m - 1) * ((p - 1) / m) = p - 1 - (p - 1) / m := by rw [Nat.sub_mul, one_mul, h2]
        omega
      have hord : orderOf (χ.ringHomComp f) = m := by
        rw [hchar_t t]; exact kgk_teich_orderOf hp2 hm hmdvd (ZMod.val_coe_unit_coprime t)
      have hmap := gkGaussPow_map_eq_gaussSum_pow hm f χ hord (gkDworkAddChar_apply hp2 hπ 0).2.2
      rw [hchar_t t] at hmap
      have hnorm_f : ‖f (gkGaussPow p m χ)‖ = ‖ι t (gkGaussPow p m χ)‖ := by
        simp only [f, RingHom.comp_apply, PadicInt.Coe.ringHom_apply, kgk_norm_padicInt]
      rw [← hnorm_f, hmap, norm_pow, (gkStickelberger_congr_and_norm hp2 hπ b hb_le).1,
        kgk_norm_pi hπ, ← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p), ← Real.rpow_intCast]
      congr 1
      have hbm : b * m = (t : ZMod m).val * (p - 1) := by
        dsimp only [b]; rw [mul_assoc, Nat.div_mul_cancel hmdvd]
      rw [hbm, Nat.cast_mul, div_mul_eq_mul_div,
        show (-1 : ℝ) * (((t : ZMod m).val : ℝ) * ((p - 1 : ℕ) : ℝ)) =
          (-((t : ZMod m).val : ℝ)) * ((p - 1 : ℕ) : ℝ) by ring,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp1.ne')]; simp
  have hγ_ne : gkGaussPow p m χ ≠ 0 := fun h0 ↦ by
    have := hnorm_γ 1; rw [h0, map_zero, norm_zero] at this
    exact absurd this.symm (zpow_pos (by exact_mod_cast hp.pos) _).ne'
  have hγ_dvd : Ideal.span {(p : 𝓞 E)} ^ m ≤ Ideal.span {gkGaussPow p m χ} := by
    have hpair :
        gkGaussPow p m χ * σ (-1) (gkGaussPow p m χ) = (χ (-1) * (p : 𝓞 E)) ^ m := by
      apply hι₁_inj
      obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
      apply Subtype.val_injective; apply (algebraMap ℚ_[p] ℂ_[p]).injective
      set f1 : 𝓞 E →+* ℂ_[p] :=
        (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι 1))
      set fm : 𝓞 E →+* ℂ_[p] :=
        (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι (-1)))
      have hι1_eq : ι 1 = ι₁ := by
        ext x
        have hσ1 : σ 1 x = x := Subtype.ext (by
          change ((IsCyclotomicExtension.autEquivPow E hirr).symm 1) (x : E) = (x : E)
          rw [map_one]; rfl)
        simp [ι, hσ1]
      have hf1 : ∀ x : 𝓞 E,
          algebraMap ℚ_[p] ℂ_[p] (ι₁ x : ℚ_[p]) = f1 x := fun x ↦ by
        simp [f1, hι1_eq]
      have hfm : ∀ x : 𝓞 E,
          algebraMap ℚ_[p] ℂ_[p] (ι₁ (σ (-1) x) : ℚ_[p]) = fm x := fun _ ↦ rfl
      simp only [map_mul, map_pow, PadicInt.coe_mul, PadicInt.coe_pow]
      rw [hf1, hfm]
      have hm_char : χ.ringHomComp fm = (χ.ringHomComp f1)⁻¹ := by
        ext a
        have hval : ((-1 : (ZMod m)ˣ) : ZMod m).val = m - 1 := by
          have hneg : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
          rw [Units.val_neg, Units.val_one, hneg, ZMod.val_natCast_of_lt (by omega)]
        have h1 : σ (-1) (χ (a : ZMod p)) = χ (a : ZMod p) ^ (m - 1) := by
          rw [hστ_χ (-1), hval]
        have h2 : χ (a : ZMod p) ^ (m - 1) * χ (a : ZMod p) = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), hχ_pow a]
        have h3 := congrArg f1 h2; rw [map_mul, map_one] at h3
        have hinv_f1 : (χ.ringHomComp f1)⁻¹ (a : ZMod p) = (f1 (χ (a : ZMod p)))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            rw [show f1 (χ (a : ZMod p)) = (χ.ringHomComp f1) (a : ZMod p) from rfl,
              ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit])
        rw [hinv_f1, MulChar.ringHomComp_apply,
          show fm (χ (a : ZMod p)) = f1 (σ (-1) (χ (a : ZMod p))) by
            simp [fm, f1, hι1_eq, ι],
          h1, map_pow]
        exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h3)
      have hord1 : orderOf (χ.ringHomComp f1) = m := by
        rw [hchar_t 1]; exact kgk_teich_orderOf hp2 hm hmdvd (ZMod.val_coe_unit_coprime 1)
      have hordm : orderOf (χ.ringHomComp fm) = m := by rw [hm_char, orderOf_inv, hord1]
      have hψ := (gkDworkAddChar_apply hp2 hπ 0).2.2
      rw [gkGaussPow_map_eq_gaussSum_pow hm f1 χ hord1 hψ,
        gkGaussPow_map_eq_gaussSum_pow hm fm χ hordm hψ, hm_char, ← mul_pow]
      have hne1 : χ.ringHomComp f1 ≠ 1 := fun h0 ↦ by rw [h0, orderOf_one] at hord1; omega
      have hinv_eq :
          (χ.ringHomComp f1)⁻¹ = (χ.ringHomComp f1) ^ (orderOf (χ.ringHomComp f1) - 1) := by
        rw [hord1]; exact (eq_inv_of_mul_eq_one_left (by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m),
            ← hord1, pow_orderOf_eq_one])).symm
      rw [hinv_eq, gaussSum_mul_gaussSum_pow_orderOf_sub_one hne1 hψ, ZMod.card]
      congr 1; simp [f1, hι1_eq, MulChar.ringHomComp]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    have hu : IsUnit (χ (-1)) := isUnit_iff_exists_inv.mpr ⟨χ (-1) ^ (m - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      exact hχ_pow (-1 : (ZMod p)ˣ)⟩
    refine ⟨σ (-1) (gkGaussPow p m χ) * ((hu.unit⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ m, ?_⟩
    rw [← mul_assoc, hpair,
      show (χ (-1) * (p : 𝓞 E)) ^ m * ((hu.unit⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ m =
        (χ (-1) * ((hu.unit⁻¹ : (𝓞 E)ˣ) : 𝓞 E)) ^ m * (p : 𝓞 E) ^ m by ring,
      hu.mul_val_inv, one_pow, one_mul]
  have hfact : Ideal.span {gkGaussPow p m χ} = ∏ t : (ZMod m)ˣ, 𝔭 t ^ (t : ZMod m).val := by
    have hI_ne : Ideal.span {gkGaussPow p m χ} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hγ_ne
    have hI_dvd : Ideal.span {gkGaussPow p m χ} ∣ ∏ t : (ZMod m)ˣ, 𝔭 t ^ m := by
      rw [show (∏ t : (ZMod m)ˣ, 𝔭 t ^ m) = (∏ t : (ZMod m)ˣ, 𝔭 t) ^ m from
        Finset.prod_pow _ _ _, hprod_p]
      exact Ideal.dvd_iff_le.mpr hγ_dvd
    have h𝔭_irr : ∀ t : (ZMod m)ˣ, Prime (𝔭 t) := fun t ↦
      Ideal.prime_of_isPrime (fun hbot ↦ by
        have := (hmax_norm t).2; rw [hbot, Ideal.absNorm_bot] at this; exact hp.ne_zero this.symm)
        (hmax_norm t).1.isPrime
    set e : (ZMod m)ˣ → ℕ := fun t ↦
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {gkGaussPow p m χ})).count (𝔭 t)
    have hI_eq_e : Ideal.span {gkGaussPow p m χ} = ∏ t : (ZMod m)ˣ, 𝔭 t ^ e t := by
      have hnf := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
      rw [associated_iff_eq] at hnf; rw [← hnf, kgk_multiset_prod_count]
      refine (Finset.prod_subset_one_on_sdiff
          (s₁ := (UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {gkGaussPow p m χ})).toFinset)
          (s₂ := Finset.univ.image 𝔭)
          (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun _ _ ↦ rfl)).trans
        (Finset.prod_image (fun t₁ _ t₂ _ h ↦ h𝔭_inj h))
      · rw [Multiset.mem_toFinset] at hP
        have hP_irr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
        have hP_dvd := dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP) hI_dvd
        obtain ⟨t, _, hPt⟩ := kgk_prime_dvd_finset_prod hP_irr hP_dvd
        have hEq := ((hmax_norm t).1.eq_of_le (fun htop ↦
            hP_irr.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one))
          (Ideal.dvd_iff_le.mp (hP_irr.dvd_of_dvd_pow hPt))).symm
        exact hEq ▸ mem_image_of_mem 𝔭 (mem_univ t)
      · rw [mem_sdiff, Multiset.mem_toFinset] at hP; rw [Multiset.count_eq_zero.mpr hP.2, pow_zero]
    have he_eq : ∀ t : (ZMod m)ˣ, e t = (t : ZMod m).val := fun t ↦ by
      have hprod_other :
          ∃ y : 𝓞 E, y ∈ (∏ s ∈ Finset.univ.erase t, 𝔭 s) ^ e t ∧ y ∉ 𝔭 t := by
        by_contra hall; push Not at hall
        have hdvd := (h𝔭_irr t).dvd_of_dvd_pow (Ideal.dvd_iff_le.mpr (hall : _ ≤ 𝔭 t))
        obtain ⟨s, hs, hts⟩ := kgk_prime_dvd_finset_prod (h𝔭_irr t) hdvd
        have heq := (hmax_norm s).1.eq_of_le (hmax_norm t).1.ne_top (Ideal.dvd_iff_le.mp hts)
        exact (mem_erase.mp hs).1 (h𝔭_inj heq)
      obtain ⟨y, hy_mem, hy_not⟩ := hprod_other
      have hγ_in_pt : gkGaussPow p m χ ∈ 𝔭 t ^ e t :=
        (show Ideal.span {gkGaussPow p m χ} ≤ 𝔭 t ^ e t by
          rw [hI_eq_e, ← Finset.mul_prod_erase _ _ (mem_univ t)]; exact Ideal.mul_le_left)
          (Ideal.subset_span (Set.mem_singleton _))
      have hyγ_in_p : y * gkGaussPow p m χ ∈ Ideal.span {(p : 𝓞 E)} ^ e t := by
        rw [← hprod_p, ← Finset.mul_prod_erase _ _ (mem_univ t), mul_pow, mul_comm]
        exact Ideal.mul_mem_mul hy_mem hγ_in_pt
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hyγ_in_p
      obtain ⟨z, hz⟩ := hyγ_in_p
      have hz_not : z ∉ 𝔭 t := fun hz_in ↦ by
        have hyγ_in1 : y * gkGaussPow p m χ ∈ 𝔭 t ^ (e t + 1) := by
          rw [hz, pow_succ]
          have hp_in : (p : 𝓞 E) ^ e t ∈ 𝔭 t ^ e t :=
            (kgk_ideal_pow_le (I := Ideal.span {(p : 𝓞 E)}) (by
              rw [← hprod_p, ← Finset.mul_prod_erase _ _ (mem_univ t)]
              exact Ideal.mul_le_left) (e t)) (by
                rw [Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _))
          exact Ideal.mul_mem_mul hp_in hz_in
        have hdiv : 𝔭 t ^ (e t + 1) ∣ Ideal.span {y} * Ideal.span {gkGaussPow p m χ} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]; exact hyγ_in1
        have hcop_y : IsCoprime (𝔭 t ^ (e t + 1)) (Ideal.span {y}) :=
          IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr (by
            by_contra hne
            have hmem : y ∈ 𝔭 t ⊔ Ideal.span {y} :=
              (le_sup_right : Ideal.span {y} ≤ 𝔭 t ⊔ Ideal.span {y})
                (Ideal.subset_span (Set.mem_singleton y))
            rw [← (hmax_norm t).1.eq_of_le hne le_sup_left] at hmem
            exact hy_not hmem))
        have hdiv_γ :
            𝔭 t ^ (e t + 1) ∣ 𝔭 t ^ e t * ∏ s ∈ Finset.univ.erase t, 𝔭 s ^ e s := by
          rw [Finset.mul_prod_erase Finset.univ (fun s ↦ 𝔭 s ^ e s) (mem_univ t), ← hI_eq_e]
          exact hcop_y.dvd_of_dvd_mul_left hdiv
        have hcop_rest :
            IsCoprime (𝔭 t ^ (e t + 1)) (∏ s ∈ Finset.univ.erase t, 𝔭 s ^ e s) :=
          IsCoprime.pow_left (IsCoprime.prod_right fun s hs ↦ IsCoprime.pow_right
            (Ideal.isCoprime_iff_sup_eq.mpr ((hmax_norm t).1.coprime_of_ne (hmax_norm s).1
              (fun h ↦ (mem_erase.mp hs).1 (h𝔭_inj h).symm))))
        have hpow_dvd : 𝔭 t ^ (e t + 1) ∣ 𝔭 t ^ e t :=
          hcop_rest.dvd_of_dvd_mul_right hdiv_γ
        have hnorm_dvd : p ^ (e t + 1) ∣ p ^ e t := by
          have := map_dvd Ideal.absNorm hpow_dvd
          simpa only [map_pow, (hmax_norm t).2] using this
        have hle := Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd
        exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)))
      have hnorm1 : ∀ x : 𝓞 E, x ∉ 𝔭 t → ‖ι t x‖ = 1 := fun x hx ↦ by
        by_contra hne1
        exact hx (by
          rw [show 𝔭 t = RingHom.ker (PadicInt.toZMod.comp (ι t)) from rfl, RingHom.mem_ker,
            RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
            PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
            ← PadicInt.norm_lt_one_iff_dvd]
          exact lt_of_le_of_ne (PadicInt.norm_le_one _) hne1)
      have hn := congrArg (fun x : 𝓞 E ↦ ‖ι t x‖) hz
      rw [map_mul, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow,
        PadicInt.norm_p, hnorm1 y hy_not, hnorm1 z hz_not, one_mul, mul_one,
        ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul] at hn
      have heq_z : -((t : ZMod m).val : ℤ) = -(e t : ℤ) :=
        StrictMono.injective (zpow_right_strictMono₀ (by exact_mod_cast hp.one_lt))
          ((hnorm_γ t).symm.trans hn)
      omega
    rw [hI_eq_e]; exact Finset.prod_congr rfl fun t _ ↦ by rw [he_eq t]
  exact ⟨hmax_norm, h𝔭_inj, hprod_p, hnorm_γ, hfact⟩

end StickelbergerFactorization

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
