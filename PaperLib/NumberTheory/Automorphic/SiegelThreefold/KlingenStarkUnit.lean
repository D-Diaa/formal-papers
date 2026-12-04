/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.ClassGroup.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicLfunc
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicGamma
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossStickel
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossApprox
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossKoblitz

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brumer--Stark Elements, Stickelberger Integrality, and Cyclotomic $S$-Unit Regulators

Textbook development of Stickelberger elements, Deligne--Ribet / Brumer--Stark smoothing
integrality, Gross--Koblitz valuation compatibility at primes above $p$, class-group annihilation,
and $p$-adic regulator lower bounds for the $\chi$-component class group in abelian CM cyclotomic
extensions $E / \mathbb{Q}$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Stickelberger Elements & Character Evaluation**:
   $\theta_m(0) = \sum_{t} (t / m - 1/2) [t^{-1}] \in \mathbb{Q}[(\mathbb{Z}/m\mathbb{Z})^\times]$,
   anti-invariance $(1 + [-1]) \theta_m(0) = 0$, $\chi(\theta_m(0)) = B_{1, \chi^{-1}}$, and
   compatibility with $-L_p(0, \psi_{d p} \omega_p)$ (`suStickelberger`, `suStickelbergerEval`,
   `suStickelberger_anti_invariance_and_eval`).
2. **Deligne--Ribet / Brumer--Stark Smoothing Integrality**:
   for odd $c$ coprime to $m$, $(c - [c]) \theta_m(0)$ and $(1 - c [c]^{-1}) \theta_m(0)$ lie
   integrally in $\mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times]$ (`suStickelbergerSmooth`,
   `suStickelberger_smoothed_integral`).
3. **Brumer--Stark Elements, Gross--Koblitz Compatibility & Class-Group Annihilation**:
   explicit Jacobi-product element $\eta_c(\chi) \in \mathcal{O}_E$ satisfying
   $\eta_c(\chi)^m \sigma_{c_u}(\gamma_m(\chi)) = \gamma_m(\chi)^c$, the exact $\mathbb{Z}_p$
   Gross--Koblitz identity, valuation $\|\iota_t(\eta_c(\chi))\|_p = p^{-\lfloor c t / m \rfloor}$,
   prime-ideal factorization, class-group annihilation in `ClassGroup (𝓞 E)`, and the anti-unit
   norm identity (`suBrumerStarkElem`, `suBrumerStark_valuation_and_annihilation`).
4. **Cyclotomic $S$-Unit $p$-Adic Regulators & Class-Group Lower Bounds**:
   $\mathrm{Reg}_p(\psi, u)$, its exact identity with $L_p'(0, \psi_{d p} \omega_p)$ at trivial
   zeros $\psi(p) = 1$, $p$-adic regulator lower bounds and $p$-adic class-index upper bounds, and
   Stickelberger $\chi$-eigenspace vanishing (`suPadicRegulator`,
   `suGrossStark_regulator_eq_Lderiv`, `suClassGroup_regulator_lower_bound`,
   `suStickelberger_classGroup_vanishing`).
5. **Ground Realization & Sharpness ($E = \mathbb{Q}(i), p = 5$)**:
   explicit verification at $m = 4, p = 5, c = 3, \psi = \chi_4$ and parity-smoothing sharpness at
   $m = 5, c = 2$ (`suStarkUnit_ground_p5`, `suStarkUnit_sharpness_p5`).

## References

* L. Stickelberger, *Ueber eine Verallgemeinerung der Kreistheilung*, Math. Ann. **37** (1890),
  321--367.
* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149--161.
* B. H. Gross and N. Koblitz, *Gauss sums and the $p$-adic $\Gamma$-function*, Ann. of Math.
  **109** (1979), 569--581.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 5, 6, 8, 14.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset NumberField Topology
open scoped BigOperators nonZeroDivisors

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Algebraic and Arithmetic Helpers -/

section LocalHelpers

private lemma su_bernoulli1_eval (q : ℚ) : (Polynomial.bernoulli 1).eval q = q - 1 / 2 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one]
  ring

private lemma su_val_neg_unit {m : ℕ} [NeZero m] (hm : 3 ≤ m) (t : (ZMod m)ˣ) :
    (((-t : (ZMod m)ˣ) : ZMod m).val : ℕ) = m - (t : ZMod m).val := by
  have _ : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have ht_pos : 0 < (t : ZMod m).val := Nat.pos_of_ne_zero fun h0 ↦
    t.ne_zero (by rw [← ZMod.natCast_zmod_val (t : ZMod m), h0, Nat.cast_zero])
  have ht_lt : (t : ZMod m).val < m := ZMod.val_lt _
  have hcast : ((m - (t : ZMod m).val : ℕ) : ZMod m) = ((-t : (ZMod m)ˣ) : ZMod m) := by
    rw [Units.val_neg, Nat.cast_sub ht_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma su_coeff_sum {R G ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma su_coeff_sum_inv {R G : Type*} [CommRing R] [CommGroup G] [Fintype G]
    (f : G → R) (g : G) :
    (∑ t : G, MonoidAlgebra.single t⁻¹ (f t)).coeff g = f g⁻¹ := by
  classical
  rw [su_coeff_sum, Finset.sum_eq_single g⁻¹]
  · rw [inv_inv, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
  · intro t _ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (fun h ↦ hne (by rw [← h, inv_inv]))]
  · intro h; exact absurd (mem_univ _) h

private lemma su_coeff_single_mul_sum_inv {R G : Type*} [CommRing R] [CommGroup G] [Fintype G]
    (a : G) (r : R) (f : G → R) (g : G) :
    (MonoidAlgebra.single a r * ∑ t : G, MonoidAlgebra.single t⁻¹ (f t)).coeff g =
      r * f (g⁻¹ * a) := by
  classical
  rw [Finset.mul_sum]; simp_rw [MonoidAlgebra.single_mul_single]
  rw [su_coeff_sum, Finset.sum_eq_single (g⁻¹ * a)]
  · rw [show a * (g⁻¹ * a)⁻¹ = g by group, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_left rfl]
  · intro t _ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro heq; apply hne
    have h1 : t⁻¹ = a⁻¹ * g := by
      have := congrArg (a⁻¹ * ·) heq; simpa [mul_assoc] using this
    simpa [mul_inv_rev, mul_comm] using congrArg Inv.inv h1
  · intro h; exact absurd (mem_univ _) h

private lemma su_sum_range_eq_sum_units {m : ℕ} [NeZero m] {K : Type*} [CommRing K]
    (χ : DirichletCharacter K m) (f : ℕ → K) :
    ∑ a ∈ range m, χ (a : ZMod m) * f a =
      ∑ t : (ZMod m)ˣ, χ (t : ZMod m) * f (t : ZMod m).val := by
  have hfilt : ∑ a ∈ range m, χ (a : ZMod m) * f a =
      ∑ a ∈ (range m : Finset ℕ).filter (fun a : ℕ ↦ IsUnit (a : ZMod m)),
        χ (a : ZMod m) * f a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : IsUnit (a : ZMod m)
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha, MulChar.map_nonunit _ ha, zero_mul]
  rw [hfilt]
  refine Finset.sum_bij (fun a ha ↦ (mem_filter.mp ha).2.unit)
    (fun _ _ ↦ mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have h1 : (a₁ : ZMod m) = (a₂ : ZMod m) := by
        simpa using congrArg (Units.val (α := ZMod m)) h
      have h2 := (ZMod.natCast_eq_natCast_iff' a₁ a₂ m).mp h1
      rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha₁).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha₂).1)] at h2
      exact h2)
    (fun t _ ↦ ⟨(t : ZMod m).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by
      rw [ZMod.natCast_zmod_val]; exact t.isUnit⟩, Units.ext (by simp)⟩)
    fun a ha ↦ by
      have hlt : a < m := mem_range.mp (mem_filter.mp ha).1
      simp only [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]

private lemma su_norm_padicInt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ = ‖x‖ := by
  rw [norm_algebraMap', PadicInt.norm_coe]

private lemma su_teich_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) : klTeichmuller p (a.val : ℤ_[p]) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 := ((klTeichmuller_props hp2).1 (a.val : ℤ_[p])).1
  have hnz : klTeichmuller p (a.val : ℤ_[p]) ≠ 0 := by
    rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1, PadicInt.norm_natCast_lt_one_iff]
    intro hd
    exact ha (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val p).mpr hd])
  exact mul_left_cancel₀ hnz (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])

private lemma su_teich_orderOf {p m b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 2 ≤ m) (hmdvd : m ∣ p - 1) (hb : Nat.Coprime b m) :
    orderOf ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^ (b * ((p - 1) / m))) = m := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow1 : ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^ (b * ((p - 1) / m))) ^ m = 1 := by
    rw [← pow_mul, mul_assoc, Nat.div_mul_cancel hmdvd]
    ext a
    rw [MulChar.pow_apply_coe, MulChar.one_apply a.isUnit, mul_comm b (p - 1), pow_mul]
    have hinv : (gkTeichChar p hp2 ℂ_[p])⁻¹ (a : ZMod p) *
        gkTeichChar p hp2 ℂ_[p] (a : ZMod p) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit]
    have h1 : gkTeichChar p hp2 ℂ_[p] (a : ZMod p) ^ (p - 1) = 1 := by
      rw [gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow, su_teich_pow_pred hp2 a.ne_zero,
        PadicInt.coe_one, map_one]
    have h2 : ((gkTeichChar p hp2 ℂ_[p])⁻¹ (a : ZMod p)) ^ (p - 1) = 1 := by
      have hmul := congrArg (· ^ (p - 1)) hinv
      rw [mul_pow, h1, mul_one, one_pow] at hmul; exact hmul
    rw [h2, one_pow]
  refine orderOf_eq_of_pow_and_pow_div_prime hpow1 fun q hq hqm hq1 ↦ ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have h1 := congrArg (fun η : MulChar (ZMod p) ℂ_[p] ↦ η (g : ZMod p)) hq1
  rw [← pow_mul, MulChar.pow_apply_coe, MulChar.one_apply g.isUnit] at h1
  have hinv : (gkTeichChar p hp2 ℂ_[p])⁻¹ (g : ZMod p) *
      gkTeichChar p hp2 ℂ_[p] (g : ZMod p) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply g.isUnit]
  have h2 : gkTeichChar p hp2 ℂ_[p] (g : ZMod p) ^ (b * ((p - 1) / m) * (m / q)) = 1 := by
    have hmul := congrArg (· ^ (b * ((p - 1) / m) * (m / q))) hinv
    rw [mul_pow, h1, one_mul, one_pow] at hmul; exact hmul
  rw [gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow] at h2
  have h2' : klTeichmuller p ((g : ZMod p).val : ℤ_[p]) ^ (b * ((p - 1) / m) * (m / q)) = 1 :=
    Subtype.val_injective ((algebraMap ℚ_[p] ℂ_[p]).injective (by simpa using h2))
  have hmod : (g : (ZMod p)ˣ) ^ (b * ((p - 1) / m) * (m / q)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    have ht : PadicInt.toZMod (klTeichmuller p ((g : ZMod p).val : ℤ_[p])) = (g : ZMod p) := by
      have hmem : klTeichmuller p ((g : ZMod p).val : ℤ_[p]) - ((g : ZMod p).val : ℤ_[p]) ∈
          RingHom.ker PadicInt.toZMod := by
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
          ← PadicInt.norm_lt_one_iff_dvd]
        exact ((klTeichmuller_props hp2).1 _).2.trans_lt
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem
      exact hmem
    have h3 := congrArg PadicInt.toZMod h2'
    rw [map_pow, ht, map_one] at h3; exact h3
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd : p - 1 ∣ b * ((p - 1) / m) * (m / q) := by
    have h0 := orderOf_dvd_of_pow_eq_one hmod; rwa [hord_g] at h0
  obtain ⟨r, hr⟩ := hdvd
  have hm_eq : ((p - 1) / m) * (m / q) * q = p - 1 := by
    rw [mul_assoc, Nat.div_mul_cancel hqm, Nat.div_mul_cancel hmdvd]
  set F := ((p - 1) / m) * (m / q)
  have hF_pos : 0 < F :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hp1 hmdvd) (by omega))
      (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq.pos)
  have hmul : F * b = F * (q * r) := by
    have : b * F = F * q * r := by rw [hm_eq]; simpa [F, mul_assoc] using hr
    ring_nf at this ⊢; exact this
  have hq_dvd_b : q ∣ b := ⟨r, Nat.eq_of_mul_eq_mul_left hF_pos hmul⟩
  exact hq.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_b hqm)

private lemma su_ideal_eq_of_pow_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} {m : ℕ} (hm : m ≠ 0) (h : I ^ m = J ^ m) : I = J := by
  by_cases hI : I = 0
  · subst hI
    rw [zero_pow hm] at h
    exact (pow_eq_zero_iff hm |>.mp h.symm).symm
  · have hJ : J ≠ 0 := fun h0 ↦ hI (pow_eq_zero_iff hm |>.mp (by rw [h, h0, zero_pow hm]))
    have hnf : m • UniqueFactorizationMonoid.normalizedFactors I =
        m • UniqueFactorizationMonoid.normalizedFactors J := by
      rw [← UniqueFactorizationMonoid.normalizedFactors_pow (x := I) m,
        ← UniqueFactorizationMonoid.normalizedFactors_pow (x := J) m, h]
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
        UniqueFactorizationMonoid.normalizedFactors J := by
      ext P
      have hc := congrArg (Multiset.count P) hnf
      simp only [Multiset.count_nsmul] at hc
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hc
    have hassoc : Associated I J :=
      (UniqueFactorizationMonoid.prod_normalizedFactors hI).symm.trans
        (hnf_eq ▸ UniqueFactorizationMonoid.prod_normalizedFactors hJ)
    exact associated_iff_eq.mp hassoc

private lemma su_padicLog_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ_[p]}
    (hx : ‖x‖ = 1) (n : ℕ) :
    klPadicLog p hp2 (x ^ n) = (n : ℚ_[p]) * klPadicLog p hp2 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, klPadicLog_eq, ite_eq_left norm_one,
      (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1), klPadicLogUnit_one]
  | succ k ih =>
    have hxk : ‖x ^ k‖ = 1 := by rw [norm_pow, hx, one_pow]
    rw [pow_succ, (klPadicLog_mul_and_continuous hp2).1 hxk hx, ih, Nat.cast_succ]; ring

private lemma su_norm_one_of_pow_pred {p : ℕ} [Fact p.Prime] {ζ : ℤ_[p]}
    (hζ : ζ ^ (p - 1) = 1) : ‖ζ‖ = 1 := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have h1 := congrArg norm hζ; rw [norm_pow, norm_one] at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hp1.ne').ne h1
  · exact absurd (PadicInt.norm_le_one ζ) hgt.not_ge

private lemma su_padicLog_eq_zero_of_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : ζ ^ (p - 1) = 1) : klPadicLog p hp2 ζ = 0 := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hlog := su_padicLog_pow hp2 (su_norm_one_of_pow_pred hζ) (p - 1)
  rw [hζ, klPadicLog_eq, ite_eq_left norm_one,
    (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1), klPadicLogUnit_one] at hlog
  exact (mul_eq_zero.mp hlog.symm).resolve_left (Nat.cast_ne_zero.mpr hp1.ne')

private lemma su_val_mul_mod {m c : ℕ} [NeZero m] (cu t : (ZMod m)ˣ)
    (hcu : ((cu : (ZMod m)ˣ) : ZMod m) = (c : ZMod m)) :
    c * (t : ZMod m).val % m = ((cu * t : (ZMod m)ˣ) : ZMod m).val := by
  symm
  rw [Units.val_mul, hcu,
    show (c : ZMod m) * (t : ZMod m) = ((c * (t : ZMod m).val : ℕ) : ZMod m) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val],
    ZMod.val_natCast]

private lemma su_ideal_map_prod {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (g : ι → Ideal R) :
    Ideal.map f (∏ i ∈ s, g i) = ∏ i ∈ s, Ideal.map f (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Ideal.map_top]
  | cons a t ha ih => rw [Finset.prod_cons, Finset.prod_cons, Ideal.map_mul, ih]

end LocalHelpers

/-! ### 1. Stickelberger Elements and Deligne--Ribet / Brumer--Stark Smoothing -/

section StickelbergerElements

/-- The **Stickelberger element** at $s = 0$ in the rational group ring
$\mathbb{Q}[(\mathbb{Z}/m\mathbb{Z})^\times]$:
$$\theta_m(0) = \sum_{t \in (\mathbb{Z}/m\mathbb{Z})^\times}
  \left(\frac{t.\mathrm{val}}{m} - \frac{1}{2}\right) [t^{-1}].$$ -/
def suStickelberger (m : ℕ) [NeZero m] : MonoidAlgebra ℚ (ZMod m)ˣ :=
  ∑ t : (ZMod m)ˣ,
    MonoidAlgebra.single t⁻¹ (((t : ZMod m).val : ℚ) / (m : ℚ) - 1 / 2)

/-- Coefficient of $[g]$ in the Stickelberger element $\theta_m(0)$. -/
@[simp] theorem suStickelberger_coeff (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) :
    (suStickelberger m).coeff g =
      (((g⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℚ) / (m : ℚ) - 1 / 2 :=
  su_coeff_sum_inv _ g

/-- Canonical evaluation ring homomorphism
$\mathbb{Q}[(\mathbb{Z}/m\mathbb{Z})^\times] \to K$ attached to a Dirichlet character $\chi$,
sending $[g] \mapsto \chi(g)$. -/
def suStickelbergerEval {m : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (χ : DirichletCharacter K m) : MonoidAlgebra ℚ (ZMod m)ˣ →+* K :=
  MonoidAlgebra.liftNCRingHom (algebraMap ℚ K)
    (χ.toMonoidHom.comp (Units.coeHom (ZMod m))) (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of `suStickelbergerEval` on a basis element `r • [g]`. -/
@[simp] theorem suStickelbergerEval_single {m : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (χ : DirichletCharacter K m) (g : (ZMod m)ˣ) (r : ℚ) :
    suStickelbergerEval χ (MonoidAlgebra.single g r) = algebraMap ℚ K r * χ (g : ZMod m) := by
  unfold suStickelbergerEval
  simp

/-- The canonical inclusion $\mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times] \hookrightarrow
\mathbb{Q}[(\mathbb{Z}/m\mathbb{Z})^\times]$. -/
def suIntToRatAlg (m : ℕ) :
    MonoidAlgebra ℤ (ZMod m)ˣ →+* MonoidAlgebra ℚ (ZMod m)ˣ :=
  MonoidAlgebra.liftNCRingHom
    (MonoidAlgebra.singleOneRingHom.comp (Int.castRingHom ℚ))
    (MonoidAlgebra.of ℚ (ZMod m)ˣ) (fun _ _ ↦ Commute.all _ _)

/-- Action of `suIntToRatAlg` on a basis element `n • [g]`. -/
@[simp] theorem suIntToRatAlg_single (m : ℕ) (g : (ZMod m)ˣ) (n : ℤ) :
    suIntToRatAlg m (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n : ℚ) := by
  unfold suIntToRatAlg
  rw [MonoidAlgebra.liftNCRingHom_single]
  change MonoidAlgebra.single 1 (n : ℚ) * MonoidAlgebra.single g 1 = _
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- The **integral smoothed Stickelberger element** in
$\mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times]$ for smoothing integer $c$:
$$\theta_{m, c}(0) = \sum_{t \in (\mathbb{Z}/m\mathbb{Z})^\times}
  \left(\left\lfloor \frac{c \cdot t.\mathrm{val}}{m} \right\rfloor -
    \left\lfloor \frac{c - 1}{2} \right\rfloor\right) [t^{-1}].$$ -/
def suStickelbergerSmooth (m c : ℕ) [NeZero m] : MonoidAlgebra ℤ (ZMod m)ˣ :=
  ∑ t : (ZMod m)ˣ,
    MonoidAlgebra.single t⁻¹
      ((((c * (t : ZMod m).val) / m : ℕ) : ℤ) - (((c - 1) / 2 : ℕ) : ℤ))

/-- Coefficient of $[g]$ in the integral smoothed Stickelberger element $\theta_{m, c}(0)$. -/
@[simp] theorem suStickelbergerSmooth_coeff (m c : ℕ) [NeZero m] (g : (ZMod m)ˣ) :
    (suStickelbergerSmooth m c).coeff g =
      (((c * ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val) / m : ℕ) : ℤ) -
        (((c - 1) / 2 : ℕ) : ℤ) :=
  su_coeff_sum_inv _ g

private lemma su_stickelberger_eval_eq {m : ℕ} [NeZero m]
    {K : Type*} [CommRing K] [Algebra ℚ K] (χ : DirichletCharacter K m) :
    suStickelbergerEval χ (suStickelberger m) = klGenBernoulli 1 χ⁻¹ := by
  unfold suStickelberger
  rw [map_sum, klGenBernoulli_eq, Nat.sub_self, pow_zero, one_mul,
    su_sum_range_eq_sum_units χ⁻¹]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [suStickelbergerEval_single, su_bernoulli1_eval, mul_comm]
  congr 1
  have h1 := congrArg (fun η : DirichletCharacter K m ↦ η (t : ZMod m)) (inv_mul_cancel χ)
  rw [MulChar.mul_apply, MulChar.one_apply t.isUnit] at h1
  have h2 : χ ((t⁻¹ : (ZMod m)ˣ) : ZMod m) * χ (t : ZMod m) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h3 := congrArg (· * χ ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) h1
  rw [mul_assoc, mul_comm (χ (t : ZMod m)), h2, mul_one, one_mul] at h3
  exact h3.symm

/-- **Stickelberger Anti-Invariance, Character Evaluation, and $L_p(0, \chi)$ Link**:
1. For every $m \ge 3$, $(1 + [-1]) \cdot \theta_m(0) = 0$ in
   $\mathbb{Q}[(\mathbb{Z}/m\mathbb{Z})^\times]$.
2. For every $\mathbb{Q}$-algebra $K$ and Dirichlet character $\chi$ of modulus $m$,
   $\mathrm{ev}_\chi(\theta_m(0)) = B_{1, \chi^{-1}}$.
3. For an odd prime $p$, $m \ge 1$ with $\gcd(m, p) = 1$, a complete ultrametric normed field
   $K / \mathbb{Q}_p$, an odd $\mathcal{O}_K$-valued character $\psi \pmod{m}$, and
   $\chi = \psi_{m p} \cdot \omega_p$, setting $p_u = (p : (\mathbb{Z}/m\mathbb{Z})^\times)$,
   $\mathrm{ev}_{\psi^{-1}}((1 - [p_u]^{-1}) \cdot \theta_m(0)) = -L_p(0, \chi)$. -/
theorem suStickelberger_anti_invariance_and_eval {m : ℕ} [NeZero m] :
    (3 ≤ m →
      (MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) +
        MonoidAlgebra.single (-1 : (ZMod m)ˣ) (1 : ℚ)) * suStickelberger m = 0) ∧
    (∀ {K : Type*} [CommRing K] [Algebra ℚ K] (χ : DirichletCharacter K m),
      suStickelbergerEval χ (suStickelberger m) = klGenBernoulli 1 χ⁻¹) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hmp : Nat.Coprime m p)
      {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
      [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
      (ψ : DirichletCharacter K m) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1), ψ (-1) = -1 →
      let pu : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime p m).mpr hmp.symm).unit
      let χ : DirichletCharacter K (m * p) :=
        DirichletCharacter.changeLevel (dvd_mul_right m p) ψ *
          DirichletCharacter.changeLevel (dvd_mul_left p m) (gkTeichChar p hp2 K)
      have hχ_int : ∀ x, ‖χ x‖ ≤ 1 := fun x ↦ by
        rw [MulChar.mul_apply, norm_mul]
        have h1 : ‖DirichletCharacter.changeLevel (dvd_mul_right m p) ψ x‖ ≤ 1 := by
          by_cases hx : IsUnit x
          · rw [gkChangeLevel_apply _ _ hx]; exact hψ_int _
          · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
        have h2 :
            ‖DirichletCharacter.changeLevel (dvd_mul_left p m)
              (gkTeichChar p hp2 K) x‖ ≤ 1 := by
          by_cases hx : IsUnit x
          · rw [gkChangeLevel_apply _ _ hx, gkTeichChar_apply, su_norm_padicInt]
            exact PadicInt.norm_le_one _
          · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
      suStickelbergerEval ψ⁻¹
        ((MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) -
          MonoidAlgebra.single pu⁻¹ (1 : ℚ)) * suStickelberger m) =
        -klPadicL p hp2 χ hχ_int 0) := by
  have hanti : 3 ≤ m →
      (MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) +
        MonoidAlgebra.single (-1 : (ZMod m)ˣ) (1 : ℚ)) * suStickelberger m = 0 := by
    intro hm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    ext g
    rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    unfold suStickelberger
    rw [su_coeff_single_mul_sum_inv, su_coeff_single_mul_sum_inv, mul_one, mul_neg_one,
      su_val_neg_unit hm g⁻¹, Nat.cast_sub (ZMod.val_lt _).le]
    field_simp [hm0]; ring
  refine ⟨hanti, fun {K} _ _ χ ↦ su_stickelberger_eval_eq χ, ?_⟩
  intro p _ hp2 hmp K _ _ _ _ _ ψ hψ_int hψ_odd pu χ hχ_int
  have hFG := (gkFerreroGreenberg hp2 hmp ψ hψ_int hψ_odd).1
  rw [map_mul, map_sub, suStickelbergerEval_single, suStickelbergerEval_single,
    su_stickelberger_eval_eq, inv_inv, map_one, one_mul, one_mul, Units.val_one, map_one, hFG]
  have hpu_eval : ψ⁻¹ ((pu⁻¹ : (ZMod m)ˣ) : ZMod m) = ψ (p : ZMod m) := by
    have hpu_val : ((pu : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := rfl
    have h1 := congrArg (fun η : DirichletCharacter K m ↦ η ((pu⁻¹ : (ZMod m)ˣ) : ZMod m))
      (mul_inv_cancel ψ)
    rw [MulChar.mul_apply, MulChar.one_apply pu⁻¹.isUnit] at h1
    have h2 : ψ (pu : ZMod m) * ψ ((pu⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h3 := congrArg (ψ (pu : ZMod m) * ·) h1
    rw [← mul_assoc, h2, one_mul, mul_one, hpu_val] at h3; exact h3
  rw [hpu_eval]; ring

/-- **Deligne--Ribet / Brumer--Stark Smoothing Integrality**:
for any $m \ge 1$ and odd integer $c \ge 1$ with $\gcd(c, m) = 1$, writing
$c_u = (c : (\mathbb{Z}/m\mathbb{Z})^\times)$:
1. $(c - [c_u]) \cdot \theta_m(0) \in \mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times]$ equals the
   image of `suStickelbergerSmooth m c`;
2. $(1 - c [c_u]^{-1}) \cdot \theta_m(0) \in \mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times]$ equals
   the image of $-[c_u]^{-1} \cdot \mathrm{suStickelbergerSmooth}\ m\ c$;
3. For every $\mathbb{Q}$-algebra $K$ and Dirichlet character $\chi$ of modulus $m$,
   $\mathrm{ev}_\chi((1 - c [c_u]^{-1}) \theta_m(0)) = (1 - c \chi(c_u^{-1})) B_{1, \chi^{-1}}$. -/
theorem suStickelberger_smoothed_integral {m c : ℕ} [NeZero m] (hc_odd : Odd c)
    (hcm : Nat.Coprime c m) :
    let cu : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime c m).mpr hcm).unit
    suIntToRatAlg m (suStickelbergerSmooth m c) =
      (MonoidAlgebra.single (1 : (ZMod m)ˣ) (c : ℚ) -
        MonoidAlgebra.single cu (1 : ℚ)) * suStickelberger m ∧
    (MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) -
      MonoidAlgebra.single cu⁻¹ (c : ℚ)) * suStickelberger m =
      suIntToRatAlg m
        (-(MonoidAlgebra.single cu⁻¹ (1 : ℤ)) * suStickelbergerSmooth m c) ∧
    (∀ {K : Type*} [CommRing K] [Algebra ℚ K] (χ : DirichletCharacter K m),
      suStickelbergerEval χ
        ((MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) -
          MonoidAlgebra.single cu⁻¹ (c : ℚ)) * suStickelberger m) =
        (1 - (c : K) * χ ((cu⁻¹ : (ZMod m)ˣ) : ZMod m)) * klGenBernoulli 1 χ⁻¹) := by
  intro cu
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨k, rfl⟩ := hc_odd
  have h1 : suIntToRatAlg m (suStickelbergerSmooth m (2 * k + 1)) =
      (MonoidAlgebra.single (1 : (ZMod m)ˣ) ((2 * k + 1 : ℕ) : ℚ) -
        MonoidAlgebra.single cu (1 : ℚ)) * suStickelberger m := by
    ext g
    have hlhs : (suIntToRatAlg m (suStickelbergerSmooth m (2 * k + 1))).coeff g =
        (((2 * k + 1) * ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val / m : ℕ) : ℚ) - (k : ℚ) := by
      unfold suStickelbergerSmooth
      rw [map_sum]; simp_rw [suIntToRatAlg_single]
      rw [su_coeff_sum_inv, show (2 * k + 1 - 1) / 2 = k by omega,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [hlhs, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    unfold suStickelberger
    rw [su_coeff_single_mul_sum_inv, su_coeff_single_mul_sum_inv, mul_one, one_mul]
    set t : (ZMod m)ˣ := g⁻¹
    have hval_mul : (((t * cu : (ZMod m)ˣ) : ZMod m).val : ℕ) =
        ((2 * k + 1) * (t : ZMod m).val) % m := by
      rw [mul_comm t cu]; exact (su_val_mul_mod cu t rfl).symm
    have hdiv : ((2 * k + 1) * (t : ZMod m).val / m : ℕ) * m +
        ((2 * k + 1) * (t : ZMod m).val) % m = (2 * k + 1) * (t : ZMod m).val := by
      rw [mul_comm]; exact Nat.div_add_mod _ m
    have hdiv_q :
        (((2 * k + 1) * (t : ZMod m).val / m : ℕ) : ℚ) * (m : ℚ) +
          (((t * cu : (ZMod m)ˣ) : ZMod m).val : ℚ) =
        ((2 * k + 1 : ℕ) : ℚ) * ((t : ZMod m).val : ℚ) := by
      rw [hval_mul]; exact_mod_cast hdiv
    refine mul_right_cancel₀ hm0 ?_
    calc ((((2 * k + 1) * (t : ZMod m).val / m : ℕ) : ℚ) - (k : ℚ)) * (m : ℚ)
        = (((2 * k + 1) * (t : ZMod m).val / m : ℕ) : ℚ) * (m : ℚ) - (k : ℚ) * (m : ℚ) := by
          ring
      _ = ((2 * k + 1 : ℕ) : ℚ) * ((t : ZMod m).val : ℚ) -
            (((t * cu : (ZMod m)ˣ) : ZMod m).val : ℚ) - (k : ℚ) * (m : ℚ) := by
          linarith [hdiv_q]
      _ = (((2 * k + 1 : ℕ) : ℚ) * (((t : ZMod m).val : ℚ) / (m : ℚ) - 1 / 2) -
            ((((t * cu : (ZMod m)ˣ) : ZMod m).val : ℚ) / (m : ℚ) - 1 / 2)) * (m : ℚ) := by
          rw [show ((2 * k + 1 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 by push_cast; ring]
          field_simp [hm0]; ring
  have h2 : (MonoidAlgebra.single (1 : (ZMod m)ˣ) (1 : ℚ) -
        MonoidAlgebra.single cu⁻¹ ((2 * k + 1 : ℕ) : ℚ)) * suStickelberger m =
      suIntToRatAlg m
        (-(MonoidAlgebra.single cu⁻¹ (1 : ℤ)) * suStickelbergerSmooth m (2 * k + 1)) := by
    rw [map_mul, map_neg, suIntToRatAlg_single, Int.cast_one, h1, ← mul_assoc, neg_mul,
      mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      mul_one, inv_mul_cancel, one_mul, one_mul, neg_sub]
  refine ⟨h1, h2, fun {K} _ _ χ ↦ ?_⟩
  rw [map_mul, map_sub, suStickelbergerEval_single, suStickelbergerEval_single,
    su_stickelberger_eval_eq χ, map_one, map_natCast, one_mul, Units.val_one, map_one]

end StickelbergerElements

/-! ### 2. Brumer--Stark Elements, Gross--Koblitz Compatibility & Class-Group Annihilation -/

section BrumerStarkElements

/-- The explicit **Brumer--Stark / Jacobi-product element** $\eta_c(\chi) \in R$ for a prime $p$,
order $m$, smoothing integer $c$, and character $\chi : \mathbb{Z}/p\mathbb{Z} \to R$:
$$\eta_c(\chi) = \gamma_m(\chi)^{\lfloor c / m \rfloor} \cdot
  \prod_{j = 1}^{(c \bmod m) - 1} J(\chi, \chi^j).$$
When $E = \mathbb{Q}(\zeta_m)$ and $m \mid p - 1$, it satisfies
$\eta_c(\chi)^m \sigma_{c_u}(\gamma_m(\chi)) = \gamma_m(\chi)^c$ and generates the smoothed
Stickelberger ideal $\mathfrak{p}_1^{(c - \sigma_c)\theta_m^{\mathrm{raw}}(0)}$. -/
def suBrumerStarkElem {R : Type*} [CommRing R] (p m c : ℕ) [NeZero p]
    (χ : MulChar (ZMod p) R) : R :=
  gkGaussPow p m χ ^ (c / m) * ∏ j ∈ Ico 1 (c % m), jacobiSum χ (χ ^ j)

/-- For $c = 1$ and $m \ge 2$, the Brumer--Stark element $\eta_1(\chi)$ equals $1$. -/
@[simp] theorem suBrumerStarkElem_one {R : Type*} [CommRing R] (p m : ℕ) [NeZero p]
    (hm : 2 ≤ m) (χ : MulChar (ZMod p) R) :
    suBrumerStarkElem p m 1 χ = 1 := by
  unfold suBrumerStarkElem
  rw [Nat.div_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 1 < m),
    pow_zero, one_mul]
  simp

/-- **Gross--Koblitz Valuation Compatibility, Exact $\Gamma_p$-Product Formula, and Brumer--Stark
Class-Group Annihilation**:
for an odd prime $p$, $m \ge 3$ dividing $p - 1$, a cyclotomic number field $E / \mathbb{Q}$ of
order $m$, a character $\chi : (\mathbb{Z}/p\mathbb{Z}) \to \mathcal{O}_E$, an embedding
$\iota_1 : \mathcal{O}_E \to \mathbb{Z}_p$ with
$\iota_1(\chi(a)) \omega_p(a)^{(p - 1)/m} = 1$, and any $c \ge 1$ coprime to $m$, let
$\sigma_t = (\mathrm{autEquivPow}_E)^{-1}(t)$, $\iota_t = \iota_1 \circ \sigma_t$,
$\mathfrak{p}_t = \ker(\mathrm{toZMod} \circ \iota_t)$, and
$c_u = (c : (\mathbb{Z}/m\mathbb{Z})^\times)$. Then:
1. **Galois Equivariance of Primes**: $\sigma_{t^{-1}}(\mathfrak{p}_1) = \mathfrak{p}_t$ for
   every $t \in (\mathbb{Z}/m\mathbb{Z})^\times$.
2. **Exact $m$-th Power Relation**: $\eta_c(\chi)^m \cdot \sigma_{c_u}(\gamma_m(\chi)) =
   \gamma_m(\chi)^c$ in $\mathcal{O}_E$.
3. **Exact Gross--Koblitz $\Gamma_p$-Identity & Valuation Compatibility at ALL Primes above $p$**:
   in $\mathbb{Z}_p$,
   $\iota_t(\eta_c(\chi)) \cdot \Gamma_p((c_u t).\mathrm{val} / m) =
     (-1)^{c - 1} (-p)^{\lfloor c t / m \rfloor} \Gamma_p(t.\mathrm{val} / m)^c$
   and $\|\iota_t(\eta_c(\chi))\|_p = p^{-\lfloor c \cdot t.\mathrm{val} / m \rfloor}$.
4. **Brumer--Stark Prime-Ideal Factorization & Class-Group Annihilation**:
   $\mathrm{Ideal.span}\{\eta_c(\chi)\} =
     \prod_t \mathfrak{p}_t^{\lfloor c \cdot t.\mathrm{val} / m \rfloor}$
   and $\prod_t [\mathfrak{p}_t]^{\lfloor c \cdot t.\mathrm{val} / m \rfloor} = 1$ in
   $\mathrm{Cl}(\mathcal{O}_E)$.
5. **Anti-Unit Norm Factorization**:
   $\mathrm{Ideal.span}\{\eta_c(\chi) \cdot \sigma_{-1}(\eta_c(\chi))\} =
   \mathrm{Ideal.span}\{p^{c - 1}\}$. -/
theorem suBrumerStark_valuation_and_annihilation {p m c : ℕ} [Fact p.Prime] [NeZero m]
    (hp2 : p ≠ 2) (hm : 3 ≤ m) (hmdvd : m ∣ p - 1) (hc1 : 1 ≤ c) (hcm : Nat.Coprime c m)
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {m} ℚ E]
    (χ : MulChar (ZMod p) (𝓞 E)) (ι₁ : 𝓞 E →+* ℤ_[p])
    (hχ_emb : ∀ a : (ZMod p)ˣ,
      ι₁ (χ (a : ZMod p)) *
        (klTeichmuller p ((a : ZMod p).val : ℤ_[p])) ^ ((p - 1) / m) = 1) :
    let hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by omega)
    let σ : (ZMod m)ˣ → (𝓞 E →+* 𝓞 E) := fun t ↦
      NumberField.RingOfIntegers.mapRingHom
        ((IsCyclotomicExtension.autEquivPow E hirr).symm t : E →+* E)
    let ι : (ZMod m)ˣ → (𝓞 E →+* ℤ_[p]) := fun t ↦ ι₁.comp (σ t)
    let 𝔭 : (ZMod m)ˣ → Ideal (𝓞 E) := fun t ↦ RingHom.ker (PadicInt.toZMod.comp (ι t))
    let cu : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime c m).mpr hcm).unit
    have hmp : Nat.Coprime m p :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun hd ↦
        (Fact.out : p.Prime).not_dvd_one
          ((Nat.dvd_sub_iff_right (Fact.out : p.Prime).one_le dvd_rfl).mp
            (dvd_trans hd hmdvd))) |>.symm
    have h𝔭_ne0 : ∀ t : (ZMod m)ˣ, 𝔭 t ≠ 0 := fun t h0 ↦ by
      have hfac := gkStickelberger_prime_ideal_factorization hp2 (by omega) hmdvd E χ ι₁ hχ_emb
      have hnorm : Ideal.absNorm (𝔭 t) = p := (hfac.1 t).2
      rw [h0, show (0 : Ideal (𝓞 E)) = ⊥ from rfl, Ideal.absNorm_bot] at hnorm
      exact (Fact.out : p.Prime).ne_zero hnorm.symm
    (∀ t : (ZMod m)ˣ, Ideal.map (σ t⁻¹) (𝔭 1) = 𝔭 t) ∧
    (suBrumerStarkElem p m c χ ^ m * σ cu (gkGaussPow p m χ) = gkGaussPow p m χ ^ c) ∧
    (∀ t : (ZMod m)ˣ,
      ι t (suBrumerStarkElem p m c χ) *
          gkPadicGamma p (gkDivCoprime p ((cu * t : (ZMod m)ˣ) : ZMod m).val m hmp) =
        (-1 : ℤ_[p]) ^ (c - 1) * (-(p : ℤ_[p])) ^ (c * (t : ZMod m).val / m) *
          gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) ^ c ∧
      ‖ι t (suBrumerStarkElem p m c χ)‖ =
        (p : ℝ) ^ (-((c * (t : ZMod m).val / m : ℕ) : ℤ))) ∧
    (Ideal.span {suBrumerStarkElem p m c χ} =
      ∏ t : (ZMod m)ˣ, 𝔭 t ^ (c * (t : ZMod m).val / m)) ∧
    (∏ t : (ZMod m)ˣ,
      ClassGroup.mk0 ⟨𝔭 t, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔭_ne0 t)⟩ ^
        (c * (t : ZMod m).val / m) = 1) ∧
    (Ideal.span {suBrumerStarkElem p m c χ * σ (-1) (suBrumerStarkElem p m c χ)} =
      Ideal.span {(p : 𝓞 E) ^ (c - 1)}) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  intro hirr σ ι 𝔭 cu hmp h𝔭_ne0
  have hstick := gkStickelberger_prime_ideal_factorization hp2 (by omega) hmdvd E χ ι₁ hχ_emb
  have hι₁_inj : Function.Injective ι₁ := by
    rw [RingHom.injective_iff_ker_eq_bot]; by_contra hne
    have hpos : 0 < Ideal.absNorm (RingHom.ker ι₁) :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hne)
    have hmem : ((Ideal.absNorm (RingHom.ker ι₁) : ℕ) : 𝓞 E) ∈ RingHom.ker ι₁ :=
      Ideal.absNorm_mem (RingHom.ker ι₁)
    rw [RingHom.mem_ker, map_natCast] at hmem
    exact hpos.ne' (Nat.cast_eq_zero.mp hmem)
  have hσ_mul : ∀ (s t : (ZMod m)ˣ) (x : 𝓞 E), σ s (σ t x) = σ (s * t) x := fun s t x ↦ by
    apply Subtype.ext
    change ((IsCyclotomicExtension.autEquivPow E hirr).symm s)
      (((IsCyclotomicExtension.autEquivPow E hirr).symm t) (x : E)) =
      ((IsCyclotomicExtension.autEquivPow E hirr).symm (s * t)) (x : E)
    rw [map_mul]; rfl
  have hσ_one : ∀ x : 𝓞 E, σ 1 x = x := fun x ↦ Subtype.ext (by
    change ((IsCyclotomicExtension.autEquivPow E hirr).symm 1) (x : E) = (x : E)
    rw [map_one]; rfl)
  have hmap_𝔭 : ∀ s t : (ZMod m)ˣ, Ideal.map (σ s) (𝔭 t) = 𝔭 (t * s⁻¹) := fun s t ↦ by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) fun y hy ↦ ?_
    · change PadicInt.toZMod (ι₁ (σ (t * s⁻¹) (σ s x))) = 0
      rw [hσ_mul, mul_assoc, inv_mul_cancel, mul_one]; exact hx
    · have hpre : σ s⁻¹ y ∈ 𝔭 t := by
        change PadicInt.toZMod (ι₁ (σ t (σ s⁻¹ y))) = 0; rw [hσ_mul]; exact hy
      have hyeq : σ s (σ s⁻¹ y) = y := by rw [hσ_mul, mul_inv_cancel, hσ_one]
      rw [← hyeq]; exact Ideal.mem_map_of_mem (σ s) hpre
  have hgal_eq : ∀ t : (ZMod m)ˣ, Ideal.map (σ t⁻¹) (𝔭 1) = 𝔭 t := fun t ↦ by
    rw [hmap_𝔭, inv_inv, one_mul]
  have hχ_pow : ∀ a : (ZMod p)ˣ, χ (a : ZMod p) ^ m = 1 := fun a ↦ by
    apply hι₁_inj; rw [map_pow, map_one]
    have hmul := congrArg (· ^ m) (hχ_emb a)
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hmdvd, su_teich_pow_pred hp2 a.ne_zero,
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
  set r : ℕ := c % m
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
    have hdvd : m ∣ c := Nat.dvd_of_mod_eq_zero h0
    have hle := Nat.le_of_dvd one_pos (hcm.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    omega
  have hr_lt : r < m := Nat.mod_lt c (by omega)
  have hbt_le : ∀ t : (ZMod m)ˣ, (t : ZMod m).val * ((p - 1) / m) ≤ p - 2 := fun t ↦ by
    have h1 : (t : ZMod m).val * ((p - 1) / m) ≤ (m - 1) * ((p - 1) / m) :=
      Nat.mul_le_mul_right _ (by have := ZMod.val_lt (t : ZMod m); omega)
    have h2 : m * ((p - 1) / m) = p - 1 := Nat.mul_div_cancel' hmdvd
    have h3 : 1 ≤ (p - 1) / m := Nat.div_pos (Nat.le_of_dvd hp1 hmdvd) (by omega)
    have h4 : (m - 1) * ((p - 1) / m) = p - 1 - (p - 1) / m := by rw [Nat.sub_mul, one_mul, h2]
    omega
  have hdiv_eq : ∀ t : (ZMod m)ˣ,
      gkDivPred p ((t : ZMod m).val * ((p - 1) / m)) =
        gkDivCoprime p (t : ZMod m).val m hmp := fun t ↦ by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp1.ne' : ((p - 1 : ℕ) : ℤ_[p]) ≠ 0) ?_
    rw [gkDivPred_mul,
      show ((p - 1 : ℕ) : ℤ_[p]) = (((p - 1) / m : ℕ) : ℤ_[p]) * ((m : ℕ) : ℤ_[p]) by
        rw [← Nat.cast_mul, mul_comm, Nat.mul_div_cancel' hmdvd],
      mul_assoc, gkDivCoprime_mul, ← Nat.cast_mul, mul_comm]
  have hη_gauss : ∀ (t : (ZMod m)ˣ) (π : ℂ_[p]) (hπ : π ^ (p - 1) = -(p : ℂ_[p])),
      let ft : 𝓞 E →+* ℂ_[p] :=
        (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι t))
      let ψπ := gkDworkAddChar p hp2 π hπ
      ft (suBrumerStarkElem p m c χ) *
          gaussSum ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^
            (((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m))) ψπ =
        gaussSum ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^
          ((t : ZMod m).val * ((p - 1) / m))) ψπ ^ c := by
    intro t π hπ ft ψπ
    set ηt : MulChar (ZMod p) ℂ_[p] := χ.ringHomComp ft
    have hηt_eq : ηt = (gkTeichChar p hp2 ℂ_[p])⁻¹ ^ ((t : ZMod m).val * ((p - 1) / m)) :=
      hchar_t t
    have hord : orderOf ηt = m := by
      rw [hηt_eq]; exact su_teich_orderOf hp2 (by omega) hmdvd (ZMod.val_coe_unit_coprime t)
    have hprim : ψπ.IsPrimitive := (gkDworkAddChar_apply hp2 hπ 0).2.2
    have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
        gaussSum (ηt ^ k) ψπ * ∏ j ∈ Ico 1 k, jacobiSum ηt (ηt ^ j) =
          gaussSum ηt ψπ ^ k := by
      intro k hk1 hkm
      obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
      induction s with
      | zero => simp
      | succ u ih =>
        have hne : ηt * ηt ^ (u + 1) ≠ 1 := by
          rw [← pow_succ']; intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hord] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        rw [show Ico 1 (u + 2) = insert (u + 1) (Ico 1 (u + 1)) by
            ext j; simp only [mem_Ico, mem_insert]; omega,
          Finset.prod_insert (by simp), ← mul_assoc,
          show ηt ^ (u + 2) = ηt * ηt ^ (u + 1) by rw [pow_succ'],
          jacobiSum_mul_nontrivial hne ψπ, mul_assoc, ih (by omega) (by omega), ← pow_succ']
    have hft_η : ft (suBrumerStarkElem p m c χ) =
        gaussSum ηt ψπ ^ (m * (c / m)) * ∏ j ∈ Ico 1 r, jacobiSum ηt (ηt ^ j) := by
      unfold suBrumerStarkElem
      rw [map_mul, map_pow, gkGaussPow_map_eq_gaussSum_pow (by omega) ft χ hord hprim,
        ← pow_mul, map_prod]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← jacobiSum_ringHomComp]; congr 1
      ext a
      rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe, MulChar.pow_apply_coe, map_pow,
        MulChar.ringHomComp_apply]
    have hηt_r : ηt ^ r = (gkTeichChar p hp2 ℂ_[p])⁻¹ ^
        (((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m)) := by
      have hω_pow1 : (gkTeichChar p hp2 ℂ_[p])⁻¹ ^ (p - 1) = 1 := by
        ext a
        rw [MulChar.pow_apply_coe, MulChar.one_apply a.isUnit]
        have hinv : (gkTeichChar p hp2 ℂ_[p])⁻¹ (a : ZMod p) *
            gkTeichChar p hp2 ℂ_[p] (a : ZMod p) = 1 := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit]
        have h1 : gkTeichChar p hp2 ℂ_[p] (a : ZMod p) ^ (p - 1) = 1 := by
          rw [gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow, su_teich_pow_pred hp2 a.ne_zero,
            PadicInt.coe_one, map_one]
        have hmul := congrArg (· ^ (p - 1)) hinv
        rw [mul_pow, h1, mul_one, one_pow] at hmul; exact hmul
      have hrt_mod : r * (t : ZMod m).val % m = ((cu * t : (ZMod m)ˣ) : ZMod m).val :=
        su_val_mul_mod cu t (ZMod.natCast_mod c m).symm
      have hrt_eq : (t : ZMod m).val * ((p - 1) / m) * r =
          (r * (t : ZMod m).val / m) * (p - 1) +
            ((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m) := by
        have hd := Nat.div_add_mod (r * (t : ZMod m).val) m
        rw [hrt_mod] at hd
        have h1 := congrArg (· * ((p - 1) / m)) hd
        simp only [add_mul] at h1
        rw [mul_right_comm m, Nat.mul_div_cancel' hmdvd, mul_comm (p - 1)] at h1
        linarith
      rw [hηt_eq, ← pow_mul, hrt_eq, pow_add, mul_comm _ (p - 1), pow_mul, hω_pow1,
        one_pow, one_mul]
    rw [hft_η, mul_assoc, mul_comm (∏ j ∈ Ico 1 r, _), ← hηt_r,
      hrec r hr_pos (by omega), ← pow_add, Nat.div_add_mod c m, hηt_eq]
  have hgk_and_norm : ∀ t : (ZMod m)ˣ,
      ι t (suBrumerStarkElem p m c χ) *
          gkPadicGamma p (gkDivCoprime p ((cu * t : (ZMod m)ˣ) : ZMod m).val m hmp) =
        (-1 : ℤ_[p]) ^ (c - 1) * (-(p : ℤ_[p])) ^ (c * (t : ZMod m).val / m) *
          gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) ^ c ∧
      ‖ι t (suBrumerStarkElem p m c χ)‖ =
        (p : ℝ) ^ (-((c * (t : ZMod m).val / m : ℕ) : ℤ)) := by
    intro t
    obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
    have hπ_ne : π ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hp1.ne'] at hπ
      exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hπ.symm
    have hEq := hη_gauss t π hπ
    dsimp only at hEq
    rw [gkGrossKoblitz hp2 hπ _ (hbt_le (cu * t)), gkGrossKoblitz hp2 hπ _ (hbt_le t),
      hdiv_eq (cu * t), hdiv_eq t] at hEq
    have hct_mod : c * (t : ZMod m).val % m = ((cu * t : (ZMod m)ˣ) : ZMod m).val :=
      su_val_mul_mod cu t rfl
    have hpow_eq : (t : ZMod m).val * ((p - 1) / m) * c =
        ((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m) +
          (p - 1) * (c * (t : ZMod m).val / m) := by
      have hd := Nat.div_add_mod (c * (t : ZMod m).val) m
      rw [hct_mod] at hd
      have h1 := congrArg (· * ((p - 1) / m)) hd
      simp only [add_mul] at h1
      rw [mul_right_comm m, Nat.mul_div_cancel' hmdvd] at h1
      linarith
    have hpi_fac : π ^ ((t : ZMod m).val * ((p - 1) / m) * c) =
        π ^ (((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m)) *
          (-(p : ℂ_[p])) ^ (c * (t : ZMod m).val / m) := by
      rw [hpow_eq, pow_add]; congr 1; rw [pow_mul, hπ]
    have hneg_fac : (-π ^ ((t : ZMod m).val * ((p - 1) / m)) *
        algebraMap ℚ_[p] ℂ_[p]
          (gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) : ℚ_[p])) ^ c =
        (-π ^ (((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m))) *
          ((-1 : ℂ_[p]) ^ (c - 1) * (-(p : ℂ_[p])) ^ (c * (t : ZMod m).val / m) *
            algebraMap ℚ_[p] ℂ_[p]
              (gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) : ℚ_[p]) ^ c) := by
      have hm1 : (-1 : ℂ_[p]) ^ c = -((-1 : ℂ_[p]) ^ (c - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hc1, pow_succ']
        rw [neg_one_mul]
      rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul, hpi_fac, hm1]; ring
    rw [hneg_fac] at hEq
    simp only [RingHom.comp_apply, PadicInt.Coe.ringHom_apply] at hEq
    have hℂp : algebraMap ℚ_[p] ℂ_[p]
          ((ι t (suBrumerStarkElem p m c χ) *
            gkPadicGamma p
              (gkDivCoprime p ((cu * t : (ZMod m)ˣ) : ZMod m).val m hmp) : ℤ_[p]) : ℚ_[p]) =
        algebraMap ℚ_[p] ℂ_[p]
          (((-1 : ℤ_[p]) ^ (c - 1) * (-(p : ℤ_[p])) ^ (c * (t : ZMod m).val / m) *
            gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) ^ c : ℤ_[p]) : ℚ_[p]) := by
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one,
        PadicInt.coe_natCast, map_mul, map_pow, map_neg, map_one, map_natCast]
      exact mul_left_cancel₀
        (neg_ne_zero.mpr (pow_ne_zero (((cu * t : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m)) hπ_ne))
        (by linear_combination hEq)
    have hℤp : ι t (suBrumerStarkElem p m c χ) *
          gkPadicGamma p (gkDivCoprime p ((cu * t : (ZMod m)ˣ) : ZMod m).val m hmp) =
        (-1 : ℤ_[p]) ^ (c - 1) * (-(p : ℤ_[p])) ^ (c * (t : ZMod m).val / m) *
          gkPadicGamma p (gkDivCoprime p (t : ZMod m).val m hmp) ^ c :=
      Subtype.val_injective ((algebraMap ℚ_[p] ℂ_[p]).injective hℂp)
    refine ⟨hℤp, ?_⟩
    have hn := congrArg norm hℤp
    rw [norm_mul, (gkPadicGamma_props hp2).2.1 _, mul_one, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_neg, PadicInt.norm_p, norm_pow,
      (gkPadicGamma_props hp2).2.1 _, one_pow, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg] at hn
    exact hn
  have hpow_rel :
      suBrumerStarkElem p m c χ ^ m * σ cu (gkGaussPow p m χ) = gkGaussPow p m χ ^ c := by
    apply hι₁_inj; apply Subtype.val_injective; apply (algebraMap ℚ_[p] ℂ_[p]).injective
    obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
    set f1 : 𝓞 E →+* ℂ_[p] :=
      (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι 1))
    set fcu : 𝓞 E →+* ℂ_[p] :=
      (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom.comp (ι cu))
    have hι1 : ι 1 = ι₁ := by ext x; simp [ι, hσ_one]
    have hord1 : orderOf (χ.ringHomComp f1) = m := by
      rw [hchar_t 1]; exact su_teich_orderOf hp2 (by omega) hmdvd (ZMod.val_coe_unit_coprime 1)
    have hord_cu : orderOf (χ.ringHomComp fcu) = m := by
      rw [hchar_t cu]; exact su_teich_orderOf hp2 (by omega) hmdvd (ZMod.val_coe_unit_coprime cu)
    have hprim := (gkDworkAddChar_apply hp2 hπ 0).2.2
    have h1 := hη_gauss 1 π hπ
    dsimp only at h1; rw [mul_one] at h1
    set g1 := gaussSum ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^
      (((1 : (ZMod m)ˣ) : ZMod m).val * ((p - 1) / m))) (gkDworkAddChar p hp2 π hπ)
    set gcu := gaussSum ((gkTeichChar p hp2 ℂ_[p])⁻¹ ^
      ((cu : ZMod m).val * ((p - 1) / m))) (gkDworkAddChar p hp2 π hπ)
    have h1m : f1 (suBrumerStarkElem p m c χ) ^ m * gcu ^ m = (g1 ^ m) ^ c := by
      have hpow := congrArg (· ^ m) h1
      rw [mul_pow] at hpow
      simpa [f1, g1, gcu, ← pow_mul, mul_comm c m] using hpow
    have hg1 : f1 (gkGaussPow p m χ) = g1 ^ m := by
      dsimp only [g1]; rw [← hchar_t 1]
      exact gkGaussPow_map_eq_gaussSum_pow (by omega) f1 χ hord1 hprim
    have hgcu : fcu (gkGaussPow p m χ) = gcu ^ m := by
      dsimp only [gcu]; rw [← hchar_t cu]
      exact gkGaussPow_map_eq_gaussSum_pow (by omega) fcu χ hord_cu hprim
    have hmap_lhs : algebraMap ℚ_[p] ℂ_[p]
          ((ι₁ (suBrumerStarkElem p m c χ ^ m *
            σ cu (gkGaussPow p m χ)) : ℤ_[p]) : ℚ_[p]) =
        f1 (suBrumerStarkElem p m c χ) ^ m * fcu (gkGaussPow p m χ) := by
      rw [← hι1, map_mul, map_pow, PadicInt.coe_mul, PadicInt.coe_pow, map_mul, map_pow]
      congr 1; simp [fcu, ι, hσ_one]
    have hmap_rhs :
        algebraMap ℚ_[p] ℂ_[p] ((ι₁ (gkGaussPow p m χ ^ c) : ℤ_[p]) : ℚ_[p]) =
        f1 (gkGaussPow p m χ) ^ c := by
      rw [← hι1, map_pow, PadicInt.coe_pow, map_pow]; rfl
    rw [hmap_lhs, hmap_rhs, hg1, hgcu]; exact h1m
  have hideal_fac : Ideal.span {suBrumerStarkElem p m c χ} =
      ∏ t : (ZMod m)ˣ, 𝔭 t ^ (c * (t : ZMod m).val / m) := by
    have hspan_pow := congrArg (fun x : 𝓞 E ↦ Ideal.span {x}) hpow_rel
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow] at hspan_pow
    have hstick_γ : Ideal.span {gkGaussPow p m χ} =
        ∏ t : (ZMod m)ˣ, 𝔭 t ^ (t : ZMod m).val := hstick.2.2.2.2
    have hmap_γ : Ideal.span {σ cu (gkGaussPow p m χ)} =
        ∏ s : (ZMod m)ˣ, 𝔭 s ^ ((cu * s : (ZMod m)ˣ) : ZMod m).val := by
      have h1 : Ideal.span {σ cu (gkGaussPow p m χ)} =
          Ideal.map (σ cu) (Ideal.span {gkGaussPow p m χ}) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [h1, hstick_γ, su_ideal_map_prod]
      simp_rw [Ideal.map_pow, hmap_𝔭]
      refine Finset.prod_bij (fun t _ ↦ t * cu⁻¹) (fun _ _ ↦ mem_univ _)
        (fun t₁ _ t₂ _ h ↦ mul_right_cancel h)
        (fun s _ ↦ ⟨cu * s, mem_univ _, by rw [mul_comm cu, mul_assoc, mul_inv_cancel, mul_one]⟩)
        fun t _ ↦ by rw [show cu * (t * cu⁻¹) = t by
          rw [mul_left_comm, mul_inv_cancel, mul_one]]
    rw [hmap_γ, hstick_γ, ← Finset.prod_pow] at hspan_pow
    have hrhs_split : ∏ t : (ZMod m)ˣ, (𝔭 t ^ (t : ZMod m).val) ^ c =
        (∏ t : (ZMod m)ˣ, 𝔭 t ^ (c * (t : ZMod m).val / m)) ^ m *
          ∏ s : (ZMod m)ˣ, 𝔭 s ^ ((cu * s : (ZMod m)ˣ) : ZMod m).val := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
      have hct_mod := su_val_mul_mod cu t rfl
      rw [mul_comm (t : ZMod m).val c, ← hct_mod, mul_comm _ m, Nat.div_add_mod]
    rw [hrhs_split] at hspan_pow
    have hprod_ne0 : (∏ s : (ZMod m)ˣ, 𝔭 s ^ ((cu * s : (ZMod m)ˣ) : ZMod m).val) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s _; exact pow_ne_zero _ (h𝔭_ne0 s)
    exact su_ideal_eq_of_pow_eq (by omega) (mul_right_cancel₀ hprod_ne0 hspan_pow)
  have hcl_ann : ∏ t : (ZMod m)ˣ,
      ClassGroup.mk0 ⟨𝔭 t, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔭_ne0 t)⟩ ^
        (c * (t : ZMod m).val / m) = 1 := by
    simp_rw [← map_pow]; rw [← map_prod]
    have hη_ne0 : suBrumerStarkElem p m c χ ≠ 0 := fun h0 ↦ by
      have hn := (hgk_and_norm 1).2
      rw [h0, map_zero, norm_zero] at hn
      exact absurd hn.symm (zpow_pos (by exact_mod_cast hp.pos) _).ne'
    have htop_ne : (⊤ : Ideal (𝓞 E)) ≠ 0 :=
      Ideal.one_eq_top (R := 𝓞 E) ▸ (one_ne_zero : (1 : Ideal (𝓞 E)) ≠ 0)
    have h1_eq : (1 : ClassGroup (𝓞 E)) =
        ClassGroup.mk0 ⟨⊤, mem_nonZeroDivisors_iff_ne_zero.mpr htop_ne⟩ := by
      have htop : (⟨⊤, mem_nonZeroDivisors_iff_ne_zero.mpr htop_ne⟩ : (Ideal (𝓞 E))⁰) = 1 :=
        Subtype.ext Ideal.one_eq_top.symm
      rw [htop, map_one]
    rw [h1_eq, ClassGroup.mk0_eq_mk0_iff]
    refine ⟨1, suBrumerStarkElem p m c χ, one_ne_zero, hη_ne0, ?_⟩
    have hval_prod : ((∏ t : (ZMod m)ˣ,
        (⟨𝔭 t, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔭_ne0 t)⟩ : (Ideal (𝓞 E))⁰) ^
          (c * (t : ZMod m).val / m) : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E)) =
        ∏ t : (ZMod m)ˣ, 𝔭 t ^ (c * (t : ZMod m).val / m) := by
      change (Submonoid.subtype _ (∏ t : (ZMod m)ˣ, _)) = _
      rw [map_prod]; refine Finset.prod_congr rfl fun t _ ↦ by rw [map_pow]; rfl
    rw [hval_prod, ← hideal_fac, Ideal.span_singleton_one, Ideal.top_mul, Ideal.mul_top]
  have hanti_unit : Ideal.span {suBrumerStarkElem p m c χ * σ (-1) (suBrumerStarkElem p m c χ)} =
      Ideal.span {(p : 𝓞 E) ^ (c - 1)} := by
    rw [← Ideal.span_singleton_mul_span_singleton,
      show Ideal.span {σ (-1) (suBrumerStarkElem p m c χ)} =
        Ideal.map (σ (-1)) (Ideal.span {suBrumerStarkElem p m c χ}) by
        rw [Ideal.map_span, Set.image_singleton],
      hideal_fac, su_ideal_map_prod]
    simp_rw [Ideal.map_pow, hmap_𝔭, inv_neg, inv_one, mul_neg_one]
    have hflip : ∏ t : (ZMod m)ˣ, 𝔭 (-t) ^ (c * (t : ZMod m).val / m) =
        ∏ t : (ZMod m)ˣ, 𝔭 t ^ (c * ((-t : (ZMod m)ˣ) : ZMod m).val / m) :=
      Finset.prod_bij (fun t _ ↦ -t) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun s _ ↦ ⟨-s, mem_univ _, neg_neg s⟩)
        fun t _ ↦ by rw [neg_neg]
    have hstick_p : (∏ t : (ZMod m)ˣ, 𝔭 t) = Ideal.span {(p : 𝓞 E)} := hstick.2.2.1
    rw [hflip, ← Finset.prod_mul_distrib, ← Ideal.span_singleton_pow, ← hstick_p,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [← pow_add]
    congr 1
    have h1 := Nat.div_add_mod (c * (t : ZMod m).val) m
    have h2 := Nat.div_add_mod (c * ((-t : (ZMod m)ˣ) : ZMod m).val) m
    have hmod1 := su_val_mul_mod cu t rfl
    have hmod2 : c * ((-t : (ZMod m)ˣ) : ZMod m).val % m =
        ((-(cu * t) : (ZMod m)ˣ) : ZMod m).val := by
      rw [show -(cu * t) = cu * (-t) by exact Units.ext (by simp)]; exact su_val_mul_mod cu (-t) rfl
    rw [hmod1] at h1; rw [hmod2, su_val_neg_unit hm (cu * t)] at h2
    have hsum_val : (t : ZMod m).val + ((-t : (ZMod m)ˣ) : ZMod m).val = m := by
      rw [su_val_neg_unit hm t]; exact Nat.add_sub_of_le (ZMod.val_lt _).le
    have hct_lt : ((cu * t : (ZMod m)ˣ) : ZMod m).val < m := ZMod.val_lt _
    have hmul_sum : m * (c * (t : ZMod m).val / m +
        c * ((-t : (ZMod m)ˣ) : ZMod m).val / m) = m * (c - 1) := by
      have htot : m * (c * (t : ZMod m).val / m) + m * (c * ((-t : (ZMod m)ˣ) : ZMod m).val / m) +
          m = m * c := by
        have : c * (t : ZMod m).val + c * ((-t : (ZMod m)ˣ) : ZMod m).val = m * c := by
          rw [← mul_add, hsum_val, mul_comm]
        omega
      have hmc : m ≤ m * c := Nat.le_mul_of_pos_right m hc1
      rw [mul_add, Nat.mul_sub, mul_one]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul_sum
  exact ⟨hgal_eq, hpow_rel, hgk_and_norm, hideal_fac, hcl_ann, hanti_unit⟩

end BrumerStarkElements

/-! ### 3. Cyclotomic $S$-Unit $p$-Adic Regulators and Class-Group Lower Bounds -/

section PadicRegulators

/-- The **$\chi$-component $p$-adic $S$-unit regulator** attached to a Dirichlet character
$\psi$ of modulus $d$ and a Galois-indexed $p$-adic unit family $u : (\mathbb{Z}/d\mathbb{Z})^\times
\to \mathbb{Z}_p$:
$$\mathrm{Reg}_p(\psi, u) = \sum_{a \in (\mathbb{Z}/d\mathbb{Z})^\times}
  \psi(a) \cdot \iota_K\bigl(\log_p(u(a))\bigr) \in K.$$ -/
def suPadicRegulator (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    {K : Type*} [CommRing K] [Algebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (u : (ZMod d)ˣ → ℤ_[p]) : K :=
  ∑ a : (ZMod d)ˣ, ψ (a : ZMod d) * algebraMap ℚ_[p] K (klPadicLog p hp2 (u a))

/-- The $p$-adic regulator of the trivial unit system $u \equiv 1$ vanishes. -/
@[simp] theorem suPadicRegulator_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    {K : Type*} [CommRing K] [Algebra ℚ_[p] K] (ψ : DirichletCharacter K d) :
    suPadicRegulator p hp2 ψ (fun _ ↦ 1) = 0 := by
  unfold suPadicRegulator
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [klPadicLog_eq, ite_eq_left norm_one,
    (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1),
    klPadicLogUnit_one, map_zero, mul_zero]

/-- **Gross--Stark / Ferrero--Greenberg Regulator-Derivative Identity**:
for an odd prime $p$, $d \ge 1$ coprime to $p$, a complete ultrametric normed field
$K / \mathbb{Q}_p$, an odd $\mathcal{O}_K$-valued character $\psi \pmod{d}$ with trivial zero
$\psi(p) = 1$ (which holds automatically whenever $d \mid p - 1$), and
$\chi = \psi_{d p} \cdot \omega_p$:
1. $L_p(0, \chi) = 0$ and $\lim_{s \to 0,\, s \neq 0} L_p(s, \chi) / s =
   \mathrm{Reg}_p(\psi, u_\Gamma)$ for the Morita--Gross--Koblitz unit system
   $u_\Gamma(a) = \Gamma_p(a.\mathrm{val} / d)$;
2. For any $c$ coprime to $d$ with $c_u = (c : (\mathbb{Z}/d\mathbb{Z})^\times)$, the smoothed
   Brumer--Stark unit system $u_c(a) = u_\Gamma(a)^c \cdot u_\Gamma(c_u a)^{-1}$ satisfies
   $\mathrm{Reg}_p(\psi, u_c) = (c - \psi(c_u^{-1})) \cdot \mathrm{Reg}_p(\psi, u_\Gamma)$. -/
theorem suGrossStark_regulator_eq_Lderiv {p d c : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hdp : Nat.Coprime d p) (hcd : Nat.Coprime c d)
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1) (hψ_odd : ψ (-1) = -1)
    (hψp : ψ (p : ZMod d) = 1) :
    let χ : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_right d p) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left p d) (gkTeichChar p hp2 K)
    have hχ_int : ∀ x, ‖χ x‖ ≤ 1 := fun x ↦ by
      rw [MulChar.mul_apply, norm_mul]
      have h1 : ‖DirichletCharacter.changeLevel (dvd_mul_right d p) ψ x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx]; exact hψ_int _
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      have h2 :
          ‖DirichletCharacter.changeLevel (dvd_mul_left p d)
            (gkTeichChar p hp2 K) x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx, gkTeichChar_apply, su_norm_padicInt]
          exact PadicInt.norm_le_one _
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    let uΓ : (ZMod d)ˣ → ℤ_[p] := fun a ↦
      gkPadicGamma p (gkDivCoprime p (a : ZMod d).val d hdp)
    let cu : (ZMod d)ˣ := ((ZMod.isUnit_iff_coprime c d).mpr hcd).unit
    let uc : (ZMod d)ˣ → ℤ_[p] := fun a ↦
      uΓ a ^ c * ((PadicInt.isUnit_iff.mpr
        ((gkPadicGamma_props hp2).2.1
          (gkDivCoprime p ((cu * a : (ZMod d)ˣ) : ZMod d).val d hdp))).unit⁻¹ : ℤ_[p]ˣ)
    klPadicL p hp2 χ hχ_int 0 = 0 ∧
    Tendsto (fun s : ℤ_[p] ↦
        klPadicL p hp2 χ hχ_int s / algebraMap ℚ_[p] K (s : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (suPadicRegulator p hp2 ψ uΓ)) ∧
    suPadicRegulator p hp2 ψ uc =
      ((c : K) - ψ ((cu⁻¹ : (ZMod d)ˣ) : ZMod d)) * suPadicRegulator p hp2 ψ uΓ := by
  intro χ hχ_int uΓ cu uc
  have hFG := gkFerreroGreenberg hp2 hdp ψ hψ_int hψ_odd
  have hL0 : klPadicL p hp2 χ hχ_int 0 = 0 := by rw [hFG.1, hψp, sub_self, neg_zero, zero_mul]
  have hreg_eq : (∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp)))) +
      (1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) =
      suPadicRegulator p hp2 ψ uΓ := by
    rw [hψp, sub_self, zero_mul, zero_mul, add_zero]
    have hrg : range d = insert 0 (Ico 1 d) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; have := NeZero.pos d; omega
    have hsum0 : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) =
        ∑ a ∈ range d, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) := by
      rw [hrg, Finset.sum_insert (by simp), Nat.cast_zero]
      have hd_gt1 : 1 < d := by
        by_contra hle; push Not at hle
        have hd1 : d = 1 := by have := NeZero.pos d; omega
        subst hd1
        have h1 : (-1 : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
        rw [h1, map_one] at hψ_odd
        exact absurd (by linear_combination hψ_odd : (2 : K) = 0) two_ne_zero
      have _ : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr hd_gt1.ne'
      rw [MulChar.map_zero, zero_mul, zero_add]
    rw [hsum0, su_sum_range_eq_sum_units]; unfold suPadicRegulator; rfl
  have hderiv : Tendsto (fun s : ℤ_[p] ↦
      klPadicL p hp2 χ hχ_int s / algebraMap ℚ_[p] K (s : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (suPadicRegulator p hp2 ψ uΓ)) := by
    have h2 := hFG.2
    rw [hreg_eq] at h2
    exact h2.congr fun s ↦ by rw [hL0, sub_zero]
  have huc : suPadicRegulator p hp2 ψ uc =
      ((c : K) - ψ ((cu⁻¹ : (ZMod d)ˣ) : ZMod d)) * suPadicRegulator p hp2 ψ uΓ := by
    unfold suPadicRegulator
    have hlog_uc : ∀ a : (ZMod d)ˣ,
        klPadicLog p hp2 (uc a) =
          (c : ℚ_[p]) * klPadicLog p hp2 (uΓ a) - klPadicLog p hp2 (uΓ (cu * a)) := by
      intro a
      set v : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr
        ((gkPadicGamma_props hp2).2.1
          (gkDivCoprime p ((cu * a : (ZMod d)ˣ) : ZMod d).val d hdp))).unit
      have hv_val : (v : ℤ_[p]) = uΓ (cu * a) := rfl
      have hv1 : ‖(v : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp v.isUnit
      have hvinv1 : ‖((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 :=
        PadicInt.isUnit_iff.mp v⁻¹.isUnit
      have hlog_inv : klPadicLog p hp2 ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
          -klPadicLog p hp2 (uΓ (cu * a)) := by
        have hsum := (klPadicLog_mul_and_continuous hp2).1 hv1 hvinv1
        rw [show (v : ℤ_[p]) * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 by
              rw [← Units.val_mul]; simp,
          klPadicLog_eq, ite_eq_left norm_one,
          (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1),
          klPadicLogUnit_one, hv_val] at hsum
        linear_combination -hsum
      have hu1 : ‖uΓ a‖ = 1 := (gkPadicGamma_props hp2).2.1 _
      have huc_val : uc a = uΓ a ^ c * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := rfl
      rw [huc_val, (klPadicLog_mul_and_continuous hp2).1 (by rw [norm_pow, hu1, one_pow]) hvinv1,
        su_padicLog_pow hp2 hu1 c, hlog_inv, sub_eq_add_neg]
    have hsplit : ∑ a : (ZMod d)ˣ, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (uc a)) =
        (c : K) * ∑ a : (ZMod d)ˣ, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (uΓ a)) -
        ∑ a : (ZMod d)ˣ, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (uΓ (cu * a))) := by
      simp_rw [hlog_uc, map_sub, map_mul, map_natCast, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hshift : ∑ a : (ZMod d)ˣ, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (uΓ (cu * a))) =
        ψ ((cu⁻¹ : (ZMod d)ˣ) : ZMod d) *
          ∑ b : (ZMod d)ˣ, ψ (b : ZMod d) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 (uΓ b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ cu * a) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ mul_left_cancel h) (fun b _ ↦ ⟨cu⁻¹ * b, mem_univ _, by group⟩)
        fun a _ ↦ ?_
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, show cu⁻¹ * (cu * a) = a by group]
    rw [hsplit, hshift]; ring
  exact ⟨hL0, hderiv, huc⟩

/-- **$p$-Adic Regulator Lower Bound and $\chi$-Component Class-Index Upper Bound**:
for an odd prime $p$, $d \ge 1$, an ultrametric normed field $K / \mathbb{Q}_p$, an
$\mathcal{O}_K$-valued character $\psi \pmod{d}$, $p$-unit systems
$u, v : (\mathbb{Z}/d\mathbb{Z})^\times \to \mathbb{Z}_p$ (`∀ a, ‖u a‖ = 1`), and an index
$h \ge 1$ satisfying a torsion-modulo power relation $v(a) = \zeta_a \cdot u(a)^h$ with
$\zeta_a^{p - 1} = 1$:
1. **Universal Upper Bound**: $\|\mathrm{Reg}_p(\psi, u)\| \le p^{-1}$;
2. **Exact Index Scaling**: $\mathrm{Reg}_p(\psi, v) = h \cdot \mathrm{Reg}_p(\psi, u)$;
3. **Regulator Lower Bound & $p$-Adic Index Cap**: whenever
   $p^{-r} \le \|\mathrm{Reg}_p(\psi, v)\|$, one has the explicit lower bound
   $p^{v_p(h) - r} \le \|\mathrm{Reg}_p(\psi, u)\|$, non-vanishing
   $\mathrm{Reg}_p(\psi, u) \ne 0$, and the $p$-adic class-index bound $v_p(h) + 1 \le r$. -/
theorem suClassGroup_regulator_lower_bound {p d h r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hh : 1 ≤ h) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1)
    (u v : (ZMod d)ˣ → ℤ_[p]) (hu : ∀ a, ‖u a‖ = 1)
    (hrel : ∀ a, ∃ ζ : ℤ_[p], ζ ^ (p - 1) = 1 ∧ v a = ζ * u a ^ h) :
    ‖suPadicRegulator p hp2 ψ u‖ ≤ (p : ℝ)⁻¹ ∧
    suPadicRegulator p hp2 ψ v = (h : K) * suPadicRegulator p hp2 ψ u ∧
    ((p : ℝ) ^ (-(r : ℤ)) ≤ ‖suPadicRegulator p hp2 ψ v‖ →
      (p : ℝ) ^ ((multiplicity p h : ℤ) - (r : ℤ)) ≤ ‖suPadicRegulator p hp2 ψ u‖ ∧
      suPadicRegulator p hp2 ψ u ≠ 0 ∧
      multiplicity p h + 1 ≤ r) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hub : ‖suPadicRegulator p hp2 ψ u‖ ≤ (p : ℝ)⁻¹ := by
    unfold suPadicRegulator
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_nonneg.mpr hp0.le)
      fun a _ ↦ ?_
    rw [norm_mul, norm_algebraMap', klPadicLog_eq, ite_eq_left (hu a),
      (klPadicLogUnit_props hp2).1 ((klDiamond_props hp2).2.1 (hu a))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ_int _)).trans
      ((klDiamond_props hp2).2.1 (hu a))
  have hscale : suPadicRegulator p hp2 ψ v = (h : K) * suPadicRegulator p hp2 ψ u := by
    unfold suPadicRegulator
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ⟨ζ, hζ_pow, hveq⟩ := hrel a
    have hζ1 := su_norm_one_of_pow_pred hζ_pow
    rw [hveq, (klPadicLog_mul_and_continuous hp2).1 hζ1 (by rw [norm_pow, hu a, one_pow]),
      su_padicLog_eq_zero_of_pow_pred hp2 hζ_pow, zero_add, su_padicLog_pow hp2 (hu a) h,
      map_mul, map_natCast]; ring
  refine ⟨hub, hscale, fun hlb ↦ ?_⟩
  have hh_norm : ‖(h : K)‖ = (p : ℝ) ^ (-(multiplicity p h : ℤ)) := by
    rw [show (h : K) = algebraMap ℚ_[p] K (h : ℚ_[p]) by simp, norm_algebraMap',
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega)),
      Padic.valuation_natCast]
  have hnorm_v : ‖suPadicRegulator p hp2 ψ v‖ =
      (p : ℝ) ^ (-(multiplicity p h : ℤ)) * ‖suPadicRegulator p hp2 ψ u‖ := by
    rw [hscale, norm_mul, hh_norm]
  have hp_pos_z : (0 : ℝ) < (p : ℝ) ^ (multiplicity p h : ℤ) := zpow_pos hp0 _
  have hreg_lb : (p : ℝ) ^ ((multiplicity p h : ℤ) - (r : ℤ)) ≤
      ‖suPadicRegulator p hp2 ψ u‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlb hp_pos_z.le
    rw [hnorm_v, ← mul_assoc,
      show (p : ℝ) ^ (multiplicity p h : ℤ) * (p : ℝ) ^ (-(multiplicity p h : ℤ)) = 1 by
        rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero],
      one_mul, ← zpow_add₀ hp0.ne', ← sub_eq_add_neg] at h1
    exact h1
  have hreg_ne : suPadicRegulator p hp2 ψ u ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hreg_lb
    exact absurd hreg_lb (not_le_of_gt (zpow_pos hp0 _))
  have hv_cap : multiplicity p h + 1 ≤ r := by
    have h1 : (p : ℝ) ^ ((multiplicity p h : ℤ) - (r : ℤ)) ≤ (p : ℝ) ^ (-1 : ℤ) := by
      simpa [zpow_neg_one] using hreg_lb.trans hub
    have h2 : ((multiplicity p h : ℤ) - (r : ℤ)) ≤ -1 :=
      (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.one_lt)).mp h1
    omega
  exact ⟨hreg_lb, hreg_ne, hv_cap⟩

/-- **Stickelberger $\chi$-Component Class-Group Vanishing Criterion**:
let $A$ be an additive abelian group carrying a $\mathbb{Z}[(\mathbb{Z}/m\mathbb{Z})^\times]$-module
structure, let $\varepsilon : (\mathbb{Z}/m\mathbb{Z})^\times \to \mathbb{Z}$ be a character
function, and let $x \in A$ lie in the $\varepsilon$-eigenspace
($[g] \cdot x = \varepsilon(g) \cdot x$) and be annihilated by the smoothed Stickelberger element
$\theta_{m, c}(0)$. Then the Stickelberger scalar
$N = \sum_{t \in (\mathbb{Z}/m\mathbb{Z})^\times}
  (\lfloor c \cdot t.\mathrm{val} / m \rfloor - \lfloor (c - 1) / 2 \rfloor) \varepsilon(t^{-1})
  \in \mathbb{Z}$
annihilates $x$ ($N \cdot x = 0$). In particular, if $p^k \cdot x = 0$ and $\gcd(|N|, p) = 1$,
then $x = 0$. -/
theorem suStickelberger_classGroup_vanishing {m c p k : ℕ} [NeZero m]
    {A : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℤ (ZMod m)ˣ) A]
    (ε : (ZMod m)ˣ → ℤ) (x : A)
    (heig : ∀ g : (ZMod m)ˣ, MonoidAlgebra.single g (1 : ℤ) • x = ε g • x)
    (hann : suStickelbergerSmooth m c • x = 0) :
    let N : ℤ := ∑ t : (ZMod m)ˣ,
      ((((c * (t : ZMod m).val) / m : ℕ) : ℤ) - (((c - 1) / 2 : ℕ) : ℤ)) * ε t⁻¹
    N • x = 0 ∧
    (p ^ k • x = 0 → Nat.Coprime N.natAbs p → x = 0) := by
  intro N
  have hNx : N • x = 0 := by
    have hsmul : suStickelbergerSmooth m c • x = N • x := by
      unfold suStickelbergerSmooth
      rw [Finset.sum_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      set coeff_t : ℤ := (((c * (t : ZMod m).val) / m : ℕ) : ℤ) - (((c - 1) / 2 : ℕ) : ℤ)
      have hsingle : MonoidAlgebra.single t⁻¹ coeff_t =
          coeff_t • MonoidAlgebra.single t⁻¹ (1 : ℤ) := by
        ext g
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [hsingle, smul_assoc, heig t⁻¹, mul_smul]
    rw [← hsmul, hann]
  refine ⟨hNx, fun hpk hcop ↦ ?_⟩
  have hcop_pk : Nat.Coprime N.natAbs (p ^ k) := hcop.pow_right k
  have hbez := Nat.gcd_eq_gcd_ab N.natAbs (p ^ k)
  rw [hcop_pk.gcd_eq_one, Nat.cast_one] at hbez
  have hN_abs : (N.natAbs : ℤ) • x = 0 := by
    rcases Int.natAbs_eq N with hpos | hneg
    · rw [← hpos]; exact hNx
    · have h1 : (N.natAbs : ℤ) = -N := by omega
      rw [h1, neg_smul, hNx, neg_zero]
  have hpk_z : ((p ^ k : ℕ) : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have h1x : (1 : ℤ) • x = 0 := by
    rw [hbez, add_smul, mul_comm (N.natAbs : ℤ), mul_comm ((p ^ k : ℕ) : ℤ),
      mul_smul, mul_smul, hN_abs, hpk_z, smul_zero, smul_zero, add_zero]
  simpa using h1x

end PadicRegulators

/-! ### 4. Ground Realization and Sharpness Checks ($E = \mathbb{Q}(i), p = 5$) -/

section GroundAndSharpness

/-- **Zero-Hypothesis Ground Realization ($m = 4, p = 5, c = 3, \psi = \chi_4$)**:
1. Stickelberger anti-invariance $(1 + [-1]) \theta_4(0) = 0$ and smoothing integrality
   $(3 - [3]) \theta_4(0) = -[1] + [3] \in \mathbb{Z}[(\mathbb{Z}/4\mathbb{Z})^\times]$;
2. Character evaluation $\mathrm{ev}_{\chi_4}(\theta_4(0)) = -1/2$;
3. Exact Gross--Stark identity $\mathrm{Reg}_5(\chi_4, u_\Gamma) = 2 \log_5(\Gamma_5(1/4)) =
   L_5'(0, \chi_4 \omega_5)$ and $\mathrm{Reg}_5(\chi_4, u_3) = 8 \log_5(\Gamma_5(1/4))$. -/
theorem suStarkUnit_ground_p5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ψ : DirichletCharacter ℚ_[5] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℚ_[5])
    let uΓ : (ZMod 4)ˣ → ℤ_[5] := fun a ↦
      gkPadicGamma 5 (gkDivCoprime 5 (a : ZMod 4).val 4 (by decide))
    let c3 : (ZMod 4)ˣ := ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)).unit
    let u3 : (ZMod 4)ˣ → ℤ_[5] := fun a ↦
      uΓ a ^ 3 * ((PadicInt.isUnit_iff.mpr ((gkPadicGamma_props (p := 5) (by decide)).2.1
        (gkDivCoprime 5 ((c3 * a : (ZMod 4)ˣ) : ZMod 4).val 4 (by decide)))).unit⁻¹ : ℤ_[5]ˣ)
    (MonoidAlgebra.single (1 : (ZMod 4)ˣ) (1 : ℚ) +
      MonoidAlgebra.single (-1 : (ZMod 4)ˣ) (1 : ℚ)) * suStickelberger 4 = 0 ∧
    (suStickelbergerSmooth 4 3).coeff (1 : (ZMod 4)ˣ) = -1 ∧
    (suStickelbergerSmooth 4 3).coeff (-1 : (ZMod 4)ˣ) = 1 ∧
    suStickelbergerEval ψ (suStickelberger 4) = -(1 / 2 : ℚ_[5]) ∧
    suPadicRegulator 5 (by decide) ψ uΓ =
      2 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) ∧
    suPadicRegulator 5 (by decide) ψ u3 =
      8 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
  intro _ ψ uΓ c3 u3
  have hanti : (MonoidAlgebra.single (1 : (ZMod 4)ˣ) (1 : ℚ) +
      MonoidAlgebra.single (-1 : (ZMod 4)ˣ) (1 : ℚ)) * suStickelberger 4 = 0 :=
    suStickelberger_anti_invariance_and_eval.{0, 0}.1 (by norm_num)
  have hsm1 : (suStickelbergerSmooth 4 3).coeff (1 : (ZMod 4)ˣ) = -1 := by
    rw [suStickelbergerSmooth_coeff]; decide
  have hsm3 : (suStickelbergerSmooth 4 3).coeff (-1 : (ZMod 4)ˣ) = 1 := by
    rw [suStickelbergerSmooth_coeff]; decide
  have huniv4 : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by decide
  have hψ1 : ψ ((1 : (ZMod 4)ˣ) : ZMod 4) = 1 := by
    change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℚ_[5]) = 1
    rw [show ZMod.χ₄ (1 : ZMod 4) = 1 by decide]; norm_num
  have hψm1 : ψ ((-1 : (ZMod 4)ˣ) : ZMod 4) = -1 := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℚ_[5]) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]; norm_num
  have hne4 : (1 : (ZMod 4)ˣ) ≠ (-1 : (ZMod 4)ˣ) := by decide
  have hv1 : ((1 : (ZMod 4)ˣ) : ZMod 4).val = 1 := by decide
  have hvm1 : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
  have heval4 : suStickelbergerEval ψ (suStickelberger 4) = -(1 / 2 : ℚ_[5]) := by
    unfold suStickelberger
    rw [map_sum, huniv4, Finset.sum_insert (by simpa using hne4), Finset.sum_singleton,
      suStickelbergerEval_single, suStickelbergerEval_single, inv_one, inv_neg, inv_one,
      hψ1, hψm1, hv1, hvm1]; norm_num
  have hdiv1 : gkDivCoprime 5 1 4 (by decide) = gkDivPred 5 1 :=
    mul_left_cancel₀ (by norm_num : ((4 : ℕ) : ℤ_[5]) ≠ 0) (by
      rw [gkDivCoprime_mul, show ((4 : ℕ) : ℤ_[5]) = ((5 - 1 : ℕ) : ℤ_[5]) by norm_num,
        gkDivPred_mul])
  have hdiv3 : gkDivCoprime 5 3 4 (by decide) = 1 - gkDivPred 5 1 :=
    mul_left_cancel₀ (by norm_num : ((4 : ℕ) : ℤ_[5]) ≠ 0) (by
      rw [gkDivCoprime_mul, mul_sub, mul_one,
        show ((4 : ℕ) : ℤ_[5]) = ((5 - 1 : ℕ) : ℤ_[5]) by norm_num, gkDivPred_mul]; norm_num)
  have hlog3 : klPadicLog 5 (by decide) (gkPadicGamma 5 (1 - gkDivPred 5 1)) =
      -klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
    have hsum := (klPadicLog_mul_and_continuous (p := 5) (by decide)).1
      ((gkPadicGamma_props (p := 5) (by decide)).2.1 (gkDivPred 5 1))
      ((gkPadicGamma_props (p := 5) (by decide)).2.1 (1 - gkDivPred 5 1))
    rw [gkGrossKoblitz_ground_p5.2.1, klPadicLog_eq, ite_eq_left norm_one,
      (klDiamond_props (p := 5) (by decide)).2.2.2.1 (by simp : ‖(1 : ℤ_[5]) - 1‖ < 1),
      klPadicLogUnit_one] at hsum
    linear_combination -hsum
  have hreg_uΓ : suPadicRegulator 5 (by decide) ψ uΓ =
      2 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
    unfold suPadicRegulator
    rw [huniv4, Finset.sum_insert (by simpa using hne4), Finset.sum_singleton, hψ1, hψm1]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, uΓ]
    rw [hv1, hvm1, hdiv1, hdiv3, hlog3]; ring
  have hψ_int : ∀ x : ZMod 4, ‖ψ x‖ ≤ 1 := fun x ↦ by
    change ‖((ZMod.χ₄ x : ℤ) : ℚ_[5])‖ ≤ 1
    rw [← PadicInt.coe_intCast, PadicInt.norm_coe]; exact PadicInt.norm_le_one (ZMod.χ₄ x : ℤ_[5])
  have hψ5 : ψ ((5 : ℕ) : ZMod 4) = 1 := by
    change ((ZMod.χ₄ ((5 : ℕ) : ZMod 4) : ℤ) : ℚ_[5]) = 1
    rw [show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 by decide]; norm_num
  have hGS := (suGrossStark_regulator_eq_Lderiv (p := 5) (d := 4) (c := 3) (by decide)
    (by decide) (by decide) ψ hψ_int hψm1 hψ5).2.2
  have hc3_eq : c3⁻¹ = (-1 : (ZMod 4)ˣ) := by
    rw [show c3 = (-1 : (ZMod 4)ˣ) from Units.ext (show (3 : ZMod 4) = -1 by decide),
      inv_neg, inv_one]
  have hreg_u3 : suPadicRegulator 5 (by decide) ψ u3 =
      8 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
    have hGS' : suPadicRegulator 5 (by decide) ψ u3 =
        ((3 : ℚ_[5]) - ψ ((c3⁻¹ : (ZMod 4)ˣ) : ZMod 4)) *
          suPadicRegulator 5 (by decide) ψ uΓ := by simpa only [Nat.cast_ofNat] using hGS
    rw [hGS', hc3_eq, hψm1, hreg_uΓ]; ring
  exact ⟨hanti, hsm1, hsm3, heval4, hreg_uΓ, hreg_u3⟩

/-- **Sharpness Checks ($p = 5$ Regulator Lower Bound, Index Non-Divisibility & Smoothing Parity)**:
1. Both $\|\mathrm{Reg}_5(\chi_4, u_\Gamma)\|_5 = 5^{-1} \neq 0$ and
   $\|\mathrm{Reg}_5(\chi_4, u_3)\|_5 = 5^{-1} \neq 0$;
2. For EVERY $p$-unit family $u : (\mathbb{Z}/4\mathbb{Z})^\times \to \mathbb{Z}_5^\times$ and
   index $h \ge 1$ satisfying $u_\Gamma(a) = \zeta_a \cdot u(a)^h$ ($\zeta_a^4 = 1$), one has
   $\|\mathrm{Reg}_5(\chi_4, u)\|_5 = 5^{-1}$ and $5 \nmid h$;
3. **Smoothing Parity Sharpness ($m = 5, c = 2$)**: when $c = 2$ is even (though coprime to $5$),
   the coefficient of $[1]$ in $(2 - [2]) \theta_5(0)$ is $-1/2 \notin \mathbb{Z}$, showing the
   oddness hypothesis in `suStickelberger_smoothed_integral` is sharp. -/
theorem suStarkUnit_sharpness_p5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ψ : DirichletCharacter ℚ_[5] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℚ_[5])
    let uΓ : (ZMod 4)ˣ → ℤ_[5] := fun a ↦
      gkPadicGamma 5 (gkDivCoprime 5 (a : ZMod 4).val 4 (by decide))
    let c2 : (ZMod 5)ˣ := ((ZMod.isUnit_iff_coprime 2 5).mpr (by decide)).unit
    ‖suPadicRegulator 5 (by decide) ψ uΓ‖ = (5 : ℝ)⁻¹ ∧
    (∀ (u : (ZMod 4)ˣ → ℤ_[5]) (h : ℕ), 1 ≤ h → (∀ a, ‖u a‖ = 1) →
      (∀ a, ∃ ζ : ℤ_[5], ζ ^ 4 = 1 ∧ uΓ a = ζ * u a ^ h) →
      ‖suPadicRegulator 5 (by decide) ψ u‖ = (5 : ℝ)⁻¹ ∧ ¬5 ∣ h) ∧
    (((MonoidAlgebra.single (1 : (ZMod 5)ˣ) (2 : ℚ) -
      MonoidAlgebra.single c2 (1 : ℚ)) * suStickelberger 5).coeff (1 : (ZMod 5)ˣ) = -1 / 2 ∧
      ∀ n : ℤ, (n : ℚ) ≠ -1 / 2) := by
  intro _ ψ uΓ c2
  have hnorm_uΓ : ‖suPadicRegulator 5 (by decide) ψ uΓ‖ = (5 : ℝ)⁻¹ := by
    rw [suStarkUnit_ground_p5.2.2.2.2.1]; exact gkGrossKoblitz_sharpness_p5.1
  have hψ_int : ∀ x : ZMod 4, ‖ψ x‖ ≤ 1 := fun x ↦ by
    change ‖((ZMod.χ₄ x : ℤ) : ℚ_[5])‖ ≤ 1
    rw [← PadicInt.coe_intCast, PadicInt.norm_coe]; exact PadicInt.norm_le_one (ZMod.χ₄ x : ℤ_[5])
  refine ⟨hnorm_uΓ, fun u h hh hu hrel ↦ ?_, ?_, fun n hn ↦ by
    have h2z : 2 * n = -1 := by exact_mod_cast (by linarith : (2 : ℚ) * (n : ℚ) = -1)
    omega⟩
  · have hbd := suClassGroup_regulator_lower_bound (p := 5) (d := 4) (h := h) (r := 1)
      (by decide) hh ψ hψ_int u uΓ hu hrel
    obtain ⟨hreg_lb, _, hm_cap⟩ := hbd.2.2 (by rw [hnorm_uΓ]; norm_num)
    have hm0 : multiplicity 5 h = 0 := by omega
    refine ⟨le_antisymm hbd.1 (by simpa [hm0, zpow_neg_one] using hreg_lb), fun hd ↦ ?_⟩
    have hfin : FiniteMultiplicity 5 h := FiniteMultiplicity.of_prime_left (by decide) (by omega)
    have h1 : 1 ≤ multiplicity 5 h :=
      FiniteMultiplicity.le_multiplicity_of_pow_dvd hfin (by simpa using hd)
    omega
  · rw [sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    unfold suStickelberger
    rw [su_coeff_single_mul_sum_inv, su_coeff_single_mul_sum_inv, inv_one, one_mul, one_mul,
      one_mul, show ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 by decide,
      show ((c2 : (ZMod 5)ˣ) : ZMod 5).val = 2 by decide]; norm_num

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
