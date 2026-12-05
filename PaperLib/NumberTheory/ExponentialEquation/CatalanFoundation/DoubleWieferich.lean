module

public import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.CasselsDivisibility
public import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.CyclotomicFactorization
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Mihăilescu's Double Wieferich Criterion for Catalan's Equation

Cyclotomic Frobenius congruences modulo $q^2$, Stickelberger linear independence modulo primes,
Mihăilescu's extra divisibility ($q^2 \mid x$, $p^2 \mid y$), and Mihăilescu's double Wieferich
criterion ($p^{q-1} \equiv 1 \pmod{q^2}$, $q^{p-1} \equiv 1 \pmod{p^2}$) for prime-exponent
Catalan solutions $x^p - y^q = 1$, proved under standard Lean axioms.
-/

public section

namespace CatalanFoundation

open NumberField IsCyclotomicExtension.Rat

private abbrev OK (p : ℕ) := 𝓞 (CyclotomicField p ℚ)

private abbrev GalP (p : ℕ) := Gal(CyclotomicField p ℚ/ℚ)

/-! ### 1. Double Wieferich Prime Pairs -/

/-- A pair of distinct primes `(p, q)` satisfying $p^{q-1} \equiv 1 \pmod{q^2}$ and
$q^{p-1} \equiv 1 \pmod{p^2}$. -/
@[expose] def IsDoubleWieferichPair (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧ q ^ (p - 1) ≡ 1 [MOD p ^ 2]

/-- Definitional unfolding of `IsDoubleWieferichPair`. -/
theorem isDoubleWieferichPair_def (p q : ℕ) :
    IsDoubleWieferichPair p q =
      (p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧ q ^ (p - 1) ≡ 1 [MOD p ^ 2]) :=
  rfl

/-- Logical characterization of `IsDoubleWieferichPair`. -/
@[simp, grind =] theorem isDoubleWieferichPair_iff (p q : ℕ) :
    IsDoubleWieferichPair p q ↔
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧ q ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
  Iff.rfl

/-- Symmetry of the double Wieferich relation. -/
theorem IsDoubleWieferichPair.symm {p q : ℕ} (h : IsDoubleWieferichPair p q) :
    IsDoubleWieferichPair q p := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-! ### 2. Cyclotomic Power Basis, Frobenius, and Mod-$q^2$ Congruence -/

section CyclotomicCongruences

private noncomputable abbrev ζ₀ (p : ℕ) [Fact p.Prime] : OK p :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger

private noncomputable abbrev galZMod (p : ℕ) [Fact p.Prime] : GalP p ≃* (ZMod p)ˣ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  galEquivZMod p (CyclotomicField p ℚ)

private noncomputable abbrev cyclotomicPB (p : ℕ) [Fact p.Prime] : PowerBasis ℤ (OK p) :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).integralPowerBasis

private lemma cyclotomicPB_gen (p : ℕ) [Fact p.Prime] : (cyclotomicPB p).gen = ζ₀ p := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact IsPrimitiveRoot.integralPowerBasis_gen _

private lemma cyclotomicPB_dim (p : ℕ) [hp : Fact p.Prime] : (cyclotomicPB p).dim = p - 1 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact (IsPrimitiveRoot.integralPowerBasis_dim _).trans (Nat.totient_prime hp.out)

private lemma zeta₀_pow_p {p : ℕ} [Fact p.Prime] : ζ₀ p ^ p = 1 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact NumberField.RingOfIntegers.coe_injective
    (by push_cast; exact (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).pow_eq_one)

private lemma zeta₀_pow_eq_one_of_dvd {p n : ℕ} [Fact p.Prime] (hdvd : p ∣ n) : ζ₀ p ^ n = 1 := by
  rcases hdvd with ⟨k, rfl⟩; rw [pow_mul, zeta₀_pow_p, one_pow]

private lemma gal_smul_intCast {p : ℕ} (σ : GalP p) (m : ℤ) : σ • (m : OK p) = (m : OK p) :=
  map_intCast (MulSemiringAction.toRingHom _ _ σ) m

private lemma intCast_mem_span_intCast_iff {p : ℕ} [hp : Fact p.Prime] (m n : ℤ) :
    (n : OK p) ∈ Ideal.span {(m : OK p)} ↔ m ∣ n := by
  constructor
  · intro hmem; rcases Ideal.mem_span_singleton.mp hmem with ⟨w, hw⟩
    set pb := cyclotomicPB p
    let i0 : Fin pb.dim := ⟨0, by rw [cyclotomicPB_dim]; have := hp.out.two_le; omega⟩
    have h1 : pb.basis.repr (n : OK p) i0 = n := by
      rw [show (n : OK p) = n • pb.basis i0 by simp [PowerBasis.basis_eq_pow, i0], map_zsmul,
        Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have h2 : pb.basis.repr ((m : OK p) * w) i0 = m * pb.basis.repr w i0 := by
      rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨pb.basis.repr w i0, by rw [← h1, hw, h2]⟩
  · rintro ⟨k, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨(k : OK p), by push_cast; rfl⟩

private lemma charP_quotient_span_nat {p q : ℕ} [Fact p.Prime] :
    CharP (OK p ⧸ Ideal.span {(q : OK p)}) q := by
  rw [charP_iff]; intro n
  rw [show ((n : OK p ⧸ Ideal.span {(q : OK p)}) = 0) ↔ (n : OK p) ∈ Ideal.span {(q : OK p)} by
      rw [show (n : OK p ⧸ Ideal.span {(q : OK p)}) =
        Ideal.Quotient.mk (Ideal.span {(q : OK p)}) (n : OK p) by simp,
        Ideal.Quotient.eq_zero_iff_mem],
    show (n : OK p) = ((n : ℤ) : OK p) by simp, show (q : OK p) = ((q : ℤ) : OK p) by simp,
    intCast_mem_span_intCast_iff]
  exact Int.ofNat_dvd

private def iterFrob {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] :
    ℕ → (R →+* R)
  | 0 => RingHom.id R
  | k + 1 => (frobenius R q).comp (iterFrob q k)

private lemma iterFrob_apply {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q]
    (k : ℕ) (x : R) : iterFrob q k x = x ^ (q ^ k) := by
  induction k with
  | zero => simp [iterFrob]
  | succ k ih => simp only [iterFrob, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, pow_succ]

private lemma one_add_mul_pow_sub_one_mem_span_sq {R : Type*} [CommRing R] (m : ℕ) (w : R) :
    (1 + (m : R) * w) ^ m - 1 ∈ Ideal.span {(m : R) ^ 2} := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  cases k with
  | zero => simp only [Nat.zero_add, pow_one, Nat.choose_one_right, Ideal.mem_span_singleton]
            exact ⟨w, by ring⟩
  | succ j =>
    rw [mul_pow, show (m : R) ^ (j + 2) = (m : R) ^ 2 * (m : R) ^ j by ring,
      Ideal.mem_span_singleton]
    exact ⟨(m : R) ^ j * w ^ (j + 2) * ↑(m.choose (j + 2)), by ring⟩

private lemma fermat_dvd_pow_sub_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hqp : q ≠ p) : p ∣ q ^ (p - 1) - 1 := by
  have hmod : q ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← Nat.totient_prime hp.out]
    exact Nat.ModEq.pow_totient ((Nat.coprime_primes hq.out hp.out).mpr hqp)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.out.pos)).mp hmod.symm

/-- **Cyclotomic Frobenius mod-$q^2$ congruence**: for distinct primes $p, q$ and
$\gamma \in \mathcal{O}_{\mathbb{Q}(\zeta_p)}$ coprime to $(q)$, we have
$(\gamma^q)^{q^{p-1}-1} \equiv 1 \pmod{q^2}$. -/
theorem pow_q_pow_sub_one_modEq_one_sq {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hqp : q ≠ p) {γ : 𝓞 (CyclotomicField p ℚ)}
    (hcop : IsCoprime (Ideal.span {γ}) (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))})) :
    (γ ^ q) ^ (q ^ (p - 1) - 1) - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  let I : Ideal (OK p) := Ideal.span {(q : OK p)}
  let R := OK p ⧸ I; let mk : OK p →+* R := Ideal.Quotient.mk I
  have : CharP R q := charP_quotient_span_nat
  let F : R →+* R := iterFrob q (p - 1)
  have hq1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.out.pos
  have hζ_fix : F (mk (ζ₀ p)) = mk (ζ₀ p) := by
    rw [iterFrob_apply, ← map_pow, show ζ₀ p ^ (q ^ (p - 1)) = ζ₀ p by
      rw [← Nat.sub_add_cancel hq1, pow_succ,
        zeta₀_pow_eq_one_of_dvd (fermat_dvd_pow_sub_one hqp), one_mul]]
  have hall_fix : ∀ a : OK p, F (mk a) = mk a := fun a ↦ by
    set pb := cyclotomicPB p
    have hrepr : a = ∑ i : Fin pb.dim, (pb.basis.repr a i : OK p) * (ζ₀ p) ^ (i : ℕ) := by
      conv_lhs => rw [← pb.basis.sum_repr a]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [zsmul_eq_mul, PowerBasis.basis_eq_pow, cyclotomicPB_gen]
    rw [hrepr, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_mul, map_intCast, map_intCast, map_pow, map_pow, hζ_fix]
  have hunit : IsUnit (mk γ) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    rcases Submodule.mem_sup.mp (show (1 : OK p) ∈ Ideal.span {γ} ⊔ I by rw [hcop]; trivial) with
      ⟨u, hu, v, hv, huv⟩
    rcases Ideal.mem_span_singleton.mp hu with ⟨a, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨mk a, ?_⟩
    have hmk := congrArg mk huv
    rwa [map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero] at hmk
  have hγ_mod_q : γ ^ (q ^ (p - 1) - 1) - 1 ∈ I := by
    have hfix := hall_fix γ; rw [iterFrob_apply, ← map_pow] at hfix
    have hmul : mk (γ ^ (q ^ (p - 1) - 1)) * mk γ = 1 * mk γ := by
      rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hq1, hfix, one_mul]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hunit.mul_right_cancel hmul, sub_self]
  rcases Ideal.mem_span_singleton.mp hγ_mod_q with ⟨w, hw⟩
  rw [← pow_mul, mul_comm, pow_mul, show γ ^ (q ^ (p - 1) - 1) = 1 + (q : OK p) * w by
    linear_combination hw, show ((q : ℤ) ^ 2 : OK p) = (q : OK p) ^ 2 by push_cast; rfl]
  exact one_add_mul_pow_sub_one_mem_span_sq q w

/-! ### 3. Linear Independence and Stickelberger Non-Vanishing -/

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- **Linear independence of $\{\zeta_p, \dots, \zeta_p^{p-1}\}$ modulo an integer**: if
$\sum_{i=0}^{p-2} c_i \zeta_p^{i+1} \in (m)$ in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$, then
$m \mid c_i$ for every $i$. -/
theorem dvd_coeff_of_sum_zeta_pow_mem_span {p : ℕ} [hp : Fact p.Prime]
    (m : ℤ) (c : Fin (p - 1) → ℤ)
    (hmem :
      have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
        CyclotomicField.isCyclotomicExtension p ℚ
      let ζ := (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
      ∑ i : Fin (p - 1), (c i : 𝓞 (CyclotomicField p ℚ)) * ζ ^ ((i : ℕ) + 1) ∈
        Ideal.span {(m : 𝓞 (CyclotomicField p ℚ))}) :
    ∀ i : Fin (p - 1), m ∣ c i := by
  dsimp only at hmem
  have hmul := Ideal.mul_mem_left _ (ζ₀ p ^ (p - 1)) hmem
  have hshift : ζ₀ p ^ (p - 1) *
      ∑ i : Fin (p - 1), (c i : OK p) * ζ₀ p ^ ((i : ℕ) + 1) =
      ∑ i : Fin (p - 1), (c i : OK p) * ζ₀ p ^ (i : ℕ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzp : ζ₀ p ^ (p - 1) * ζ₀ p = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, zeta₀_pow_p]
    calc ζ₀ p ^ (p - 1) * ((c i : OK p) * ζ₀ p ^ ((i : ℕ) + 1))
        = (c i : OK p) * ((ζ₀ p ^ (p - 1) * ζ₀ p) * ζ₀ p ^ (i : ℕ)) := by rw [pow_succ]; ring
      _ = (c i : OK p) * ζ₀ p ^ (i : ℕ) := by rw [hzp, one_mul]
  rw [hshift, Ideal.mem_span_singleton] at hmul; rcases hmul with ⟨w, hw⟩
  set pb := cyclotomicPB p; have hdim : pb.dim = p - 1 := cyclotomicPB_dim p
  have hcc : ∀ x : Fin (p - 1), Fin.cast hdim (Fin.cast hdim.symm x) = x := fun _ ↦ Fin.ext rfl
  intro i; let i' : Fin pb.dim := Fin.cast hdim.symm i
  have hsum_eq : ∑ j : Fin (p - 1), (c j : OK p) * ζ₀ p ^ (j : ℕ) =
      ∑ j : Fin pb.dim, c (Fin.cast hdim j) • pb.basis j :=
    Fintype.sum_equiv (finCongr hdim.symm) _ _ fun j ↦ by
      simp only [PowerBasis.basis_eq_pow, pb, cyclotomicPB_gen, zsmul_eq_mul, finCongr_apply,
        Fin.val_cast, hcc]
  have hrepr : pb.basis.repr (∑ j : Fin pb.dim, c (Fin.cast hdim j) • pb.basis j) i' = c i := by
    rw [map_sum, finsupp_finset_sum_apply]
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, i', hcc]
  have hw_repr : pb.basis.repr ((m : OK p) * w) i' = m * pb.basis.repr w i' := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨pb.basis.repr w i', by rw [← hrepr, ← hsum_eq, hw, hw_repr]⟩

private noncomputable abbrev conjGal (p : ℕ) [Fact p.Prime] : GalP p :=
  (galZMod p).symm (-1)

private lemma cyclotomicComplexConj_smul_zeta {p : ℕ} [hp : Fact p.Prime] :
    conjGal p • ζ₀ p = ζ₀ p ^ (p - 1) := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have h1 := galEquivZMod_smul_of_pow_eq p (CyclotomicField p ℚ)
    (conjGal p) zeta₀_pow_p
  have hval : ((galZMod p (conjGal p) : (ZMod p)ˣ) : ZMod p).val =
      p - 1 := by
    rw [conjGal, MulEquiv.apply_symm_apply]
    change (-1 : ZMod p).val = p - 1
    rcases Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero with ⟨k, rfl⟩
    exact ZMod.val_neg_one k
  exact h1.trans (congrArg (ζ₀ p ^ ·) hval)

private lemma cyclotomicComplexConj_mul_self {p : ℕ} [Fact p.Prime] :
    conjGal p * conjGal p = 1 := by
  apply (galZMod p).injective
  rw [map_mul, conjGal, MulEquiv.apply_symm_apply, map_one]; simp

private lemma gal_mul_comm {p : ℕ} [Fact p.Prime] (σ τ : GalP p) : σ * τ = τ * σ :=
  (galZMod p).injective (by rw [map_mul, map_mul, mul_comm])

private lemma val_galZMod_pos {p : ℕ} [Fact p.Prime] (τ : GalP p) :
    0 < ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val :=
  Nat.pos_of_ne_zero fun h0 ↦ Units.ne_zero (galZMod p τ) ((ZMod.val_eq_zero _).mp h0)

private lemma stickelberger_diff_sum_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ c : Fin (p - 1) → ℤ, (∀ i, c i = 1 ∨ c i = -1) ∧
      ∑ τ : GalP p,
        ((stickelbergerCoeff p 2 τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p - τ⁻¹ • ζ₀ p ^ (p - 1)) =
      ∑ i : Fin (p - 1), (c i : OK p) * ζ₀ p ^ ((i : ℕ) + 1) := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  set θ := stickelbergerCoeff p 2; set ι := conjGal p
  have hι2 : ι * ι = 1 := cyclotomicComplexConj_mul_self
  have hterm : ∀ τ : GalP p, τ⁻¹ • ζ₀ p ^ (p - 1) = (ι * τ)⁻¹ • ζ₀ p := fun τ ↦ by
    rw [← cyclotomicComplexConj_smul_zeta, smul_smul, mul_inv_rev,
      inv_eq_of_mul_eq_one_right hι2, gal_mul_comm]
  have hsum1 : ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p - τ⁻¹ • ζ₀ p ^ (p - 1)) =
      ∑ τ : GalP p, (((θ τ : ℤ) - (θ (ι * τ) : ℤ) : ℤ) : OK p) * (τ⁻¹ • ζ₀ p) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hterm]
    have hshift : ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * ((ι * τ)⁻¹ • ζ₀ p) =
        ∑ τ : GalP p, ((θ (ι * τ) : ℤ) : OK p) * (τ⁻¹ • ζ₀ p) :=
      Fintype.sum_equiv (Equiv.mulLeft ι) _ _ fun τ ↦ by
        change ((θ τ : ℤ) : OK p) * ((ι * τ)⁻¹ • ζ₀ p) =
          ((θ (ι * (ι * τ)) : ℤ) : OK p) * ((ι * τ)⁻¹ • ζ₀ p)
        rw [← mul_assoc, hι2, one_mul]
    rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by push_cast; ring
  let e : GalP p ≃ Fin (p - 1) :=
    { toFun := fun τ ↦ ⟨((galZMod p τ⁻¹ : (ZMod p)ˣ) : ZMod p).val - 1, by
        have := val_galZMod_pos τ⁻¹; have := ZMod.val_lt ((galZMod p τ⁻¹ : (ZMod p)ˣ) : ZMod p)
        omega⟩
      invFun := fun i ↦ ((galZMod p).symm (ZMod.unitOfCoprime ((i : ℕ) + 1) <|
        ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))).symm))⁻¹
      left_inv := fun τ ↦ by
        apply inv_injective; apply (galZMod p).injective; apply Units.ext
        simp only [inv_inv, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime]
        rw [Nat.sub_add_cancel (val_galZMod_pos τ⁻¹), ZMod.natCast_zmod_val]
      right_inv := fun i ↦ by
        ext; simp only [inv_inv, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime]
        rw [ZMod.val_natCast_of_lt (by omega : (i : ℕ) + 1 < p)]; omega }
  refine ⟨fun i ↦ (θ (e.symm i) : ℤ) - (θ (ι * e.symm i) : ℤ), fun i ↦ ?_, ?_⟩
  · dsimp only
    have hadd : θ (e.symm i) + θ (ι * e.symm i) = 1 :=
      stickelbergerCoeff_add_conj (p := p) (c := 2) (by omega) (by omega) (e.symm i)
    rcases stickelbergerCoeff_two_eq_zero_or_one (p := p) (e.symm i) with h0 | h1
    · right; change θ (e.symm i) = 0 at h0; omega
    · left; change θ (e.symm i) = 1 at h1; omega
  · rw [hsum1]; refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
    dsimp only; rw [Equiv.symm_apply_apply]; congr 1
    have hsm := galEquivZMod_smul_of_pow_eq p (CyclotomicField p ℚ) τ⁻¹ zeta₀_pow_p
    change τ⁻¹ • ζ₀ p = ζ₀ p ^ (((galZMod p τ⁻¹ : (ZMod p)ˣ) : ZMod p).val - 1 + 1)
    rw [Nat.sub_add_cancel (val_galZMod_pos τ⁻¹)]; exact hsm

private lemma dvd_of_mul_stickelberger_diff_mem_span {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (m k : ℤ)
    (hmem : (k : OK p) * ∑ τ : GalP p,
      ((stickelbergerCoeff p 2 τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p - τ⁻¹ • ζ₀ p ^ (p - 1)) ∈
      Ideal.span {(m : OK p)}) :
    m ∣ k := by
  obtain ⟨c, hc, hcsum⟩ := stickelberger_diff_sum_eq (p := p) hp3
  rw [hcsum, Finset.mul_sum] at hmem
  have hrew : ∑ i : Fin (p - 1), (k : OK p) * ((c i : OK p) * ζ₀ p ^ ((i : ℕ) + 1)) =
      ∑ i : Fin (p - 1), ((k * c i : ℤ) : OK p) * ζ₀ p ^ ((i : ℕ) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hrew] at hmem
  have hdvd := dvd_coeff_of_sum_zeta_pow_mem_span m (fun i ↦ k * c i) hmem ⟨0, by omega⟩
  rcases hc ⟨0, by omega⟩ with h1 | hneg
  · simpa [h1] using hdvd
  · simpa [hneg] using dvd_neg.mp (by simpa [hneg] using hdvd)

/-- **Stickelberger non-vanishing modulo primes**: for any odd prime $p \ge 3$ and any prime $q$,
the Stickelberger difference sum
$\sum_\tau \theta_2(\tau)(\tau^{-1}(\zeta_p) - \tau^{-1}(\zeta_p^{p-1}))$
does not lie in $(q) \subset \mathcal{O}_{\mathbb{Q}(\zeta_p)}$. -/
theorem stickelberger_diff_not_mem_span {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
    ∑ τ : Gal(CyclotomicField p ℚ/ℚ),
      ((stickelbergerCoeff p 2 τ : ℤ) : 𝓞 (CyclotomicField p ℚ)) *
        (τ⁻¹ • ζ - τ⁻¹ • ζ ^ (p - 1)) ∉
      Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))} := by
  dsimp only; intro hmem
  rw [show (q : OK p) = ((q : ℤ) : OK p) by simp] at hmem
  have h1 : (q : ℤ) ∣ 1 := dvd_of_mul_stickelberger_diff_mem_span hp3 (q : ℤ) 1
    (by simpa only [Int.cast_one, one_mul] using hmem)
  exact hq.out.not_dvd_one (Int.ofNat_dvd.mp h1)

/-! ### 4. Mihăilescu's Extra Divisibility Theorem ($q^2 \mid x$ and $p^2 \mid y$) -/

private lemma prod_one_sub_mul_mem_span_sq {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (x : R) (b : ι → R) :
    (∏ i ∈ s, (1 - x * b i)) - (1 - x * ∑ i ∈ s, b i) ∈ Ideal.span {x ^ 2} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rcases Ideal.mem_span_singleton.mp ih with ⟨w, hw⟩
    rw [show ∏ i ∈ s, (1 - x * b i) = (1 - x * ∑ i ∈ s, b i) + x ^ 2 * w by
      linear_combination hw, Ideal.mem_span_singleton]
    exact ⟨b a * ∑ i ∈ s, b i + (1 - x * b a) * w, by ring⟩

private lemma one_sub_mul_pow_mem_span_sq {R : Type*} [CommRing R] (x a : R) (n : ℕ) :
    (1 - x * a) ^ n - (1 - (n : R) * x * a) ∈ Ideal.span {x ^ 2} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Ideal.mem_span_singleton.mp ih with ⟨w, hw⟩
    rw [pow_succ (1 - x * a),
      show (1 - x * a) ^ n = (1 - (n : R) * x * a) + x ^ 2 * w by linear_combination hw,
      Ideal.mem_span_singleton]
    exact ⟨(n : R) * a ^ 2 + w * (1 - x * a), by push_cast; ring⟩

private lemma one_add_mul_pow_mem_span_sq {R : Type*} [CommRing R] (x a : R) (n : ℕ) :
    (1 + x * a) ^ n - (1 + (n : R) * x * a) ∈ Ideal.span {x ^ 2} := by
  simpa only [mul_neg, sub_neg_eq_add] using one_sub_mul_pow_mem_span_sq x (-a) n

private lemma isCoprime_smul_span_intCast {p : ℕ} (σ : GalP p) {β : OK p} {m : ℤ}
    (hcop : IsCoprime (Ideal.span {β}) (Ideal.span {(m : OK p)})) :
    IsCoprime (Ideal.span {σ • β}) (Ideal.span {(m : OK p)}) := by
  rw [Ideal.isCoprime_iff_sup_eq] at hcop ⊢
  have hfix : Ideal.map (MulSemiringAction.toRingHom _ _ σ) (Ideal.span {(m : OK p)}) =
      Ideal.span {(m : OK p)} := by rw [Ideal.map_span, Set.image_singleton, map_intCast]
  have hβ : Ideal.map (MulSemiringAction.toRingHom _ _ σ) (Ideal.span {β}) =
      Ideal.span {σ • β} := by rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [← hβ, ← hfix, ← Ideal.map_sup, hcop, Ideal.map_top]

private lemma galPow_theta2_linearize {p : ℕ} [Fact p.Prime] (x : ℤ) (z z_inv : OK p)
    (hinv : z * z_inv = 1) :
    let θ := stickelbergerCoeff p 2
    let T := Finset.univ.filter (fun τ : GalP p ↦ θ τ = 1)
    let u := ∏ τ ∈ T, (-(τ⁻¹ • z))
    let S := ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • z_inv)
    galPow θ ((x : OK p) - z) - u * (1 - (x : OK p) * S) ∈ Ideal.span {(x : OK p) ^ 2} := by
  dsimp only; set θ := stickelbergerCoeff p 2
  set T := Finset.univ.filter (fun τ : GalP p ↦ θ τ = 1)
  have hgal : galPow θ ((x : OK p) - z) =
      (∏ τ ∈ T, (-(τ⁻¹ • z))) * ∏ τ ∈ T, (1 - (x : OK p) * (τ⁻¹ • z_inv)) := by
    rw [galPow_def, ← Finset.prod_mul_distrib,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : GalP p ↦ θ τ = 1)]
    have hother : ∏ τ ∈ Finset.univ.filter (fun τ : GalP p ↦ ¬ θ τ = 1),
        (τ⁻¹ • ((x : OK p) - z)) ^ θ τ = 1 := Finset.prod_eq_one fun τ hτ ↦ by
      have h0 : θ τ = 0 :=
        (stickelbergerCoeff_two_eq_zero_or_one τ).resolve_right (Finset.mem_filter.mp hτ).2
      rw [h0, pow_zero]
    rw [hother, mul_one]; refine Finset.prod_congr rfl fun τ hτ ↦ ?_
    have hzm : (τ⁻¹ • z) * (τ⁻¹ • z_inv) = 1 := by rw [← smul_mul', hinv, smul_one]
    rw [(Finset.mem_filter.mp hτ).2, pow_one, smul_sub, gal_smul_intCast]
    calc (x : OK p) - τ⁻¹ • z
        = -(τ⁻¹ • z) + (x : OK p) * ((τ⁻¹ • z) * (τ⁻¹ • z_inv)) := by rw [hzm, mul_one]; ring
      _ = -(τ⁻¹ • z) * (1 - (x : OK p) * (τ⁻¹ • z_inv)) := by ring
  have hS : ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • z_inv) = ∑ τ ∈ T, (τ⁻¹ • z_inv) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : GalP p ↦ θ τ = 1)]
    have hother : ∑ τ ∈ Finset.univ.filter (fun τ : GalP p ↦ ¬ θ τ = 1),
        ((θ τ : ℤ) : OK p) * (τ⁻¹ • z_inv) = 0 := Finset.sum_eq_zero fun τ hτ ↦ by
      have h0 : θ τ = 0 :=
        (stickelbergerCoeff_two_eq_zero_or_one τ).resolve_right (Finset.mem_filter.mp hτ).2
      simp [h0]
    rw [hother, add_zero]
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]; simp
  rw [hgal, hS, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (prod_one_sub_mul_mem_span_sq T (x : OK p) (fun τ ↦ τ⁻¹ • z_inv))

private lemma neg_smul_zeta_pow_eq_one {p E : ℕ} [Fact p.Prime] (hE_even : Even E)
    (hE_dvd : p ∣ E) (τ : GalP p) (k : ℕ) : (-(τ⁻¹ • ζ₀ p ^ k)) ^ E = 1 := by
  rw [hE_even.neg_pow]
  change (MulSemiringAction.toRingHom _ _ τ⁻¹ (ζ₀ p ^ k)) ^ E = 1
  rw [← map_pow, ← pow_mul, mul_comm k E, pow_mul, zeta₀_pow_eq_one_of_dvd hE_dvd, one_pow,
    map_one]

private lemma even_q_pow_sub_one {p q : ℕ} [hq : Fact q.Prime] (hq3 : 3 ≤ q) :
    Even (q ^ (p - 1) - 1) := by
  rcases (hq.out.odd_of_ne_two (by omega)).pow (n := p - 1) with ⟨t, ht⟩
  exact ⟨t, by omega⟩

private lemma mk_pow_q_pow_sub_one_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    {γ : OK p} (hcop : IsCoprime (Ideal.span {γ}) (Ideal.span {(q : OK p)})) :
    Ideal.Quotient.mk (Ideal.span {(((q : ℤ) ^ 2 : ℤ) : OK p)})
      ((γ ^ q) ^ (q ^ (p - 1) - 1)) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    show (((q : ℤ) ^ 2 : ℤ) : OK p) = ((q : ℤ) ^ 2 : OK p) by push_cast; rfl]
  exact pow_q_pow_sub_one_modEq_one_sq hqp hcop

private lemma mk_galPow_theta2_pow_eq {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq3 : 3 ≤ q) (hqp : q ≠ p) {x : ℤ} (hqx : (q : ℤ) ∣ x) (z_inv : OK p)
    (hinv : ζ₀ p ^ k * z_inv = 1) :
    let I₂ : Ideal (OK p) := Ideal.span {(((q : ℤ) ^ 2 : ℤ) : OK p)}
    let mk₂ : OK p →+* OK p ⧸ I₂ := Ideal.Quotient.mk I₂
    let E := q ^ (p - 1) - 1
    let S := ∑ τ : GalP p, ((stickelbergerCoeff p 2 τ : ℤ) : OK p) * (τ⁻¹ • z_inv)
    mk₂ (galPow (stickelbergerCoeff p 2) ((x : OK p) - ζ₀ p ^ k) ^ E) =
      mk₂ (1 - (E : OK p) * (x : OK p) * S) := by
  dsimp only; set θ := stickelbergerCoeff p 2; set E := q ^ (p - 1) - 1
  set I₂ : Ideal (OK p) := Ideal.span {(((q : ℤ) ^ 2 : ℤ) : OK p)}
  let mk₂ : OK p →+* OK p ⧸ I₂ := Ideal.Quotient.mk I₂
  set T := Finset.univ.filter (fun τ : GalP p ↦ θ τ = 1)
  set S := ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • z_inv)
  have hx2_le : Ideal.span {(x : OK p) ^ 2} ≤ I₂ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    rcases hqx with ⟨c, rfl⟩; exact ⟨(c : OK p) ^ 2, by push_cast; ring⟩
  have hlin : mk₂ (galPow θ ((x : OK p) - ζ₀ p ^ k)) =
      mk₂ (∏ τ ∈ T, (-(τ⁻¹ • ζ₀ p ^ k))) * mk₂ (1 - (x : OK p) * S) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hx2_le (galPow_theta2_linearize x (ζ₀ p ^ k) z_inv hinv)
  have hu_pow : (∏ τ ∈ T, (-(τ⁻¹ • ζ₀ p ^ k))) ^ E = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun τ _ ↦
      neg_smul_zeta_pow_eq_one (even_q_pow_sub_one hq3) (fermat_dvd_pow_sub_one hqp) τ k
  have hpow_lin : mk₂ ((1 - (x : OK p) * S) ^ E) = mk₂ (1 - (E : OK p) * (x : OK p) * S) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hx2_le (one_sub_mul_pow_mem_span_sq (x : OK p) S E)
  rw [map_pow, hlin, mul_pow, ← map_pow, hu_pow, map_one, one_mul, ← map_pow, hpow_lin]

/-- **Mihăilescu's extra divisibility theorem (Stickelberger form)**: for distinct odd primes
$p, q \ge 3$ and integers $x, u$ satisfying $p \mid (x - 1)$, $u \ne 0$,
$\sum_{i=0}^{p-1} x^i = p u^q$, $\gcd(q, u) = 1$, and $q \mid x$, we have $q^2 \mid x$. -/
theorem sq_dvd_x_of_catalan_stickelberger {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p) {x u : ℤ}
    (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0) (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q)
    (hcop_qu : IsCoprime (q : ℤ) u) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ 2 ∣ x := by
  obtain ⟨s, r, β, hs, _, _, hβ_m, heq⟩ :=
    exists_minus_stickelberger_pow_eq (p := p) hp3 hq.out.pos hpx hu hsum (c := 2)
      (by omega) (by omega)
  set θ := stickelbergerCoeff p 2; set ι := conjGal p
  set E := q ^ (p - 1) - 1; set I₂ : Ideal (OK p) := Ideal.span {(((q : ℤ) ^ 2 : ℤ) : OK p)}
  let mk₂ : OK p →+* OK p ⧸ I₂ := Ideal.Quotient.mk I₂
  have hβ_q : IsCoprime (Ideal.span {β}) (Ideal.span {(q : OK p)}) := by
    simpa using hβ_m (q : ℤ) hcop_qu
  have hιβ_q : IsCoprime (Ideal.span {ι • β}) (Ideal.span {(q : OK p)}) := by
    simpa using isCoprime_smul_span_intCast ι (hβ_m (q : ℤ) hcop_qu)
  have hs_pow : (s : OK p) ^ E = 1 :=
    hs.elim (fun h ↦ by simp [h])
      (fun h ↦ by subst h; push_cast; exact (even_q_pow_sub_one hq3).neg_one_pow)
  have hζr_pow : (ζ₀ p ^ r) ^ E = 1 := by
    rw [← pow_mul, mul_comm r E, pow_mul, zeta₀_pow_eq_one_of_dvd (fermat_dvd_pow_sub_one hqp),
      one_pow]
  have hζ_inv : ζ₀ p ^ 1 * ζ₀ p ^ (p - 1) = 1 := by
    rw [pow_one, ← pow_succ', Nat.sub_add_cancel hp.out.pos, zeta₀_pow_p]
  set S₁ := ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p)
  set S₂ := ∑ τ : GalP p, ((θ τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p ^ (p - 1))
  have hlhs_g : mk₂ (galPow θ ((x : OK p) - ζ₀ p) ^ E) =
      mk₂ (1 - (E : OK p) * (x : OK p) * S₂) := by
    simpa only [pow_one] using mk_galPow_theta2_pow_eq (k := 1) hq3 hqp hqx (ζ₀ p ^ (p - 1)) hζ_inv
  have hrhs_g : mk₂ (galPow θ ((x : OK p) - ζ₀ p ^ (p - 1)) ^ E) =
      mk₂ (1 - (E : OK p) * (x : OK p) * S₁) :=
    mk_galPow_theta2_pow_eq (k := p - 1) hq3 hqp hqx (ζ₀ p) (by simpa [mul_comm] using hζ_inv)
  have hEx_mem : (E : OK p) * (x : OK p) * (S₁ - S₂) ∈ I₂ := by
    have heq' : galPow θ ((x : OK p) - ζ₀ p) * (ι • β) ^ q =
        (s : OK p) * ζ₀ p ^ r * galPow θ ((x : OK p) - ζ₀ p ^ (p - 1)) * β ^ q := heq
    have h0 := congrArg (fun z : OK p ↦ mk₂ (z ^ E)) heq'
    simp only [mul_pow, map_mul] at h0
    rw [hlhs_g, hrhs_g, mk_pow_q_pow_sub_one_eq_one hqp hιβ_q,
      mk_pow_q_pow_sub_one_eq_one hqp hβ_q, hs_pow, hζr_pow, map_one, one_mul, one_mul,
      mul_one, mul_one] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := sub_eq_zero.mpr h0; rw [← map_sub] at h1
    rwa [show (1 - (E : OK p) * (x : OK p) * S₂) - (1 - (E : OK p) * (x : OK p) * S₁) =
      (E : OK p) * (x : OK p) * (S₁ - S₂) by ring] at h1
  rcases hqx with ⟨k, rfl⟩
  have hx_S_mem : (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) ∈ I₂ := by
    have hE1 : (q : ℤ) ∣ (E : ℤ) + 1 := by
      rw [show (E : ℤ) + 1 = (q : ℤ) ^ (p - 1) by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow (p - 1) q hq.out.pos)]
      exact dvd_pow_self (q : ℤ) (by omega : p - 1 ≠ 0)
    rcases hE1 with ⟨a, ha⟩
    have hadd_mem : ((E : OK p) + 1) * (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) ∈ I₂ := by
      refine Ideal.mem_span_singleton.mpr ⟨(a : OK p) * (k : OK p) * (S₁ - S₂), ?_⟩
      rw [show (E : OK p) + 1 = (q : OK p) * (a : OK p) by exact_mod_cast ha]; push_cast; ring
    have hsub := I₂.sub_mem hadd_mem hEx_mem
    rwa [show ((E : OK p) + 1) * (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) -
      (E : OK p) * (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) =
      (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) by ring] at hsub
  have hk_S_mem : (k : OK p) * (S₁ - S₂) ∈ Ideal.span {((q : ℤ) : OK p)} := by
    rcases Ideal.mem_span_singleton.mp hx_S_mem with ⟨w, hw⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨w, mul_left_cancel₀ (by exact_mod_cast hq.out.ne_zero : (q : OK p) ≠ 0) ?_⟩
    calc (q : OK p) * ((k : OK p) * (S₁ - S₂))
        = (((q : ℤ) * k : ℤ) : OK p) * (S₁ - S₂) := by push_cast; ring
      _ = (((q : ℤ) ^ 2 : ℤ) : OK p) * w := hw
      _ = (q : OK p) * (((q : ℤ) : OK p) * w) := by push_cast; ring
  have hS_diff : S₁ - S₂ = ∑ τ : GalP p,
      ((θ τ : ℤ) : OK p) * (τ⁻¹ • ζ₀ p - τ⁻¹ • ζ₀ p ^ (p - 1)) := by
    simp only [S₁, S₂, ← Finset.sum_sub_distrib, mul_sub]
  rcases dvd_of_mul_stickelberger_diff_mem_span hp3 (q : ℤ) k (hS_diff ▸ hk_S_mem) with ⟨m, rfl⟩
  exact ⟨m, by ring⟩

private lemma catalan_stickelberger_data {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x) :
    (p : ℤ) ∣ x - 1 ∧ ∃ u : ℤ, u ≠ 0 ∧ ∑ i ∈ Finset.range p, x ^ i = p * u ^ q ∧
      IsCoprime (q : ℤ) u := by
  have ⟨hp, hq, _, _, _, _, heq⟩ := h
  obtain ⟨hpx1, a, u, ha0, hu1, _, _, hx1, hfac, hy_eq⟩ := factor_int_pow_sub_one_of_dvd h hpy
  have hx1_ne : x - 1 ≠ 0 := hx1 ▸ mul_ne_zero
    (pow_ne_zero _ (Int.ofNat_ne_zero.mpr hp.ne_zero)) (pow_ne_zero _ ha0)
  have hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q :=
    mul_left_cancel₀ hx1_ne ((by rw [mul_comm, geom_sum_mul] :
      (x - 1) * ∑ i ∈ Finset.range p, x ^ i = x ^ p - 1).trans hfac)
  have hq_not_dvd_u : ¬ (q : ℤ) ∣ u := fun hqu ↦
    hq.not_dvd_one <| Int.ofNat_dvd.mp <| by
      rw [Nat.cast_one, ← heq]
      exact dvd_sub (dvd_pow hqx hp.ne_zero)
        (dvd_pow (hy_eq ▸ dvd_mul_of_dvd_right hqu _) hq.ne_zero)
  exact ⟨hpx1, u, by omega, hsum,
    (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hq_not_dvd_u⟩

/-- **Mihăilescu's extra divisibility for Catalan solutions**: if $(x, y, p, q)$ is a
signed-integer Catalan solution with odd primes $p, q$ satisfying $p \mid y$ and $q \mid x$,
then $q^2 \mid x$ and $p^2 \mid y$. -/
theorem catalan_sq_dvd_of_cassels {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ 2 ∣ x ∧ (p : ℤ) ^ 2 ∣ y := by
  have ⟨hp, hq, hp2, hq2, _, _, _⟩ := h
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hne : p ≠ q := h.ne_exp
  constructor
  · obtain ⟨hpx1, u, hu, hsum, hcop⟩ := catalan_stickelberger_data h hpy hqx
    exact sq_dvd_x_of_catalan_stickelberger hp3 hq3 hne.symm hpx1 hu hsum hcop hqx
  · obtain ⟨hqy1, v, hv, hsum, hcop⟩ :=
      catalan_stickelberger_data h.symm (dvd_neg.mpr hqx) (dvd_neg.mpr hpy)
    exact dvd_neg.mp
      (sq_dvd_x_of_catalan_stickelberger hq3 hp3 hne hqy1 hv hsum hcop (dvd_neg.mpr hpy))

/-! ### 5. Mihăilescu's Double Wieferich Criterion -/

private lemma wieferich_of_pow_q_pow_sub_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hqp : q ≠ p) (hpE_dvd : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ (q ^ (p - 1) - 1) - 1) :
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hp1 : 1 ≤ p ^ (q - 1) := Nat.one_le_pow _ _ hp.out.pos
  have hfermat : (q : ℤ) ∣ (p : ℤ) ^ (q - 1) - 1 := by
    have h' := Int.ofNat_dvd.mpr (fermat_dvd_pow_sub_one hqp.symm)
    rwa [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one] at h'
  rcases hfermat with ⟨t, ht⟩
  let M : ℕ := ∑ j ∈ Finset.range (p - 1), q ^ j
  have hE_fac : q ^ (p - 1) - 1 = (q - 1) * M := by
    have hz : ((q - 1 : ℕ) : ℤ) * (M : ℤ) = ((q ^ (p - 1) - 1 : ℕ) : ℤ) := by
      have hq1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.out.pos
      rw [Nat.cast_sub hq.out.pos, Nat.cast_one, show (M : ℤ) = ∑ j ∈ Finset.range (p - 1),
        (q : ℤ) ^ j by push_cast [M]; rfl, mul_comm, geom_sum_mul, Nat.cast_sub hq1]
      push_cast; rfl
    exact_mod_cast hz.symm
  have hM_mod : M ≡ 1 [MOD q] := by
    rw [show M = ∑ j ∈ Finset.range ((p - 2) + 1), q ^ j by rw [show p - 2 + 1 = p - 1 by omega],
      Finset.sum_range_succ', pow_zero]
    rcases Finset.dvd_sum (fun j _ ↦ dvd_pow_self q (Nat.succ_ne_zero j)) with ⟨c, hc⟩
    rw [hc, Nat.ModEq, Nat.mul_add_mod]
  have hMqt : (q : ℤ) ^ 2 ∣ (M : ℤ) * (q : ℤ) * t := by
    have hpowM : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ (q ^ (p - 1) - 1) - (1 + (M : ℤ) * (q : ℤ) * t) := by
      rw [hE_fac, pow_mul, show (p : ℤ) ^ (q - 1) = 1 + (q : ℤ) * t by linarith]
      exact Ideal.mem_span_singleton.mp (one_add_mul_pow_mem_span_sq (q : ℤ) t M)
    have hsub := dvd_sub hpE_dvd hpowM
    rwa [show ((p : ℤ) ^ (q ^ (p - 1) - 1) - 1) -
      ((p : ℤ) ^ (q ^ (p - 1) - 1) - (1 + (M : ℤ) * (q : ℤ) * t)) =
      (M : ℤ) * (q : ℤ) * t by ring] at hsub
  have hqMt : (q : ℤ) ∣ (M : ℤ) * t :=
    let ⟨c, hc⟩ := hMqt; ⟨c, mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hq.out.ne_zero) (by linarith)⟩
  have hq_not_M : ¬ (q : ℤ) ∣ (M : ℤ) := fun hqM ↦ by
    have h1 : 1 % q = 0 := by rw [← hM_mod, Nat.dvd_iff_mod_eq_zero.mp (Int.ofNat_dvd.mp hqM)]
    rw [Nat.mod_eq_of_lt hq.out.one_lt] at h1; omega
  rcases ((Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp hqMt).resolve_left hq_not_M with ⟨c, rfl⟩
  have hnat : q ^ 2 ∣ p ^ (q - 1) - 1 := Int.ofNat_dvd.mp <| by
    rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]; exact ⟨c, by linarith⟩
  exact ((Nat.modEq_iff_dvd' hp1).mpr hnat).symm

/-- **Mihăilescu's Wieferich criterion (Stickelberger form)**: for distinct odd primes $p, q \ge 3$
and integers $x, u$ with $p \mid (x - 1)$, $u \ne 0$, $\sum_{i=0}^{p-1} x^i = p u^q$,
$\gcd(q, u) = 1$, and $q \mid x$, we have $p^{q-1} \equiv 1 \pmod{q^2}$. -/
theorem wieferich_of_catalan_stickelberger {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p) {x u : ℤ}
    (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0) (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q)
    (hcop_qu : IsCoprime (q : ℤ) u) (hqx : (q : ℤ) ∣ x) :
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hq2x : (q : ℤ) ^ 2 ∣ x :=
    sq_dvd_x_of_catalan_stickelberger hp3 hq3 hqp hpx hu hsum hcop_qu hqx
  obtain ⟨r, γ, _, _, hγ_m, heq⟩ := exists_even_weight_stickelberger_pow_eq (p := p) hp3
    (hq.out.odd_of_ne_two (by omega)) hpx hu hsum
  set E := q ^ (p - 1) - 1; set I₂ : Ideal (OK p) := Ideal.span {(((q : ℤ) ^ 2 : ℤ) : OK p)}
  let mk₂ : OK p →+* OK p ⧸ I₂ := Ideal.Quotient.mk I₂
  have hE_dvd : p ∣ E := fermat_dvd_pow_sub_one hqp
  have hγ_pow : mk₂ ((γ ^ q) ^ E) = 1 :=
    mk_pow_q_pow_sub_one_eq_one hqp (by simpa using hγ_m (q : ℤ) hcop_qu)
  have hζr_pow : (ζ₀ p ^ r) ^ E = 1 := by
    rw [← pow_mul, mul_comm r E, pow_mul, zeta₀_pow_eq_one_of_dvd hE_dvd, one_pow]
  have hx_zero : mk₂ (x : OK p) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, intCast_mem_span_intCast_iff]; exact hq2x
  have hlhs_pow : mk₂ (galPow (fun τ ↦ 2 * stickelbergerCoeff p 2 τ)
      ((x : OK p) - ζ₀ p) ^ E) = 1 := by
    rw [galPow_def, ← Finset.prod_pow, map_prod]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    rw [smul_sub, gal_smul_intCast, ← pow_mul, mul_comm _ E, pow_mul, map_pow, map_pow, map_sub,
      hx_zero, zero_sub, ← map_neg, ← map_pow,
      show (-(τ⁻¹ • ζ₀ p)) ^ E = 1 by
        simpa using neg_smul_zeta_pow_eq_one (even_q_pow_sub_one hq3) hE_dvd τ 1, map_one, one_pow]
  have heq' : galPow (fun τ ↦ 2 * stickelbergerCoeff p 2 τ) ((x : OK p) - ζ₀ p) =
      ζ₀ p ^ r * (p : OK p) * γ ^ q := heq
  have hpE_one : mk₂ ((p : OK p) ^ E) = 1 := by
    have h1 := congrArg (fun z : OK p ↦ mk₂ (z ^ E)) heq'
    rw [hlhs_pow] at h1; simp only [mul_pow, map_mul] at h1
    rw [hζr_pow, map_one, one_mul, hγ_pow, mul_one] at h1; exact h1.symm
  refine wieferich_of_pow_q_pow_sub_one hp3 hqp ?_
  rw [← intCast_mem_span_intCast_iff (p := p), ← Ideal.Quotient.eq_zero_iff_mem]
  change mk₂ (((p : ℤ) ^ E - 1 : ℤ) : OK p) = 0; push_cast; rw [map_sub, map_one, hpE_one, sub_self]

/-- **Mihăilescu's Double Wieferich Criterion (2003)**: any signed-integer Catalan solution
$x^p - y^q = 1$ with odd primes $p, q$ satisfying $p \mid y$ and $q \mid x$ forces $(p, q)$ to
be a double Wieferich pair. -/
theorem mihailescu_double_wieferich {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x) :
    IsDoubleWieferichPair p q := by
  have ⟨hp, hq, hp2, hq2, _, _, _⟩ := h
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hne : p ≠ q := h.ne_exp
  obtain ⟨hpx1, u, hu, hsum1, hcop1⟩ := catalan_stickelberger_data h hpy hqx
  obtain ⟨hqy1, v, hv, hsum2, hcop2⟩ :=
    catalan_stickelberger_data h.symm (dvd_neg.mpr hqx) (dvd_neg.mpr hpy)
  exact ⟨hp, hq, hne,
    wieferich_of_catalan_stickelberger hp3 hq3 hne.symm hpx1 hu hsum1 hcop1 hqx,
    wieferich_of_catalan_stickelberger hq3 hp3 hne hqy1 hv hsum2 hcop2 (dvd_neg.mpr hpy)⟩

/-- **Unconditional Double Wieferich Corollary for $p < q < 2p$**: every positive Catalan
solution $x^p = y^q + 1$ with odd primes $p < q < 2p$ forces $(p, q)$ to be a double Wieferich
pair. -/
theorem mihailescu_double_wieferich_of_lt_two_mul {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpq : p < q) (h2p : q < 2 * p) :
    IsDoubleWieferichPair p q := by
  have hsol : IsCatalanPrimeSol (x : ℤ) (y : ℤ) p q := by
    rcases h with ⟨hp, hq, hp2, hq2, hx, hy, heq⟩
    refine ⟨hp, hq, hp2, hq2, Int.ofNat_ne_zero.mpr hx.ne', Int.ofNat_ne_zero.mpr hy.ne', ?_⟩
    have : (x : ℤ) ^ p = (y : ℤ) ^ q + 1 := by exact_mod_cast heq
    omega
  exact mihailescu_double_wieferich hsol (Int.ofNat_dvd.mpr (cassels_dvd_y_of_lt h hpq))
    (Int.ofNat_dvd.mpr (cassels_dvd_x_of_lt_two_mul h hpq h2p))

/-! ### 6. Non-Degenerate & Sharpness Witnesses -/

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma modPowAux_eq (fuel b e m : ℕ) (h : e < 2 ^ fuel) :
    modPowAux fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero => have he0 : e = 0 := by omega
            subst he0; simp [modPowAux]
  | succ fuel ih =>
    rw [modPowAux]; split_ifs with h0 hpar
    · subst h0; simp
    · dsimp only
      rw [ih (e / 2) (by rw [pow_succ] at h; omega), ← Nat.mul_mod, ← pow_add,
        show e / 2 + e / 2 = e by omega]
    · dsimp only
      rw [ih (e / 2) (by rw [pow_succ] at h; omega), ← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m,
        Nat.mod_mul_mod, ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- The concrete prime pair `(83, 4871)` is a double Wieferich pair. -/
theorem isDoubleWieferichPair_83_4871 : IsDoubleWieferichPair 83 4871 := by
  refine ⟨by norm_num, by norm_num, by decide, ?_, ?_⟩
  · rw [Nat.ModEq, show 4871 - 1 = 4870 from rfl,
      ← modPowAux_eq 13 83 4870 (4871 ^ 2) (by decide)]; decide
  · rw [Nat.ModEq, show 83 - 1 = 82 from rfl,
      ← modPowAux_eq 7 4871 82 (83 ^ 2) (by decide)]; decide

/-- The prime pair `(3, 5)` is not a double Wieferich pair ($3^4 = 81 \not\equiv 1 \pmod{25}$). -/
theorem not_isDoubleWieferichPair_3_5 : ¬ IsDoubleWieferichPair 3 5 := by
  rw [isDoubleWieferichPair_iff]; intro h; exact absurd h.2.2.2.1 (by decide)

/-- Unconditional impossibility of $x^3 = y^5 + 1$ in positive integers via Mihăilescu's double
Wieferich criterion. -/
theorem catalan_three_five_impossible {x y : ℕ} : ¬ IsPositiveCatalanPrimeSol x y 3 5 :=
  fun h ↦ not_isDoubleWieferichPair_3_5
    (mihailescu_double_wieferich_of_lt_two_mul h (by omega) (by omega))

end CyclotomicCongruences

end CatalanFoundation
