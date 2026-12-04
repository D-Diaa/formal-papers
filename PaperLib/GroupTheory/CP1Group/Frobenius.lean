module

public import PaperLib.GroupTheory.CP1Group.Basic
public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.PGroup
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Frobenius $\mathrm{CP}_1$-Groups and Fixed-Point-Free Prime-Exponent Actions

Foundational properties of Frobenius $\mathrm{CP}_1$-groups and Higman's prime-order restriction on
fixed-point-free prime-exponent automorphism groups:

1. **Frobenius sufficiency** (`Group.isCP1_of_isFrobeniusComplement_sylow_prime`): if $G$ is a
   finite group with normal subgroup $P \trianglelefteq G$ of exponent dividing a prime $p$ and
   Frobenius complement $Q \le G$ (`P.IsComplement' Q`) of prime order $q$, then $G$ is a solvable
   non-nilpotent $\mathrm{CP}_1$-group with $p \neq q$, nontrivial kernel $P$, and
   `Monoid.exponent P = p`.
2. **Element-order sum formula** (`Group.elementOrderSum_of_isFrobeniusComplement_prime`): for such
   a Frobenius $\mathrm{CP}_1$-group with $|P| = p^n$ and $|Q| = q$,
   $\psi(G) = 1 + p(p^n - 1) + q(q - 1)p^n$ and $\psi(Q) = 1 + q(q - 1)$.
3. **Non-commuting coprime elements** (`Group.IsCP1.not_commute_of_prime_orderOf_ne`): in a
   $\mathrm{CP}_1$-group, elements of distinct prime orders never commute.
4. **Fixed-point-free prime-exponent action bound**
   (`Group.card_eq_prime_of_fixedPointFree_comm`): if a finite nontrivial $q$-group $Q$ of exponent
   dividing $q$ acts fixed-point-freely by automorphisms on a nontrivial commutative group $W$ of
   exponent dividing $p \neq q$, then $|Q| = q$.
5. **Domain witnesses**: $\mathrm{Sym}(3)$ ($P = A_3$ of order $3$, $Q$ of order $2$,
   $\psi(\mathrm{Sym}(3)) = 13$) and a negative commuting counterexample on $C_6$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Group.isCP1_of_isFrobeniusComplement_sylow_prime`
- `Group.elementOrderSum_of_isFrobeniusComplement_prime`
- `Group.IsCP1.not_commute_of_prime_orderOf_ne`
- `Group.card_eq_prime_of_fixedPointFree_comm`
- `Group.isFrobeniusComplement_stabilizer_perm_fin_three`
- `Group.not_isCP1_multiplicative_zmod_six`

## References

- G. Higman, *Finite groups in which every element has prime power order*, J. London Math. Soc.
  **32** (1957), 335–342.
- M. Deaconescu, *Classification of finite groups with all elements of prime order*, Proc. Amer.
  Math. Soc. **106** (1989), 625–629.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008.
-/

public section

namespace Group

section FrobeniusSufficiency

private lemma orderOf_eq_prime_of_notMem_frobeniusKernel {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) {P Q : Subgroup G} (hQ : TauCeti.IsFrobeniusComplement Q)
    (hPQ : P.IsComplement' Q) (hcardQ : Nat.card Q = q) {x : G} (hxP : x ∉ P) :
    orderOf x = q := by
  have hcoe : (P : Set G) = TauCeti.frobeniusKernel Q :=
    hQ.isTISubgroup.coe_eq_frobeniusKernel_of_isComplement' hPQ
  have hxnot : x ∉ TauCeti.frobeniusKernel Q := by
    rwa [← hcoe]
  obtain ⟨hx1, g, hg⟩ := (TauCeti.notMem_frobeniusKernel_iff (H := Q)).mp hxnot
  let y : Q := ⟨g⁻¹ * x * g, hg⟩
  have hy1 : y ≠ 1 := fun h1 ↦ hx1 (by
    have hval : g⁻¹ * x * g = 1 := congrArg Subtype.val h1
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = 1 := by rw [hval]; group)
  have hdvd : orderOf y ∣ q := hcardQ ▸ orderOf_dvd_natCard y
  have hy_ord : orderOf y = q :=
    (Nat.dvd_prime hq).mp hdvd |>.resolve_left (orderOf_eq_one_iff.not.mpr hy1)
  have hconj_ord : orderOf (g⁻¹ * x * g) = orderOf x := by
    simpa [MulAut.conj_apply] using orderOf_injective (MulAut.conj g⁻¹).toMonoidHom
      (MulAut.conj g⁻¹).injective x
  have hy_coe : orderOf (y : G) = orderOf y := Subgroup.orderOf_coe y
  rw [← hconj_ord]
  exact hy_coe.trans hy_ord

/-- **Frobenius sufficiency for solvable non-nilpotent $\mathrm{CP}_1$-groups**: if $G$ is a
finite group with normal subgroup $P \trianglelefteq G$ of exponent dividing a prime $p$ and
Frobenius complement $Q \le G$ (`P.IsComplement' Q`) of prime order $q$, then $G$ is a solvable
non-nilpotent $\mathrm{CP}_1$-group with $p \neq q$, nontrivial kernel $P$, and
`Monoid.exponent P = p`. -/
theorem isCP1_of_isFrobeniusComplement_sylow_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {P : Subgroup G} [P.Normal]
    {Q : Subgroup G} (hQ : TauCeti.IsFrobeniusComplement Q) (hPQ : P.IsComplement' Q)
    (hexp : ∀ x ∈ P, x ^ p = 1) (hcardQ : Nat.card Q = q) :
    IsCP1 G ∧ IsSolvable G ∧ ¬ IsNilpotent G ∧
      p ≠ q ∧ Nontrivial P ∧ Monoid.exponent P = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hker : TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup = P :=
    TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hQ.isTISubgroup hPQ
  have hP_ne_bot : P ≠ ⊥ := hker ▸ TauCeti.frobeniusKernelSubgroup_ne_bot hQ.isTISubgroup hQ.ne_top
  have hntP : Nontrivial P := P.bot_or_nontrivial.resolve_left hP_ne_bot
  have hexpP_forall : ∀ x : P, x ^ p = 1 := fun x ↦ Subtype.ext (hexp x.1 x.2)
  have hexpP : Monoid.exponent P = p := by
    have hdvd : Monoid.exponent P ∣ p :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hexpP_forall
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : P)
    have hne1 : Monoid.exponent P ≠ 1 := fun h1 ↦
      hx₀ (by simpa [h1] using Monoid.pow_exponent_eq_one x₀)
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left hne1
  have hpq : p ≠ q := by
    intro heq
    subst heq
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : P)
    have hord_x₀ : orderOf x₀ = p := orderOf_eq_prime (hexpP_forall x₀) hx₀
    have hpdvdP : p ∣ Nat.card P := hord_x₀ ▸ orderOf_dvd_natCard x₀
    have hcop : Nat.Coprime (Nat.card Q) (Nat.card P) := by
      simpa [hker] using TauCeti.coprime_card_card_frobeniusKernelSubgroup hQ.isTISubgroup
    rw [hcardQ] at hcop
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpdvdP)
  have hcp1 : IsCP1 G := by
    refine ⟨inferInstance, fun x hx ↦ ?_⟩
    by_cases hxP : x ∈ P
    · rw [orderOf_eq_prime (hexp x hxP) hx]
      exact hp
    · rw [orderOf_eq_prime_of_notMem_frobeniusKernel hq hQ hPQ hcardQ hxP]
      exact hq
  have hsolv : IsSolvable G := by
    have hP_pgroup : IsPGroup p P := fun x ↦ ⟨1, by simpa [pow_one] using hexpP_forall x⟩
    have _ : IsNilpotent P := hP_pgroup.isNilpotent
    have hcard_quot : Nat.card (G ⧸ P) = q ^ 1 := by
      have hmulG : Nat.card G = Nat.card (G ⧸ P) * Nat.card P :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup P
      have hmulPQ : Nat.card P * Nat.card Q = Nat.card G := Nat.card_prod P Q ▸
        Nat.card_congr (Equiv.ofBijective _ hPQ)
      have hPpos : 0 < Nat.card P := Nat.card_pos
      rw [pow_one]
      nlinarith
    have hquot_pgroup : IsPGroup q (G ⧸ P) := IsPGroup.of_card hcard_quot
    have _ : IsNilpotent (G ⧸ P) := hquot_pgroup.isNilpotent
    exact isSolvable_of_ker_le_range P.subtype (QuotientGroup.mk' P) fun x hx ↦ by
      rw [QuotientGroup.ker_mk'] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hnot_nilp : ¬ IsNilpotent G := by
    intro hnil
    obtain ⟨r, hr, _, hexpG⟩ := hcp1.isNilpotent_iff.mp hnil
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : P)
    have hx₀_ne : (x₀ : G) ≠ 1 := fun h1 ↦ hx₀ (Subtype.ext h1)
    have hord_x₀ : orderOf (x₀ : G) = p := orderOf_eq_prime (hexp x₀.1 x₀.2) hx₀_ne
    have hpr : p = r := (Nat.dvd_prime hr).mp
      (hord_x₀ ▸ orderOf_dvd_of_pow_eq_one (hexpG x₀.1)) |>.resolve_left hp.ne_one
    have hQnt : Nontrivial Q := Q.bot_or_nontrivial.resolve_left hQ.ne_bot
    obtain ⟨y₀, hy₀⟩ := exists_ne (1 : Q)
    have hy₀_ord : orderOf y₀ = q :=
      (Nat.dvd_prime hq).mp (hcardQ ▸ orderOf_dvd_natCard y₀) |>.resolve_left
        (orderOf_eq_one_iff.not.mpr hy₀)
    have hy₀_ordG : orderOf (y₀ : G) = q := (Subgroup.orderOf_coe y₀).trans hy₀_ord
    have hqr : q = r := (Nat.dvd_prime hr).mp
      (hy₀_ordG ▸ orderOf_dvd_of_pow_eq_one (hexpG y₀.1)) |>.resolve_left hq.ne_one
    exact hpq (hpr.trans hqr.symm)
  exact ⟨hcp1, hsolv, hnot_nilp, hpq, hntP, hexpP⟩

end FrobeniusSufficiency

section ElementOrderSum

/-- **Element-order sum formula for Frobenius $\mathrm{CP}_1$-groups**: if $G$ is a finite group
with a subgroup $P \le G$ of exponent dividing a prime $p$ and cardinality $p^n$, complemented by a
Frobenius complement $Q \le G$ (`P.IsComplement' Q`) of prime cardinality $q$, then
$\psi(G) = 1 + p(p^n - 1) + q(q - 1)p^n$ and $\psi(Q) = 1 + q(q - 1)$. -/
theorem elementOrderSum_of_isFrobeniusComplement_prime {G : Type*} [Group G] [Finite G]
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) {P Q : Subgroup G}
    (hQ : TauCeti.IsFrobeniusComplement Q) (hPQ : P.IsComplement' Q)
    (hexp : ∀ x ∈ P, x ^ p = 1) (hcardP : Nat.card P = p ^ n) (hcardQ : Nat.card Q = q) :
    Monoid.elementOrderSum G = 1 + p * (p ^ n - 1) + q * (q - 1) * p ^ n ∧
      Monoid.elementOrderSum Q = 1 + q * (q - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Q
  have hsumQ : Monoid.elementOrderSum Q = 1 + q * (q - 1) := by
    rw [Monoid.elementOrderSum_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ (fun y : Q ↦ orderOf y) (Finset.mem_univ 1),
      orderOf_one]
    have hconst : ∀ y ∈ Finset.univ.erase (1 : Q), orderOf y = q := by
      intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      exact (Nat.dvd_prime hq).mp (hcardQ ▸ orderOf_dvd_natCard y) |>.resolve_left
        (orderOf_eq_one_iff.not.mpr hy1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ (1 : Q)), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcardQ, mul_comm]
  have hsumG : Monoid.elementOrderSum G = 1 + p * (p ^ n - 1) + q * (q - 1) * p ^ n := by
    rw [Monoid.elementOrderSum_eq_sum]
    have hsplit : (∑ x : G, orderOf x) =
        (∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∈ P), orderOf x) +
        (∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∉ P), orderOf x) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G ↦ x ∈ P) orderOf).symm
    rw [hsplit]
    let sP : Finset G := Finset.univ.filter (fun x : G ↦ x ∈ P)
    let sC : Finset G := Finset.univ.filter (fun x : G ↦ x ∉ P)
    have h1mem : (1 : G) ∈ sP := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.one_mem⟩
    have hcard_sP : sP.card = p ^ n := by
      have heq : sP.card = Fintype.card P := by
        refine Finset.card_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : P))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
        intro y _
        exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩, rfl⟩
      rw [heq, ← Nat.card_eq_fintype_card, hcardP]
    have hsum_sP : (∑ x ∈ sP, orderOf x) = 1 + p * (p ^ n - 1) := by
      rw [← Finset.add_sum_erase sP orderOf h1mem, orderOf_one]
      have hconst : ∀ x ∈ sP.erase 1, orderOf x = p := by
        intro x hx
        obtain ⟨hx1, hxsP⟩ := Finset.mem_erase.mp hx
        exact orderOf_eq_prime (hexp x (Finset.mem_filter.mp hxsP).2) hx1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem h1mem, hcard_sP, mul_comm]
    have hcardG : Fintype.card G = p ^ n * q := by
      rw [← Nat.card_eq_fintype_card]
      have hmulPQ : Nat.card P * Nat.card Q = Nat.card G := Nat.card_prod P Q ▸
        Nat.card_congr (Equiv.ofBijective _ hPQ)
      rw [← hmulPQ, hcardP, hcardQ]
    have hcard_sC : sC.card = (q - 1) * p ^ n := by
      have htot : sP.card + sC.card = Fintype.card G := by
        simpa [sP, sC, Finset.card_univ] using
          Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G ↦ x ∈ P)
      rw [hcard_sP, hcardG] at htot
      have hq1 : 1 ≤ q := hq.one_lt.le
      zify [hq1] at htot ⊢
      linarith
    have hsum_sC : (∑ x ∈ sC, orderOf x) = q * (q - 1) * p ^ n := by
      have hconst : ∀ x ∈ sC, orderOf x = q := by
        intro x hx
        exact orderOf_eq_prime_of_notMem_frobeniusKernel hq hQ hPQ hcardQ
          (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_sC]
      ring
    exact congrArg₂ (· + ·) hsum_sP hsum_sC
  exact ⟨hsumG, hsumQ⟩

end ElementOrderSum

section FixedPointFreeActions

/-- In a $\mathrm{CP}_1$-group, elements of distinct prime orders never commute. -/
theorem IsCP1.not_commute_of_prime_orderOf_ne {G : Type*} [Group G] (hG : IsCP1 G)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : G}
    (hx : orderOf x = p) (hy : orderOf y = q) :
    ¬ Commute x y := by
  intro hcomm
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hx, hy]
    exact (Nat.coprime_primes hp hq).mpr hpq
  have hord : orderOf (x * y) = p * q := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
  have hne1 : x * y ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    have : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
    omega
  have hp_xy : (orderOf (x * y)).Prime := hG.prime_orderOf hne1
  rw [hord] at hp_xy
  exact Nat.not_prime_mul hp.ne_one hq.ne_one hp_xy

/-- **Fixed-point-free prime-exponent action bound**: if a finite nontrivial $q$-group $Q$ of
exponent dividing a prime $q$ acts fixed-point-freely by automorphisms on a nontrivial commutative
group $W$ of exponent dividing a prime $p \neq q$, then $|Q| = q$. -/
theorem card_eq_prime_of_fixedPointFree_comm {W : Type*} [CommGroup W]
    [Nontrivial W] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hexpW : ∀ v : W, v ^ p = 1) {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q]
    (hQp : IsPGroup q Q) (hexpQ : ∀ y : Q, y ^ q = 1) (φ : Q →* MulAut W)
    (hfpf : ∀ y : Q, y ≠ 1 → ∀ v : W, φ y v = v → v = 1) :
    Nat.card Q = q := by
  have : Fact q.Prime := ⟨hq⟩
  have h1ltq : 1 < q := hq.one_lt
  have : Fact (1 < q) := ⟨h1ltq⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQp
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by
    have h1 : 1 < Nat.card Q := Finite.one_lt_card
    rw [hm, h0, pow_zero] at h1
    omega
  by_cases hm1 : m = 1
  · rw [hm, hm1, pow_one]
  exfalso
  have hm2 : 2 ≤ m := by omega
  have hcent_nt : Nontrivial (Subgroup.center Q) := hQp.center_nontrivial
  obtain ⟨z, hz_ne⟩ := exists_ne (1 : Subgroup.center Q)
  let z₀ : Q := z.1
  have hz₀_ne : z₀ ≠ 1 := fun h1 ↦ hz_ne (Subtype.ext h1)
  have hz₀_ord : orderOf z₀ = q := orderOf_eq_prime (hexpQ z₀) hz₀_ne
  have hcard_zp : Nat.card (Subgroup.zpowers z₀) = q := by
    rw [Nat.card_zpowers, hz₀_ord]
  have hzp_ne_top : Subgroup.zpowers z₀ ≠ ⊤ := fun htop ↦ by
    have hlt : Nat.card (Subgroup.zpowers z₀) < Nat.card Q := by
      rw [hcard_zp, hm]
      simpa using Nat.pow_lt_pow_right h1ltq hm2
    rw [htop, Subgroup.card_top] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Q, w₀ ∉ Subgroup.zpowers z₀ := by
    by_contra h_all
    push Not at h_all
    exact hzp_ne_top (eq_top_iff.mpr fun x _ ↦ h_all x)
  have hcomm_zw : Commute z₀ w₀ := (Subgroup.mem_center_iff.mp z.2 w₀).symm
  have hpow_mod_q : ∀ (y : Q) (k : ℕ), y ^ (k % q) = y ^ k := fun y k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k q, pow_add, pow_mul, hexpQ y, one_pow, one_mul]
  let ψ : ZMod q × ZMod q → Q := fun x ↦ z₀ ^ x.1.val * w₀ ^ x.2.val
  have hψ_zero : ψ (0, 0) = 1 := by simp [ψ]
  have hψ_add : ∀ x y : ZMod q × ZMod q, ψ (x + y) = ψ x * ψ y := by
    intro x y
    simp only [ψ, Prod.fst_add, Prod.snd_add, ZMod.val_add, hpow_mod_q, pow_add]
    calc z₀ ^ x.1.val * z₀ ^ y.1.val * (w₀ ^ x.2.val * w₀ ^ y.2.val)
        = z₀ ^ x.1.val * (z₀ ^ y.1.val * w₀ ^ x.2.val) * w₀ ^ y.2.val := by group
      _ = z₀ ^ x.1.val * (w₀ ^ x.2.val * z₀ ^ y.1.val) * w₀ ^ y.2.val := by
          rw [(hcomm_zw.pow_pow y.1.val x.2.val).eq]
      _ = (z₀ ^ x.1.val * w₀ ^ x.2.val) * (z₀ ^ y.1.val * w₀ ^ y.2.val) := by group
  have hψ_ne_one : ∀ u : ZMod q × ZMod q, u ≠ 0 → ψ u ≠ 1 := by
    intro ⟨a, b⟩ hu h1
    dsimp [ψ] at h1
    by_cases hb : b = 0
    · subst hb
      simp only [ZMod.val_zero, pow_zero, mul_one] at h1
      have hdvd : orderOf z₀ ∣ a.val := orderOf_dvd_of_pow_eq_one h1
      rw [hz₀_ord] at hdvd
      have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt
      exact hu (Prod.ext ((ZMod.val_eq_zero a).mp ha0) rfl)
    · have hw_pow : w₀ ^ b.val = (z₀ ^ a.val)⁻¹ :=
        mul_eq_one_iff_eq_inv.mp ((hcomm_zw.pow_pow a.val b.val).symm.trans h1)
      let c : ZMod q := b⁻¹
      have hbc : b * c = 1 := mul_inv_cancel₀ hb
      have hw_eq : w₀ ^ (b.val * c.val) = w₀ := by
        rw [← hpow_mod_q w₀ (b.val * c.val), ← ZMod.val_mul, hbc, ZMod.val_one, pow_one]
      have hw_mem : w₀ ∈ Subgroup.zpowers z₀ := by
        rw [← hw_eq, pow_mul, hw_pow]
        exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _
          (Subgroup.mem_zpowers z₀) _)) _
      exact hw₀ hw_mem
  let _ := Fintype.ofFinite (ZMod q)
  obtain ⟨v, hv_ne⟩ := exists_ne (1 : W)
  let smulZ : ZMod q → ZMod q × ZMod q → ZMod q × ZMod q := fun c u ↦ (c * u.1, c * u.2)
  have hline_one : ∀ u : ZMod q × ZMod q, u ≠ 0 →
      (∏ c : ZMod q, φ (ψ (smulZ c u)) v) = 1 := by
    intro u hu
    refine hfpf (ψ u) (hψ_ne_one u hu) _ ?_
    rw [map_prod]
    have hstep : ∀ c : ZMod q,
        φ (ψ u) (φ (ψ (smulZ c u)) v) = φ (ψ (smulZ (c + 1) u)) v := by
      intro c
      have hadd : u + smulZ c u = smulZ (c + 1) u := by
        ext <;> simp [smulZ, add_mul, one_mul, add_comm]
      rw [← MulAut.mul_apply, ← map_mul φ, ← hψ_add, hadd]
    simp_rw [hstep]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod q)) fun c ↦ φ (ψ (smulZ c u)) v
  have h10_ne : ((1 : ZMod q), (0 : ZMod q)) ≠ 0 := fun h ↦
    one_ne_zero (congrArg Prod.fst h)
  have htot_one : (∏ x : ZMod q × ZMod q, φ (ψ x) v) = 1 := by
    refine hfpf (ψ (1, 0)) (hψ_ne_one (1, 0) h10_ne) _ ?_
    rw [map_prod]
    have hstep : ∀ x : ZMod q × ZMod q,
        φ (ψ (1, 0)) (φ (ψ x) v) = φ (ψ ((1, 0) + x)) v := fun x ↦ by
      rw [← MulAut.mul_apply, ← map_mul φ, ← hψ_add]
    simp_rw [hstep]
    exact Equiv.prod_comp (Equiv.addLeft ((1 : ZMod q), (0 : ZMod q))) fun x ↦ φ (ψ x) v
  have hprod_lines :
      (∏ t : ZMod q, ∏ c : ZMod q, φ (ψ (smulZ c (t, 1))) v) =
        v ^ q * ∏ c ∈ Finset.univ.erase (0 : ZMod q), ∏ a : ZMod q, φ (ψ (a, c)) v := by
    have hsplit : ∀ t : ZMod q,
        (∏ c : ZMod q, φ (ψ (smulZ c (t, 1))) v) =
          v * ∏ c ∈ Finset.univ.erase (0 : ZMod q), φ (ψ (c * t, c)) v := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
      have h0 : φ (ψ (smulZ 0 (t, 1))) v = v := by simp [smulZ, hψ_zero]
      rw [h0]
      refine congrArg (v * ·) (Finset.prod_congr rfl fun c _ ↦ ?_)
      simp [smulZ]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card,
      Finset.prod_comm]
    refine congrArg (v ^ q * ·) (Finset.prod_congr rfl fun c hc ↦ ?_)
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    let ec : ZMod q ≃ ZMod q :=
      { toFun := fun t ↦ c * t
        invFun := fun t ↦ c⁻¹ * t
        left_inv := fun t ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        right_inv := fun t ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] }
    exact Equiv.prod_comp ec fun a ↦ φ (ψ (a, c)) v
  have hlhs_one : (∏ t : ZMod q, ∏ c : ZMod q, φ (ψ (smulZ c (t, 1))) v) = 1 := by
    refine Finset.prod_eq_one fun t _ ↦ hline_one (t, 1) fun h ↦ ?_
    exact one_ne_zero (congrArg Prod.snd h)
  have hline10 : (∏ a : ZMod q, φ (ψ (a, 0)) v) = 1 := by
    simpa [smulZ] using hline_one (1, 0) h10_ne
  have hfull_grid :
      (∏ a : ZMod q, φ (ψ (a, 0)) v) *
        (∏ c ∈ Finset.univ.erase (0 : ZMod q), ∏ a : ZMod q, φ (ψ (a, c)) v) =
      ∏ x : ZMod q × ZMod q, φ (ψ x) v := by
    rw [Finset.mul_prod_erase Finset.univ (fun c : ZMod q ↦ ∏ a : ZMod q, φ (ψ (a, c)) v)
      (Finset.mem_univ 0), Finset.prod_comm]
    exact (Fintype.prod_prod_type fun x ↦ φ (ψ x) v).symm
  have hvq : v ^ q = 1 := by
    calc v ^ q
        = v ^ q * ((∏ a : ZMod q, φ (ψ (a, 0)) v) *
            ∏ c ∈ Finset.univ.erase (0 : ZMod q), ∏ a : ZMod q, φ (ψ (a, c)) v) := by
          rw [hfull_grid, htot_one, mul_one]
      _ = (∏ a : ZMod q, φ (ψ (a, 0)) v) *
          (v ^ q * ∏ c ∈ Finset.univ.erase (0 : ZMod q), ∏ a : ZMod q, φ (ψ (a, c)) v) := by
          simp only [mul_left_comm]
      _ = 1 * 1 := by rw [hline10, ← hprod_lines, hlhs_one]
      _ = 1 := one_mul 1
  have hdvd_p : orderOf v ∣ p := orderOf_dvd_of_pow_eq_one (hexpW v)
  have hdvd_q : orderOf v ∣ q := orderOf_dvd_of_pow_eq_one hvq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvd1 : orderOf v ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_p hdvd_q
  exact hv_ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1))

end FixedPointFreeActions

section Witnesses

/-- Concrete Frobenius $\mathrm{CP}_1$-group witness on $\mathrm{Sym}(3)$: the stabilizer of
$0 \in \mathrm{Fin}\,3$ is a Frobenius complement of order $2$ to the alternating subgroup $A_3$
of order $3$, yielding $\psi(\mathrm{Sym}(3)) = 13$ and $\psi(Q) = 3$. -/
theorem isFrobeniusComplement_stabilizer_perm_fin_three :
    let P : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let Q : Subgroup (Equiv.Perm (Fin 3)) :=
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    TauCeti.IsFrobeniusComplement Q ∧
      P.IsComplement' Q ∧
      Nat.card P = 3 ∧
      Nat.card Q = 2 ∧
      Monoid.elementOrderSum (Equiv.Perm (Fin 3)) = 13 ∧
      Monoid.elementOrderSum Q = 3 := by
  intro P Q
  have hcardP : Nat.card P = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcardQ : Nat.card Q = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hdisj : Disjoint P Q := by
    rw [Subgroup.disjoint_def]
    intro x hxP hxQ
    simp only [P, Q, Equiv.Perm.mem_alternatingGroup, MulAction.mem_stabilizer_iff] at hxP hxQ
    revert x hxP hxQ
    decide
  have hPQ : P.IsComplement' Q := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe, P, Q,
      Equiv.Perm.mem_alternatingGroup, MulAction.mem_stabilizer_iff]
    revert x
    decide
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ by
    have : Nat.card Q = 1 := hbot ▸ Subgroup.card_bot
    omega
  have hQ_ne_top : Q ≠ ⊤ := fun htop ↦ by
    have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have : Nat.card Q = 6 := by rw [htop, Subgroup.card_top, hcardG]
    omega
  have hfpf : ∀ h : Q, h ≠ 1 →
      MonoidHom.FixedPointFree (MulAut.conjNormal (h : Equiv.Perm (Fin 3)) : MulAut P) :=
    TauCeti.fixedPointFree_conjNormal_alternatingGroup_fin_three 0
  have hFrob : TauCeti.IsFrobeniusComplement Q :=
    TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree hPQ hQ_ne_bot hQ_ne_top hfpf
  have hexpP : ∀ x ∈ P, x ^ 3 = 1 := by
    intro x hx
    simp only [P, Equiv.Perm.mem_alternatingGroup] at hx
    revert x hx
    decide
  have hsums := elementOrderSum_of_isFrobeniusComplement_prime (n := 1)
    Nat.prime_three Nat.prime_two hFrob hPQ hexpP (by simpa using hcardP) hcardQ
  exact ⟨hFrob, hPQ, hcardP, hcardQ, by simpa using hsums.1, by simpa using hsums.2⟩

/-- Negative commuting witness: $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ has coprime
prime-order elements that commute and therefore is not a $\mathrm{CP}_1$-group. -/
theorem not_isCP1_multiplicative_zmod_six : ¬ IsCP1 (Multiplicative (ZMod 6)) := by
  intro h
  have hp : (orderOf (Multiplicative.ofAdd (1 : ZMod 6))).Prime := h.prime_orderOf (by decide)
  have h6 : orderOf (Multiplicative.ofAdd (1 : ZMod 6)) = 6 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  rw [h6] at hp
  exact absurd hp (by decide)

end Witnesses

end Group
