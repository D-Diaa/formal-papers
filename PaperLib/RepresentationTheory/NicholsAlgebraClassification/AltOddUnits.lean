module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltDiagonalCollapse
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.FieldTheory.Finite.Basic

/-!
# Odd-Order Alternating Unit-Action Helpers and Case II Collapse

This module supplies elementary, Zolotarev-free sign and arithmetic helpers for the
multiplicative action of `(ZMod L)ˣ` on `ZMod L`, non-existence of order-`3` non-real elements
in `alternatingGroup (Fin n)` (`n ≥ 5`), and the Case II (`Fin 3 × Bool` and `Fin 3`) collapse
branches used by `AltOddCollapse`.
-/

namespace NicholsAlgebra

open Equiv

public lemma zmod_ringHom_eq {N : ℕ} {R : Type*} [Ring R] (f g : ZMod N →+* R) (x : ZMod N) :
    f x = g x := by
  have h : ∀ n : ℕ, f (n : ZMod N) = g (n : ZMod N) := fun n ↦ by simp
  rcases eq_or_ne N 0 with rfl | hN
  · rcases Int.eq_nat_or_neg (x : ℤ) with ⟨k, hk | hk⟩
    · have hx : x = (k : ZMod 0) := hk
      rw [hx]; exact h k
    · have hx : x = -(k : ZMod 0) := hk
      rw [hx, map_neg, map_neg, h k]
  · have _ : NeZero N := ⟨hN⟩
    rw [← ZMod.natCast_zmod_val x]; exact h x.val

/-- If every element in the support of `P : Perm α` has minimal period `L` (with `L` even and
positive) and `P ^ L = 1`, then every cycle of `P` has length `L`, so
`#P.support = #P.cycleFactorsFinset * L` and `sign P = (-1) ^ #P.cycleFactorsFinset`. -/
public lemma sign_of_constant_cycle_len {α : Type*} [Fintype α] [DecidableEq α]
    (P : Perm α) (L : ℕ) (hL_even : Even L) (_hL_pos : 0 < L)
    (hpow : P ^ L = 1)
    (hmin : ∀ x ∈ P.support, ∀ r : ℕ, (P ^ r) x = x → L ∣ r) :
    P.support.card = P.cycleFactorsFinset.card * L ∧
    Perm.sign P = (-1 : ℤˣ) ^ P.cycleFactorsFinset.card := by
  have hlen : ∀ c ∈ P.cycleFactorsFinset, c.support.card = L := by
    intro c hc_mem
    obtain ⟨hc_cyc, hc_eq⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc_mem
    have hpow_eq : ∀ (r : ℕ) (a : α), a ∈ c.support →
        (c ^ r) a = (P ^ r) a ∧ (c ^ r) a ∈ c.support := by
      intro r
      induction r with
      | zero => intro a ha; exact ⟨rfl, ha⟩
      | succ r ih =>
        intro a ha
        obtain ⟨h1, h2⟩ := ih a ha
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hc_eq _ h2, h1]
        exact ⟨rfl, by rw [← h1, ← hc_eq _ h2]; exact Perm.apply_mem_support.mpr h2⟩
    obtain ⟨x, hx, _⟩ := id hc_cyc
    have hx_supp : x ∈ c.support := Perm.mem_support.mpr hx
    have hx_P : x ∈ P.support := Perm.mem_support.mpr (by rw [← hc_eq x hx_supp]; exact hx)
    have hdvd1 : L ∣ c.support.card := by
      apply hmin x hx_P
      rw [← (hpow_eq c.support.card x hx_supp).1, ← hc_cyc.orderOf, pow_orderOf_eq_one]
      rfl
    have hdvd2 : c.support.card ∣ L := by
      rw [← hc_cyc.orderOf, orderOf_dvd_iff_pow_eq_one]
      ext a
      by_cases ha : a ∈ c.support
      · rw [(hpow_eq L a ha).1, hpow]
      · have hfix : c a = a := Perm.notMem_support.mp ha
        have hfix_r : ∀ r : ℕ, (c ^ r) a = a := fun r ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
        exact hfix_r L
    exact Nat.dvd_antisymm hdvd2 hdvd1
  have hcard : P.support.card = P.cycleFactorsFinset.card * L := by
    rw [← Perm.sum_cycleType, Perm.cycleType_def]
    have hmap : P.cycleFactorsFinset.val.map (Finset.card ∘ Perm.support) =
        P.cycleFactorsFinset.val.map (fun _ ↦ L) :=
      Multiset.map_congr rfl fun c hc ↦ hlen c hc
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
    rfl
  have hsign : Perm.sign P = (-1 : ℤˣ) ^ P.cycleFactorsFinset.card := by
    have hprod := Perm.cycleFactorsFinset_noncommProd (f := P)
    conv_lhs => rw [← hprod]
    rw [Finset.map_noncommProd]
    have hterm : ∀ c ∈ P.cycleFactorsFinset, Perm.sign c = (-1 : ℤˣ) := fun c hc ↦ by
      have hc_cyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
      rw [hc_cyc.sign, hlen c hc, hL_even.neg_one_pow]
    rw [Finset.noncommProd_eq_prod]
    calc ∏ c ∈ P.cycleFactorsFinset, Perm.sign c
        = ∏ _c ∈ P.cycleFactorsFinset, (-1 : ℤˣ) := Finset.prod_congr rfl hterm
      _ = (-1 : ℤˣ) ^ P.cycleFactorsFinset.card := Finset.prod_const _
  exact ⟨hcard, hsign⟩

/-- Multiplication by a unit `u ∈ (ZMod L)ˣ` as a permutation of `ZMod L`. -/
@[expose] public def multPermZMod (L : ℕ) : (ZMod L)ˣ →* Perm (ZMod L) where
  toFun u :=
    { toFun := fun x ↦ u.1 * x
      invFun := fun x ↦ u⁻¹.1 * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

@[simp] public lemma multPermZMod_apply (L : ℕ) (u : (ZMod L)ˣ) (x : ZMod L) :
    multPermZMod L u x = u.1 * x := rfl

/-- Elementary lifting-the-exponent lemma: if `x ≡ 1 [MOD p]` then
`x ^ (p ^ j) ≡ 1 [MOD p ^ (j + 1)]`. -/
public lemma pow_prime_pow_modEq_one {p : ℕ} (hp : p.Prime) :
    ∀ (j x : ℕ), x ≡ 1 [MOD p] → x ^ (p ^ j) ≡ 1 [MOD p ^ (j + 1)] := by
  intro j
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih =>
    intro x hx
    have hj : x ^ (p ^ j) ≡ 1 [MOD p ^ (j + 1)] := ih x hx
    set y := x ^ (p ^ j)
    have hy1 : 1 ≤ y := by
      have hx_pos : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        rw [hx0] at hx
        have h1 : 1 % p = 0 := by
          rw [Nat.ModEq] at hx
          rw [← hx, Nat.zero_mod]
        exact hp.not_dvd_one (Nat.dvd_of_mod_eq_zero h1)
      exact Nat.one_le_pow _ _ hx_pos
    have hdiv1 : p ^ (j + 1) ∣ y - 1 := (Nat.modEq_iff_dvd' hy1).mp hj.symm
    have hdiv_p : p ∣ y - 1 := dvd_trans (dvd_pow_self p (by omega)) hdiv1
    have hy_mod_p : y ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' hy1).mpr hdiv_p |>.symm
    have hsum_mod : (∑ r ∈ Finset.range p, y ^ r) ≡ 0 [MOD p] := by
      have h1 : (∑ r ∈ Finset.range p, y ^ r) ≡ ∑ _r ∈ Finset.range p, 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcast : (y : ZMod p) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff y 1 p).mpr hy_mod_p
        rw [hcast, one_pow]
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hdiv2 : p ∣ ∑ r ∈ Finset.range p, y ^ r := Nat.modEq_zero_iff_dvd.mp hsum_mod
    have hgeom : (y - 1) * ∑ r ∈ Finset.range p, y ^ r = y ^ p - 1 := by
      have hz : ((y : ℤ) - 1) * ∑ r ∈ Finset.range p, (y : ℤ) ^ r = (y : ℤ) ^ p - 1 := by
        rw [mul_comm]; exact geom_sum_mul (y : ℤ) p
      have hyp1 : 1 ≤ y ^ p := Nat.one_le_pow p y hy1
      zify [hy1, hyp1]
      simpa using hz
    have hprod_dvd : p ^ (j + 2) ∣ y ^ p - 1 := by
      rw [← hgeom, pow_succ]
      exact mul_dvd_mul hdiv1 hdiv2
    have hgoal : y ^ p ≡ 1 [MOD p ^ (j + 2)] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow p y hy1)).mpr hprod_dvd).symm
    simpa [y, pow_succ, pow_mul] using hgoal

public lemma exists_odd_sign_multPerm_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (e rest : ℕ) [NeZero rest] (he_odd : Odd e) (hrest_odd : Odd rest)
    (hcop_pr : Nat.Coprime p rest) :
    ∃ b₀ : (ZMod (p ^ e * rest))ˣ,
      Perm.sign (multPermZMod (p ^ e * rest) b₀) = -1 ∧
      ZMod.castHom (dvd_mul_left rest (p ^ e)) (ZMod rest) b₀.1 = 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have he_pos : 0 < e := by rcases he_odd with ⟨r, hr⟩; omega
  have hrest_pos : 0 < rest := by rcases hrest_odd with ⟨r, hr⟩; omega
  set k := (p - 1).factorization 2
  set m := ordCompl[2] (p - 1)
  have hpm_eq : 2 ^ k * m = p - 1 := Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
  have hm_odd : Odd m := by
    have hcop2 : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by
      have h2 := Nat.prime_two.coprime_iff_not_dvd.mp hcop2
      omega)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, one_mul] at hpm_eq
    rcases hp_odd with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    omega
  have hm_pos : 0 < m := by rcases hm_odd with ⟨b, hb⟩; omega
  have h2k_even : Even (2 ^ k) := by
    refine ⟨2 ^ (k - 1), ?_⟩
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  -- Pick g₀ ∈ (ZMod p)ˣ of exact order 2^k
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hordγ : orderOf γ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units p]
  let g₀ : (ZMod p)ˣ := γ ^ m
  have hord_g₀ : orderOf g₀ = 2 ^ k := by
    rw [show g₀ = γ ^ m from rfl, orderOf_pow' γ (Nat.ne_of_gt hm_pos), hordγ, ← hpm_eq,
      Nat.gcd_eq_right (dvd_mul_left m (2 ^ k)), Nat.mul_div_cancel _ hm_pos]
  -- Lift g₀ to g₁ ∈ (ZMod (p ^ e))ˣ of exact order 2^k reducing to g₀ mod p
  let gNat : ℕ := g₀.1.val
  have hgNat_cop_p : Nat.Coprime gNat p := by
    have hunit : IsUnit (gNat : ZMod p) := by
      simp [gNat]
    exact (ZMod.isUnit_iff_coprime gNat p).mp hunit
  have hgNat_cop_pe : Nat.Coprime gNat (p ^ e) := hgNat_cop_p.pow_right e
  let uLift : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime gNat hgNat_cop_pe
  let g₁ : (ZMod (p ^ e))ˣ := uLift ^ (p ^ (e - 1))
  let πp : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt he_pos)) (ZMod p)
  have hπp_g₁ : πp g₁.1 = g₀.1 := by
    have hπp_u : πp uLift.1 = g₀.1 := by
      change πp (gNat : ZMod (p ^ e)) = g₀.1
      rw [map_natCast]; exact ZMod.natCast_zmod_val g₀.1
    have hg₀_p : ∀ j : ℕ, g₀.1 ^ (p ^ j) = g₀.1 := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_mul, ih]
        have hfermat : g₀.1 ^ (p - 1) = 1 := by
          have hdvd : orderOf g₀ ∣ p - 1 := by rw [hord_g₀, ← hpm_eq]; exact dvd_mul_right _ _
          have h1 : g₀ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
          exact congrArg Units.val h1
        calc g₀.1 ^ p = g₀.1 ^ ((p - 1) + 1) := congrArg (g₀.1 ^ ·) (by omega)
          _ = g₀.1 ^ (p - 1) * g₀.1 := pow_succ _ _
          _ = g₀.1 := by rw [hfermat, one_mul]
    have hval : g₁.1 = uLift.1 ^ (p ^ (e - 1)) := Units.val_pow_eq_pow_val uLift _
    rw [hval, map_pow, hπp_u, hg₀_p]
  have hg₁_pow : g₁ ^ (2 ^ k) = 1 := by
    have hmod_p : gNat ^ (2 ^ k) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have h1 : g₀.1 ^ (2 ^ k) = 1 := by
        have := pow_orderOf_eq_one g₀
        rw [hord_g₀] at this
        exact congrArg Units.val this
      simpa [gNat, ZMod.natCast_zmod_val] using h1
    have hmod_pe : (gNat ^ (2 ^ k)) ^ (p ^ (e - 1)) ≡ 1 [MOD p ^ e] := by
      have h1 := pow_prime_pow_modEq_one hp (e - 1) (gNat ^ (2 ^ k)) hmod_p
      rwa [Nat.sub_add_cancel he_pos] at h1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hval : g₁.1 ^ (2 ^ k) = ((gNat ^ (2 ^ k)) ^ (p ^ (e - 1)) : ℕ) := by
      have h1 : g₁.1 = (gNat : ZMod (p ^ e)) ^ (p ^ (e - 1)) := by
        simp [g₁, uLift]
      rw [h1, ← pow_mul, mul_comm (p ^ (e - 1)), pow_mul]
      push_cast; rfl
    rw [hval]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 (p ^ e)).mpr hmod_pe
  -- Combine (g₁, 1) via CRT into b₀ ∈ (ZMod (p ^ e * rest))ˣ
  have hcop_pe : Nat.Coprime (p ^ e) rest := hcop_pr.pow_left e
  let eCRT : ZMod (p ^ e * rest) ≃+* ZMod (p ^ e) × ZMod rest := ZMod.chineseRemainder hcop_pe
  let b₀ : (ZMod (p ^ e * rest))ˣ :=
    { val := eCRT.symm (g₁.1, 1)
      inv := eCRT.symm (g₁⁻¹.1, 1)
      val_inv := by rw [← map_mul]; simp
      inv_val := by rw [← map_mul]; simp }
  have hb₀_rest : ZMod.castHom (dvd_mul_left rest (p ^ e)) (ZMod rest) b₀.1 = 1 := by
    let f : ZMod (p ^ e * rest) →+* ZMod rest := (RingHom.snd _ _).comp eCRT.toRingHom
    rw [zmod_ringHom_eq (ZMod.castHom (dvd_mul_left rest (p ^ e)) (ZMod rest)) f b₀.1]
    simp [f, b₀]
  refine ⟨b₀, ?_, hb₀_rest⟩
  -- Transport multPermZMod (p ^ e * rest) b₀ along eCRT to P (x, y) = (g₁ * x, y)
  let P : Perm (ZMod (p ^ e) × ZMod rest) :=
    { toFun := fun z ↦ (g₁.1 * z.1, z.2)
      invFun := fun z ↦ (g₁⁻¹.1 * z.1, z.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp [← mul_assoc]
      right_inv := fun ⟨x, y⟩ ↦ by simp [← mul_assoc] }
  have hconj : eCRT.toEquiv.permCongr (multPermZMod (p ^ e * rest) b₀) = P := by
    ext ⟨x, y⟩ <;> simp [Equiv.permCongr_apply, multPermZMod, b₀, P, map_mul]
  have hsign_eq : Perm.sign (multPermZMod (p ^ e * rest) b₀) = Perm.sign P := by
    rw [← hconj, Perm.sign_permCongr]
  have hP_pow_apply : ∀ (r : ℕ) (z : ZMod (p ^ e) × ZMod rest),
      (P ^ r) z = ((g₁ ^ r).1 * z.1, z.2) := by
    intro r
    induction r with
    | zero => intro ⟨x, y⟩; simp
    | succ r ih =>
      intro ⟨x, y⟩
      rw [pow_succ', Perm.mul_apply, ih ⟨x, y⟩]
      simp [P, pow_succ', mul_assoc]
  have hP_pow : P ^ (2 ^ k) = 1 := by
    ext ⟨x, y⟩ <;> simp [hP_pow_apply, hg₁_pow]
  have hP_min : ∀ z ∈ P.support, ∀ r : ℕ, (P ^ r) z = z → 2 ^ k ∣ r := by
    intro ⟨x, y⟩ hz r hfix
    have hx0 : x ≠ 0 := fun hx ↦ by
      rw [Perm.mem_support] at hz
      apply hz; simp [P, hx]
    have hmul : ((g₁ ^ r).1 - 1) * x = 0 := by
      have h1 := congrArg Prod.fst hfix
      rw [hP_pow_apply] at h1
      dsimp only at h1
      rw [sub_mul, one_mul, h1, sub_self]
    have hnot_unit : ¬ IsUnit ((g₁ ^ r).1 - 1) := fun hu ↦ by
      rcases hu with ⟨u, hu⟩
      have h0 : u.1 * x = 0 := hu.symm ▸ hmul
      have hx' : x = 0 := by
        calc x = u⁻¹.1 * (u.1 * x) := by simp [← mul_assoc]
          _ = 0 := by rw [h0, mul_zero]
      exact hx0 hx'
    have hdvd_p : p ∣ ((g₁ ^ r).1 - 1).val := by
      by_contra hndvd
      have hcop1 : Nat.Coprime ((g₁ ^ r).1 - 1).val p :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hcop2 : Nat.Coprime ((g₁ ^ r).1 - 1).val (p ^ e) := hcop1.pow_right e
      have hu : IsUnit (((g₁ ^ r).1 - 1).val : ZMod (p ^ e)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcop2
      rw [ZMod.natCast_zmod_val] at hu
      exact hnot_unit hu
    have hg₀_r : g₀ ^ r = 1 := by
      apply Units.ext
      have hzero : πp ((g₁ ^ r).1 - 1) = 0 := by
        rw [← ZMod.natCast_zmod_val ((g₁ ^ r).1 - 1), map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd_p
      rw [map_sub, map_one, Units.val_pow_eq_pow_val, map_pow, hπp_g₁, sub_eq_zero] at hzero
      simpa using hzero
    rw [← hord_g₀]
    exact orderOf_dvd_iff_pow_eq_one.mpr hg₀_r
  have hP_supp : P.support =
      (Finset.univ.filter fun x : ZMod (p ^ e) ↦ x ≠ 0) ×ˢ (Finset.univ : Finset (ZMod rest)) := by
    ext ⟨x, y⟩
    simp only [Perm.mem_support, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
    constructor
    · intro hne hx; apply hne; simp [P, hx]
    · intro hx heq
      have h2k_dvd : 2 ^ k ∣ 1 := hP_min ⟨x, y⟩ (Perm.mem_support.mpr fun h ↦ by
        have h1 := congrArg Prod.fst h
        dsimp [P] at h1
        have hsub : (g₁.1 - 1) * x = 0 := by rw [sub_mul, one_mul, h1, sub_self]
        have hnu : ¬ IsUnit (g₁.1 - 1) := fun ⟨u, hu⟩ ↦ hx (by
          calc x = u⁻¹.1 * (u.1 * x) := by simp [← mul_assoc]
            _ = 0 := by rw [hu, hsub, mul_zero])
        have hdp : p ∣ (g₁.1 - 1).val := by
          by_contra hnd
          have hu : IsUnit ((g₁.1 - 1).val : ZMod (p ^ e)) :=
            (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e)
          rw [ZMod.natCast_zmod_val] at hu; exact hnu hu
        have hzero : πp (g₁.1 - 1) = 0 := by
          rw [← ZMod.natCast_zmod_val (g₁.1 - 1), map_natCast, ZMod.natCast_eq_zero_iff]; exact hdp
        rw [map_sub, map_one, hπp_g₁, sub_eq_zero] at hzero
        have hg₀1 : g₀ = 1 := Units.ext hzero
        have : orderOf g₀ = 1 := orderOf_eq_one_iff.mpr hg₀1
        rw [hord_g₀] at this
        have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
        omega) 1 (by simpa using heq)
      have hle : 2 ^ k ≤ 1 := Nat.le_of_dvd (by omega) h2k_dvd
      have hge : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
      omega
  obtain ⟨hsupp_eq, hsign_P⟩ := sign_of_constant_cycle_len P (2 ^ k) h2k_even h2k_pos hP_pow hP_min
  have hsupp_card : P.support.card = (p ^ e - 1) * rest := by
    rw [hP_supp, Finset.card_product, Finset.card_univ, ZMod.card rest]
    congr 1
    have hfil : (Finset.univ.filter fun x : ZMod (p ^ e) ↦ x ≠ 0) = Finset.univ.erase 0 := by
      ext x; simp
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card (p ^ e)]
  have hgeom_pe : p ^ e - 1 = (p - 1) * ∑ j ∈ Finset.range e, p ^ j := by
    have hz : ((p : ℤ) - 1) * ∑ j ∈ Finset.range e, (p : ℤ) ^ j = (p : ℤ) ^ e - 1 := by
      rw [mul_comm]; exact geom_sum_mul (p : ℤ) e
    have hp1 : 1 ≤ p := by omega
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
    zify [hp1, hpe1]
    exact hz.symm
  have hcyc_eq : P.cycleFactorsFinset.card = m * (∑ j ∈ Finset.range e, p ^ j) * rest := by
    apply Nat.mul_right_cancel h2k_pos
    calc P.cycleFactorsFinset.card * 2 ^ k
        = P.support.card := hsupp_eq.symm
      _ = (p ^ e - 1) * rest := hsupp_card
      _ = (2 ^ k * m * ∑ j ∈ Finset.range e, p ^ j) * rest := by rw [hgeom_pe, ← hpm_eq]
      _ = m * (∑ j ∈ Finset.range e, p ^ j) * rest * 2 ^ k := by ring
  have hsum_odd : Odd (∑ j ∈ Finset.range e, p ^ j) := by
    rw [Nat.odd_iff]
    have hmod2 : (∑ j ∈ Finset.range e, p ^ j) ≡ ∑ _j ∈ Finset.range e, 1 [MOD 2] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp2 : (p : ZMod 2) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff p 1 2).mpr (Nat.odd_iff.mp hp_odd)
      rw [hp2, one_pow]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hmod2
    rw [Nat.ModEq] at hmod2
    have he1 : e % 2 = 1 := Nat.odd_iff.mp he_odd
    omega
  have hcyc_odd : Odd P.cycleFactorsFinset.card := by
    rw [hcyc_eq]
    exact (hm_odd.mul hsum_odd).mul hrest_odd
  rw [hsign_eq, hsign_P, hcyc_odd.neg_one_pow]

/-- For odd `L` whose every prime factor `p ≥ 5` occurs to an even exponent, there exists
`ι ∈ (ZMod L)ˣ` with `Perm.sign (multPermZMod L ι) = 1`, `ι ≡ 1 [MOD ordProj[3] L]`,
and `ι ≡ -1 [MOD ordCompl[3] L]`. -/
public lemma exists_even_sign_neg_one_mod_ordCompl3 (L : ℕ) [NeZero L] (hL_odd : Odd L)
    (heven_ge5 : ∀ p : ℕ, p.Prime → 5 ≤ p → Even (L.factorization p)) :
    let q3 := ordProj[3] L
    let s := ordCompl[3] L
    ∃ ι : (ZMod L)ˣ,
      Perm.sign (multPermZMod L ι) = 1 ∧
      ZMod.castHom (Nat.ordProj_dvd L 3) (ZMod q3) ι.1 = 1 ∧
      ZMod.castHom (Nat.ordCompl_dvd L 3) (ZMod s) ι.1 = -1 := by
  intro q3 s
  have hL_pos : 0 < L := by rcases hL_odd with ⟨r, hr⟩; omega
  have hL_ne : L ≠ 0 := Nat.ne_of_gt hL_pos
  have hq3s : q3 * s = L := Nat.ordProj_mul_ordCompl_eq_self L 3
  have hs_pos : 0 < s := Nat.ordCompl_pos 3 hL_ne
  have hs_ne : s ≠ 0 := Nat.ne_of_gt hs_pos
  have hq3_pos : 0 < q3 := Nat.ordProj_pos L 3
  have hcop : Nat.Coprime q3 s := (Nat.coprime_ordCompl Nat.prime_three hL_ne).pow_left _
  have hs_odd : Odd s := hL_odd.of_dvd_nat (Nat.ordCompl_dvd L 3)
  have _ : NeZero q3 := ⟨Nat.ne_of_gt hq3_pos⟩
  have _ : NeZero s := ⟨hs_ne⟩
  -- Every prime factor of s is ≥ 5 and has even exponent, so s is an odd square, hence s % 4 = 1.
  have hs_even_fac : ∀ p ∈ s.factorization.support, Even (s.factorization p) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_s : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h2 ↦ by
      rw [h2] at hp_dvd_s; rcases hs_odd with ⟨r, hr⟩; omega
    have hp_ne3 : p ≠ 3 := fun h3 ↦ by
      rw [h3] at hp_dvd_s
      exact Nat.prime_three.not_dvd_one
        ((Nat.coprime_ordCompl Nat.prime_three hL_ne).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_s)
    have hp5 : 5 ≤ p := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      by_contra hlt
      interval_cases p
      · exact hp_ne2 rfl
      · exact hp_ne3 rfl
      · exact absurd hp_prime (by decide)
    have hfac_eq : s.factorization p = L.factorization p := by
      have h1 : L.factorization p = q3.factorization p + s.factorization p := by
        rw [← hq3s, Nat.factorization_mul (Nat.ne_of_gt hq3_pos) hs_ne, Finsupp.add_apply]
      have hq3_zero : q3.factorization p = 0 := by
        change (3 ^ L.factorization 3).factorization p = 0
        have hnot3 : ¬ p ∣ 3 := fun hd ↦
          hp_ne3 (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp_prime.ne_one)
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hnot3,
          smul_zero]
      omega
    rw [hfac_eq]
    exact heven_ge5 p hp_prime hp5
  have hs_sq : ∃ t : ℕ, s = t ^ 2 := by
    refine ⟨∏ p ∈ s.factorization.support, p ^ (s.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_ne]
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul]
    obtain ⟨r, hr⟩ := hs_even_fac p hp
    congr 1; omega
  have hs_mod4 : 4 ∣ s - 1 := by
    obtain ⟨t, ht⟩ := hs_sq
    have ht_odd : Odd t := by
      rw [ht] at hs_odd
      by_contra hnot
      have hte : Even t := Nat.not_odd_iff_even.mp hnot
      rcases hte with ⟨a, ha⟩
      rcases hs_odd with ⟨b, hb⟩
      have : 2 * (2 * a * a) = 2 * b + 1 := by
        calc 2 * (2 * a * a) = (a + a) ^ 2 := by ring
          _ = 2 * b + 1 := by rw [← ha, hb]
      omega
    rcases ht_odd with ⟨a, ha⟩
    refine ⟨a * (a + 1), ?_⟩
    have : s = 4 * (a * (a + 1)) + 1 := by rw [ht, ha]; ring
    omega
  -- Construct ι via CRT on ZMod (q3 * s) ≃+* ZMod q3 × ZMod s, then cast along q3 * s = L.
  let eMul : ZMod L ≃+* ZMod (q3 * s) := ZMod.ringEquivCongr hq3s.symm
  let eCRT : ZMod L ≃+* ZMod q3 × ZMod s := eMul.trans (ZMod.chineseRemainder hcop)
  let uInv : (ZMod L)ˣ :=
    { val := eCRT.symm (1, -1)
      inv := eCRT.symm (1, -1)
      val_inv := by rw [← map_mul]; simp
      inv_val := by rw [← map_mul]; simp }
  have huInv_q3 : ZMod.castHom (Nat.ordProj_dvd L 3) (ZMod q3) uInv.1 = 1 := by
    let f : ZMod L →+* ZMod q3 := (RingHom.fst _ _).comp eCRT.toRingHom
    rw [zmod_ringHom_eq _ f uInv.1]; simp [f, uInv]
  have huInv_s : ZMod.castHom (Nat.ordCompl_dvd L 3) (ZMod s) uInv.1 = -1 := by
    let f : ZMod L →+* ZMod s := (RingHom.snd _ _).comp eCRT.toRingHom
    rw [zmod_ringHom_eq _ f uInv.1]; simp [f, uInv]
  refine ⟨uInv, ?_, huInv_q3, huInv_s⟩
  let P : Perm (ZMod q3 × ZMod s) :=
    { toFun := fun z ↦ (z.1, -z.2)
      invFun := fun z ↦ (z.1, -z.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp }
  have hconj : eCRT.toEquiv.permCongr (multPermZMod L uInv) = P := by
    ext ⟨x, y⟩ <;> simp [Equiv.permCongr_apply, multPermZMod_apply, uInv, P, map_mul]
  have hsign_eq : Perm.sign (multPermZMod L uInv) = Perm.sign P := by
    rw [← hconj, Perm.sign_permCongr]
  have hP2 : P ^ 2 = 1 := by ext ⟨x, y⟩ <;> simp [sq, P]
  have hP_min : ∀ z ∈ P.support, ∀ r : ℕ, (P ^ r) z = z → 2 ∣ r := by
    intro z hz r hfix
    rw [Perm.mem_support] at hz
    by_contra hndvd
    have hmod : r % 2 = 1 := by omega
    have hPr : P ^ r = P := by
      conv_lhs => rw [← Nat.div_add_mod r 2, pow_add, pow_mul, hP2, one_pow, one_mul, hmod,
        pow_one]
    rw [hPr] at hfix
    exact hz hfix
  obtain ⟨hsupp_eq, hsign_P⟩ := sign_of_constant_cycle_len P 2 ⟨1, rfl⟩ (by omega) hP2 hP_min
  have htwo_unit : IsUnit (2 : ZMod s) :=
    (ZMod.isUnit_iff_coprime 2 s).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hs_odd with ⟨a, ha⟩; omega))
  have hP_supp : P.support =
      (Finset.univ : Finset (ZMod q3)) ×ˢ (Finset.univ.filter fun y : ZMod s ↦ y ≠ 0) := by
    ext ⟨x, y⟩
    simp only [Perm.mem_support, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · intro hne hy; apply hne; simp [P, hy]
    · intro hy heq
      have h1 : -y = y := congrArg Prod.snd heq
      have h2y : (2 : ZMod s) * y = 0 := by
        calc (2 : ZMod s) * y = y + y := two_mul y
          _ = -y + y := by rw [h1]
          _ = 0 := neg_add_cancel y
      rcases htwo_unit with ⟨u, hu⟩
      have hy0 : y = 0 := by
        calc y = u⁻¹.1 * (u.1 * y) := by simp [← mul_assoc]
          _ = 0 := by rw [hu, h2y, mul_zero]
      exact hy hy0
  have hsupp_card : P.support.card = q3 * (s - 1) := by
    rw [hP_supp, Finset.card_product, Finset.card_univ, ZMod.card q3]
    congr 1
    have hfil : (Finset.univ.filter fun y : ZMod s ↦ y ≠ 0) = Finset.univ.erase 0 := by
      ext y; simp
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card s]
  have hcyc_even : Even P.cycleFactorsFinset.card := by
    rcases hs_mod4 with ⟨t, ht⟩
    refine ⟨q3 * t, ?_⟩
    have hmul : P.cycleFactorsFinset.card * 2 = (q3 * t + q3 * t) * 2 := by
      rw [← hsupp_eq, hsupp_card, ht]; ring
    exact Nat.mul_right_cancel (by omega : 0 < 2) hmul
  rw [hsign_eq, hsign_P, hcyc_even.neg_one_pow]

/-- A non-identity non-real element of `alternatingGroup (Fin n)` (`n ≥ 5`) cannot have order `3`.
-/
public lemma not_orderOf_eq_three_of_nonreal {n : ℕ} (hn : 5 ≤ n)
    {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (hnonreal : ¬ ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹) :
    orderOf σ ≠ 3 := by
  intro hord3
  have hno_odd_cent : ∀ u : Perm (Fin n), Perm.sign u = -1 → ¬ Commute u σ.1 := by
    intro u hsu hcomm
    have hconj : IsConj σ.1 (σ.1)⁻¹ :=
      Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv σ.1).symm
    rcases isConj_iff.mp hconj with ⟨v, hv⟩
    by_cases hsv : Perm.sign v = 1
    · refine hnonreal ⟨⟨v, Perm.mem_alternatingGroup.mpr hsv⟩, Subtype.ext ?_⟩
      exact hv
    · have hsv_neg : Perm.sign v = -1 :=
        (Int.units_eq_one_or (Perm.sign v)).resolve_left hsv
      have hvu_sign : Perm.sign (v * u) = 1 := by rw [map_mul, hsv_neg, hsu]; decide
      refine hnonreal ⟨⟨v * u, Perm.mem_alternatingGroup.mpr hvu_sign⟩, Subtype.ext ?_⟩
      change (v * u) * σ.1 * (v * u)⁻¹ = (σ.1)⁻¹
      calc (v * u) * σ.1 * (v * u)⁻¹ = v * (u * σ.1 * u⁻¹) * v⁻¹ := by group
        _ = v * σ.1 * v⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
        _ = (σ.1)⁻¹ := hv
  have hσ3 : σ.1 ^ 3 = 1 := by
    have := pow_orderOf_eq_one σ
    rw [hord3] at this
    simpa using congrArg Subtype.val this
  set F := σ.1.cycleFactorsFinset
  have hF_len : ∀ c ∈ F, c.support.card = 3 := by
    intro c hc
    obtain ⟨hc_cyc, hc_eq⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    have hc3 : c ^ 3 = 1 := by
      ext x
      by_cases hx : x ∈ c.support
      · have h1 : c x ∈ c.support := Perm.apply_mem_support.mpr hx
        have h2 : c (c x) ∈ c.support := Perm.apply_mem_support.mpr h1
        have h3 : (c ^ 3) x = (σ.1 ^ 3) x := by
          simp only [pow_succ', pow_zero, Perm.mul_apply, Perm.coe_one, id_eq]
          rw [hc_eq x hx, ← hc_eq x hx, hc_eq _ h1, ← hc_eq _ h1, hc_eq _ h2, hc_eq _ h1,
            hc_eq x hx]
        rw [h3, hσ3]
      · have hfix : c x = x := Perm.notMem_support.mp hx
        simp [pow_succ', hfix]
    have hdvd : c.support.card ∣ 3 := by
      rw [← hc_cyc.orderOf]; exact orderOf_dvd_of_pow_eq_one hc3
    have hge2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
    have hle3 : c.support.card ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : c.support.card <;> omega
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : σ.1 = 1 := by
      have h := Perm.cycleFactorsFinset_noncommProd (f := σ.1)
      have h2 := Finset.noncommProd_congr hemp (fun _ _ ↦ rfl)
        (Perm.cycleFactorsFinset_mem_commute σ.1)
      exact h.symm.trans (h2.trans (Finset.noncommProd_empty id _))
    exact hσ (Subtype.ext h1)
  by_cases hcard1 : F.card = 1
  · have hsupp_card : σ.1.support.card = 3 := by
      rw [← Perm.sum_cycleType, Perm.cycleType_def]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
      have hcm : c ∈ F := by rw [hc]; exact Finset.mem_singleton_self c
      rw [show σ.1.cycleFactorsFinset = F from rfl, hc]
      simpa using hF_len c hcm
    have hcompl_card : (Finset.univ \ σ.1.support).card ≥ 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsupp_card]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ σ.1.support).card)
    have ha' : σ.1 a = a := Perm.notMem_support.mp (Finset.mem_sdiff.mp ha).2
    have hb' : σ.1 b = b := Perm.notMem_support.mp (Finset.mem_sdiff.mp hb).2
    refine hno_odd_cent (Equiv.swap a b) (Perm.sign_swap hab) ?_
    change Equiv.swap a b * σ.1 = σ.1 * Equiv.swap a b
    ext x
    simp only [Perm.mul_apply, Equiv.swap_apply_def]
    by_cases h1 : x = a
    · subst h1; simp [ha', hb']
    · by_cases h2 : x = b
      · subst h2; simp [ha', hb', h1]
      · have h1' : σ.1 x ≠ a := fun h ↦ h1 (σ.1.injective (h.trans ha'.symm))
        have h2' : σ.1 x ≠ b := fun h ↦ h2 (σ.1.injective (h.trans hb'.symm))
        simp [h1, h2, h1', h2']
  · have hcard2 : 1 < F.card := by
      have := Finset.Nonempty.card_pos hF_ne; omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hcard2
    have hdisj12 : Perm.Disjoint c₁ c₂ :=
      Perm.cycleFactorsFinset_pairwise_disjoint σ.1 hc₁ hc₂ hc12
    have hc₁_cyc : c₁.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
    have hc₂_cyc : c₂.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp hc₂).1
    have hlen1 : c₁.support.card = 3 := hF_len c₁ hc₁
    have hlen2 : c₂.support.card = 3 := hF_len c₂ hc₂
    obtain ⟨a₀, ha₀_ne, _⟩ := id hc₁_cyc
    obtain ⟨b₀, hb₀_ne, _⟩ := id hc₂_cyc
    let a₁ := c₁ a₀; let a₂ := c₁ a₁
    let b₁ := c₂ b₀; let b₂ := c₂ b₁
    have hc₁_ord : c₁ ^ 3 = 1 := by
      rw [← hlen1, ← hc₁_cyc.orderOf]; exact pow_orderOf_eq_one c₁
    have hc₂_ord : c₂ ^ 3 = 1 := by
      rw [← hlen2, ← hc₂_cyc.orderOf]; exact pow_orderOf_eq_one c₂
    have ha₂_next : c₁ a₂ = a₀ := by
      have h := congrFun (congrArg DFunLike.coe hc₁_ord) a₀
      simpa [a₁, a₂, pow_succ', Perm.mul_apply] using h
    have hb₂_next : c₂ b₂ = b₀ := by
      have h := congrFun (congrArg DFunLike.coe hc₂_ord) b₀
      simpa [b₁, b₂, pow_succ', Perm.mul_apply] using h
    have ha01 : a₀ ≠ a₁ := fun h ↦ ha₀_ne h.symm
    have ha12 : a₁ ≠ a₂ := fun h ↦ ha01 (c₁.injective h)
    have ha02 : a₀ ≠ a₂ := fun h ↦ ha01 (by rw [← ha₂_next, ← h])
    have hb01 : b₀ ≠ b₁ := fun h ↦ hb₀_ne h.symm
    have hb12 : b₁ ≠ b₂ := fun h ↦ hb01 (c₂.injective h)
    have hb02 : b₀ ≠ b₂ := fun h ↦ hb01 (by rw [← hb₂_next, ← h])
    have ha_supp : a₀ ∈ c₁.support ∧ a₁ ∈ c₁.support ∧ a₂ ∈ c₁.support := by
      have h0 : a₀ ∈ c₁.support := Perm.mem_support.mpr ha₀_ne
      have h1 : a₁ ∈ c₁.support := Perm.apply_mem_support.mpr h0
      exact ⟨h0, h1, Perm.apply_mem_support.mpr h1⟩
    have hb_supp : b₀ ∈ c₂.support ∧ b₁ ∈ c₂.support ∧ b₂ ∈ c₂.support := by
      have h0 : b₀ ∈ c₂.support := Perm.mem_support.mpr hb₀_ne
      have h1 : b₁ ∈ c₂.support := Perm.apply_mem_support.mpr h0
      exact ⟨h0, h1, Perm.apply_mem_support.mpr h1⟩
    have hab : ∀ x ∈ c₁.support, ∀ y ∈ c₂.support, x ≠ y := fun x hx y hy hxy ↦ by
      subst hxy
      rcases hdisj12 x with h1 | h2
      · exact (Perm.mem_support.mp hx) h1
      · exact (Perm.mem_support.mp hy) h2
    have hne_ab : a₀ ≠ b₀ ∧ a₀ ≠ b₁ ∧ a₀ ≠ b₂ ∧ a₁ ≠ b₀ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧
        a₂ ≠ b₀ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ :=
      ⟨hab _ ha_supp.1 _ hb_supp.1, hab _ ha_supp.1 _ hb_supp.2.1, hab _ ha_supp.1 _ hb_supp.2.2,
       hab _ ha_supp.2.1 _ hb_supp.1, hab _ ha_supp.2.1 _ hb_supp.2.1,
       hab _ ha_supp.2.1 _ hb_supp.2.2, hab _ ha_supp.2.2 _ hb_supp.1,
       hab _ ha_supp.2.2 _ hb_supp.2.1, hab _ ha_supp.2.2 _ hb_supp.2.2⟩
    let u : Perm (Fin n) := Equiv.swap a₀ b₀ * Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂
    have hu_sign : Perm.sign u = -1 := by
      rw [show u = Equiv.swap a₀ b₀ * Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ from rfl,
        map_mul, map_mul, Perm.sign_swap hne_ab.1, Perm.sign_swap hne_ab.2.2.2.2.1,
        Perm.sign_swap hne_ab.2.2.2.2.2.2.2.2]
      decide
    have hsupp1 : c₁.support = {a₀, a₁, a₂} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        by_contra hnot
        have hsub : ({a₀, a₁, a₂} : Finset (Fin n)) ⊆ c₁.support := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact ha_supp.1
          · exact ha_supp.2.1
          · exact ha_supp.2.2
        have hcard3 : ({a₀, a₁, a₂} : Finset (Fin n)).card = 3 := by
          simp [ha01, ha02, ha12]
        have hlt : ({a₀, a₁, a₂} : Finset (Fin n)).card < c₁.support.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hx)⟩)
        omega
      · simp [ha01, ha02, ha12, hlen1]
    have hsupp2 : c₂.support = {b₀, b₁, b₂} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        by_contra hnot
        have hsub : ({b₀, b₁, b₂} : Finset (Fin n)) ⊆ c₂.support := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hb_supp.1
          · exact hb_supp.2.1
          · exact hb_supp.2.2
        have hcard3 : ({b₀, b₁, b₂} : Finset (Fin n)).card = 3 := by
          simp [hb01, hb02, hb12]
        have hlt : ({b₀, b₁, b₂} : Finset (Fin n)).card < c₂.support.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hx)⟩)
        omega
      · simp [hb01, hb02, hb12, hlen2]
    have hσ_a : σ.1 a₀ = a₁ ∧ σ.1 a₁ = a₂ ∧ σ.1 a₂ = a₀ := by
      have h1 := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).2
      exact ⟨(h1 a₀ ha_supp.1).symm, (h1 a₁ ha_supp.2.1).symm,
        (h1 a₂ ha_supp.2.2).symm.trans ha₂_next⟩
    have hσ_b : σ.1 b₀ = b₁ ∧ σ.1 b₁ = b₂ ∧ σ.1 b₂ = b₀ := by
      have h2 := (Perm.mem_cycleFactorsFinset_iff.mp hc₂).2
      exact ⟨(h2 b₀ hb_supp.1).symm, (h2 b₁ hb_supp.2.1).symm,
        (h2 b₂ hb_supp.2.2).symm.trans hb₂_next⟩
    have hu_eval : u a₀ = b₀ ∧ u a₁ = b₁ ∧ u a₂ = b₂ ∧ u b₀ = a₀ ∧ u b₁ = a₁ ∧ u b₂ = a₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [u, Equiv.swap_apply_of_ne_of_ne, ha01, ha02, ha12, ha01.symm, ha02.symm, ha12.symm,
          hb01, hb02, hb12, hb01.symm, hb02.symm, hb12.symm,
          hne_ab.2.1, hne_ab.2.2.1, hne_ab.2.2.2.1,
          hne_ab.2.2.2.2.2.1, hne_ab.2.2.2.2.2.2.1, hne_ab.2.2.2.2.2.2.2.1,
          hne_ab.2.1.symm, hne_ab.2.2.1.symm, hne_ab.2.2.2.1.symm,
          hne_ab.2.2.2.2.2.1.symm, hne_ab.2.2.2.2.2.2.1.symm, hne_ab.2.2.2.2.2.2.2.1.symm]
    refine hno_odd_cent u hu_sign ?_
    change u * σ.1 = σ.1 * u
    ext x
    simp only [Perm.mul_apply]
    by_cases hx1 : x = a₀
    · subst hx1; rw [hσ_a.1, hu_eval.1, hu_eval.2.1, hσ_b.1]
    · by_cases hx2 : x = a₁
      · subst hx2; rw [hσ_a.2.1, hu_eval.2.1, hu_eval.2.2.1, hσ_b.2.1]
      · by_cases hx3 : x = a₂
        · subst hx3; rw [hσ_a.2.2, hu_eval.2.2.1, hu_eval.1, hσ_b.2.2]
        · by_cases hy1 : x = b₀
          · subst hy1; rw [hσ_b.1, hu_eval.2.2.2.1, hu_eval.2.2.2.2.1, hσ_a.1]
          · by_cases hy2 : x = b₁
            · subst hy2; rw [hσ_b.2.1, hu_eval.2.2.2.2.1, hu_eval.2.2.2.2.2, hσ_a.2.1]
            · by_cases hy3 : x = b₂
              · subst hy3; rw [hσ_b.2.2, hu_eval.2.2.2.2.2, hu_eval.2.2.2.1, hσ_a.2.2]
              · have hu_x : u x = x := by
                  simp [u, Equiv.swap_apply_of_ne_of_ne, hx1, hx2, hx3, hy1, hy2, hy3]
                have hu_σx : u (σ.1 x) = σ.1 x := by
                  have hne' : σ.1 x ≠ a₀ ∧ σ.1 x ≠ a₁ ∧ σ.1 x ≠ a₂ ∧
                      σ.1 x ≠ b₀ ∧ σ.1 x ≠ b₁ ∧ σ.1 x ≠ b₂ := by
                    refine ⟨fun h ↦ hx3 (σ.1.injective (h.trans hσ_a.2.2.symm)),
                      fun h ↦ hx1 (σ.1.injective (h.trans hσ_a.1.symm)),
                      fun h ↦ hx2 (σ.1.injective (h.trans hσ_a.2.1.symm)),
                      fun h ↦ hy3 (σ.1.injective (h.trans hσ_b.2.2.symm)),
                      fun h ↦ hy1 (σ.1.injective (h.trans hσ_b.1.symm)),
                      fun h ↦ hy2 (σ.1.injective (h.trans hσ_b.2.1.symm))⟩
                  simp [u, Equiv.swap_apply_of_ne_of_ne, hne'.1, hne'.2.1, hne'.2.2.1,
                    hne'.2.2.2.1, hne'.2.2.2.2.1, hne'.2.2.2.2.2]
                rw [hu_x, hu_σx]


public section

universe u w

/-- Case II (`Fin 3 × Bool` and `Fin 3`) collapse for odd-order non-real elements of `A_n`
(`n ≥ 5`) whose cycle lengths have even exponent at every prime `p ≥ 5`. -/
theorem not_finite_inducedYD_of_odd_nonreal_caseII
    {K : Type u} [Field K] [CharZero K]
    {W : Type w} [AddCommGroup W] [Module K W]
    {n : ℕ} (hn : 5 ≤ n) {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (hnonreal : ¬ ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W))
    {w : W} (hw0 : w ≠ 0)
    (lamC : σ.1.cycleFactorsFinset → K)
    (hlamC_ord : ∀ c : σ.1.cycleFactorsFinset, (lamC c) ^ c.1.support.card = 1)
    (hlamC_ne : ∀ c : σ.1.cycleFactorsFinset, lamC c ≠ 0)
    (hProd : (∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ) →* Perm (Fin n))
    [∀ c : σ.1.cycleFactorsFinset, NeZero c.1.support.card]
    (hProd_sign : ∀ a, Perm.sign (hProd a) =
      ∏ c : σ.1.cycleFactorsFinset, Perm.sign (multPermZMod c.1.support.card (a c)))
    (hProd_conj_inj : Function.Injective
      (fun a : ∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ ↦
        conjAct (hProd a) σ.1))
    (hact_hProd : ∀ (a : ∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ)
      (ha : hProd a ∈ alternatingGroup (Fin n)),
      MonoidAlgebra.single (conjAct (⟨hProd a, ha⟩ : alternatingGroup (Fin n)) σ) (1 : K) •
        InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
        (∏ c : σ.1.cycleFactorsFinset, (lamC c) ^ (a c).1.val) •
          InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w)
    (hL_odd : ∀ c : σ.1.cycleFactorsFinset, Odd c.1.support.card)
    (hL_ge3 : ∀ c : σ.1.cycleFactorsFinset, 3 ≤ c.1.support.card)
    (hL_pos : ∀ c : σ.1.cycleFactorsFinset, 0 < c.1.support.card)
    (hord_eq : ∀ c : σ.1.cycleFactorsFinset, orderOf c.1 = c.1.support.card)
    (hσ_noncomm : σ.1 = Finset.univ.noncommProd (fun c : σ.1.cycleFactorsFinset ↦ c.1)
      (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2))
    (hD_pos : 0 < Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)))
    (hcop_q3D : Nat.Coprime
      (ordProj[3] (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c))))
      (ordCompl[3] (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)))))
    (hord_lamD' : orderOf ((∏ c : σ.1.cycleFactorsFinset, lamC c) ^
      (ordCompl[3] (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c))))) = 3)
    (hlamCD'_mod : ∀ (c : σ.1.cycleFactorsFinset) {a b : ℕ},
      a ≡ b [MOD ordProj[3] c.1.support.card] →
      ((lamC c) ^ (ordCompl[3]
        (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c))))) ^ a =
      ((lamC c) ^ (ordCompl[3]
        (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c))))) ^ b)
    (heven_all : ∀ (c : σ.1.cycleFactorsFinset) (p : ℕ),
      p.Prime → 5 ≤ p → Even (c.1.support.card.factorization p)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let F := σ.1.cycleFactorsFinset
  let L : F → ℕ := fun c ↦ c.1.support.card
  let lam : K := ∏ c : F, lamC c
  let d := orderOf lam
  let dC : F → ℕ := fun c ↦ orderOf (lamC c)
  let D : ℕ := Finset.univ.lcm dC
  let q3D := ordProj[3] D
  let D' := ordCompl[3] D
  have hlam_ord : ∀ c : F, dC c ∣ L c := fun c ↦ orderOf_dvd_of_pow_eq_one (hlamC_ord c)
  have hlamD'_sq_ne1 : (lam ^ D') ^ 2 ≠ 1 := fun h ↦ by
    have hdvd : 3 ∣ 2 := hord_lamD' ▸ orderOf_dvd_of_pow_eq_one h
    omega
  have hlamD'_cube : (lam ^ D') ^ 3 = 1 := by
    rw [← hord_lamD']; exact pow_orderOf_eq_one _
  let x₀ : conjClass (alternatingGroup (Fin n)) σ := ⟨σ, self_mem_conjClass σ⟩
  let v₀ : InducedYDModule K (alternatingGroup (Fin n)) σ ρ := InducedYDModule.single ρ x₀ w
  by_cases hCaseIIa : ∃ (c₀ : F) (p : ℕ), p.Prime ∧ 5 ≤ p ∧ p ^ 2 ∣ L c₀
  · -- SUBCASE IIa: ∃ c₀ ∈ F, ∃ p ≥ 5 prime, p ^ 2 ∣ L c₀ → collapse on Fin 3 × Bool
    obtain ⟨c₀, p, hp, hp5, hp2_dvd⟩ := hCaseIIa
    set e := (L c₀).factorization p
    have he_ge2 : 2 ≤ e :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (hL_pos c₀))).mp hp2_dvd
    set pe := p ^ e
    set rest := ordCompl[p] (L c₀)
    have hL0_eq : pe * rest = L c₀ := Nat.ordProj_mul_ordCompl_eq_self (L c₀) p
    have hcop_pr : Nat.Coprime pe rest :=
      (Nat.coprime_ordCompl hp (Nat.ne_of_gt (hL_pos c₀))).pow_left e
    -- Construct u ∈ (ZMod (L c₀))ˣ with u ≡ 1 + p^(e-1) [MOD p^e] and u ≡ 1 [MOD rest]
    have hsq0 : ((p ^ (e - 1) : ℕ) : ZMod pe) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    have hp_mul0 : (p : ZMod pe) * ((p ^ (e - 1) : ℕ) : ZMod pe) = 0 := by
      rw [← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e),
        ZMod.natCast_self]
    have hu_pe_pow : ∀ k : ℕ,
        (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) ^ k =
          1 + (k : ZMod pe) * ((p ^ (e - 1) : ℕ) : ZMod pe) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, ← sq, hsq0,
          mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    let u_pe : (ZMod pe)ˣ :=
      { val := 1 + ((p ^ (e - 1) : ℕ) : ZMod pe)
        inv := (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) ^ (p - 1)
        val_inv := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hu_pe_pow, hp_mul0, add_zero]
        inv_val := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hu_pe_pow, hp_mul0, add_zero] }
    have hu_pe_p : u_pe ^ p = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      change (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) ^ p = 1
      rw [hu_pe_pow, hp_mul0, add_zero]
    let eCRT0 : ZMod (L c₀) ≃+* ZMod pe × ZMod rest :=
      (ZMod.ringEquivCongr hL0_eq.symm).trans (ZMod.chineseRemainder hcop_pr)
    let u₀ : (ZMod (L c₀))ˣ :=
      { val := eCRT0.symm (u_pe.1, 1)
        inv := eCRT0.symm (u_pe⁻¹.1, 1)
        val_inv := by rw [← map_mul]; simp
        inv_val := by rw [← map_mul]; simp }
    have hu₀_p : u₀ ^ p = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have : eCRT0 (u₀.1 ^ p) = eCRT0 1 := by
        rw [map_pow, map_one]; simp [u₀]
        have h1 := congrArg Units.val hu_pe_p
        simpa using h1
      exact eCRT0.injective this
    have hu₀_sq : u₀ = (u₀ ^ ((p + 1) / 2)) ^ 2 := by
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have h2 : (p + 1) / 2 * 2 = p + 1 := by rcases hp_odd with ⟨r, hr⟩; omega
      rw [← pow_mul, h2, pow_succ, hu₀_p, one_mul]
    -- Construct ι c ∈ (ZMod (L c))ˣ with even sign, ≡ 1 mod 3^e_c, ≡ -1 mod s_c
    have hι_ex : ∀ c : F, ∃ ι : (ZMod (L c))ˣ,
        Perm.sign (multPermZMod (L c) ι) = 1 ∧
        ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) ι.1 = 1 ∧
        ZMod.castHom (Nat.ordCompl_dvd (L c) 3) (ZMod (ordCompl[3] (L c))) ι.1 = -1 :=
      fun c ↦ exists_even_sign_neg_one_mod_ordCompl3 (L c) (hL_odd c) (heven_all c)
    let ιF : ∀ c : F, (ZMod (L c))ˣ := fun c ↦ Classical.choose (hι_ex c)
    have hι_spec : ∀ c : F,
        Perm.sign (multPermZMod (L c) (ιF c)) = 1 ∧
        ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) (ιF c).1 = 1 ∧
        ZMod.castHom (Nat.ordCompl_dvd (L c) 3) (ZMod (ordCompl[3] (L c))) (ιF c).1 = -1 :=
      fun c ↦ Classical.choose_spec (hι_ex c)
    have hιF_sign : Perm.sign (hProd ιF) = 1 := by
      rw [hProd_sign]
      exact Finset.prod_eq_one fun c _ ↦ (hι_spec c).1
    let singleU : ∀ c : F, (ZMod (L c))ˣ := fun c ↦ if h : c = c₀ then h ▸ u₀ else 1
    have hsingleU_sign : Perm.sign (hProd singleU) = 1 := by
      let halfU : ∀ c : F, (ZMod (L c))ˣ := fun c ↦
        if h : c = c₀ then h ▸ (u₀ ^ ((p + 1) / 2)) else 1
      have hsq : singleU = halfU ^ 2 := by
        funext c; by_cases hc : c = c₀
        · subst hc; simp [singleU, halfU, ← hu₀_sq]
        · simp [singleU, halfU, hc]
      rw [hsq, map_pow, map_pow]
      rcases Int.units_eq_one_or (Perm.sign (hProd halfU)) with h | h <;> simp [h]
    have hu₀_q3 : ZMod.castHom (Nat.ordProj_dvd (L c₀) 3)
        (ZMod (ordProj[3] (L c₀))) u₀.1 = 1 := by
      have hq3_dvd_rest : ordProj[3] (L c₀) ∣ rest := by
        have h3p : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_prime hp).mp hd; omega
        have hcop3p : Nat.Coprime (ordProj[3] (L c₀)) pe := (h3p.pow_left _).pow_right e
        exact hcop3p.dvd_of_dvd_mul_left (hL0_eq.symm ▸ Nat.ordProj_dvd (L c₀) 3)
      let f : ZMod (L c₀) →+* ZMod (ordProj[3] (L c₀)) :=
        (ZMod.castHom hq3_dvd_rest _).comp ((RingHom.snd _ _).comp eCRT0.toRingHom)
      rw [zmod_ringHom_eq _ f u₀.1]
      dsimp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, u₀]
      rw [RingEquiv.apply_symm_apply]
      exact map_one _
    have hsingleU_q3 : ∀ c : F, ZMod.castHom (Nat.ordProj_dvd (L c) 3)
        (ZMod (ordProj[3] (L c))) (singleU c).1 = 1 := by
      intro c; by_cases hc : c = c₀
      · subst hc; simpa [singleU] using hu₀_q3
      · simp only [singleU, hc, ↓reduceDIte, Units.val_one, map_one]
    -- Family on Fin 3 × Bool
    let xFam : Fin 3 × Bool → (∀ c : F, (ZMod (L c))ˣ) := fun a ↦
      singleU ^ a.1.1 * (if a.2 then ιF else 1)
    have hxFam_mem : ∀ a : Fin 3 × Bool, hProd (xFam a) ∈ alternatingGroup (Fin n) := by
      intro ⟨k, b⟩
      have hx_eq : xFam (k, b) = singleU ^ k.1 * (if b then ιF else 1) := rfl
      rw [Perm.mem_alternatingGroup, hx_eq,
        map_mul, map_pow, map_mul, map_pow, hsingleU_sign, one_pow, one_mul]
      cases b <;> simp [hιF_sign]
    let tFam : Fin 3 × Bool → alternatingGroup (Fin n) := fun a ↦ ⟨hProd (xFam a), hxFam_mem a⟩
    let q : Matrix (Fin 3 × Bool) (Fin 3 × Bool) K :=
      Matrix.of fun i j ↦ ∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)
    have hq_ne : ∀ i j, q i j ≠ 0 := fun i j ↦
      Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ (hlamC_ne c)
    have hact : ∀ i j, MonoidAlgebra.single (conjAct ((tFam j)⁻¹ * tFam i) σ) (1 : K) • v₀ =
        q i j • v₀ := by
      intro i j
      have hsub : (tFam j)⁻¹ * tFam i =
          ⟨hProd ((xFam j)⁻¹ * xFam i), by
            rw [map_mul, map_inv]; exact mul_mem (inv_mem (tFam j).2) (tFam i).2⟩ := by
        apply Subtype.ext
        change (hProd (xFam j))⁻¹ * hProd (xFam i) = hProd ((xFam j)⁻¹ * xFam i)
        simp [map_mul, map_inv]
      rw [hsub, hact_hProd ((xFam j)⁻¹ * xFam i) _]
      rfl
    -- Verify hinj on Fin 3 × Bool
    have hinj : Function.Injective (fun a : Fin 3 × Bool ↦ conjAct (tFam a) σ) := by
      intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hij
      have hxeq : xFam (k₁, b₁) = xFam (k₂, b₂) := hProd_conj_inj (congrArg Subtype.val hij)
      have hc0_eq : u₀ ^ k₁.1 * (if b₁ then ιF c₀ else 1) =
          u₀ ^ k₂.1 * (if b₂ then ιF c₀ else 1) := by
        have h := congrFun hxeq c₀
        cases b₁ <;> cases b₂ <;> simpa [xFam, singleU] using h
      -- Reduce mod p: u₀ ≡ 1 [MOD p], ιF c₀ ≡ -1 [MOD p]
      have hp_dvd_L0 : p ∣ L c₀ := dvd_trans (dvd_pow_self p (by omega)) hp2_dvd
      have hp_dvd_pe : p ∣ pe := dvd_pow_self p (by omega)
      have hp_dvd_s0 : p ∣ ordCompl[3] (L c₀) := by
        have h3p : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_prime hp).mp hd; omega
        have hcop3p : Nat.Coprime (ordProj[3] (L c₀)) p := h3p.pow_left _
        exact hcop3p.symm.dvd_of_dvd_mul_left (by rwa [Nat.ordProj_mul_ordCompl_eq_self])
      have hu₀_modp : ZMod.castHom hp_dvd_L0 (ZMod p) u₀.1 = 1 := by
        let f : ZMod (L c₀) →+* ZMod p :=
          (ZMod.castHom hp_dvd_pe (ZMod p)).comp ((RingHom.fst _ _).comp eCRT0.toRingHom)
        rw [zmod_ringHom_eq _ f u₀.1]
        dsimp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, u₀]
        rw [RingEquiv.apply_symm_apply]
        change ZMod.castHom hp_dvd_pe (ZMod p) (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) = 1
        rw [map_add, map_one, map_natCast]
        have h0 : ((p ^ (e - 1) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p (by omega))
        rw [h0, add_zero]
      have hι_modp : ZMod.castHom hp_dvd_L0 (ZMod p) (ιF c₀).1 = -1 := by
        let f : ZMod (L c₀) →+* ZMod p :=
          (ZMod.castHom hp_dvd_s0 (ZMod p)).comp
            (ZMod.castHom (Nat.ordCompl_dvd (L c₀) 3) (ZMod (ordCompl[3] (L c₀))))
        rw [zmod_ringHom_eq _ f (ιF c₀).1]
        dsimp only [f, RingHom.comp_apply]
        rw [(hι_spec c₀).2.2, map_neg, map_one]
      have hb_eq : b₁ = b₂ := by
        have h1 := congrArg
          (fun u : (ZMod (L c₀))ˣ ↦ ZMod.castHom hp_dvd_L0 (ZMod p) u.1) hc0_eq
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hu₀_modp,
          one_pow, one_mul] at h1
        have hne1 : (1 : ZMod p) ≠ -1 := by
          intro heq
          have h2 : (2 : ZMod p) = 0 := by linear_combination heq
          have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd2
          omega
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_one, map_one, hι_modp] at h1
          exact absurd h1 hne1
        · simp only [↓reduceIte, Bool.false_eq_true, Units.val_one, map_one, hι_modp] at h1
          exact absurd h1.symm hne1
        · rfl
      subst hb_eq
      have hk_eq : k₁ = k₂ := by
        have hu_eq : u₀ ^ k₁.1 = u₀ ^ k₂.1 := mul_right_cancel hc0_eq
        have hpe_eq : u_pe.1 ^ k₁.1 = u_pe.1 ^ k₂.1 := by
          have h1 := congrArg (fun u : (ZMod (L c₀))ˣ ↦ (eCRT0 u.1).1) hu_eq
          simpa [u₀] using h1
        change (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) ^ k₁.1 =
          (1 + ((p ^ (e - 1) : ℕ) : ZMod pe)) ^ k₂.1 at hpe_eq
        rw [hu_pe_pow, hu_pe_pow] at hpe_eq
        have hdiff :
            ((k₁.1 : ZMod pe) - (k₂.1 : ZMod pe)) * ((p ^ (e - 1) : ℕ) : ZMod pe) = 0 := by
          linear_combination hpe_eq
        have hle_or : ∀ (a b : ℕ), a < 3 → b < 3 → a ≤ b →
            ((b - a : ℕ) : ZMod pe) * ((p ^ (e - 1) : ℕ) : ZMod pe) = 0 → a = b := by
          intro a b ha hb hab h0
          rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
          have hdvd_p : p ∣ b - a := by
            have hpe' : pe = p ^ (e - 1) * p := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
            rw [hpe', mul_comm (b - a)] at h0
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (e - 1))).mp h0
          by_contra hne
          have hpos : 0 < b - a := by omega
          have hle : p ≤ b - a := Nat.le_of_dvd hpos hdvd_p
          omega
        rcases le_total k₁.1 k₂.1 with hle | hle
        · refine Fin.ext (hle_or k₁.1 k₂.1 k₁.2 k₂.2 hle ?_)
          rw [Nat.cast_sub hle]; linear_combination -hdiff
        · refine Fin.ext ((hle_or k₂.1 k₁.1 k₂.2 k₁.2 hle ?_).symm)
          rw [Nat.cast_sub hle]; exact hdiff
      rw [hk_eq]
    -- Helper: for EVERY i, j and c, ((xFam j c)⁻¹ * xFam i c) ≡ 1 [MOD ordProj[3] (L c)]
    have hq3_one : ∀ (i j : Fin 3 × Bool) (c : F),
        ((xFam j c)⁻¹ * xFam i c).1.val ≡ 1 [MOD ordProj[3] (L c)] := by
      intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ c
      have _ : NeZero (L c) := ⟨Nat.ne_of_gt (hL_pos c)⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      let πq : ZMod (L c) →+* ZMod (ordProj[3] (L c)) :=
        ZMod.castHom (Nat.ordProj_dvd (L c) 3) _
      rw [← map_natCast πq, ZMod.natCast_zmod_val, Nat.cast_one]
      have h1 : ∀ a : Fin 3 × Bool, πq (xFam a c).1 = 1 := fun ⟨k, b⟩ ↦ by
        cases b
        · simp only [xFam, πq, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, Pi.pow_apply,
            Pi.one_apply, mul_one, Units.val_pow_eq_pow_val, map_pow, hsingleU_q3 c, one_pow]
        · simp only [xFam, πq, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, Units.val_mul,
            Units.val_pow_eq_pow_val, map_mul, map_pow, hsingleU_q3 c, (hι_spec c).2.1,
            one_pow, one_mul]
      have hinv : πq (xFam (k₂, b₂) c)⁻¹.1 = 1 := by
        have := congrArg πq (xFam (k₂, b₂) c).mul_inv
        rw [map_mul, h1, one_mul, map_one] at this; exact this
      rw [Units.val_mul, map_mul, hinv, h1, one_mul]
    -- Verify q i j ^ D' = lam ^ D' for all i, j!
    have hq_D' : ∀ i j : Fin 3 × Bool, q i j ^ D' = lam ^ D' := by
      intro i j
      simp only [q, Matrix.of_apply, lam, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← pow_mul, mul_comm _ D', pow_mul]
      exact (hlamCD'_mod c (hq3_one i j c)).trans (pow_one _)
    -- Verify hprod by checking Z ^ D' = 1 and Z ^ q3D = 1 (since Nat.Coprime q3D D')!
    have hprod : ∏ i : Fin 3 × Bool, ∏ j : Fin 3 × Bool, q i j = 1 := by
      let Z := ∏ i : Fin 3 × Bool, ∏ j : Fin 3 × Bool, q i j
      have hZD' : Z ^ D' = 1 := by
        have hstep : Z ^ D' = ((lam ^ D') ^ 6) ^ 6 := by
          dsimp only [Z]
          rw [← Finset.prod_pow]
          simp_rw [← Finset.prod_pow, hq_D', Finset.prod_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        rw [hstep]
        calc ((lam ^ D') ^ 6) ^ 6 = ((lam ^ D') ^ 3) ^ 12 := by ring
          _ = 1 := by rw [hlamD'_cube, one_pow]
      have hZq3D : Z ^ q3D = 1 := by
        -- Pull out product over c : F; ((lamC c)^q3D) has order dividing ordCompl[3] (L c)
        have hswap : Z ^ q3D = ∏ c : F, ((lamC c) ^ q3D) ^
            (∑ i : Fin 3 × Bool, ∑ j : Fin 3 × Bool, ((xFam j c)⁻¹ * xFam i c).1.val) := by
          dsimp only [Z, q, Matrix.of_apply]
          rw [← Finset.prod_pow]
          simp_rw [← Finset.prod_pow]
          calc (∏ i : Fin 3 × Bool, ∏ j : Fin 3 × Bool,
                ∏ c : F, ((lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)) ^ q3D)
              = ∏ i : Fin 3 × Bool, ∏ c : F, ∏ j : Fin 3 × Bool,
                  ((lamC c) ^ q3D) ^ (((xFam j c)⁻¹ * xFam i c).1.val) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                rw [Finset.prod_comm]
                refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
                rw [← pow_mul, mul_comm _ q3D, pow_mul]
            _ = ∏ c : F, ∏ i : Fin 3 × Bool, ∏ j : Fin 3 × Bool,
                  ((lamC c) ^ q3D) ^ (((xFam j c)⁻¹ * xFam i c).1.val) := Finset.prod_comm
            _ = ∏ c : F, ((lamC c) ^ q3D) ^
                  (∑ i : Fin 3 × Bool, ∑ j : Fin 3 × Bool,
                    ((xFam j c)⁻¹ * xFam i c).1.val) :=
                Finset.prod_congr rfl fun c _ ↦ by simp_rw [Finset.prod_pow_eq_pow_sum]
        rw [hswap]
        refine Finset.prod_eq_one fun c _ ↦ ?_
        have hord_c : ((lamC c) ^ q3D) ^ (ordCompl[3] (L c)) = 1 := by
          rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
          have hdvd1 : ordProj[3] (dC c) ∣ q3D :=
            Nat.ordProj_dvd_ordProj_of_dvd (Nat.ne_of_gt hD_pos)
              (Finset.dvd_lcm (Finset.mem_univ c)) 3
          have hdvd2 : ordCompl[3] (dC c) ∣ ordCompl[3] (L c) :=
            Nat.ordCompl_dvd_ordCompl_of_dvd (hlam_ord c) 3
          change dC c ∣ q3D * ordCompl[3] (L c)
          rw [← Nat.ordProj_mul_ordCompl_eq_self (dC c) 3]
          exact mul_dvd_mul hdvd1 hdvd2
        have hsum_dvd : ordCompl[3] (L c) ∣
            ∑ i : Fin 3 × Bool, ∑ j : Fin 3 × Bool, ((xFam j c)⁻¹ * xFam i c).1.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have _ : NeZero (L c) := ⟨Nat.ne_of_gt (hL_pos c)⟩
          let πs : ZMod (L c) →+* ZMod (ordCompl[3] (L c)) :=
            ZMod.castHom (Nat.ordCompl_dvd (L c) 3) _
          rw [Nat.cast_sum]
          simp_rw [Nat.cast_sum]
          have hterm : ∀ i j : Fin 3 × Bool,
              ((((xFam j c)⁻¹ * xFam i c).1.val : ℕ) : ZMod (ordCompl[3] (L c))) =
                πs ((xFam j c)⁻¹.1 * (xFam i c).1) := fun i j ↦ by
            rw [← map_natCast πs, ZMod.natCast_zmod_val, Units.val_mul]
          simp_rw [hterm]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
          rw [Fintype.sum_bool, map_mul, map_mul]
          have ht : πs (xFam (k₁, true) c).1 = πs ((singleU c ^ k₁.1).1) * (-1) := by
            change πs ((singleU c ^ k₁.1).1 * (ιF c).1) = _
            rw [map_mul]
            exact congrArg (πs ((singleU c ^ k₁.1).1) * ·) (hι_spec c).2.2
          have hf : πs (xFam (k₁, false) c).1 = πs ((singleU c ^ k₁.1).1) := by
            simp [xFam]
          rw [ht, hf]; ring
        rcases hsum_dvd with ⟨t', ht'⟩
        rw [ht', pow_mul, hord_c, one_pow]
      have hdvd1 : orderOf Z ∣ D' := orderOf_dvd_of_pow_eq_one hZD'
      have hdvd2 : orderOf Z ∣ q3D := orderOf_dvd_of_pow_eq_one hZq3D
      have hdvd_gcd : orderOf Z ∣ Nat.gcd q3D D' := Nat.dvd_gcd hdvd2 hdvd1
      rw [hcop_q3D.gcd_eq_one] at hdvd_gcd
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_gcd)
    -- Verify hpair: (q i₀ j * q j i₀) ^ D' = (lam ^ D') ^ 2 ≠ 1
    have hpair : ∀ j : Fin 3 × Bool,
        j ≠ (0, false) → q (0, false) j * q j (0, false) ≠ 1 := by
      intro j _ h1
      have h1D' : (q (0, false) j * q j (0, false)) ^ D' = 1 := by rw [h1, one_pow]
      rw [mul_pow, hq_D', hq_D', ← sq] at h1D'
      exact hlamD'_sq_ne1 h1D'
    exact not_finite_inducedYD_of_conj_family
      ρ (0, false) tFam hinj hw0 q hq_ne hact hprod hpair
  · -- SUBCASE IIb: every L c is a power of 3, orderOf σ ≠ 3 ⇒ ∃ c₀, 9 ∣ L c₀, d = 3
    push Not at hCaseIIa
    have hLc_pow3 : ∀ c : F, L c = ordProj[3] (L c) := by
      intro c
      have hs1 : ordCompl[3] (L c) = 1 := by
        by_contra hne1
        have hgt1 : 1 < ordCompl[3] (L c) := by
          have hpos_s : 0 < ordCompl[3] (L c) := Nat.ordCompl_pos 3 (Nat.ne_of_gt (hL_pos c))
          omega
        let p := (ordCompl[3] (L c)).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_s : p ∣ ordCompl[3] (L c) := Nat.minFac_dvd _
        have hp_dvd_L : p ∣ L c := dvd_trans hp_dvd_s (Nat.ordCompl_dvd (L c) 3)
        have hp_ne2 : p ≠ 2 := fun h2 ↦ by
          rw [h2] at hp_dvd_L
          rcases hL_odd c with ⟨r, hr⟩
          change L c = 2 * r + 1 at hr
          omega
        have hp_ne3 : p ≠ 3 := fun h3 ↦ by
          rw [h3] at hp_dvd_s
          exact Nat.prime_three.not_dvd_one
            ((Nat.coprime_ordCompl Nat.prime_three (Nat.ne_of_gt (hL_pos c))).gcd_eq_one ▸
              Nat.dvd_gcd dvd_rfl hp_dvd_s)
        have hp5 : 5 ≤ p := by
          have := hp.two_le; by_contra hlt
          interval_cases p
          · exact hp_ne2 rfl
          · exact hp_ne3 rfl
          · exact absurd hp (by decide)
        have hfac_pos : 0 < (L c).factorization p := by
          have hge : 1 ≤ (L c).factorization p :=
            (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (hL_pos c))).mp
              (by rw [pow_one]; exact hp_dvd_L)
          omega
        have hfac_even : Even ((L c).factorization p) := heven_all c p hp hp5
        have hfac_ge2 : 2 ≤ (L c).factorization p := by
          rcases hfac_even with ⟨r, hr⟩; omega
        exact hCaseIIa c p hp hp5
          ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (hL_pos c))).mpr hfac_ge2)
      have h := Nat.ordProj_mul_ordCompl_eq_self (L c) 3
      rw [hs1, mul_one] at h; exact h.symm
    -- Hence D is a power of 3, so d = 3 (since d ∣ D and 3 ∣ d ∧ ¬ 9 ∣ d)!
    have hd_eq3 : d = 3 := by
      have hD'_eq1 : D' = 1 := by
        have hdvd : D ∣ ∏ c : F, L c := Finset.lcm_dvd fun c _ ↦
          dvd_trans (hlam_ord c) (Finset.dvd_prod_of_mem L (Finset.mem_univ c))
        have hprod_ordCompl : ordCompl[3] (∏ c : F, L c) = 1 := by
          have hgen : ∀ S : Finset F, ordCompl[3] (∏ c ∈ S, L c) = 1 := by
            intro S; induction S using Finset.cons_induction with
            | empty => simp
            | cons c s _ ih =>
              rw [Finset.prod_cons, Nat.ordCompl_mul, ih, mul_one]
              conv_lhs => rw [hLc_pow3 c]
              exact Nat.ordCompl_self_pow Nat.prime_three
          exact hgen Finset.univ
        exact Nat.dvd_one.mp (hprod_ordCompl ▸ Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 3)
      have h := hord_lamD'
      change orderOf (lam ^ D') = 3 at h
      rwa [hD'_eq1, pow_one] at h
    have hlam3 : lam ^ 3 = 1 := by rw [← hd_eq3]; exact pow_orderOf_eq_one lam
    have hlam2_ne : lam ^ 2 ≠ 1 := fun h ↦ by
      have : 3 ∣ 2 := hd_eq3 ▸ orderOf_dvd_of_pow_eq_one h; omega
    -- Since orderOf σ ≠ 3, there exists c₀ ∈ F with 9 ∣ L c₀!
    have hex9 : ∃ c₀ : F, 9 ∣ L c₀ := by
      by_contra hno9; push Not at hno9
      have hL_eq3 : ∀ c : F, L c = 3 := fun c ↦ by
        have hge3 : 3 ≤ L c := hL_ge3 c
        have hpow := hLc_pow3 c
        change L c = 3 ^ (L c).factorization 3 at hpow
        have hlt2 : (L c).factorization 3 < 2 := by
          by_contra hge2
          have hposL : 0 < L c := hL_pos c
          have h9 : 3 ^ 2 ∣ L c :=
            (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hposL)).mpr (by omega)
          exact hno9 c (by norm_num at h9; exact h9)
        have hne0 : (L c).factorization 3 ≠ 0 := fun h0 ↦ by
          rw [h0, pow_zero] at hpow; omega
        have h1 : (L c).factorization 3 = 1 := by omega
        rw [h1, pow_one] at hpow; exact hpow
      have hσ3 : σ ^ 3 = 1 := by
        apply Subtype.ext
        change σ.1 ^ 3 = 1
        rw [hσ_noncomm]
        have hcomm_right : ∀ (c : F) (T : Finset F)
            (hT : (T : Set F).Pairwise (Function.onFun Commute fun c' : F ↦ c'.1)),
            Commute c.1 (T.noncommProd (fun c' : F ↦ c'.1) hT) := by
          intro c T; induction T using Finset.cons_induction with
          | empty => intro hT; rw [Finset.noncommProd_empty]; exact Commute.one_right _
          | cons a t _ iha =>
            intro hT; rw [Finset.noncommProd_cons]
            exact (Perm.cycleFactorsFinset_mem_commute' σ.1 c.2 a.2).mul_right (iha _)
        have hgen : ∀ (S : Finset F)
            (hS : (S : Set F).Pairwise (Function.onFun Commute fun c : F ↦ c.1)),
            (S.noncommProd (fun c : F ↦ c.1) hS) ^ 3 = 1 := by
          intro S; induction S using Finset.cons_induction with
          | empty => intro hS; rw [Finset.noncommProd_empty, one_pow]
          | cons c s hc ih =>
            intro hS
            rw [Finset.noncommProd_cons]
            have hs_pw : (s : Set F).Pairwise (Function.onFun Commute fun c' : F ↦ c'.1) :=
              fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2
            have hcm := hcomm_right c s hs_pw
            rw [hcm.mul_pow, ih hs_pw, mul_one, ← hL_eq3 c]
            dsimp only [L]
            rw [← hord_eq c, pow_orderOf_eq_one]
        exact hgen Finset.univ _
      have hord_dvd3 : orderOf σ ∣ 3 := orderOf_dvd_of_pow_eq_one hσ3
      have hord_ne1 : orderOf σ ≠ 1 := fun h1 ↦ hσ (orderOf_eq_one_iff.mp h1)
      have hord3 : orderOf σ = 3 :=
        (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 |>.resolve_left hord_ne1
      exact not_orderOf_eq_three_of_nonreal hn hσ hnonreal hord3
    obtain ⟨c₀, h9_L0⟩ := hex9
    let L₀ := L c₀
    let q0 := L₀ / 3
    have hL0_pos : 0 < L₀ := hL_pos c₀
    have h3q0 : 3 * q0 = L₀ := Nat.mul_div_cancel' (dvd_trans (by norm_num : 3 ∣ 9) h9_L0)
    have hq0_ge3 : 3 ≤ q0 := by rcases h9_L0 with ⟨t', ht'⟩; omega
    have h3_q0 : 3 ∣ q0 := by rcases h9_L0 with ⟨t', ht'⟩; exact ⟨t', by omega⟩
    have hq0_sq0 : ((q0 : ZMod L₀)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      rcases h3_q0 with ⟨t', ht'⟩
      exact ⟨t', by rw [← h3q0, ht']; ring⟩
    have hu_pow : ∀ k : ℕ,
        (1 + (q0 : ZMod L₀)) ^ k = 1 + (k : ZMod L₀) * (q0 : ZMod L₀) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, ← sq, hq0_sq0,
          mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    have h3q0_0 : (3 : ZMod L₀) * (q0 : ZMod L₀) = 0 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, h3q0, ZMod.natCast_self]
    let u₀ : (ZMod L₀)ˣ :=
      { val := 1 + (q0 : ZMod L₀)
        inv := (1 + (q0 : ZMod L₀)) ^ 2
        val_inv := by rw [← pow_succ', hu_pow 3]; simpa using h3q0_0
        inv_val := by rw [← pow_succ, hu_pow 3]; simpa using h3q0_0 }
    have hu₀_cube : u₀ ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      change (1 + (q0 : ZMod L₀)) ^ 3 = 1
      rw [hu_pow 3]; simpa using h3q0_0
    have hu₀_sq : u₀ = (u₀ ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hu₀_cube, one_mul]
    let singleU : ∀ c : F, (ZMod (L c))ˣ := fun c ↦ if h : c = c₀ then h ▸ u₀ else 1
    have hsingleU_sign : Perm.sign (hProd singleU) = 1 := by
      let halfU : ∀ c : F, (ZMod (L c))ˣ := fun c ↦
        if h : c = c₀ then h ▸ (u₀ ^ 2) else 1
      have hsq : singleU = halfU ^ 2 := by
        funext c; by_cases hc : c = c₀
        · subst hc; simp [singleU, halfU, ← hu₀_sq]
        · simp [singleU, halfU, hc]
      rw [hsq, map_pow, map_pow]
      rcases Int.units_eq_one_or (Perm.sign (hProd halfU)) with h | h <;> simp [h]
    -- Family on Fin 3
    let xFam : Fin 3 → (∀ c : F, (ZMod (L c))ˣ) := fun a ↦ singleU ^ a.1
    have hxFam_mem : ∀ a : Fin 3, hProd (xFam a) ∈ alternatingGroup (Fin n) := fun a ↦ by
      rw [Perm.mem_alternatingGroup, show xFam a = singleU ^ a.1 from rfl,
        map_pow, map_pow, hsingleU_sign, one_pow]
    let tFam : Fin 3 → alternatingGroup (Fin n) := fun a ↦ ⟨hProd (xFam a), hxFam_mem a⟩
    let ω : K := (lamC c₀) ^ q0
    have hω3 : ω ^ 3 = 1 := by
      rw [show ω = (lamC c₀) ^ q0 from rfl, ← pow_mul, mul_comm q0 3, h3q0]
      exact hlamC_ord c₀
    have hω_ne : ω ≠ 0 := pow_ne_zero _ (hlamC_ne c₀)
    have hlam_ne : lam ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦ hlamC_ne c
    let q : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of fun i j ↦ lam * ω ^ ((i.1 + 3 - j.1) % 3)
    have hq_ne : ∀ i j : Fin 3, q i j ≠ 0 := fun i j ↦
      mul_ne_zero hlam_ne (pow_ne_zero _ hω_ne)
    -- Compute ((xFam j c₀)⁻¹ * xFam i c₀).1.val = 1 + ((i + 3 - j) % 3) * q0
    have hu₀_diff_val : ∀ i j : Fin 3,
        (((u₀ ^ j.1)⁻¹ * u₀ ^ i.1).1.val) = 1 + ((i.1 + 3 - j.1) % 3) * q0 := by
      intro i j
      have _ : NeZero L₀ := ⟨Nat.ne_of_gt (hL_pos c₀)⟩
      have hpow_eq : (u₀ ^ j.1)⁻¹ * u₀ ^ i.1 = u₀ ^ ((i.1 + 3 - j.1) % 3) := by
        apply mul_left_cancel (a := u₀ ^ j.1)
        rw [← mul_assoc, mul_inv_cancel, one_mul, ← pow_add]
        have hmod : j.1 + (i.1 + 3 - j.1) % 3 ≡ i.1 [MOD 3] := by
          have h1 := Nat.mod_modEq (i.1 + 3 - j.1) 3
          have h2 : j.1 + (i.1 + 3 - j.1) = i.1 + 3 := by omega
          calc j.1 + (i.1 + 3 - j.1) % 3 ≡ j.1 + (i.1 + 3 - j.1) [MOD 3] := h1.add_left _
            _ = i.1 + 3 := h2
            _ ≡ i.1 [MOD 3] := by rw [Nat.ModEq, Nat.add_mod_right]
        have hrem : ∀ k : ℕ, u₀ ^ k = u₀ ^ (k % 3) := fun k ↦ by
          conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hu₀_cube, one_pow, one_mul]
        rw [hrem i.1, hrem (j.1 + (i.1 + 3 - j.1) % 3), hmod]
      rw [hpow_eq, Units.val_pow_eq_pow_val]
      change ((1 + (q0 : ZMod L₀)) ^ ((i.1 + 3 - j.1) % 3)).val = _
      rw [hu_pow]
      have hlt : 1 + ((i.1 + 3 - j.1) % 3) * q0 < L₀ := by
        have hle2 : (i.1 + 3 - j.1) % 3 ≤ 2 := by omega
        have hmul_le : ((i.1 + 3 - j.1) % 3) * q0 ≤ 2 * q0 := Nat.mul_le_mul_right q0 hle2
        omega
      have hcast : (1 + (((i.1 + 3 - j.1) % 3 : ℕ) : ZMod L₀) * (q0 : ZMod L₀)) =
          ((1 + ((i.1 + 3 - j.1) % 3) * q0 : ℕ) : ZMod L₀) := by
        push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    have hact : ∀ i j : Fin 3,
        MonoidAlgebra.single (conjAct ((tFam j)⁻¹ * tFam i) σ) (1 : K) • v₀ = q i j • v₀ := by
      intro i j
      have hsub : (tFam j)⁻¹ * tFam i =
          ⟨hProd ((xFam j)⁻¹ * xFam i), by
            rw [map_mul, map_inv]; exact mul_mem (inv_mem (tFam j).2) (tFam i).2⟩ := by
        apply Subtype.ext
        change (hProd (xFam j))⁻¹ * hProd (xFam i) = hProd ((xFam j)⁻¹ * xFam i)
        simp [map_mul, map_inv]
      rw [hsub, hact_hProd ((xFam j)⁻¹ * xFam i) _]
      congr 1
      have hval_other : ∀ c : F, c ≠ c₀ → (((xFam j c)⁻¹ * xFam i c).1.val) = 1 := by
        intro c hne
        have _ : NeZero (L c) := ⟨Nat.ne_of_gt (hL_pos c)⟩
        have h1 : (xFam j c)⁻¹ * xFam i c = 1 := by simp [xFam, singleU, hne]
        rw [h1, Units.val_one]
        have hge3 : 3 ≤ L c := hL_ge3 c
        exact (ZMod.val_one_eq_one_mod (L c)).trans (Nat.mod_eq_of_lt (by omega))
      have hval_c0 :
          (((xFam j c₀)⁻¹ * xFam i c₀).1.val) = 1 + ((i.1 + 3 - j.1) % 3) * q0 := by
        simpa [xFam, singleU] using hu₀_diff_val i j
      have hsplit : (∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)) =
          (lamC c₀) ^ (1 + ((i.1 + 3 - j.1) % 3) * q0) *
            ∏ c ∈ Finset.univ.erase c₀, lamC c := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀), hval_c0]
        congr 1
        refine Finset.prod_congr rfl fun c hc ↦ ?_
        rw [hval_other c (Finset.ne_of_mem_erase hc), pow_one]
      change (∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)) = q i j
      rw [hsplit, pow_add, pow_one, mul_comm ((i.1 + 3 - j.1) % 3) q0, pow_mul]
      calc lamC c₀ * ω ^ ((i.1 + 3 - j.1) % 3) * ∏ c ∈ Finset.univ.erase c₀, lamC c
          = (lamC c₀ * ∏ c ∈ Finset.univ.erase c₀, lamC c) * ω ^ ((i.1 + 3 - j.1) % 3) := by
            ring
        _ = lam * ω ^ ((i.1 + 3 - j.1) % 3) := by
            rw [Finset.mul_prod_erase Finset.univ lamC (Finset.mem_univ c₀)]
    have hinj : Function.Injective (fun i : Fin 3 ↦ conjAct (tFam i) σ) := by
      intro i j hij
      have hxeq := hProd_conj_inj (congrArg Subtype.val hij)
      have hc0 : u₀ ^ i.1 = u₀ ^ j.1 := by
        have := congrFun hxeq c₀; simpa [xFam, singleU] using this
      have h1 : ((u₀ ^ j.1)⁻¹ * u₀ ^ i.1).1.val = 1 := by
        have _ : NeZero L₀ := ⟨Nat.ne_of_gt (hL_pos c₀)⟩
        rw [hc0, inv_mul_cancel, Units.val_one]
        exact ZMod.val_one_eq_one_mod L₀ |>.trans (Nat.mod_eq_of_lt (by omega))
      rw [hu₀_diff_val i j] at h1
      have hzero : ((i.1 + 3 - j.1) % 3) = 0 := by
        have : ((i.1 + 3 - j.1) % 3) * q0 = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
      exact Fin.ext (by omega)
    have hprod : ∏ i : Fin 3, ∏ j : Fin 3, q i j = 1 := by
      simp only [Fin.prod_univ_three, q, Matrix.of_apply]
      norm_num
      calc (lam * (lam * ω ^ 2) * (lam * ω)) *
            ((lam * ω) * lam * (lam * ω ^ 2)) *
            ((lam * ω ^ 2) * (lam * ω) * lam)
          = (lam ^ 3) ^ 3 * (ω ^ 3) ^ 3 := by ring
        _ = 1 := by rw [hlam3, hω3]; norm_num
    have hpair : ∀ j : Fin 3, j ≠ 0 → q 0 j * q j 0 ≠ 1 := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp only [q, Matrix.of_apply]; norm_num
        have : lam * ω ^ 2 * (lam * ω) = lam ^ 2 * ω ^ 3 := by ring
        rw [this, hω3, mul_one]; exact hlam2_ne
      · simp only [q, Matrix.of_apply]; norm_num
        have : lam * ω * (lam * ω ^ 2) = lam ^ 2 * ω ^ 3 := by ring
        rw [this, hω3, mul_one]; exact hlam2_ne
    exact not_finite_inducedYD_of_conj_family
      ρ (0 : Fin 3) tFam hinj hw0 q hq_ne hact hprod hpair

end

end NicholsAlgebra
