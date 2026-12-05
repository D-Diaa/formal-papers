module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import Mathlib.GroupTheory.Frattini

import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinFour.Alternating

/-!
# Burnside's $p'$-Automorphism Lemma, Thompson's $A \times B$ Lemma, and Hall–Higman Lemma 1.2.3

Proves three foundational centralizer and coprime-action theorems for finite $p$-groups and
$p$-solvable groups, upper $p$-series functoriality, and `[Nontrivial]` witnesses, all under
standard Lean axioms:

1. **Burnside's Coprime Automorphism Lemma on Frattini Quotients**:
   `MulAction.smul_eq_self_of_frattini_quotient`, `MulAction.smul_eq_self_of_mk'_frattini_eq`,
   `MulAction.fixedPoints_subgroup_eq_top_of_frattini_quotient`,
   `MulAction.smul_eq_self_of_coprime_commutator_fixed`.
2. **Thompson's $A \times B$ Lemma**:
   `MulAction.isTrivial_of_coprime_commute_centralizer`,
   `MulAction.fixedPoints_subgroup_eq_top_of_coprime_commute_centralizer`,
   `MulAction.isTrivial_of_coprime_prod_centralizer`,
   `Subgroup.le_centralizer_of_isPGroup_commute`.
3. **Upper $p$-series functoriality and Hall–Higman Lemma 1.2.3**:
   `Subgroup.map_upperPSeries_le_of_surjective`, `Subgroup.upperPSeries_subgroupOf_le`,
   `Group.IsPLengthAtMostOne.{of_surjective,quotient,subgroup}`,
   `Subgroup.centralizer_pCore_le_of_isPSolvable_of_piCore_eq_bot`,
   `Subgroup.centralizer_pCore_eq_map_center_of_isPSolvable_of_piCore_eq_bot`,
   `Group.centralizer_upperPSeries_two_quotient_le`,
   `Subgroup.comap_centralizer_upperPSeries_two_le_of_isPSolvable`,
   `Group.mem_upperPSeries_two_of_forall_commutator_mem_piCore`,
   `Group.centralizer_upperPSeries_two_le_of_isPSolvable`.
4. **Domain-authentic `[Nontrivial]` positive and sharpness witnesses** (`Section 4`),
-/

public section

open scoped Pointwise commutatorElement

/-! ### 1. Coprime commutator triviality and Burnside's Frattini-quotient theorem -/

section CoprimeAndBurnside

private lemma comap_mk'_congr {G : Type*} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (heq : H₁ = H₂) (F : ∀ (N : Subgroup G) [N.Normal], Subgroup (G ⧸ N)) :
    (F H₁).comap (QuotientGroup.mk' H₁) = (F H₂).comap (QuotientGroup.mk' H₂) := by
  subst heq; rfl

private lemma orderOf_coprime_of_isPGroup_of_isPiGroup {p : ℕ} {P A : Type*} [Group P] [Group A]
    (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) (a : A) (u : P)
    (hpow : u ^ orderOf a = 1) : u = 1 := by
  have hdivA : orderOf u ∣ orderOf a := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hk⟩ := hP u
  have hdivP : orderOf u ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  by_contra hu
  have hne1 : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu
  let q := (orderOf u).minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  have hqu : q ∣ orderOf u := Nat.minFac_dvd (orderOf u)
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqu.trans hdivP))
  exact (hA.mem_of_prime_dvd_orderOf hq (hqu.trans hdivA)) (hqp ▸ rfl)

private lemma mulDistribMulAction_smul_pow {A P : Type*} [Monoid A] [Group P]
    [MulDistribMulAction A P] (a : A) (u : P) (k : ℕ) : a • u ^ k = (a • u) ^ k := by
  induction k with
  | zero => simp [smul_one]
  | succ k ih => rw [pow_succ, smul_mul', ih, pow_succ]

private lemma mulDistribMulAction_smul_pow_eq {A P : Type*} [Monoid A] [Group P]
    [MulDistribMulAction A P] (a : A) (x : P)
    (hfix : a • (x⁻¹ * a • x) = x⁻¹ * a • x) (k : ℕ) :
    (a ^ k) • x = x * (x⁻¹ * a • x) ^ k := by
  let u := x⁻¹ * a • x
  induction k with
  | zero => simp
  | succ k ih =>
    have hpowu : a • u ^ k = u ^ k := by
      rw [mulDistribMulAction_smul_pow, hfix]
    calc
      (a ^ (k + 1)) • x = a • ((a ^ k) • x) := by rw [pow_succ', mul_smul]
      _ = a • (x * u ^ k) := by rw [ih]
      _ = (a • x) * (a • u ^ k) := smul_mul' a x (u ^ k)
      _ = (x * u) * u ^ k := by rw [mul_inv_cancel_left, hpowu]
      _ = x * u ^ (k + 1) := by rw [mul_assoc, ← pow_succ']

namespace MulAction

/-- If a torsion $p'$-group $A$ acts by group automorphisms on a $p$-group $P$ and every
element $a \in A$ fixes all commutators $x^{-1} (a \cdot x)$ ($x \in P$), then $A$ acts
trivially on $P$. -/
theorem smul_eq_self_of_coprime_commutator_fixed {p : ℕ} {P A : Type*} [Group P] [Group A]
    [MulDistribMulAction A P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A)
    (hfix : ∀ (a : A) (x : P), a • (x⁻¹ * a • x) = x⁻¹ * a • x) (a : A) (x : P) :
    a • x = x := by
  have hpow := mulDistribMulAction_smul_pow_eq a x (hfix a x) (orderOf a)
  rw [pow_orderOf_eq_one, one_smul] at hpow
  have hu1 : (x⁻¹ * a • x) ^ orderOf a = 1 :=
    mul_left_cancel (hpow.symm.trans (mul_one x).symm)
  exact (inv_mul_eq_one.mp
    (orderOf_coprime_of_isPGroup_of_isPiGroup hp hP hA a (x⁻¹ * a • x) hu1)).symm

private lemma burnside_prime_pow_order {p q : ℕ} {P A : Type*} [Group P] [Finite P] [Group A]
    [MulDistribMulAction A P] (hp : p.Prime) (hq : q.Prime) (hqne : q ≠ p) (hP : IsPGroup p P)
    (a : A) (hpow : IsPGroup q (Subgroup.zpowers a))
    (hfix : ∀ g ∈ Subgroup.zpowers a, ∀ x : P, (g • x)⁻¹ * x ∈ frattini P) (x : P) :
    a • x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let H := Subgroup.zpowers a
  let C : Subgroup P :=
    { carrier := {y : P | ∀ h ∈ H, h • y = y}
      one_mem' := fun h _ ↦ smul_one h
      mul_mem' := fun {y z} hy hz h hh ↦ by rw [smul_mul', hy h hh, hz h hh]
      inv_mem' := fun {y} hy h hh ↦ by rw [smul_inv', hy h hh] }
  have hC_sup : C ⊔ frattini P = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    let S := {y : P // y⁻¹ * z ∈ frattini P}
    let instAct : MulAction H S :=
      { smul := fun h y ↦
          ⟨(h : A) • (y : P), by
            have h1 : ((h : A) • (y : P))⁻¹ * (y : P) ∈ frattini P := hfix h h.2 y
            have h2 := (frattini P).mul_mem h1 y.2
            rwa [mul_assoc, mul_inv_cancel_left] at h2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul A (y : P))
        mul_smul := fun h₁ h₂ y ↦ Subtype.ext (mul_smul (h₁ : A) (h₂ : A) (y : P)) }
    let e : S ≃ frattini P :=
      { toFun := fun y ↦ ⟨(y : P)⁻¹ * z, y.2⟩
        invFun := fun f ↦ ⟨z * (f : P)⁻¹, by simp [mul_inv_rev]⟩
        left_inv := fun y ↦ Subtype.ext (by simp [mul_inv_rev])
        right_inv := fun f ↦ Subtype.ext (by simp [mul_inv_rev]) }
    have hcard_S : Nat.card S = Nat.card (frattini P) := Nat.card_congr e
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (frattini P))
    have hndvd : ¬ q ∣ Nat.card S := by
      rw [hcard_S, hk]
      exact fun hdvd ↦ hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
    obtain ⟨y, hy⟩ := @IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card
      q H _ hpow ⟨hq⟩ S instAct hndvd
    have hyC : (y : P) ∈ C := fun h hh ↦ congrArg Subtype.val (hy ⟨h, hh⟩)
    rw [← mul_inv_cancel_left (y : P) z]
    exact Subgroup.mul_mem_sup hyC y.2
  have hC_top : C = ⊤ := frattini_nongenerating hC_sup
  exact (hC_top ▸ Subgroup.mem_top x : x ∈ C) a (Subgroup.mem_zpowers a)

private lemma burnside_aux {p : ℕ} {P A : Type*} [Group P] [Finite P] [Group A]
    [MulDistribMulAction A P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) :
    ∀ (n : ℕ) (a : A), orderOf a = n →
      (∀ (b : A) (x : P), (b • x)⁻¹ * x ∈ frattini P) → ∀ x : P, a • x = x := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro a ha hfix x
  by_cases hn0 : n = 0
  · exfalso
    exact (orderOf_pos_iff.mpr (hA.isOfFinOrder a)).ne' (ha.trans hn0)
  by_cases hn1 : n = 1
  · have ha1 : a = 1 := orderOf_eq_one_iff.mp (ha.trans hn1)
    rw [ha1, one_smul]
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn1
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqne : q ≠ p := fun hqp ↦
    (hA.mem_of_prime_dvd_orderOf hq (ha ▸ hqn)) (hqp ▸ rfl)
  let u := q ^ n.factorization q
  let v := n / u
  have hu_dvd : u ∣ n := Nat.ordProj_dvd n q
  have huv : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hcop : u.Coprime v := by
    have hq_not_dvd_v : ¬ q ∣ v := by
      intro hqv
      have huq_dvd : u * q ∣ n := by
        obtain ⟨t, ht⟩ := hqv
        exact ⟨t, by rw [← huv, ht, mul_assoc]⟩
      have hfac := (hq.pow_dvd_iff_le_factorization hn0).mp
        (show q ^ (n.factorization q + 1) ∣ n by rwa [pow_succ])
      omega
    exact Nat.Coprime.pow_left _ (hq.coprime_iff_not_dvd.mpr hq_not_dvd_v)
  have hu_gt : 1 < u := by
    have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hq.pos hpos
  by_cases hv1 : v = 1
  · have hnu : n = u := by simpa [hv1] using huv.symm
    have hpow : IsPGroup q (Subgroup.zpowers a) := by
      rintro ⟨g, hg⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine ⟨n.factorization q, Subtype.ext ?_⟩
      change (a ^ j) ^ (q ^ n.factorization q) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have hau : a ^ u = 1 := by rw [← hnu, ← ha, pow_orderOf_eq_one]
      rw [show q ^ n.factorization q = u from rfl, hau, one_zpow]
    exact burnside_prime_pow_order hp hq hqne hP a hpow (fun g _ y ↦ hfix g y) x
  · have hvpos : 0 < v := Nat.pos_of_ne_zero fun hv0 ↦ by simp [hv0] at huv; exact hn0 huv.symm
    have hv_gt : 1 < v := Nat.lt_of_le_of_ne hvpos (Ne.symm hv1)
    have hu_lt : u < n := huv ▸ lt_mul_of_one_lt_right (lt_trans Nat.zero_lt_one hu_gt) hv_gt
    have hv_lt : v < n := huv ▸ lt_mul_of_one_lt_left hvpos hu_gt
    have hbez : (1 : ℤ) = u * Nat.gcdA u v + v * Nat.gcdB u v := by
      have hg := Nat.gcd_eq_gcd_ab u v; rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    let a₁ : A := a ^ ((u : ℤ) * Nat.gcdA u v)
    let a₂ : A := a ^ ((v : ℤ) * Nat.gcdB u v)
    have ha₁_pow : a₁ ^ v = 1 := by
      change (a ^ ((u : ℤ) * Nat.gcdA u v)) ^ v = 1
      rw [← zpow_natCast, ← zpow_mul, show (u : ℤ) * Nat.gcdA u v * v = (n : ℤ) * Nat.gcdA u v
        by rw [← huv, Nat.cast_mul]; ring, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one,
        one_zpow]
    have ha₂_pow : a₂ ^ u = 1 := by
      change (a ^ ((v : ℤ) * Nat.gcdB u v)) ^ u = 1
      rw [← zpow_natCast, ← zpow_mul, show (v : ℤ) * Nat.gcdB u v * u = (n : ℤ) * Nat.gcdB u v
        by rw [← huv, Nat.cast_mul]; ring, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one,
        one_zpow]
    have ha₁_ord : orderOf a₁ < n :=
      lt_of_le_of_lt (Nat.le_of_dvd hvpos (orderOf_dvd_of_pow_eq_one ha₁_pow)) hv_lt
    have ha₂_ord : orderOf a₂ < n :=
      lt_of_le_of_lt (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hu_gt)
        (orderOf_dvd_of_pow_eq_one ha₂_pow)) hu_lt
    have ha_eq : a = a₁ * a₂ := by
      calc a = a ^ (1 : ℤ) := (zpow_one a).symm
        _ = a ^ ((u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v) := by rw [← hbez]
        _ = a₁ * a₂ := zpow_add a _ _
    rw [ha_eq, mul_smul, ih (orderOf a₂) ha₂_ord a₂ rfl hfix x,
      ih (orderOf a₁) ha₁_ord a₁ rfl hfix x]

/-- **Burnside's Coprime Automorphism Lemma on Frattini Quotients**: if a torsion $p'$-group $A$
acts by group automorphisms on a finite $p$-group $P$ and acts trivially on $P / \Phi(P)$ (i.e.,
$(a \cdot x)^{-1} x \in \Phi(P)$ for all $a \in A$, $x \in P$), then $A$ acts trivially on $P$. -/
theorem smul_eq_self_of_frattini_quotient {p : ℕ} {P A : Type*} [Group P] [Finite P]
    [Group A] [MulDistribMulAction A P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A)
    (hfix : ∀ (a : A) (x : P), (a • x)⁻¹ * x ∈ frattini P) (a : A) (x : P) :
    a • x = x :=
  burnside_aux hp hP hA (orderOf a) a rfl hfix x

/-- Quotient-projection form of Burnside's coprime automorphism lemma on Frattini quotients. -/
theorem smul_eq_self_of_mk'_frattini_eq {p : ℕ} {P A : Type*} [Group P] [Finite P]
    [Group A] [MulDistribMulAction A P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A)
    (hfix : ∀ (a : A) (x : P),
      QuotientGroup.mk' (frattini P) (a • x) = QuotientGroup.mk' (frattini P) x)
    (a : A) (x : P) : a • x = x :=
  smul_eq_self_of_frattini_quotient hp hP hA
    (fun a x ↦ QuotientGroup.eq.mp (hfix a x)) a x

/-- Fixed-point subgroup form of Burnside's coprime automorphism lemma on Frattini quotients:
`FixedPoints.subgroup A P = ⊤`. -/
theorem fixedPoints_subgroup_eq_top_of_frattini_quotient {p : ℕ} {P A : Type*} [Group P]
    [Finite P] [Group A] [MulDistribMulAction A P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A)
    (hfix : ∀ (a : A) (x : P), (a • x)⁻¹ * x ∈ frattini P) :
    FixedPoints.subgroup A P = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (FixedPoints.mem_subgroup A P x).mpr fun a ↦
    smul_eq_self_of_frattini_quotient hp hP hA hfix a x

end MulAction

end CoprimeAndBurnside

/-! ### 2. Thompson's $A \times B$ Lemma -/

section ThompsonAB

@[instance_reducible]
private def mulDistribOfAutHom {A P : Type*} [Group A] [Group P] (φ : A →* MulAut P) :
    MulDistribMulAction A P where
  smul a x := φ a x
  one_smul x := by change φ 1 x = x; simp
  mul_smul a b x := by change φ (a * b) x = φ a (φ b x); simp
  smul_one a := map_one (φ a)
  smul_mul a x y := map_mul (φ a) x y

@[instance_reducible]
private def mulDistribMulActionSubgroup {G M : Type*} [Group G] [Group M]
    [MulDistribMulAction M G] (H : Subgroup G) (hH : ∀ m : M, ∀ x ∈ H, m • x ∈ H) :
    MulDistribMulAction M H where
  smul m x := ⟨m • (x : G), hH m x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul M (x : G))
  mul_smul m₁ m₂ x := Subtype.ext (mul_smul m₁ m₂ (x : G))
  smul_one m := Subtype.ext (smul_one m)
  smul_mul m x y := Subtype.ext (smul_mul' m (x : G) (y : G))

private lemma mulDistribMulAction_comm_semidirect_lt {p : ℕ} {P B : Type*} [Group P] [Finite P]
    [Group B] [Finite B] (hp : p.Prime) (hP : IsPGroup p P) (hB : IsPGroup p B)
    [MulDistribMulAction B P] [Nontrivial P] :
    let K : Subgroup P := Subgroup.closure {z : P | ∃ (x : P) (b : B), z = x⁻¹ * b • x}
    Nat.card K < Nat.card P := by
  intro K
  have : Fact p.Prime := ⟨hp⟩
  let φB : B →* MulAut P := MulDistribMulAction.toMulAut B P
  let E := P ⋊[φB] B
  have : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp hP
  obtain ⟨kB, hkB⟩ := IsPGroup.iff_card.mp hB
  have hE_p : IsPGroup p E :=
    IsPGroup.of_card (n := kP + kB) (by rw [SemidirectProduct.card, hkP, hkB, pow_add])
  have : Group.IsNilpotent E := hE_p.isNilpotent
  let inl : P →* E := SemidirectProduct.inl
  let inr : B →* E := SemidirectProduct.inr
  let P₀ : Subgroup E := inl.range
  have hP₀_norm : P₀.Normal := by
    rw [show P₀ = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hP₀_ne_bot : P₀ ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (1 : P)
    intro hbot
    have hxP₀ : inl x ∈ P₀ := ⟨x, rfl⟩
    rw [hbot] at hxP₀
    exact hx (SemidirectProduct.inl_injective (Subgroup.mem_bot.mp hxP₀))
  have hcomm_lt : ⁅P₀, (⊤ : Subgroup E)⁆ < P₀ := by
    refine lt_of_le_of_ne (Subgroup.commutator_le_left P₀ ⊤) fun heq ↦ ?_
    have hle_lcs : ∀ m : ℕ, P₀ ≤ Subgroup.lowerCentralSeries (⊤ : Subgroup E) m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ, ← heq]
        exact Subgroup.commutator_mono_left ih
    have hle_bot := (hle_lcs (Group.nilpotencyClass E)).trans
      (Subgroup.lowerCentralSeries_nilpotencyClass (G := E)).le
    exact hP₀_ne_bot (le_bot_iff.mp hle_bot)
  have hK_le : K.map inl ≤ ⁅P₀, (⊤ : Subgroup E)⁆ := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨x, b, rfl⟩
    change inl (x⁻¹ * b • x) ∈ ⁅P₀, (⊤ : Subgroup E)⁆
    have hcomm_eq : inl (x⁻¹ * b • x) = ⁅(inl x)⁻¹, inr b⁆ := by
      rw [commutatorElement_def, inv_inv, map_mul, map_inv]
      have haut : inl (b • x) = inr b * inl x * inr b⁻¹ :=
        SemidirectProduct.inl_aut (φ := φB) b x
      rw [haut, map_inv]
      group
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator (P₀.inv_mem ⟨x, rfl⟩) (Subgroup.mem_top _)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.map_top] at hK_le
    exact hcomm_lt.not_ge hK_le
  rw [← K.card_mul_index]
  exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_index_of_ne_top hK_ne_top)

private lemma thompson_ab_ind {p : ℕ} {P A B : Type*} [Group P] [Finite P] [Group A] [Group B]
    [Finite B] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPiGroup ({p}ᶜ : Set ℕ) A)
    (hB : IsPGroup p B) [MulDistribMulAction A P] [MulDistribMulAction B P] [SMulCommClass A B P]
    (hcent : ∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x) :
    ∀ (n : ℕ) (Q : Subgroup P), Nat.card Q = n →
      (∀ (a : A) (q : P), q ∈ Q → a • q ∈ Q) →
      (∀ (b : B) (q : P), q ∈ Q → b • q ∈ Q) →
      ∀ (a : A) (q : P), q ∈ Q → a • q = q := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro Q hnQ hQA hQB a q hq
  by_cases hsub : Subsingleton Q
  · exact congrArg Subtype.val (hsub.elim ⟨a • q, hQA a q hq⟩ ⟨q, hq⟩)
  have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
  let instActAQ : MulDistribMulAction A Q := mulDistribMulActionSubgroup Q hQA
  let instActBQ : MulDistribMulAction B Q := mulDistribMulActionSubgroup Q hQB
  have : SMulCommClass A B Q := ⟨fun a' b' z ↦ Subtype.ext (smul_comm a' b' (z : P))⟩
  let KQ : Subgroup Q := Subgroup.closure {z : Q | ∃ (x : Q) (b : B), z = x⁻¹ * b • x}
  let K : Subgroup P := KQ.map Q.subtype
  have hKQ_lt : Nat.card KQ < Nat.card Q :=
    mulDistribMulAction_comm_semidirect_lt hp (hP.to_subgroup Q) hB
  have hK_card : Nat.card K = Nat.card KQ :=
    Nat.card_congr (Subgroup.equivMapOfInjective KQ Q.subtype Q.subtype_injective).symm.toEquiv
  have hK_lt : Nat.card K < n := hnQ ▸ hK_card.symm ▸ hKQ_lt
  have hmem_K_iff : ∀ z : Q, (z : P) ∈ K ↔ z ∈ KQ := fun z ↦
    ⟨fun ⟨y, hy, hyz⟩ ↦ Q.subtype_injective hyz ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hKA : ∀ (a' : A) (z : P), z ∈ K → a' • z ∈ K := fun a' z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Subgroup.mem_map.mp hz; subst hzw; clear hz
    refine Subgroup.mem_map.mpr ⟨a' • w, ?_, rfl⟩
    induction hw using Subgroup.closure_induction with
    | mem _ hu =>
      rcases hu with ⟨x, b, rfl⟩
      have heq : a' • (x⁻¹ * b • x) = (a' • x)⁻¹ * b • (a' • x) := by
        rw [smul_mul', smul_inv', smul_comm]
      exact heq ▸ Subgroup.subset_closure ⟨a' • x, b, rfl⟩
    | one => simp
    | mul u v _ _ ihu ihv => rw [smul_mul']; exact KQ.mul_mem ihu ihv
    | inv u _ ihu => rw [smul_inv']; exact KQ.inv_mem ihu
  have hKB : ∀ (b' : B) (z : P), z ∈ K → b' • z ∈ K := fun b' z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Subgroup.mem_map.mp hz; subst hzw; clear hz
    refine Subgroup.mem_map.mpr ⟨b' • w, ?_, rfl⟩
    induction hw using Subgroup.closure_induction with
    | mem _ hu =>
      rcases hu with ⟨x, b, rfl⟩
      have heq : b' • (x⁻¹ * b • x) = (b' • x)⁻¹ * (b' * b * b'⁻¹) • (b' • x) := by
        rw [smul_mul', smul_inv', smul_smul, smul_smul, mul_assoc, inv_mul_cancel, mul_one]
      exact heq ▸ Subgroup.subset_closure ⟨b' • x, b' * b * b'⁻¹, rfl⟩
    | one => simp
    | mul u v _ _ ihu ihv => rw [smul_mul']; exact KQ.mul_mem ihu ihv
    | inv u _ ihu => rw [smul_inv']; exact KQ.inv_mem ihu
  have hK_triv : ∀ (a' : A) (z : P), z ∈ K → a' • z = z :=
    ih (Nat.card K) hK_lt K rfl hKA hKB
  let φ : (A × B) →* MulAut Q :=
    { toFun := fun ab ↦
        (MulDistribMulAction.toMulAut A Q ab.1) * (MulDistribMulAction.toMulAut B Q ab.2)
      map_one' := by ext z; simp
      map_mul' := fun ab₁ ab₂ ↦ by
        ext z
        simp only [MulAut.mul_apply, MulDistribMulAction.toMulAut_apply,
          MulDistribMulAction.toMulEquiv_apply, Prod.fst_mul, Prod.snd_mul, mul_smul]
        rw [smul_comm ab₂.1 ab₁.2 (ab₂.2 • z)] }
  let G := Q ⋊[φ] (A × B)
  let inl : Q →* G := SemidirectProduct.inl
  let inr : A × B →* G := SemidirectProduct.inr
  let HQ : Subgroup G := inl.range
  let HA : Subgroup G := (inr.comp (MonoidHom.inl A B)).range
  let HB : Subgroup G := (inr.comp (MonoidHom.inr A B)).range
  have hautA (a' : A) (z : Q) : inr (a', (1 : B)) * inl z * (inr (a', (1 : B)))⁻¹ =
      inl (a' • z) := by
    have h := (SemidirectProduct.inl_aut (φ := φ) (a', (1 : B)) z).symm
    rw [map_inv] at h; simpa [φ, one_smul] using h
  have hautB (b' : B) (z : Q) : inr ((1 : A), b') * inl z * (inr ((1 : A), b'))⁻¹ =
      inl (b' • z) := by
    have h := (SemidirectProduct.inl_aut (φ := φ) ((1 : A), b') z).symm
    rw [map_inv] at h; simpa [φ, one_smul] using h
  have hHA_HB : ⁅HA, HB⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]; rintro _ ⟨a', rfl⟩
    rw [Subgroup.mem_centralizer_iff]; rintro _ ⟨b', rfl⟩
    change inr (1, b') * inr (a', 1) = inr (a', 1) * inr (1, b')
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]
  have h1 : ⁅⁅HA, HB⁆, HQ⁆ = ⊥ := by rw [hHA_HB, Subgroup.commutator_bot_left]
  have h2 : ⁅⁅HB, HQ⁆, HA⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    have hHB_HQ_le : ⁅HB, HQ⁆ ≤ KQ.map inl := by
      rw [Subgroup.commutator_le]; rintro _ ⟨b', rfl⟩ _ ⟨y, rfl⟩
      have heq : ⁅inr ((1 : A), b'), inl y⁆ = inl (y⁻¹⁻¹ * b' • y⁻¹)⁻¹ := by
        rw [commutatorElement_def, hautB, ← map_inv inl, ← map_mul inl]
        congr 1; simp [mul_inv_rev, smul_inv']
      exact heq ▸ Subgroup.mem_map_of_mem inl (KQ.inv_mem (Subgroup.subset_closure ⟨y⁻¹, b', rfl⟩))
    refine hHB_HQ_le.trans ?_; rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_centralizer_iff]; rintro _ ⟨a', rfl⟩
    have haz : a' • z = z := Subtype.ext (hK_triv a' (z : P) ((hmem_K_iff z).mpr hz))
    have h := hautA a' z; rw [haz] at h; exact mul_inv_eq_iff_eq_mul.mp h
  have h3 : ⁅⁅HQ, HA⁆, HB⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  have hcomm_u : ∀ (a' : A) (x : Q),
      let u : Q := x⁻¹ * a' • x
      ∀ b' : B, b' • u = u := by
    intro a' x u b'
    have hu_mem : inl u ∈ ⁅HQ, HA⁆ := by
      have heq : inl u = ⁅(inl x)⁻¹, inr (a', (1 : B))⁆ := by
        rw [commutatorElement_def, inv_inv, map_mul, map_inv, ← hautA]; group
      exact heq ▸ Subgroup.commutator_mem_commutator (HQ.inv_mem ⟨x, rfl⟩) ⟨a', rfl⟩
    have hcomm := Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h3 hu_mem) (inr (1, b')) ⟨b', rfl⟩
    have hbu := hautB b' u
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one] at hbu
    exact SemidirectProduct.inl_injective hbu.symm
  have hfixQ : ∀ (a' : A) (x : Q), a' • (x⁻¹ * a' • x) = x⁻¹ * a' • x := fun a' x ↦ by
    apply Subtype.ext
    exact hcent ((x⁻¹ * a' • x : Q) : P) (fun b' ↦ congrArg Subtype.val (hcomm_u a' x b')) a'
  exact congrArg Subtype.val
    (MulAction.smul_eq_self_of_coprime_commutator_fixed hp (hP.to_subgroup Q) hA hfixQ a ⟨q, hq⟩)

namespace MulAction

/-- **Thompson's $A \times B$ Lemma**: if commuting actions of a torsion $p'$-group $A$ and a
finite $p$-group $B$ by group automorphisms on a finite $p$-group $P$ satisfy that $A$ acts
trivially on $C_P(B)$, then $A$ acts trivially on $P$. -/
theorem isTrivial_of_coprime_commute_centralizer {p : ℕ} {P A B : Type*} [Group P] [Finite P]
    [Group A] [Group B] [Finite B] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) (hB : IsPGroup p B) [MulDistribMulAction A P]
    [MulDistribMulAction B P] [SMulCommClass A B P]
    (hcent : ∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x) (a : A) (x : P) :
    a • x = x :=
  thompson_ab_ind hp hP hA hB hcent (Nat.card P) ⊤ Subgroup.card_top
    (fun _ _ _ ↦ Subgroup.mem_top _) (fun _ _ _ ↦ Subgroup.mem_top _) a x (Subgroup.mem_top x)

/-- Fixed-point subgroup formulation of Thompson's $A \times B$ lemma:
if `FixedPoints.subgroup B P ≤ FixedPoints.subgroup A P`, then `FixedPoints.subgroup A P = ⊤`. -/
theorem fixedPoints_subgroup_eq_top_of_coprime_commute_centralizer {p : ℕ} {P A B : Type*}
    [Group P] [Finite P] [Group A] [Group B] [Finite B] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) (hB : IsPGroup p B) [MulDistribMulAction A P]
    [MulDistribMulAction B P] [SMulCommClass A B P]
    (hcent : FixedPoints.subgroup B P ≤ FixedPoints.subgroup A P) :
    FixedPoints.subgroup A P = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (FixedPoints.mem_subgroup A P x).mpr fun a ↦
    isTrivial_of_coprime_commute_centralizer hp hP hA hB
      (fun y hy ↦ (FixedPoints.mem_subgroup A P y).mp
        (hcent ((FixedPoints.mem_subgroup B P y).mpr hy)))
      a x

/-- Product-action formulation of Thompson's $A \times B$ lemma for
`[MulDistribMulAction (A × B) P]`. -/
theorem isTrivial_of_coprime_prod_centralizer {p : ℕ} {P A B : Type*} [Group P] [Finite P]
    [Group A] [Group B] [Finite B] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) (hB : IsPGroup p B) [MulDistribMulAction (A × B) P]
    (hcent : ∀ x : P, (∀ b : B, ((1 : A), b) • x = x) → ∀ a : A, (a, (1 : B)) • x = x)
    (a : A) (x : P) : ((a, (1 : B)) : A × B) • x = x := by
  let instA : MulDistribMulAction A P :=
    mulDistribOfAutHom ((MulDistribMulAction.toMulAut (A × B) P).comp (MonoidHom.inl A B))
  let instB : MulDistribMulAction B P :=
    mulDistribOfAutHom ((MulDistribMulAction.toMulAut (A × B) P).comp (MonoidHom.inr A B))
  have instComm : SMulCommClass A B P :=
    ⟨fun a' b' x' ↦ by
      change (a', (1 : B)) • ((1 : A), b') • x' = ((1 : A), b') • (a', (1 : B)) • x'
      rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]⟩
  exact isTrivial_of_coprime_commute_centralizer hp hP hA hB hcent a x

end MulAction

namespace Subgroup

/-- **Internal subgroup conjugation form of Thompson's $A \times B$ lemma**: if $P, A, B \le G$
with $P$ a finite $p$-group, $A$ a torsion $p'$-group, $B$ a finite $p$-group normalizing $P$ with
$[A, B] = \bot$, and $P \sqcap C_G(B) \le C_G(A)$, then $P \le C_G(A)$. -/
theorem le_centralizer_of_isPGroup_commute {p : ℕ} {G : Type*} [Group G] {P A B : Subgroup G}
    [Finite P] [Finite B] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPiGroup ({p}ᶜ : Set ℕ) A) (hB : IsPGroup p B)
    (hAnorm : A ≤ Subgroup.normalizer (P : Set G))
    (hBnorm : B ≤ Subgroup.normalizer (P : Set G)) (hAB : ⁅A, B⁆ = ⊥)
    (hcent : P ⊓ Subgroup.centralizer (B : Set G) ≤ Subgroup.centralizer (A : Set G)) :
    P ≤ Subgroup.centralizer (A : Set G) := by
  let instA : MulDistribMulAction A P :=
    mulDistribOfAutHom ((P.normalizerMonoidHom).comp (Subgroup.inclusion hAnorm))
  let instB : MulDistribMulAction B P :=
    mulDistribOfAutHom ((P.normalizerMonoidHom).comp (Subgroup.inclusion hBnorm))
  have hcommAB : ∀ (a' : A) (b' : B), (a' : G) * (b' : G) = (b' : G) * (a' : G) :=
    fun a' b' ↦ (Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hAB a'.2) (b' : G) b'.2).symm
  have instComm : SMulCommClass A B P := ⟨fun a' b' x' ↦ by
    apply Subtype.ext
    change (a' : G) * ((b' : G) * (x' : G) * (b' : G)⁻¹) * (a' : G)⁻¹ =
      (b' : G) * ((a' : G) * (x' : G) * (a' : G)⁻¹) * (b' : G)⁻¹
    have hcab : (a' : G) * (b' : G) = (b' : G) * (a' : G) := hcommAB a' b'
    have hcinv : (b' : G)⁻¹ * (a' : G)⁻¹ = (a' : G)⁻¹ * (b' : G)⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, hcab]
    calc (a' : G) * ((b' : G) * (x' : G) * (b' : G)⁻¹) * (a' : G)⁻¹
        = ((a' : G) * (b' : G)) * (x' : G) * ((b' : G)⁻¹ * (a' : G)⁻¹) := by group
      _ = ((b' : G) * (a' : G)) * (x' : G) * ((a' : G)⁻¹ * (b' : G)⁻¹) := by rw [hcab, hcinv]
      _ = (b' : G) * ((a' : G) * (x' : G) * (a' : G)⁻¹) * (b' : G)⁻¹ := by group⟩
  have hcent' : ∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x := fun x hx a ↦ by
    have hxB : (x : G) ∈ Subgroup.centralizer (B : Set G) := Subgroup.mem_centralizer_iff.mpr
      fun b hb ↦ by
        have hval := congrArg Subtype.val (hx ⟨b, hb⟩)
        change b * (x : G) * b⁻¹ = (x : G) at hval; exact mul_inv_eq_iff_eq_mul.mp hval
    have hxA := hcent ⟨x.2, hxB⟩
    apply Subtype.ext; change (a : G) * (x : G) * (a : G)⁻¹ = (x : G)
    exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hxA (a : G) a.2)
  intro x hx a ha
  have hval := congrArg Subtype.val
    (MulAction.isTrivial_of_coprime_commute_centralizer hp hP hA hB hcent' ⟨a, ha⟩ ⟨x, hx⟩)
  change a * x * a⁻¹ = x at hval; exact mul_inv_eq_iff_eq_mul.mp hval

end Subgroup

end ThompsonAB

/-! ### 3. Upper $p$-series functoriality and Hall–Higman Lemma 1.2.3 -/

section HallHigman

namespace Subgroup

private lemma map_pCore_le_of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : (pCore p G).map f ≤ pCore p H := by
  rw [map_le_iff_le_comap, pCore_def, sSup_le_iff]
  rintro N ⟨hNnorm, hNp⟩; rw [← map_le_iff_le_comap]
  have : (N.map f).Normal := hNnorm.map f hf; exact le_pCore_of_normal_of_isPGroup (hNp.map f)

private lemma map_piCore_le_of_surjective {π : Set ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : (piCore π G).map f ≤ piCore π H := by
  rw [map_le_iff_le_comap, piCore_def, sSup_le_iff]
  rintro N ⟨hNnorm, hNpi⟩; rw [← map_le_iff_le_comap]
  have : (N.map f).Normal := hNnorm.map f hf; exact le_piCore_of_isPiGroup (hNpi.map f)

/-- Surjective group homomorphisms map every term of the upper $p$-series into the corresponding
term of the target: `f(O_n^{(p)}(G)) ≤ O_n^{(p)}(H)`. -/
theorem map_upperPSeries_le_of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (upperPSeries p G n).map f ≤ upperPSeries p H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let N := upperPSeries p G n; let N' := upperPSeries p H n
    let fbar : G ⧸ N →* H ⧸ N' := QuotientGroup.map N N' f (map_le_iff_le_comap.mp ih)
    have hfbar : Function.Surjective fbar := fun y ↦ by
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N' y; obtain ⟨g, rfl⟩ := hf h
      exact ⟨QuotientGroup.mk' N g, rfl⟩
    have hcomm : (QuotientGroup.mk' N').comp f = fbar.comp (QuotientGroup.mk' N) := rfl
    rw [upperPSeries_succ, upperPSeries_succ]; split_ifs
    · rw [map_le_iff_le_comap, comap_comap, hcomm, ← comap_comap]
      exact comap_mono (map_le_iff_le_comap.mp (map_piCore_le_of_surjective fbar hfbar))
    · rw [map_le_iff_le_comap, comap_comap, hcomm, ← comap_comap]
      exact comap_mono (map_le_iff_le_comap.mp (map_pCore_le_of_surjective fbar hfbar))

/-- Restriction of the upper $p$-series to a subgroup $K \le G$:
`O_n^{(p)}(G) \sqcap K \le O_n^{(p)}(K)` (`(upperPSeries p G n).subgroupOf K ≤
  upperPSeries p K n`). -/
theorem upperPSeries_subgroupOf_le {p : ℕ} {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (n : ℕ) : (upperPSeries p G n).subgroupOf K ≤ upperPSeries p K n := by
  induction n with
  | zero => simp [subgroupOf]
  | succ n ih =>
    let U := upperPSeries p G n; let UK := upperPSeries p K n; let V := upperPSeries p G (n + 1)
    let ψU : K →* G ⧸ U := (QuotientGroup.mk' U).comp K.subtype
    let ψU₀ : K →* ψU.range := ψU.rangeRestrict; let ψUK : K →* K ⧸ UK := QuotientGroup.mk' UK
    have hker : ψU.ker ≤ UK.comap (MonoidHom.id K) := fun x hx ↦ by
      rw [MonoidHom.mem_ker] at hx; exact ih ((QuotientGroup.eq_one_iff (x : G)).mp hx)
    let q : ψU.range →* K ⧸ UK := (QuotientGroup.map ψU.ker UK (MonoidHom.id K) hker).comp
      (QuotientGroup.quotientKerEquivRange ψU).symm.toMonoidHom
    have hq_map : ∀ k : K, q (ψU₀ k) = ψUK k := fun k ↦ by
      have h1 : ψU₀ k = (QuotientGroup.quotientKerEquivRange ψU) (QuotientGroup.mk' ψU.ker k) := rfl
      change QuotientGroup.map ψU.ker UK (MonoidHom.id K) hker
        ((QuotientGroup.quotientKerEquivRange ψU).symm (ψU₀ k)) = ψUK k
      rw [h1, (QuotientGroup.quotientKerEquivRange ψU).symm_apply_apply
        (QuotientGroup.mk' ψU.ker k)]; rfl
    have hV_norm : (V.subgroupOf K).Normal := Subgroup.normal_subgroupOf
    have : ((V.subgroupOf K).map ψUK).Normal := hV_norm.map ψUK (QuotientGroup.mk'_surjective UK)
    have himg_eq : ((V.subgroupOf K).map ψU₀).map q = (V.subgroupOf K).map ψUK := by
      ext z; simp only [Subgroup.mem_map]; constructor
      · rintro ⟨w, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, (hq_map k).symm⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨ψU₀ k, ⟨k, hk, rfl⟩, hq_map k⟩
    have hnorm_img : (((V.subgroupOf K).map ψU₀).map q).Normal := himg_eq.symm ▸ inferInstance
    have hrange_le : ∀ z ∈ (V.subgroupOf K).map ψU₀, (z : G ⧸ U) ∈ V.map (QuotientGroup.mk' U) := by
      rintro ⟨y, k, rfl⟩ ⟨x, hx, hxk⟩
      exact ⟨x, hx, by simpa [ψU₀, ψU] using congrArg Subtype.val hxk⟩
    let ι : ↥((V.subgroupOf K).map ψU₀) →* ↥(V.map (QuotientGroup.mk' U)) :=
      { toFun := fun z ↦ ⟨z.1.1, hrange_le z.1 z.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
      (Subtype.val : ↥(V.map (QuotientGroup.mk' U)) → G ⧸ U) h))
    rw [upperPSeries_succ p K n]; split_ifs with heven
    · rw [← map_le_iff_le_comap, ← himg_eq]
      have hV_step : V.map (QuotientGroup.mk' U) ≤ piCore ({p}ᶜ : Set ℕ) (G ⧸ U) := by
        have hstep := upperPSeries_succ p G n; simp only [heven, ↓reduceIte] at hstep
        exact map_le_iff_le_comap.mpr hstep.le
      exact le_piCore_of_isPiGroup
        ((((isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ U)).to_le hV_step).of_injective ι hι_inj).map q)
    · rw [← map_le_iff_le_comap, ← himg_eq]
      have hV_step : V.map (QuotientGroup.mk' U) ≤ pCore p (G ⧸ U) := by
        have hstep := upperPSeries_succ p G n; simp only [heven, ↓reduceIte] at hstep
        exact map_le_iff_le_comap.mpr hstep.le
      exact le_pCore_of_normal_of_isPGroup
        ((((isPGroup_pCore p (G ⧸ U)).to_le hV_step).of_injective ι hι_inj).map q)

end Subgroup

namespace Group

private lemma isPSolvable_of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPSolvable p G) {f : G →* H} (hf : Function.Surjective f) : IsPSolvable p H := by
  rw [isPSolvable_iff] at hG ⊢
  obtain ⟨n, hn⟩ := hG
  refine ⟨n, top_unique ?_⟩
  have htop : (Subgroup.upperPSeries p G n).map f = ⊤ := by
    rw [hn, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
  rw [← htop]
  exact Subgroup.map_upperPSeries_le_of_surjective f hf n

/-- Surjective group homomorphisms preserve having $p$-length at most $1$. -/
theorem IsPLengthAtMostOne.of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPLengthAtMostOne p G) {f : G →* H} (hf : Function.Surjective f) :
    IsPLengthAtMostOne p H := by
  rw [isPLengthAtMostOne_iff] at hG ⊢
  refine top_unique ?_
  have htop : (Subgroup.upperPSeries p G 3).map f = ⊤ := by
    rw [hG, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
  rw [← htop]
  exact Subgroup.map_upperPSeries_le_of_surjective f hf 3

/-- Every quotient $G / N$ of a group $G$ of $p$-length at most $1$ has $p$-length at most $1$. -/
theorem IsPLengthAtMostOne.quotient {p : ℕ} {G : Type*} [Group G] (hG : IsPLengthAtMostOne p G)
    (N : Subgroup G) [N.Normal] : IsPLengthAtMostOne p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

/-- Every subgroup $K \le G$ of a finite group $G$ of $p$-length at most $1$ has $p$-length at most
$1$. -/
theorem IsPLengthAtMostOne.subgroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hG : IsPLengthAtMostOne p G) (K : Subgroup G) : IsPLengthAtMostOne p K := by
  rw [isPLengthAtMostOne_iff] at hG ⊢
  refine top_unique ?_
  have hsub : (Subgroup.upperPSeries p G 3).subgroupOf K = ⊤ := by ext; simp [hG]
  rw [← hsub]
  exact Subgroup.upperPSeries_subgroupOf_le K 3

end Group

namespace Subgroup

/-- **Hall–Higman Lemma 1.2.3 (base case $O_{p'}(G) = \bot$)**: in a finite $p$-solvable group
$G$ with trivial $p'$-core $O_{p'}(G) = \bot$, the centralizer of the $p$-core $O_p(G)$ is
contained in $O_p(G)$: $C_G(O_p(G)) \le O_p(G)$. -/
theorem centralizer_pCore_le_of_isPSolvable_of_piCore_eq_bot {p : ℕ} {G : Type*} [Group G]
    [Finite G] (hp : p.Prime) (hG : Group.IsPSolvable p G)
    (hO : piCore ({p}ᶜ : Set ℕ) G = ⊥) :
    centralizer (pCore p G : Set G) ≤ pCore p G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let P := pCore p G
  let C := centralizer (P : Set G)
  have hU2_eq : upperPSeries p G 2 = P := by
    rw [upperPSeries_two, comap_mk'_congr hO (fun N _ ↦ pCore p (G ⧸ N))]
    have hmap := (QuotientGroup.quotientBot (G := G)).symm.map_pCore p
    change (pCore p G).map (QuotientGroup.mk' (⊥ : Subgroup G)) = _ at hmap
    rw [← hmap, comap_map_eq, QuotientGroup.ker_mk', sup_bot_eq]
  by_contra hnotle
  have hex : ∃ n : ℕ, ¬ C ⊓ upperPSeries p G n ≤ P := by
    rw [Group.isPSolvable_iff] at hG
    obtain ⟨n, hn⟩ := hG
    exact ⟨n, by rw [hn, inf_top_eq]; exact hnotle⟩
  let m := Nat.find hex
  have hm_spec : ¬ C ⊓ upperPSeries p G m ≤ P := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h0 ↦ hm_spec (by simp [h0, upperPSeries_zero])
  have hm1 : m ≠ 1 := fun h1 ↦ hm_spec (by simp [h1, upperPSeries_one, hO])
  have hm2 : m ≠ 2 := fun h2 ↦ hm_spec (by rw [h2, hU2_eq]; exact inf_le_right)
  have hm3 : 3 ≤ m := by omega
  let k := m - 1
  have hmk : m = k + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hk_lt : k < m := by omega
  have hCU : C ⊓ upperPSeries p G k ≤ P := by
    by_contra hnot
    exact Nat.find_min hex hk_lt hnot
  let U := upperPSeries p G k
  let V := upperPSeries p G (k + 1)
  let L := C ⊓ V
  have hL_not_le : ¬ L ≤ P := by simpa [V, L, hmk] using hm_spec
  have hP_le_U : P ≤ U := hU2_eq ▸ upperPSeries_mono p G hk2
  have hL_norm : L.Normal := inferInstance
  have hLU_eq_LP : P.subgroupOf L = U.subgroupOf L := by
    apply le_antisymm
    · exact fun ⟨x, _⟩ hxP ↦ hP_le_U hxP
    · exact fun ⟨_, hxL⟩ hxU ↦ hCU ⟨hxL.1, hxU⟩
  let N := P.subgroupOf L
  have hN_center : N ≤ center L := by
    intro ⟨x, _⟩ hxP
    rw [mem_center_iff]
    rintro ⟨y, hyL⟩
    exact Subtype.ext ((mem_centralizer_iff.mp hyL.1 x hxP).symm)
  have hN_norm : N.Normal := normal_of_le_center hN_center
  have hN_comm : IsMulCommutative N :=
    ⟨⟨fun a b ↦ Subtype.ext ((mem_center_iff.mp (hN_center a.2)) b).symm⟩⟩
  have hN_p : IsPGroup p N :=
    (isPGroup_pCore p G).of_injective
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P ↦ (z : G)) h))
  let ψ : L →* G ⧸ U := (QuotientGroup.mk' U).comp L.subtype
  have hψ_ker : ψ.ker = N := by
    ext x
    change ψ x = 1 ↔ x ∈ P.subgroupOf L
    rw [hLU_eq_LP, mem_subgroupOf]
    exact QuotientGroup.eq_one_iff (x : G)
  have hψ_range : ψ.range ≤ V.map (QuotientGroup.mk' U) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, x.2.2, rfl⟩
  have hLN_equiv : L ⧸ N ≃* ψ.range :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans (QuotientGroup.quotientKerEquivRange ψ)
  by_cases hkeven : k % 2 = 0
  · have hV_pi : IsPiGroup ({p}ᶜ : Set ℕ) (V.map (QuotientGroup.mk' U)) := by
      have hstep := upperPSeries_succ p G k
      simp only [hkeven, ↓reduceIte] at hstep
      exact (isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ U)).to_le (map_le_iff_le_comap.mpr hstep.le)
    have hQ_pi : IsPiGroup ({p}ᶜ : Set ℕ) (L ⧸ N) :=
      (hV_pi.to_le hψ_range).of_equiv hLN_equiv.symm
    have hcop : (Nat.card N).Coprime N.index := by
      obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hN_p
      rw [he, N.index_eq_card]
      exact Nat.Coprime.pow_left e <| hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        (isPiGroup_iff_prime_dvd_card.mp hQ_pi p hp hdvd) rfl
    obtain ⟨K', hcomp⟩ := exists_right_complement'_of_coprime hcop
    have hK'_norm : K'.Normal := ⟨fun x hxK' l ↦ by
      obtain ⟨⟨⟨n, hnN⟩, ⟨k₀, hk₀K'⟩⟩, hlk, _⟩ := hcomp.existsUnique l
      dsimp only at hlk
      have hc := (mem_center_iff.mp (hN_center hnN) (k₀ * x * k₀⁻¹)).symm
      have hconj : l * x * l⁻¹ = k₀ * x * k₀⁻¹ := by
        rw [← hlk, mul_inv_rev]
        calc (n : L) * k₀ * x * (k₀⁻¹ * n⁻¹)
            = (n : L) * (k₀ * x * k₀⁻¹) * n⁻¹ := by simp only [mul_assoc]
          _ = (k₀ * x * k₀⁻¹) * (n : L) * n⁻¹ := by rw [hc]
          _ = k₀ * x * k₀⁻¹ := mul_inv_cancel_right _ _
      rw [hconj]
      exact K'.mul_mem (K'.mul_mem hk₀K' hxK') (K'.inv_mem hk₀K')⟩
    have hK'_pi : IsPiGroup ({p}ᶜ : Set ℕ) K' := by
      let φ : K' →* L ⧸ N := (QuotientGroup.mk' N).comp K'.subtype
      have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ⟨x, hxK'⟩ hx1 ↦ by
        have hxN : x ∈ N := (QuotientGroup.eq_one_iff x).mp hx1
        exact Subtype.ext (disjoint_def.mp hcomp.disjoint hxN hxK')
      exact hQ_pi.of_injective φ hinj
    have hK'_le : K' ≤ piCore ({p}ᶜ : Set ℕ) L := le_piCore_of_isPiGroup hK'_pi
    have hW_norm : ((piCore ({p}ᶜ : Set ℕ) L).map L.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    have hW_pi : IsPiGroup ({p}ᶜ : Set ℕ) ((piCore ({p}ᶜ : Set ℕ) L).map L.subtype) :=
      (isPiGroup_piCore ({p}ᶜ : Set ℕ) L).map L.subtype
    have hW_bot : (piCore ({p}ᶜ : Set ℕ) L).map L.subtype = ⊥ :=
      le_bot_iff.mp ((le_piCore_of_isPiGroup hW_pi).trans hO.le)
    rw [Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at hW_bot
    have hK'_bot : K' = ⊥ := le_bot_iff.mp (hK'_le.trans hW_bot)
    have hN_top : N = ⊤ := isComplement'_bot_right.mp (hK'_bot ▸ hcomp)
    exact hL_not_le fun x hxL ↦ (hN_top ▸ mem_top (⟨x, hxL⟩ : L) : (⟨x, hxL⟩ : L) ∈ N)
  · have hV_p : IsPGroup p (V.map (QuotientGroup.mk' U)) := by
      have hstep := upperPSeries_succ p G k
      simp only [hkeven, ↓reduceIte] at hstep
      exact (isPGroup_pCore p (G ⧸ U)).to_le (map_le_iff_le_comap.mpr hstep.le)
    have hQ_p : IsPGroup p (L ⧸ N) := (hV_p.to_le hψ_range).of_equiv hLN_equiv.symm
    obtain ⟨e₁, he₁⟩ := IsPGroup.iff_card.mp hN_p
    obtain ⟨e₂, he₂⟩ := IsPGroup.iff_card.mp hQ_p
    have hL_p : IsPGroup p L := IsPGroup.of_card (n := e₁ + e₂) <| by
      rw [N.card_eq_card_quotient_mul_card_subgroup, he₁, he₂, mul_comm, pow_add]
    exact hL_not_le (le_pCore_of_normal_of_isPGroup hL_p)

/-- In a finite $p$-solvable group $G$ with $O_{p'}(G) = \bot$, $C_G(O_p(G)) = Z(O_p(G))$. -/
theorem centralizer_pCore_eq_map_center_of_isPSolvable_of_piCore_eq_bot {p : ℕ} {G : Type*}
    [Group G] [Finite G] (hp : p.Prime) (hG : Group.IsPSolvable p G)
    (hO : piCore ({p}ᶜ : Set ℕ) G = ⊥) :
    centralizer (pCore p G : Set G) = (center (pCore p G)).map (pCore p G).subtype := by
  have hsub : (centralizer (pCore p G : Set G)).subgroupOf (pCore p G) = center (pCore p G) := by
    ext x
    rw [mem_subgroupOf, mem_centralizer_iff, mem_center_iff]
    exact ⟨fun hx y ↦ Subtype.ext (hx y.1 y.2), fun hx y hy ↦ congrArg Subtype.val (hx ⟨y, hy⟩)⟩
  rw [← hsub,
    map_subgroupOf_eq_of_le (centralizer_pCore_le_of_isPSolvable_of_piCore_eq_bot hp hG hO)]

end Subgroup

namespace Group

/-- **Hall–Higman Lemma 1.2.3 (quotient form)**: in any finite $p$-solvable group $G$, the
centralizer of $O_{p',p}(G) / O_{p'}(G)$ in $G / O_{p'}(G)$ lies inside
$O_{p',p}(G) / O_{p'}(G)$. -/
theorem centralizer_upperPSeries_two_quotient_le {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hG : IsPSolvable p G) :
    Subgroup.centralizer
        ((Subgroup.upperPSeries p G 2).map
          (QuotientGroup.mk' (Subgroup.piCore ({p}ᶜ : Set ℕ) G)) : Set _) ≤
      (Subgroup.upperPSeries p G 2).map
        (QuotientGroup.mk' (Subgroup.piCore ({p}ᶜ : Set ℕ) G)) := by
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  have hQ_solv : IsPSolvable p (G ⧸ O) :=
    isPSolvable_of_surjective hG (QuotientGroup.mk'_surjective O)
  have hQ_bot : Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ O) = ⊥ :=
    Subgroup.piCore_quotient_piCore_eq_bot ({p}ᶜ : Set ℕ) G
  have hmap_eq :
      (Subgroup.upperPSeries p G 2).map (QuotientGroup.mk' O) = Subgroup.pCore p (G ⧸ O) := by
    rw [Subgroup.upperPSeries_two,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O)]
  rw [hmap_eq]
  exact Subgroup.centralizer_pCore_le_of_isPSolvable_of_piCore_eq_bot hp hQ_solv hQ_bot

end Group

namespace Subgroup

/-- **Hall–Higman Lemma 1.2.3 (preimage form)**: in a finite $p$-solvable group $G$, the preimage
in $G$ of $C_{G / O_{p'}(G)}(O_{p',p}(G) / O_{p'}(G))$ is contained in $O_{p',p}(G)$. -/
theorem comap_centralizer_upperPSeries_two_le_of_isPSolvable {p : ℕ} {G : Type*} [Group G]
    [Finite G] (hp : p.Prime) (hG : Group.IsPSolvable p G) :
    (centralizer ((upperPSeries p G 2).map
        (QuotientGroup.mk' (piCore ({p}ᶜ : Set ℕ) G)) : Set _)).comap
        (QuotientGroup.mk' (piCore ({p}ᶜ : Set ℕ) G)) ≤
      upperPSeries p G 2 := by
  let O := piCore ({p}ᶜ : Set ℕ) G
  have hle := comap_mono (f := QuotientGroup.mk' O)
    (Group.centralizer_upperPSeries_two_quotient_le hp hG)
  refine hle.trans_eq ?_
  rw [upperPSeries_two, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O)]

end Subgroup

namespace Group

/-- **Hall–Higman Lemma 1.2.3 (elementwise quotient-centralizer form)**: in a finite $p$-solvable
group $G$, any $g \in G$ acting trivially by conjugation on $O_{p',p}(G) / O_{p'}(G)$ belongs to
$O_{p',p}(G)$. -/
theorem mem_upperPSeries_two_of_forall_commutator_mem_piCore {p : ℕ} {G : Type*} [Group G]
    [Finite G] (hp : p.Prime) (hG : IsPSolvable p G) {g : G}
    (hg : ∀ x ∈ Subgroup.upperPSeries p G 2,
      g * x * g⁻¹ * x⁻¹ ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) G) :
    g ∈ Subgroup.upperPSeries p G 2 := by
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  refine Subgroup.comap_centralizer_upperPSeries_two_le_of_isPSolvable hp hG ?_
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  rintro _ ⟨x, hx, rfl⟩
  have h1 : QuotientGroup.mk' O (g * x * g⁻¹ * x⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hg x hx)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm

/-- **Hall–Higman Lemma 1.2.3 (ambient centralizer form)**: in any finite $p$-solvable group $G$,
$C_G(O_{p',p}(G)) \le O_{p',p}(G)$. -/
theorem centralizer_upperPSeries_two_le_of_isPSolvable {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hG : IsPSolvable p G) :
    Subgroup.centralizer (Subgroup.upperPSeries p G 2 : Set G) ≤ Subgroup.upperPSeries p G 2 :=
  fun g hg ↦ mem_upperPSeries_two_of_forall_commutator_mem_piCore hp hG fun x hx ↦ by
    have hcomm : g * x = x * g := (Subgroup.mem_centralizer_iff.mp hg x hx).symm
    rw [hcomm, mul_inv_cancel_right, mul_inv_cancel]
    exact (Subgroup.piCore ({p}ᶜ : Set ℕ) G).one_mem

end Group

end HallHigman

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses and sharpness counterexamples -/

section ConcreteWitnesses

private def mulAutOfAddEquiv {α : Type*} [AddGroup α] (f g : α → α)
    (hgf : ∀ u, g (f u) = u) (hfg : ∀ u, f (g u) = u)
    (hadd : ∀ u v, f (u + v) = f u + f v) : MulAut (Multiplicative α) where
  toFun p := Multiplicative.ofAdd (f p.toAdd)
  invFun p := Multiplicative.ofAdd (g p.toAdd)
  left_inv p := Multiplicative.toAdd.injective (hgf p.toAdd)
  right_inv p := Multiplicative.toAdd.injective (hfg p.toAdd)
  map_mul' p q := Multiplicative.toAdd.injective (hadd p.toAdd q.toAdd)

private def zmodActionOfPow {n : ℕ} {G : Type*} [Group G] [NeZero n]
    (τ : MulAut G) (hτ : τ ^ n = 1) : Multiplicative (ZMod n) →* MulAut G where
  toFun a := τ ^ a.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    have hmod (m : ℕ) : τ ^ (m % n) = τ ^ m := by
      conv_rhs => rw [← Nat.div_add_mod m n]
      rw [pow_add, pow_mul, hτ, one_pow, one_mul]
    change τ ^ (a.toAdd + b.toAdd).val = τ ^ a.toAdd.val * τ ^ b.toAdd.val
    rw [ZMod.val_add, hmod, pow_add]

private lemma zmodAction_two_one {G : Type*} [Group G] (τ : MulAut G) (hτ : τ ^ 2 = 1) (x : G) :
    zmodActionOfPow τ hτ (Multiplicative.ofAdd 1) x = τ x := by
  change (τ ^ (1 : ZMod 2).val) x = τ x; rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

private lemma zmodAction_three_one {G : Type*} [Group G] (τ : MulAut G) (hτ : τ ^ 3 = 1) (x : G) :
    zmodActionOfPow τ hτ (Multiplicative.ofAdd 1) x = τ x := by
  change (τ ^ (1 : ZMod 3).val) x = τ x; rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]

private lemma zmodAction_three_two {G : Type*} [Group G] (τ : MulAut G) (hτ : τ ^ 3 = 1) (x : G) :
    zmodActionOfPow τ hτ (Multiplicative.ofAdd 2) x = τ (τ x) := by
  change (τ ^ (2 : ZMod 3).val) x = τ (τ x); rw [show (2 : ZMod 3).val = 2 from rfl, pow_two]; rfl

private lemma zmodTwo_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a.toAdd with ha | ha <;> [left; right] <;> exact Multiplicative.toAdd.injective ha

private lemma zmodThree_cases (a : Multiplicative (ZMod 3)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 ∨ a = Multiplicative.ofAdd 2 := by
  have h : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h a.toAdd with ha | ha | ha <;>
    [left; right; right] <;> [skip; left; right] <;> exact Multiplicative.toAdd.injective ha

private def permFinTwoActionOfSq {G : Type*} [Group G] (τ : MulAut G) (hτ : τ * τ = 1) :
    Equiv.Perm (Fin 2) →* MulAut G where
  toFun b := if b = 1 then 1 else τ
  map_one' := by simp
  map_mul' a b := by
    have hcases : ∀ u : Equiv.Perm (Fin 2), u = 1 ∨ u = Equiv.swap 0 1 := by decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp [hτ]

private lemma isPiGroup_compl_two_zmod_three :
    IsPiGroup ({2}ᶜ : Set ℕ) (Multiplicative (ZMod 3)) :=
  isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hdvd
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd]

private lemma isPGroup_two_of_two_smul {α : Type*} [AddGroup α] (h : ∀ u : α, u + u = 0) :
    IsPGroup 2 (Multiplicative α) := fun x ↦
  ⟨1, Multiplicative.toAdd.injective (by simpa [pow_one, two_nsmul] using h x.toAdd)⟩

private lemma sq_mem_frattini_of_isPGroup_two {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (x : P) : x ^ 2 ∈ frattini P := by
  rw [frattini, Order.radical, Subgroup.mem_iInf]; intro M; rw [Subgroup.mem_iInf]; intro hM
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Group.IsNilpotent P := hP.isNilpotent
  have hind : M.index = 2 := (hP.isCoatom_iff_index_eq_prime).mp hM
  have : M.Normal := Subgroup.normal_of_index_eq_two hind
  have hord := orderOf_dvd_natCard (QuotientGroup.mk' M x)
  rw [← Subgroup.index_eq_card, hind] at hord
  exact (QuotientGroup.eq_one_iff (x ^ 2)).mp
    (by rw [← QuotientGroup.mk'_apply, map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hord)

private lemma nontrivial_of_card_zmod_mul {α : Type*} [Finite α] {n : ℕ}
    (hc : Nat.card α = n) (hn : 1 < n) : Nontrivial (Multiplicative α) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_congr Multiplicative.toAdd, hc]; exact hn)

private def rotZMod4Fun (u : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 := (u.2, -u.1 - u.2)

private def rotV4PairFun (u : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) := ((u.1.2, u.1.1 + u.1.2), u.2)

private def shearCubeFun (u : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (u.1, u.2.1, u.2.2 + u.1 + u.2.1)

/-- **Positive faithful Burnside witness**: $A = C_3$ acts faithfully on the finite $2$-group
$P = (\mathbb{Z}/4\mathbb{Z})^2$ with nontrivial Frattini subgroup $\Phi(P) = 2P \ne \bot$,
forcing nontrivial action on $P / \Phi(P)$ by `MulAction.smul_eq_self_of_frattini_quotient`. -/
theorem MulAction.burnside_frattini_zmod_four_faithful_witness :
    let P := Multiplicative (ZMod 4 × ZMod 4)
    let A := Multiplicative (ZMod 3)
    ∃ _ : MulDistribMulAction A P,
      Nontrivial P ∧ Nontrivial A ∧ IsPGroup 2 P ∧ IsPiGroup ({2}ᶜ : Set ℕ) A ∧
      ⊥ < frattini P ∧ frattini P < ⊤ ∧
      (∀ a : A, (∀ x : P, a • x = x) → a = 1) ∧
      ∃ (a : A) (x : P), (a • x)⁻¹ * x ∉ frattini P := by
  let P := Multiplicative (ZMod 4 × ZMod 4); let A := Multiplicative (ZMod 3)
  let g : ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4 := fun u ↦ (-u.1 - u.2, u.1)
  let τ : MulAut P := mulAutOfAddEquiv rotZMod4Fun g (by decide) (by decide) (by decide)
  have hτ : τ ^ 3 = 1 := MulEquiv.ext fun p ↦ Multiplicative.toAdd.injective
    ((by decide : ∀ u, rotZMod4Fun (rotZMod4Fun (rotZMod4Fun u)) = u) p.toAdd)
  let instAct : MulDistribMulAction A P := mulDistribOfAutHom (zmodActionOfPow τ hτ)
  have hP : IsPGroup 2 P := fun x ↦ ⟨2, Multiplicative.toAdd.injective
    ((by decide : ∀ u : ZMod 4 × ZMod 4, (2 ^ 2) • u = 0) x.toAdd)⟩
  have hA : IsPiGroup ({2}ᶜ : Set ℕ) A := isPiGroup_compl_two_zmod_three
  have hsq_mem : (Multiplicative.ofAdd (2, 0) : P) ∈ frattini P := by
    have hsq_eq : (Multiplicative.ofAdd (1, 0) : P) ^ 2 = Multiplicative.ofAdd (2, 0) :=
      Multiplicative.toAdd.injective (by decide)
    exact hsq_eq ▸ sq_mem_frattini_of_isPGroup_two hP (Multiplicative.ofAdd (1, 0))
  have hfr_gt : ⊥ < frattini P := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    have h1 := congrArg (fun z : P ↦ z.toAdd.1) (Subgroup.mem_bot.mp (hbot ▸ hsq_mem))
    change (2 : ZMod 4) = 0 at h1; revert h1; decide
  have hfr_lt : frattini P < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hcard1 := congrArg (fun S : Subgroup P ↦ Nat.card S)
      (frattini_nongenerating (G := P) (K := ⊥) (by rw [htop, bot_sup_eq]))
    rw [Subgroup.card_top, Subgroup.card_bot, Nat.card_congr Multiplicative.toAdd,
      Nat.card_prod, Nat.card_zmod] at hcard1; omega
  have hfaith : ∀ a : A, (∀ x : P, a • x = x) → a = 1 := fun a ha ↦ by
    have hx := ha (Multiplicative.ofAdd (1, 0))
    rcases zmodThree_cases a with rfl | rfl | rfl
    · rfl
    · exfalso; change zmodActionOfPow τ hτ (Multiplicative.ofAdd 1) _ = _ at hx
      rw [zmodAction_three_one] at hx; have h1 := congrArg Multiplicative.toAdd hx
      change rotZMod4Fun (1, 0) = (1, 0) at h1; revert h1; decide
    · exfalso; change zmodActionOfPow τ hτ (Multiplicative.ofAdd 2) _ = _ at hx
      rw [zmodAction_three_two] at hx; have h1 := congrArg Multiplicative.toAdd hx
      change rotZMod4Fun (rotZMod4Fun (1, 0)) = (1, 0) at h1; revert h1; decide
  have hex_not : ∃ (a : A) (x : P), (a • x)⁻¹ * x ∉ frattini P := by
    by_contra hfor; push Not at hfor
    have htriv := MulAction.smul_eq_self_of_frattini_quotient Nat.prime_two hP hA hfor
    have h1 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd
      (hfaith (Multiplicative.ofAdd 1) (htriv (Multiplicative.ofAdd 1)))
    revert h1; decide
  exact ⟨instAct, nontrivial_of_card_zmod_mul (by rw [Nat.card_prod, Nat.card_zmod]) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 3) (by decide), hP, hA, hfr_gt, hfr_lt, hfaith,
    hex_not⟩

/-- **Sharpness counterexample for Burnside's lemma**: when `IsPiGroup {p}ᶜ A` is dropped,
$A = C_2$ acts on $P = \mathbb{Z}/4\mathbb{Z}$ by inversion ($x \mapsto x^{-1}$), acting
trivially on $P / \Phi(P)$ yet nontrivially on $P$. -/
theorem MulAction.burnside_frattini_noncoprime_zmod_four_sharpness :
    let P := Multiplicative (ZMod 4)
    let A := Multiplicative (ZMod 2)
    ∃ _ : MulDistribMulAction A P,
      Nontrivial P ∧ Nontrivial A ∧ IsPGroup 2 P ∧ ¬ IsPiGroup ({2}ᶜ : Set ℕ) A ∧
      (∀ (a : A) (x : P), (a • x)⁻¹ * x ∈ frattini P) ∧
      ∃ (a : A) (x : P), a • x ≠ x := by
  let P := Multiplicative (ZMod 4); let A := Multiplicative (ZMod 2)
  let τ : MulAut P :=
    { toFun := fun x ↦ x⁻¹, invFun := fun x ↦ x⁻¹, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := fun x y ↦ by simp [mul_comm] }
  have hτ : τ ^ 2 = 1 := MulEquiv.ext fun x ↦ by change (x⁻¹)⁻¹ = x; exact inv_inv x
  let instAct : MulDistribMulAction A P := mulDistribOfAutHom (zmodActionOfPow τ hτ)
  have hP : IsPGroup 2 P := fun x ↦ ⟨2, Multiplicative.toAdd.injective (by revert x; decide)⟩
  have hA_not : ¬ IsPiGroup ({2}ᶜ : Set ℕ) A := fun hpi ↦ by
    have hdvd : 2 ∣ Nat.card A := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact (isPiGroup_iff_prime_dvd_card.mp hpi 2 Nat.prime_two hdvd) rfl
  have hfix : ∀ (a : A) (x : P), (a • x)⁻¹ * x ∈ frattini P := by
    intro a x; rcases zmodTwo_cases a with rfl | rfl
    · simp
    · have hinv : ((Multiplicative.ofAdd (1 : ZMod 2)) • x)⁻¹ * x = x ^ 2 := by
        change (zmodActionOfPow τ hτ (Multiplicative.ofAdd 1) x)⁻¹ * x = x ^ 2
        rw [zmodAction_two_one]; change (x⁻¹)⁻¹ * x = x ^ 2; simp [sq]
      exact hinv ▸ sq_mem_frattini_of_isPGroup_two hP x
  refine ⟨instAct, nontrivial_of_card_zmod_mul (Nat.card_zmod 4) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 2) (by decide), hP, hA_not, hfix,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, fun h ↦ ?_⟩
  change zmodActionOfPow τ hτ (Multiplicative.ofAdd 1) _ = _ at h; rw [zmodAction_two_one] at h
  have h1 := congrArg Multiplicative.toAdd h; change (-(1 : ZMod 4)) = 1 at h1; revert h1; decide

/-- **Direct positive witness for Thompson's $A \times B$ lemma**: $A = C_3$ and $B = C_2$ act
commutingly on $V_4 = (\mathbb{Z}/2\mathbb{Z})^2$, where $B$ swaps coordinates (so
$\bot < C_P(B) < \top$) and $A$ centralizes $C_P(B)$ (hence centralizes $P$). -/
theorem MulAction.thompson_ab_v4_positive_witness :
    let P := Multiplicative (ZMod 2 × ZMod 2)
    let A := Multiplicative (ZMod 3)
    let B := Multiplicative (ZMod 2)
    ∃ (_ : MulDistribMulAction A P) (_ : MulDistribMulAction B P),
      SMulCommClass A B P ∧ Nontrivial P ∧ Nontrivial A ∧ Nontrivial B ∧
      IsPGroup 2 P ∧ IsPiGroup ({2}ᶜ : Set ℕ) A ∧ IsPGroup 2 B ∧
      (∃ (b : B) (x : P), b • x ≠ x) ∧
      ⊥ < FixedPoints.subgroup B P ∧ FixedPoints.subgroup B P < ⊤ ∧
      (∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x) ∧
      (∀ (a : A) (x : P), a • x = x) := by
  let P := Multiplicative (ZMod 2 × ZMod 2)
  let A := Multiplicative (ZMod 3); let B := Multiplicative (ZMod 2)
  let τB : MulAut P := mulAutOfAddEquiv (fun u ↦ (u.2, u.1)) (fun u ↦ (u.2, u.1))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hτB : τB ^ 2 = 1 := MulEquiv.ext fun _ ↦ rfl
  let instA : MulDistribMulAction A P := mulDistribOfAutHom (1 : A →* MulAut P)
  let instB : MulDistribMulAction B P := mulDistribOfAutHom (zmodActionOfPow τB hτB)
  have instComm : SMulCommClass A B P := ⟨fun _ _ _ ↦ rfl⟩
  have hP : IsPGroup 2 P := isPGroup_two_of_two_smul (by decide)
  have hA : IsPiGroup ({2}ᶜ : Set ℕ) A := isPiGroup_compl_two_zmod_three
  have hB : IsPGroup 2 B := isPGroup_two_of_two_smul (by decide)
  have hB1 (y : P) : (Multiplicative.ofAdd (1 : ZMod 2)) • y = τB y := zmodAction_two_one τB hτB y
  have hB_nt : ∃ (b : B) (x : P), b • x ≠ x :=
    ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (1, 0), fun h ↦ by
      rw [hB1] at h; have h1 := congrArg Multiplicative.toAdd h
      change ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) at h1; revert h1; decide⟩
  have hfix_gt : ⊥ < FixedPoints.subgroup B P := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    have hmem : Multiplicative.ofAdd (1, 1) ∈ FixedPoints.subgroup B P :=
      (FixedPoints.mem_subgroup B P _).mpr fun b ↦ by
        rcases zmodTwo_cases b with rfl | rfl <;> [rfl; exact hB1 _]
    have h1 := congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (hbot ▸ hmem))
    change ((1 : ZMod 2), (1 : ZMod 2)) = (0, 0) at h1; revert h1; decide
  have hfix_lt : FixedPoints.subgroup B P < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem := (FixedPoints.mem_subgroup B P (Multiplicative.ofAdd (1, 0))).mp
      (htop ▸ Subgroup.mem_top _) (Multiplicative.ofAdd 1)
    rw [hB1] at hmem; have h1 := congrArg Multiplicative.toAdd hmem
    change ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) at h1; revert h1; decide
  have hcent : ∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x := fun _ _ _ ↦ rfl
  exact ⟨instA, instB, instComm,
    nontrivial_of_card_zmod_mul (by rw [Nat.card_prod, Nat.card_zmod]) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 3) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 2) (by decide),
    hP, hA, hB, hB_nt, hfix_gt, hfix_lt, hcent,
    MulAction.isTrivial_of_coprime_commute_centralizer Nat.prime_two hP hA hB hcent⟩

/-- **Faithful $C_3 \times C_2$ Thompson witness on $V_4 \times V_4$**: $A = C_3$ acts faithfully
on the first $V_4$ factor and $B = C_2$ swaps coordinates in the second $V_4$ factor, giving a
faithful commuting action of $A \times B$ on $P$ in which Thompson's $A \times B$ lemma forces
$A$ to act nontrivially on $C_P(B)$. -/
theorem MulAction.thompson_ab_c3_c2_faithful_witness :
    let P := Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
    let A := Multiplicative (ZMod 3)
    let B := Multiplicative (ZMod 2)
    ∃ (_ : MulDistribMulAction A P) (_ : MulDistribMulAction B P),
      SMulCommClass A B P ∧ Nontrivial P ∧ Nontrivial A ∧ Nontrivial B ∧
      IsPGroup 2 P ∧ IsPiGroup ({2}ᶜ : Set ℕ) A ∧ IsPGroup 2 B ∧
      (∀ (a : A) (b : B), (∀ x : P, a • b • x = x) → a = 1 ∧ b = 1) ∧
      ⊥ < FixedPoints.subgroup B P ∧ FixedPoints.subgroup B P < ⊤ ∧
      ∃ x ∈ FixedPoints.subgroup B P, ∃ a : A, a • x ≠ x := by
  let P := Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
  let A := Multiplicative (ZMod 3); let B := Multiplicative (ZMod 2)
  let gA : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    fun u ↦ ((u.1.1 + u.1.2, u.1.1), u.2)
  let τA : MulAut P := mulAutOfAddEquiv rotV4PairFun gA (by decide) (by decide) (by decide)
  have hτA : τA ^ 3 = 1 := MulEquiv.ext fun p ↦ Multiplicative.toAdd.injective
    ((by decide : ∀ u, rotV4PairFun (rotV4PairFun (rotV4PairFun u)) = u) p.toAdd)
  let τB : MulAut P := mulAutOfAddEquiv (fun u ↦ (u.1, (u.2.2, u.2.1)))
    (fun u ↦ (u.1, (u.2.2, u.2.1))) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hτB : τB ^ 2 = 1 := MulEquiv.ext fun _ ↦ rfl
  let instA : MulDistribMulAction A P := mulDistribOfAutHom (zmodActionOfPow τA hτA)
  let instB : MulDistribMulAction B P := mulDistribOfAutHom (zmodActionOfPow τB hτB)
  have hcommτ : Commute τA τB := MulEquiv.ext fun _ ↦ rfl
  have instComm : SMulCommClass A B P := ⟨fun a b x ↦ by
    change (τA ^ a.toAdd.val) ((τB ^ b.toAdd.val) x) = (τB ^ b.toAdd.val) ((τA ^ a.toAdd.val) x)
    exact congrFun (congrArg DFunLike.coe (hcommτ.pow_pow _ _).eq) x⟩
  have hP : IsPGroup 2 P := isPGroup_two_of_two_smul (by decide)
  have hA : IsPiGroup ({2}ᶜ : Set ℕ) A := isPiGroup_compl_two_zmod_three
  have hB : IsPGroup 2 B := isPGroup_two_of_two_smul (by decide)
  have hA1 (y : P) : (Multiplicative.ofAdd (1 : ZMod 3)) • y = τA y := zmodAction_three_one τA hτA y
  have hA2 (y : P) : (Multiplicative.ofAdd (2 : ZMod 3)) • y = τA (τA y) :=
    zmodAction_three_two τA hτA y
  have hB1 (y : P) : (Multiplicative.ofAdd (1 : ZMod 2)) • y = τB y := zmodAction_two_one τB hτB y
  have hfaith : ∀ (a : A) (b : B), (∀ x : P, a • b • x = x) → a = 1 ∧ b = 1 := by
    intro a b hab
    have hx₁ := hab (Multiplicative.ofAdd ((1, 0), (0, 0)))
    have hx₂ := hab (Multiplicative.ofAdd ((0, 0), (1, 0)))
    rcases zmodThree_cases a with rfl | rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso; rw [one_smul, hB1] at hx₂; have h1 := congrArg Multiplicative.toAdd hx₂
      change (((0 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))) = ((0, 0), (1, 0)) at h1
      revert h1; decide
    · exfalso; rw [one_smul, hA1] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change rotV4PairFun ((1, 0), (0, 0)) = ((1, 0), (0, 0)) at h1; revert h1; decide
    · exfalso; rw [hB1, hA1] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change rotV4PairFun ((1, 0), (0, 0)) = ((1, 0), (0, 0)) at h1; revert h1; decide
    · exfalso; rw [one_smul, hA2] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change rotV4PairFun (rotV4PairFun ((1, 0), (0, 0))) = ((1, 0), (0, 0)) at h1
      revert h1; decide
    · exfalso; rw [hB1, hA2] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change rotV4PairFun (rotV4PairFun ((1, 0), (0, 0))) = ((1, 0), (0, 0)) at h1
      revert h1; decide
  have hfix_gt : ⊥ < FixedPoints.subgroup B P := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    have hmem : Multiplicative.ofAdd ((1, 0), (0, 0)) ∈ FixedPoints.subgroup B P :=
      (FixedPoints.mem_subgroup B P _).mpr fun b ↦ by
        rcases zmodTwo_cases b with rfl | rfl <;> [rfl; exact hB1 _]
    have h1 := congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (hbot ▸ hmem))
    change (((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (0 : ZMod 2))) = ((0, 0), (0, 0)) at h1
    revert h1; decide
  have hfix_lt : FixedPoints.subgroup B P < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem := (FixedPoints.mem_subgroup B P (Multiplicative.ofAdd ((0, 0), (1, 0)))).mp
      (htop ▸ Subgroup.mem_top _) (Multiplicative.ofAdd 1)
    rw [hB1] at hmem; have h1 := congrArg Multiplicative.toAdd hmem
    change (((0 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))) = ((0, 0), (1, 0)) at h1
    revert h1; decide
  have hex_cent : ∃ x ∈ FixedPoints.subgroup B P, ∃ a : A, a • x ≠ x := by
    by_contra hcent; push Not at hcent
    have htriv := MulAction.isTrivial_of_coprime_commute_centralizer Nat.prime_two hP hA hB
      (fun x hx a ↦ hcent x ((FixedPoints.mem_subgroup B P x).mpr hx) a)
    have h2 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd
      (hfaith (Multiplicative.ofAdd 1) 1 fun x ↦ by
        rw [one_smul, htriv (Multiplicative.ofAdd 1) x]).1
    revert h2; decide
  exact ⟨instA, instB, instComm,
    nontrivial_of_card_zmod_mul (by rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 3) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 2) (by decide),
    hP, hA, hB, hfaith, hfix_gt, hfix_lt, hex_cent⟩

/-- **Sharpness counterexample for Thompson's $A \times B$ lemma**: when `IsPiGroup {p}ᶜ A` is
dropped, $A = C_2$ and $B = \mathrm{Sym}(2) \cong C_2$ act faithfully and commutingly on
$P = (\mathbb{Z}/2\mathbb{Z})^3$ ($A : (x,y,z) \mapsto (x,y,z+x+y)$ and
$B : (x,y,z) \mapsto (y,x,z)$) so that $A$ acts trivially on $C_P(B) = \{(x,x,z)\}$ yet
nontrivially on $P$. -/
theorem MulAction.thompson_ab_noncoprime_sharpness :
    let P := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
    let A := Multiplicative (ZMod 2)
    let B := Equiv.Perm (Fin 2)
    ∃ (_ : MulDistribMulAction A P) (_ : MulDistribMulAction B P),
      SMulCommClass A B P ∧ Nontrivial P ∧ Nontrivial A ∧ Nontrivial B ∧
      IsPGroup 2 P ∧ IsPGroup 2 B ∧ ¬ IsPiGroup ({2}ᶜ : Set ℕ) A ∧
      (∀ (a : A) (b : B), (∀ x : P, a • b • x = x) → a = 1 ∧ b = 1) ∧
      (∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x) ∧
      ∃ (a : A) (x : P), a • x ≠ x := by
  let P := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
  let A := Multiplicative (ZMod 2); let B := Equiv.Perm (Fin 2)
  let τA : MulAut P :=
    mulAutOfAddEquiv shearCubeFun shearCubeFun (by decide) (by decide) (by decide)
  let τB : MulAut P := mulAutOfAddEquiv (fun u ↦ (u.2.1, u.1, u.2.2))
    (fun u ↦ (u.2.1, u.1, u.2.2)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hτA : τA ^ 2 = 1 := MulEquiv.ext fun p ↦ Multiplicative.toAdd.injective
    ((by decide : ∀ u, shearCubeFun (shearCubeFun u) = u) p.toAdd)
  have hτB : τB * τB = 1 := MulEquiv.ext fun _ ↦ rfl
  let instA : MulDistribMulAction A P := mulDistribOfAutHom (zmodActionOfPow τA hτA)
  let instB : MulDistribMulAction B P := mulDistribOfAutHom (permFinTwoActionOfSq τB hτB)
  have hswap : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have hA1' (y : P) : zmodActionOfPow τA hτA (Multiplicative.ofAdd 1) y = τA y :=
    zmodAction_two_one τA hτA y
  have hB1' (y : P) : permFinTwoActionOfSq τB hτB (Equiv.swap (0 : Fin 2) 1) y = τB y := by
    change (if Equiv.swap (0 : Fin 2) 1 = 1 then 1 else τB) y = τB y; simp [hswap]
  have hA1 (y : P) : (Multiplicative.ofAdd (1 : ZMod 2)) • y = τA y := hA1' y
  have hB1 (y : P) : (Equiv.swap (0 : Fin 2) 1) • y = τB y := hB1' y
  have hτA_toAdd (p : P) : (τA p).toAdd = shearCubeFun p.toAdd := rfl
  have hτB_toAdd (p : P) : (τB p).toAdd = (p.toAdd.2.1, p.toAdd.1, p.toAdd.2.2) := rfl
  have hperm : ∀ u : B, u = 1 ∨ u = Equiv.swap 0 1 := by decide
  have instComm : SMulCommClass A B P := ⟨fun a b x ↦ by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases hperm b with rfl | rfl
    · rfl
    · rfl
    · rfl
    · change zmodActionOfPow τA hτA (Multiplicative.ofAdd 1)
          (permFinTwoActionOfSq τB hτB (Equiv.swap (0 : Fin 2) 1) x) =
        permFinTwoActionOfSq τB hτB (Equiv.swap (0 : Fin 2) 1)
          (zmodActionOfPow τA hτA (Multiplicative.ofAdd 1) x)
      rw [hB1', hA1', hA1', hB1']
      apply Multiplicative.toAdd.injective
      rw [hτA_toAdd, hτB_toAdd, hτB_toAdd, hτA_toAdd]
      simp only [shearCubeFun]
      refine Prod.ext rfl (Prod.ext rfl ?_); ring⟩
  have hP : IsPGroup 2 P := isPGroup_two_of_two_smul (by decide)
  have hB : IsPGroup 2 B := fun b ↦ by
    rcases hperm b with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by decide⟩]
  have hA_not : ¬ IsPiGroup ({2}ᶜ : Set ℕ) A := fun hpi ↦ by
    have hdvd : 2 ∣ Nat.card A := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact (isPiGroup_iff_prime_dvd_card.mp hpi 2 Nat.prime_two hdvd) rfl
  have hfaith : ∀ (a : A) (b : B), (∀ x : P, a • b • x = x) → a = 1 ∧ b = 1 := fun a b hab ↦ by
    have hx₁ := hab (Multiplicative.ofAdd (1, 0, 0))
    rcases zmodTwo_cases a with rfl | rfl <;> rcases hperm b with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso; rw [one_smul, hB1] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) = (1, 0, 0) at h1; revert h1; decide
    · exfalso; rw [one_smul, hA1] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change shearCubeFun (1, 0, 0) = (1, 0, 0) at h1; revert h1; decide
    · exfalso; rw [hB1, hA1] at hx₁; have h1 := congrArg Multiplicative.toAdd hx₁
      change shearCubeFun (0, 1, 0) = (1, 0, 0) at h1; revert h1; decide
  have hcent : ∀ x : P, (∀ b : B, b • x = x) → ∀ a : A, a • x = x := fun x hx a ↦ by
    have hxy : x.toAdd.1 = x.toAdd.2.1 := by
      have h1 := hx (Equiv.swap 0 1); rw [hB1] at h1
      exact (congrArg (fun g : P ↦ g.toAdd.1) h1).symm
    rcases zmodTwo_cases a with rfl | rfl
    · rfl
    · rw [hA1]; apply Multiplicative.toAdd.injective
      rw [hτA_toAdd]; simp only [shearCubeFun]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have h2x : ∀ t : ZMod 2, t + t = 0 := by decide
      rw [← hxy, add_assoc, h2x, add_zero]
  refine ⟨instA, instB, instComm,
    nontrivial_of_card_zmod_mul (by rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]) (by decide),
    nontrivial_of_card_zmod_mul (Nat.card_zmod 2) (by decide),
    ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, hP, hB, hA_not, hfaith, hcent,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd (1, 0, 0), fun h ↦ ?_⟩
  rw [hA1] at h; have h1 := congrArg Multiplicative.toAdd h
  change shearCubeFun (1, 0, 0) = (1, 0, 0) at h1; revert h1; decide

private lemma mem_kleinFour_map_subtype_iff_fin_four (g : Equiv.Perm (Fin 4)) :
    g ∈ (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype ↔
      g ∈ alternatingGroup (Fin 4) ∧ g ^ 2 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨x.2, ?_⟩
    have : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
      alternatingGroup.kleinFour_isKleinFour (by simp)
    simpa [sq] using congrArg (fun z : alternatingGroup.kleinFour (Fin 4) ↦
      ((z : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))) (IsKleinFour.mul_self ⟨x, hx⟩)
  · rintro ⟨hgA, hg2⟩
    have hcyc := alternatingGroup.mem_kleinFour_of_order_two_pow (α := Fin 4) (by simp) hgA
      (orderOf_dvd_of_pow_eq_one (by rw [pow_one]; exact hg2))
    have hmem : (⟨g, hgA⟩ : alternatingGroup (Fin 4)) ∈
        (alternatingGroup.kleinFour (Fin 4) : Set (alternatingGroup (Fin 4))) := by
      rw [alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)]
      rcases hcyc with hc | hc
      · left; rw [Set.mem_singleton_iff, Subtype.ext_iff]; exact Equiv.Perm.cycleType_eq_zero.mp hc
      · right; exact hc
    exact ⟨⟨g, hgA⟩, hmem, rfl⟩

/-- **Positive Hall–Higman witness on $\mathrm{Sym}(4)$ at $p = 3$**: $\mathrm{Sym}(4)$ is
$3$-solvable with nontrivial $3'$-core $O_{3'}(\mathrm{Sym}(4)) = V_4$, $O_{3',3}(\mathrm{Sym}(4)) =
A_4$, and exact quotient-centralizer equality $C_{S_4}(A_4 / V_4) = A_4$
(and $C_{S_4}(A_4) \le A_4$). -/
theorem Group.hallHigman_perm_fin_four_three_witness :
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      Group.IsPSolvable 3 (Equiv.Perm (Fin 4)) ∧
      Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) ≠ ⊥ ∧
      Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2 = alternatingGroup (Fin 4) ∧
      (Subgroup.centralizer ((Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2).map
        (QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))) : Set _)).comap
        (QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))) =
        alternatingGroup (Fin 4) ∧
      Subgroup.centralizer (Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2 :
          Set (Equiv.Perm (Fin 4))) ≤
        Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2 := by
  have hsolv : Group.IsPSolvable 3 (Equiv.Perm (Fin 4)) :=
    Group.isPLengthAtMostOne_three_perm_fin_four.isPSolvable
  have hOne : Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) ≠ ⊥ := by
    rw [Subgroup.piCore_compl_three_perm_fin_four]; intro hbot
    have hmem : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈
        (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype :=
      (mem_kleinFour_map_subtype_iff_fin_four _).mpr
        ⟨Equiv.Perm.mem_alternatingGroup.mpr (by decide), by decide⟩
    exact absurd (Subgroup.mem_bot.mp (hbot ▸ hmem)) (by decide)
  have hU2 := Subgroup.upperPSeries_three_two_perm_fin_four
  have hle := Subgroup.comap_centralizer_upperPSeries_two_le_of_isPSolvable Nat.prime_three hsolv
  have hge : alternatingGroup (Fin 4) ≤
      (Subgroup.centralizer ((Subgroup.upperPSeries 3 (Equiv.Perm (Fin 4)) 2).map
        (QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))) : Set _)).comap
        (QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))) := by
    intro g hg; rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]; rintro _ ⟨x, hx, rfl⟩
    rw [hU2] at hx
    have hcomm : g * x * g⁻¹ * x⁻¹ ∈ Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) := by
      rw [Subgroup.piCore_compl_three_perm_fin_four, mem_kleinFour_map_subtype_iff_fin_four]
      have hcommA : g * x * g⁻¹ * x⁻¹ ∈ alternatingGroup (Fin 4) :=
        (alternatingGroup (Fin 4)).mul_mem
          ((alternatingGroup (Fin 4)).mul_mem ((alternatingGroup (Fin 4)).mul_mem hg hx)
            ((alternatingGroup (Fin 4)).inv_mem hg)) ((alternatingGroup (Fin 4)).inv_mem hx)
      have : (alternatingGroup.kleinFour (Fin 4)).Normal :=
        alternatingGroup.normal_kleinFour (by simp)
      have hQ_card : Nat.card (alternatingGroup (Fin 4) ⧸ alternatingGroup.kleinFour (Fin 4)) =
          3 := by
        have hm := (alternatingGroup.kleinFour (Fin 4)).card_eq_card_quotient_mul_card_subgroup
        rw [alternatingGroup.card_of_card_eq_four (by simp),
          alternatingGroup.kleinFour_card_of_card_eq_four (by simp)] at hm; omega
      have hQ_comm :
          IsMulCommutative (alternatingGroup (Fin 4) ⧸ alternatingGroup.kleinFour (Fin 4)) :=
        (isCyclic_of_prime_card hQ_card).isMulCommutative
      have h1 : ⁅(⟨g, hg⟩ : alternatingGroup (Fin 4)), ⟨x, hx⟩⁆ ∈
          _root_.commutator (alternatingGroup (Fin 4)) := by
        rw [_root_.commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hcomm_mem : ⟨g * x * g⁻¹ * x⁻¹, hcommA⟩ ∈ alternatingGroup.kleinFour (Fin 4) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm h1
      exact ⟨hcommA, ((mem_kleinFour_map_subtype_iff_fin_four _).mp ⟨_, hcomm_mem, rfl⟩).2⟩
    have hq : QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))
        (g * x * g⁻¹ * x⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hq
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hq)).symm
  exact ⟨⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, hsolv, hOne, hU2, le_antisymm (hle.trans hU2.le) hge,
    Group.centralizer_upperPSeries_two_le_of_isPSolvable Nat.prime_three hsolv⟩

/-- **Positive Hall–Higman witness on $\mathrm{Sym}(4)$ at $p = 2$**: $\mathrm{Sym}(4)$ is
$2$-solvable (`Group.IsPSolvable 2`), has trivial $2'$-core $O_{2'}(\mathrm{Sym}(4)) = \bot$,
$O_{2',2}(\mathrm{Sym}(4)) = V_4$, and exact self-centralizer equality $C_{S_4}(V_4) = V_4$. -/
theorem Group.hallHigman_perm_fin_four_two_witness :
    let V4 := (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      Group.IsPSolvable 2 (Equiv.Perm (Fin 4)) ∧
      Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) = ⊥ ∧
      Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 = V4 ∧
      Subgroup.centralizer (Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 :
          Set (Equiv.Perm (Fin 4))) =
        Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 := by
  let q := TauCeti.symmetricGroupFourMatchingHom; let V4 := q.ker
  have hV4_eq : V4 = (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype :=
    TauCeti.ker_symmetricGroupFourMatchingHom
  have hV4_p : IsPGroup 2 V4 := fun ⟨_, hx⟩ ↦ ⟨1, Subtype.ext <| by
    rw [hV4_eq, mem_kleinFour_map_subtype_iff_fin_four] at hx; simpa using hx.2⟩
  have hcent_V4 : Subgroup.centralizer (V4 : Set (Equiv.Perm (Fin 4))) ≤ V4 := by
    intro σ hσ; change σ ∈ q.ker; rw [MonoidHom.mem_ker]; refine Equiv.Perm.ext fun m ↦ ?_
    have hm_mem : TauCeti.symmetricGroupFourMatching m ∈ V4 :=
      TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨m, rfl⟩)
    exact TauCeti.mem_centralizer_symmetricGroupFourMatching_iff.mp
      (Subgroup.mem_centralizer_iff.mpr fun _ hy ↦
        Subgroup.mem_centralizer_iff.mp hσ _ (Set.mem_singleton_iff.mp hy ▸ hm_mem))
  have hO : Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) = ⊥ := by
    let O := Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdisj : Disjoint O V4 := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))
      (isPiGroup_singleton_iff_isPGroup.mpr hV4_p)
    have hO_le_cent : O ≤ Subgroup.centralizer (V4 : Set (Equiv.Perm (Fin 4))) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp
        (Subgroup.commutator_eq_bot_of_disjoint hdisj)
    exact le_bot_iff.mp ((le_inf le_rfl (hO_le_cent.trans hcent_V4)).trans hdisj.le_bot)
  have hpCore_eq : Subgroup.pCore 2 (Equiv.Perm (Fin 4)) = V4 := by
    apply le_antisymm
    · let P := Subgroup.pCore 2 (Equiv.Perm (Fin 4))
      have : (P.map q).Normal := Subgroup.Normal.map
        (Subgroup.instNormalPCore (G := Equiv.Perm (Fin 4)) 2) q
        TauCeti.symmetricGroupFourMatchingHom_surjective
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hP_pi2 : IsPiGroup ({2} : Set ℕ) (P.map q) :=
        isPiGroup_singleton_iff_isPGroup.mpr ((Subgroup.isPGroup_pCore 2 _).map q)
      exact (Subgroup.map_eq_bot_iff P).mp <| le_bot_iff.mp
        ((Subgroup.le_piCore_of_isPiGroup hP_pi2).trans
          Subgroup.piCore_two_perm_fin_three_eq_bot.le)
    · exact Subgroup.le_pCore_of_normal_of_isPGroup hV4_p
  have hU2 : Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 = V4 := by
    rw [Subgroup.upperPSeries_two,
      comap_mk'_congr hO (fun N _ ↦ Subgroup.pCore 2 (Equiv.Perm (Fin 4) ⧸ N))]
    have hmap := (QuotientGroup.quotientBot (G := Equiv.Perm (Fin 4))).symm.map_pCore 2
    change (Subgroup.pCore 2 (Equiv.Perm (Fin 4))).map
      (QuotientGroup.mk' (⊥ : Subgroup (Equiv.Perm (Fin 4)))) = _ at hmap
    rw [← hmap, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_bot_eq, hpCore_eq]
  have hU3 : Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 3 = alternatingGroup (Fin 4) := by
    rw [Subgroup.upperPSeries_succ]; simp only [show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte,
      comap_mk'_congr hU2 (fun N _ ↦ Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ N))]
    let e := TauCeti.symmetricGroupFourQuotientMatchingEquiv; ext σ; rw [Subgroup.mem_comap]
    have he_map : (Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ V4)).map e.toMonoidHom =
        alternatingGroup (Fin 3) := by
      rw [e.map_piCore ({2}ᶜ : Set ℕ), Subgroup.piCore_compl_two_perm_fin_three]
    have hm1 : (QuotientGroup.mk' V4 σ) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ V4) ↔
        e (QuotientGroup.mk' V4 σ) ∈
          (Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ V4)).map e.toMonoidHom :=
      ⟨fun h ↦ Subgroup.mem_map_of_mem _ h, fun h ↦ by
        obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp h; exact e.injective hxe ▸ hx⟩
    change (QuotientGroup.mk' V4 σ) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4) ⧸ V4) ↔ _
    rw [hm1, he_map, show QuotientGroup.mk' V4 σ = (σ : Equiv.Perm (Fin 4) ⧸ V4) from rfl,
      TauCeti.symmetricGroupFourQuotientMatchingEquiv_mk, Equiv.Perm.mem_alternatingGroup,
      Equiv.Perm.mem_alternatingGroup, TauCeti.sign_symmetricGroupFourMatchingHom]
  have hsolv : Group.IsPSolvable 2 (Equiv.Perm (Fin 4)) := by
    rw [Group.isPSolvable_iff]; refine ⟨4, top_unique ?_⟩
    rw [Subgroup.upperPSeries_succ]; simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte,
      comap_mk'_congr hU3 (fun N _ ↦ Subgroup.pCore 2 (Equiv.Perm (Fin 4) ⧸ N))]
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _), top_le_iff,
      Subgroup.pCore_eq_top_iff]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine isPiGroup_singleton_iff_isPGroup.mp (isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_)
    rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hcent_eq : Subgroup.centralizer (Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 :
      Set (Equiv.Perm (Fin 4))) = Subgroup.upperPSeries 2 (Equiv.Perm (Fin 4)) 2 := by
    refine le_antisymm (Group.centralizer_upperPSeries_two_le_of_isPSolvable Nat.prime_two hsolv) ?_
    rw [hU2, hV4_eq]; rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
    have : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
      alternatingGroup.kleinFour_isKleinFour (by simp)
    have hcomm := IsKleinFour.isMulCommutative (G := alternatingGroup.kleinFour (Fin 4))
    exact congrArg (fun z : alternatingGroup.kleinFour (Fin 4) ↦
      ((z : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)))
      (hcomm.is_comm.comm ⟨y', hy'⟩ ⟨x', hx'⟩)
  exact ⟨⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, hsolv, hO, hU2.trans hV4_eq,
    by simpa [← hV4_eq] using hcent_eq⟩

/-- **Negative witness for Hall–Higman Lemma 1.2.3 on $A_5$ at $p = 2$**: $A_5$ is not
$2$-solvable, $O_{2',2}(A_5) = \bot$, and $C_{A_5}(O_{2',2}(A_5)) = \top \not\le \bot$. -/
theorem Group.not_centralizer_upperPSeries_two_le_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧ ¬ Group.IsPSolvable 2 (alternatingGroup (Fin 5)) ∧
      Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2 = ⊥ ∧
      Subgroup.centralizer (Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2 :
        Set (alternatingGroup (Fin 5))) = ⊤ ∧
      ¬ (Subgroup.centralizer (Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2 :
        Set (alternatingGroup (Fin 5))) ≤
          Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hU2 : Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2 = ⊥ :=
    Subgroup.upperPSeries_two_alternatingGroup_fin_five 2
  have hcent : Subgroup.centralizer (Subgroup.upperPSeries 2 (alternatingGroup (Fin 5)) 2 :
      Set (alternatingGroup (Fin 5))) = ⊤ := by
    rw [hU2, Subgroup.centralizer_eq_top_iff_subset, Subgroup.coe_bot, Set.singleton_subset_iff]
    exact Subgroup.one_mem _
  refine ⟨inferInstance, Group.not_isPSolvable_two_alternatingGroup_fin_five, hU2, hcent,
    fun hle ↦ top_ne_bot (le_bot_iff.mp (by rwa [hcent, hU2] at hle))⟩

end ConcreteWitnesses

