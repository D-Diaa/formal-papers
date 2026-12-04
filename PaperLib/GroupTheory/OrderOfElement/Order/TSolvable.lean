module

public import PaperLib.GroupTheory.Order.TSolvable.Core

import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries.SemisimpleSocle
import PaperLib.GroupTheory.FiniteSimpleGroup.ScottLemma
import PaperLib.GroupTheory.Order.TSolvable.AlternatingAut
import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# $T$-Solvable Groups, the Frobenius Criterion, and Coprime Prime-Graph Obstructions

This module proves the Frobenius-criterion prime-graph complement obstruction for finite strictly
$T$-solvable groups (together with private `[Nontrivial]` sanity checks on $A_7$ and
$C_{11} \times A_7$), building on:

- `PaperLib.GroupTheory.Order.TSolvable.Core`: `Group.IsTSolvable`,
  `Group.IsStrictlyTSolvable`, closure API, and `Group.SatisfiesFrobeniusCriterion`.
- `PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup`: Burnside's theorem for finite
  $p$-groups without a $C_p \times C_p$ subgroup and the fixed-point-free coprime action
  obstruction `IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act`.
- `PaperLib.GroupTheory.Order.TSolvable.AlternatingAut`: $\mathrm{Aut}(A_n) \cong S_n$ and
  $\pi(A_n) = \pi(S_n) = \pi(\mathrm{Aut}(A_n))$ for $n \ge 7$.

## Main results

- `PaperLib.GroupTheory.OrderOfElement.primeGraphCompl_not_adj_of_not_satisfiesFrobeniusCriterion`:
  if $G$ is a finite strictly $T$-solvable group ($T$ finite nonabelian simple with
  $\pi(T) = \pi(\mathrm{Aut}(T))$), $r \in \pi(T)$ is a prime whose Sylow $r$-subgroups in $T$
  fail the Frobenius criterion, and $p \in \pi(G) \setminus \pi(T)$, then $r$ and $p$ are
  non-adjacent in $\overline{\Gamma}(G)$ (i.e. $r p \in \omega(G)$).

## References

- J. S. Williams, *Prime graph components of finite groups*, J. Algebra 69 (1981), no. 2,
  487–513, doi:10.1016/0021-8693(81)90218-0.
- M. S. Lucido, *The diameter of the prime graph of a finite group*, J. Group Theory 2 (1999),
  no. 2, 157–172, doi:10.1515/jgth.1999.011.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing, vol. 301, 2007, ISBN 978-0-8218-4342-0.
- O. Manz and T. R. Wolf, *Representations of Solvable Groups*, Cambridge University Press, 1993,
  doi:10.1017/cbo9780511525971.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

section FrobeniusObstruction

universe u

/-- If commuting elements $x, y$ of a finite group have orders divisible by distinct primes
$r, p$, then $r p \in \omega(G)$. -/
private lemma mul_mem_orderSpectrum_of_commute_of_dvd_orderOf {G : Type*} [Group G] [Finite G]
    {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p)
    {x y : G} (hcomm : Commute x y) (hrx : r ∣ orderOf x) (hpy : p ∣ orderOf y) :
    r * p ∈ Monoid.orderSpectrum G := by
  have hxfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hyfin : IsOfFinOrder y := isOfFinOrder_of_finite y
  let x' : G := x ^ (orderOf x / r)
  let y' : G := y ^ (orderOf y / p)
  have hx' : orderOf x' = r := by
    rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hr.ne_zero, Nat.le_of_dvd hxfin.orderOf_pos hrx⟩)]
    rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd hrx), Nat.div_div_self hrx hxfin.orderOf_pos.ne']
  have hy' : orderOf y' = p := by
    rw [orderOf_pow' y (Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hyfin.orderOf_pos hpy⟩)]
    rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpy), Nat.div_div_self hpy hyfin.orderOf_pos.ne']
  have hcomm' : Commute x' y' := (hcomm.pow_left _).pow_right _
  have hcop : Nat.Coprime (orderOf x') (orderOf y') := by
    rw [hx', hy']; exact (Nat.coprime_primes hr hp).mpr hrp
  have hord : orderOf (x' * y') = r * p := by
    rw [hcomm'.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx', hy']
  exact ⟨x' * y', isOfFinOrder_of_finite _, hord⟩

/-- Helper for lifting an element of order `a * b` through a normal `a`-subgroup when `a, b` are
distinct primes: `K` maps surjectively onto a cyclic group of order `a * b` with `a`-group kernel.
-/
private lemma mul_mem_orderSpectrum_of_cyclic_quotient_prime_eq {K C : Type*} [Group K] [Finite K]
    [Group C] {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (πK : K →* C) (hsurj : Function.Surjective πK)
    (hker : IsPGroup a πK.ker) {y : C} (hy_cyc : ∀ z : C, z ∈ Subgroup.zpowers y)
    (hy_ord : orderOf y = a * b) :
    a * b ∈ Monoid.orderSpectrum K := by
  have hb_fact : Fact b.Prime := ⟨hb⟩
  have ha_fact : Fact a.Prime := ⟨ha⟩
  have hC_card : Nat.card C = a * b := by
    have htop : Subgroup.zpowers y = ⊤ := eq_top_iff.mpr fun z _ ↦ hy_cyc z
    rw [← Subgroup.card_top, ← htop, Nat.card_zpowers, hy_ord]
  have hK_card : Nat.card K = Nat.card πK.ker * (a * b) := by
    have hmul := Subgroup.card_mul_index πK.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πK hsurj).toEquiv, hC_card] at hmul
    exact hmul.symm
  have hbK : b ∣ Nat.card K := by
    rw [hK_card]; exact dvd_mul_of_dvd_right (dvd_mul_left b a) _
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' b hbK
  obtain ⟨c, hc_map⟩ := hsurj (y ^ b)
  let coset : Set K := {u : K | πK u = πK c}
  let Psub : Subgroup K := Subgroup.zpowers x
  have hPsub : IsPGroup b Psub := by
    rw [IsPGroup.iff_card]
    exact ⟨1, by rw [Nat.card_zpowers, hx_ord, pow_one]⟩
  have hC_conj : ∀ (g : Psub) (u : K), u ∈ coset → g.1 * u * g.1⁻¹ ∈ coset := fun g u hu ↦ by
    change πK (g.1 * u * g.1⁻¹) = πK c
    rw [map_mul, map_mul, map_inv]
    have hcomm : Commute (πK g.1) (πK u) := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hy_cyc (πK g.1))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hy_cyc (πK u))
      rw [Commute, SemiconjBy, ← hm, ← hk, ← zpow_add, ← zpow_add, add_comm]
    rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one, hu]
  let act : MulAction Psub coset :=
    { smul := fun g u ↦ ⟨g.1 * u.1 * g.1⁻¹, hC_conj g u.1 u.2⟩
      one_smul := fun u ↦ Subtype.ext (by
        change (1 : K) * u.1 * (1 : K)⁻¹ = u.1
        simp)
      mul_smul := fun g₁ g₂ u ↦ Subtype.ext (by
        change (g₁.1 * g₂.1) * u.1 * (g₁.1 * g₂.1)⁻¹ = g₁.1 * (g₂.1 * u.1 * g₂.1⁻¹) * g₁.1⁻¹
        simp [mul_assoc]) }
  have hC_equiv : coset ≃ πK.ker :=
    { toFun := fun u ↦ ⟨c⁻¹ * u.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, u.2, inv_mul_cancel]⟩
      invFun := fun n ↦ ⟨c * n.1, by
        change πK (c * n.1) = πK c
        rw [map_mul, MonoidHom.mem_ker.mp n.2, mul_one]⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun n ↦ Subtype.ext (by simp) }
  have hfinC : Finite coset := Finite.of_equiv πK.ker hC_equiv.symm
  have hmod := hPsub.card_modEq_card_fixedPoints coset
  have hfix_ne : Nat.card (MulAction.fixedPoints Psub coset) ≠ 0 := by
    intro h0
    rw [h0] at hmod
    have hbdvd : b ∣ Nat.card coset := Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.card_congr hC_equiv] at hbdvd
    obtain ⟨k, hk⟩ := hker.exists_card_eq
    rw [hk] at hbdvd
    exact hab ((Nat.prime_dvd_prime_iff_eq hb ha).mp (hb.dvd_of_dvd_pow hbdvd)).symm
  obtain ⟨⟨u, huC⟩, hufix⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne)).1
  have hcomm_ux : Commute u x := by
    have hx_mem : x ∈ Psub := Subgroup.mem_zpowers x
    have hsmul : (⟨x, hx_mem⟩ : Psub) • (⟨u, huC⟩ : coset) = ⟨u, huC⟩ := hufix ⟨x, hx_mem⟩
    have hconj : x * u * x⁻¹ = u := congrArg (fun z : coset ↦ z.1) hsmul
    exact Commute.symm (eq_mul_inv_iff_mul_eq.mp hconj.symm).symm
  have ha_dvd_u : a ∣ orderOf u := by
    have hord_map : orderOf (πK u) = a := by
      rw [huC, hc_map, orderOf_pow' y hb.ne_zero, hy_ord, Nat.gcd_eq_right (dvd_mul_left b a),
        Nat.mul_div_cancel _ hb.pos]
    exact hord_map ▸ orderOf_map_dvd πK u
  exact mul_mem_orderSpectrum_of_commute_of_dvd_orderOf ha hb hab hcomm_ux ha_dvd_u
    (hx_ord ▸ dvd_rfl)

/-- In a finite group $G$, if $N \trianglelefteq G$ is a $q$-group ($q$ prime) and $G / N$ has an
element of order $r p$ with $r, p$ distinct primes, then $r p \in \omega(G)$. -/
private lemma mul_mem_orderSpectrum_of_quotient_of_isPGroup {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {q r p : ℕ} [hq : Fact q.Prime] (hr : r.Prime) (hp : p.Prime)
    (hrp : r ≠ p) (hN : IsPGroup q N) (hrpQ : r * p ∈ Monoid.orderSpectrum (G ⧸ N)) :
    r * p ∈ Monoid.orderSpectrum G := by
  obtain ⟨y, _, hy_ord⟩ := hrpQ
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let K : Subgroup G := (Subgroup.zpowers y).comap π
  let NK : Subgroup K := N.subgroupOf K
  have hNleK : N ≤ K := fun n hn ↦ by
    change π n ∈ Subgroup.zpowers y
    have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [h1]; exact one_mem _
  have hNK_norm : NK.Normal := Subgroup.normal_subgroupOf
  let πK : K →* Subgroup.zpowers y :=
    (π.comp K.subtype).codRestrict (Subgroup.zpowers y) (fun k ↦ k.2)
  have hπK_surj : Function.Surjective πK := fun ⟨z, hz⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨⟨g, hz⟩, rfl⟩
  have hπK_ker : πK.ker = NK := by
    ext ⟨k, hk⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff k
  have hker_p : IsPGroup q πK.ker := by
    rw [hπK_ker]
    exact hN.of_injective (Subgroup.subgroupOfEquivOfLe hNleK).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hNleK).injective
  let ysub : Subgroup.zpowers y := ⟨y, Subgroup.mem_zpowers y⟩
  have hy_cyc : ∀ z : Subgroup.zpowers y, z ∈ Subgroup.zpowers ysub := fun ⟨z, hz⟩ ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext rfl⟩
  have hysub_ord : orderOf ysub = r * p := by rw [Subgroup.orderOf_mk, hy_ord]
  by_cases hqr : q = r
  · subst hqr
    exact Monoid.orderSpectrum_subset_of_injective K.subtype K.subtype_injective
      (mul_mem_orderSpectrum_of_cyclic_quotient_prime_eq hr hp hrp πK hπK_surj hker_p hy_cyc
        hysub_ord)
  · by_cases hqp : q = p
    · subst hqp
      rw [mul_comm]
      exact Monoid.orderSpectrum_subset_of_injective K.subtype K.subtype_injective
        (mul_mem_orderSpectrum_of_cyclic_quotient_prime_eq hp hr hrp.symm πK hπK_surj hker_p
          hy_cyc (by rw [hysub_ord, mul_comm]))
    · -- Case $q \neq r$ and $q \neq p$: Schur–Zassenhaus splits $N \trianglelefteq K$.
      let eQ : K ⧸ NK ≃* Subgroup.zpowers y :=
        (QuotientGroup.quotientMulEquivOfEq hπK_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πK hπK_surj)
      have hNK_card : Nat.card NK = Nat.card N :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNleK).toEquiv
      have hNK_idx : NK.index = r * p := by
        rw [Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv, Nat.card_zpowers, hy_ord]
      have hcop : Nat.Coprime (Nat.card NK) NK.index := by
        rw [hNK_card, hNK_idx]
        obtain ⟨k, hk⟩ := hN.exists_card_eq
        rw [hk]
        exact (((Nat.coprime_primes hq.out hr).mpr hqr).mul_right
          ((Nat.coprime_primes hq.out hp).mpr hqp)).pow_left k
      obtain ⟨H, hHcomp⟩ := Subgroup.exists_left_complement'_of_coprime hcop
      let eH : H ≃* Subgroup.zpowers y := hHcomp.QuotientMulEquiv.symm.trans eQ
      have hmemH : r * p ∈ Monoid.orderSpectrum H := by
        rw [eH.orderSpectrum_eq]
        exact ⟨ysub, isOfFinOrder_of_finite _, hysub_ord⟩
      exact Monoid.orderSpectrum_subset_of_injective (K.subtype.comp H.subtype)
        (K.subtype_injective.comp H.subtype_injective) hmemH

/-- A finite abelian minimal normal subgroup of a finite group is a $q$-group for some prime $q$. -/
private lemma exists_prime_isPGroup_of_isMinimalNormal_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hcomm : IsMulCommutative N) :
    ∃ q : ℕ, q.Prime ∧ IsPGroup q N := by
  have h1lt : 1 < Nat.card N := by
    have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
    exact Finite.one_lt_card
  let q := (Nat.card N).minFac
  have hq : q.Prime := Nat.minFac_prime h1lt.ne'
  have hq_fact : Fact q.Prime := ⟨hq⟩
  have hq_dvd : q ∣ Nat.card N := Nat.minFac_dvd (Nat.card N)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q N))
  have hP_ne : P.1 ≠ ⊥ := P.ne_bot_of_dvd_card hq_dvd
  have hP_norm : P.1.Normal := inferInstance
  have hP_uniq : Unique (Sylow q N) := Sylow.unique_of_normal P hP_norm
  have hP_char : P.1.Characteristic := by
    refine Subgroup.characteristic_iff_map_le.mpr fun e ↦ ?_
    let P' : Sylow q N :=
      { toSubgroup := P.1.map e.toMonoidHom
        maximal_isPGroup := by
          refine ⟨P.isPGroup.map e.toMonoidHom, fun Q hQ hle ↦ ?_⟩
          have hQ' : IsPGroup q (Q.comap e.toMonoidHom) :=
            hQ.of_injective ((e.toMonoidHom.comp (Q.comap e.toMonoidHom).subtype).codRestrict Q
              fun x ↦ x.2) fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
          have h1 := P.maximal_isPGroup.2 hQ' (fun x hx ↦ hle ⟨x, hx, rfl⟩)
          intro y hy
          have hy' : e.symm y ∈ Q.comap e.toMonoidHom := by
            change e (e.symm y) ∈ Q
            simpa using hy
          exact ⟨e.symm y, h1 hy', e.apply_symm_apply y⟩ }
    have heq : P' = P := Subsingleton.elim P' P
    exact (congrArg (fun S : Sylow q N ↦ (S : Subgroup N)) heq).le
  have hN_norm : N.Normal := hN.normal
  have hmap_norm : (P.1.map N.subtype).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨MulAut.conjNormal (H := N) g a, ?_, rfl⟩
    have hle := (Subgroup.characteristic_iff_map_le.mp hP_char) (MulAut.conjNormal (H := N) g)
    exact hle ⟨a, ha, rfl⟩
  have hmap_ne : P.1.map N.subtype ≠ ⊥ := fun hbot ↦ hP_ne <| eq_bot_iff.mpr fun x hx ↦ by
    have hx1 : (x : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨x, hx, rfl⟩)
    exact Subgroup.mem_bot.mpr (Subtype.ext hx1)
  have hmap_eq : P.1.map N.subtype = N :=
    (hN.eq_bot_or_eq_self hmap_norm (Subgroup.map_subtype_le P.1)).resolve_left hmap_ne
  have hP_top : P.1 = ⊤ := top_unique fun x _ ↦ by
    have hx : (x : G) ∈ P.1.map N.subtype := hmap_eq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy
  refine ⟨q, hq, ?_⟩
  exact P.isPGroup.of_surjective P.1.subtype (fun x ↦
    ⟨⟨x, hP_top.symm ▸ Subgroup.mem_top _⟩, rfl⟩)

/-- For a surjective homomorphism $f : K \to_* T$ of finite groups and a Sylow $r$-subgroup $R$ of
$K$, the image `R.1.map f` is a Sylow $r$-subgroup of $T$. -/
private lemma exists_sylow_eq_map_of_surjective {K T : Type*} [Group K] [Finite K]
    [Group T] [Finite T] {r : ℕ} [hr : Fact r.Prime] (f : K →* T) (hf : Function.Surjective f)
    (R : Sylow r K) :
    ∃ R_T : Sylow r T, (R_T : Subgroup T) = R.1.map f := by
  have himg_p : IsPGroup r (R.1.map f) := R.isPGroup.map f
  obtain ⟨R_T, hle⟩ := himg_p.exists_le_sylow
  refine ⟨R_T, ?_⟩
  have hidx_dvd : (R.1.map f).index ∣ R.1.index := by
    have h1 : R.1 ≤ (R.1.map f).comap f := Subgroup.le_comap_map f R.1
    have h2 : ((R.1.map f).comap f).index ∣ R.1.index := Subgroup.index_dvd_of_le h1
    rwa [Subgroup.index_comap_of_surjective _ hf] at h2
  have hnotdvd_K : ¬ r ∣ R.1.index := by
    intro hdvd
    have hcard : Nat.card R.1 = r ^ (Nat.card K).factorization r := R.card_eq_multiplicity
    have hmul : Nat.card R.1 * R.1.index = Nat.card K := Subgroup.card_mul_index R.1
    have hpow : r ^ ((Nat.card K).factorization r + 1) ∣ Nat.card K := by
      have h1 : r ^ (Nat.card K).factorization r * r ∣
          r ^ (Nat.card K).factorization r * R.1.index :=
        mul_dvd_mul_left _ hdvd
      rw [← pow_succ, ← hcard, hmul] at h1
      exact h1
    have hle_fac := (hr.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hpow
    omega
  have hnotdvd_T : ¬ r ∣ (R.1.map f).index := fun hdvd ↦ hnotdvd_K (hdvd.trans hidx_dvd)
  have hcard_eq : Nat.card (R.1.map f) = Nat.card R_T.1 := by
    have hle_card : Nat.card (R.1.map f) ≤ Nat.card R_T.1 :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
    have hmul_map := Subgroup.card_mul_index (R.1.map f)
    have hdvd_card : Nat.card R_T.1 ∣ Nat.card (R.1.map f) * (R.1.map f).index := by
      rw [hmul_map]; exact Subgroup.card_subgroup_dvd_card R_T.1
    have hcop : Nat.Coprime (Nat.card R_T.1) (R.1.map f).index := by
      obtain ⟨m, hm⟩ := R_T.isPGroup.exists_card_eq
      rw [hm]
      exact (hr.out.coprime_iff_not_dvd.mpr hnotdvd_T).pow_left m
    have hge_card : Nat.card R_T.1 ≤ Nat.card (R.1.map f) :=
      Nat.le_of_dvd Nat.card_pos (hcop.dvd_of_dvd_mul_right hdvd_card)
    omega
  exact (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm

/-- Power-periodicity lemma: if `a ^ p = 1` and `m₁ ≡ m₂ [MOD p]`, then `a ^ m₁ = a ^ m₂`. -/
private lemma pow_eq_of_modEq {M : Type*} [Monoid M] {a : M} {p m₁ m₂ : ℕ}
    (ha : a ^ p = 1) (hmod : m₁ ≡ m₂ [MOD p]) : a ^ m₁ = a ^ m₂ := by
  have hred : ∀ m : ℕ, a ^ m = a ^ (m % p) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, ha, one_pow, one_mul]
  rw [hred m₁, hred m₂, hmod]

/-- **Frobenius-criterion prime-graph complement obstruction for strictly $T$-solvable groups**:
Let $T$ be a finite nonabelian simple group with $\pi(T) = \pi(\mathrm{Aut}(T))$ and let $G$ be a
finite strictly $T$-solvable group. If $r \in \pi(T)$ is a prime whose Sylow $r$-subgroups in $T$
do not satisfy `Group.SatisfiesFrobeniusCriterion`, and $p \in \pi(G) \setminus \pi(T)$, then $r$
and $p$ are non-adjacent in $\overline{\Gamma}(G)$ (equivalently, $r p \in \omega(G)$). -/
theorem primeGraphCompl_not_adj_of_not_satisfiesFrobeniusCriterion
    {T : Type*} {G : Type u} [Group T] [Finite T] [hT : Group.IsNonabelianSimple T]
    [Group G] [Finite G]
    (hG : Group.IsStrictlyTSolvable T G)
    (hAut : Monoid.primeSpectrum T = Monoid.primeSpectrum (MulAut T))
    {r : ℕ} (hrT : r ∈ Monoid.primeSpectrum T)
    (hFrob : ∀ R : Sylow r T, ¬ Group.SatisfiesFrobeniusCriterion R)
    {p : ℕ} (hpG : p ∈ Monoid.primeSpectrum G) (hpT : p ∉ Monoid.primeSpectrum T) :
    ¬ (Monoid.primeGraphCompl G).Adj ⟨r, hG.primeSpectrum_subset hrT⟩ ⟨p, hpG⟩ := by
  have hr : r.Prime := hrT.2
  have hp : p.Prime := hpG.2
  have hrp : r ≠ p := fun h ↦ hpT (h ▸ hrT)
  have hr_fact : Fact r.Prime := ⟨hr⟩
  have hp_fact : Fact p.Prime := ⟨hp⟩
  suffices hord : r * p ∈ Monoid.orderSpectrum G by
    rw [Monoid.primeGraphCompl_adj_iff]
    exact fun h ↦ h.2 hord
  -- Strong induction on `n = Nat.card G` within universe `u`.
  have hmain : ∀ (n : ℕ) (H : Type u) [Group H] [Finite H], Nat.card H = n →
      Group.IsStrictlyTSolvable T H → p ∈ Monoid.primeSpectrum H →
      r * p ∈ Monoid.orderSpectrum H := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H _ _ hHcard hH hpH
      by_cases hsol : Subgroup.solvableRadical H = ⊥
      · -- Semisimple socle case: `Subgroup.solvableRadical H = ⊥`.
        have hHne : (⊤ : Subgroup H) ≠ ⊥ := by
          intro hbot
          have h1 : Nat.card H = 1 := by
            rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
          have hdvd := (Group.mem_primeSpectrum_iff_dvd_natCard.mp hpH).2
          rw [h1] at hdvd
          exact hp.not_dvd_one hdvd
        obtain ⟨N, hN, _⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hHne
        have hN_norm : N.Normal := hN.normal
        obtain ⟨k, S, hk, hSna, ⟨eNS⟩⟩ :=
          hN.exists_fin_pow_simple_of_solvableRadical_eq_bot hsol
        -- Show $S \simeq^* T$ since $N \trianglelefteq H$ is $T$-solvable and $S$ is a nonabelian
        -- simple composition factor of $N$.
        have hN_TS : Group.IsTSolvable T N :=
          ((Group.isTSolvable_iff_normal_and_quotient N).mp hH.1).1
        have hST : Nonempty (↥S ≃* T) := by
          have hpi_TS : Group.IsTSolvable T (Fin k → ↥S) := hN_TS.of_mulEquiv eNS
          let i₀ : Fin k := ⟨0, hk⟩
          let eval0 : (Fin k → ↥S) →* ↥S := Pi.evalMonoidHom (fun _ : Fin k ↦ ↥S) i₀
          have heval0_surj : Function.Surjective eval0 := fun s ↦
            ⟨MonoidHom.mulSingle (fun _ : Fin k ↦ ↥S) i₀ s, by simp [eval0]⟩
          let eQ : (Fin k → ↥S) ⧸ eval0.ker ≃* ↥S :=
            QuotientGroup.quotientKerEquivOfSurjective eval0 heval0_surj
          have hS_TS : Group.IsTSolvable T ↥S :=
            ((Group.isTSolvable_iff_normal_and_quotient eval0.ker).mp hpi_TS).2.of_mulEquiv eQ
          obtain ⟨sS, hsS, hstepS⟩ :=
            (Group.isTSolvable_iff_exists_compositionSeries (T := T) (G := ↥S)).mp hS_TS
          have hS_nonab : ¬ IsMulCommutative ↥S := hSna.not_isMulCommutative
          have hex_i : ∃ i : Fin sS.length, Nonempty (sS.StepFactor i ≃* ↥S) := by
            have h1 : 1 ≤ sS.length := by
              by_contra h0
              have hlen : sS.length = 0 := by omega
              have hbot_eq_top : (⊥ : Subgroup ↥S) = ⊤ := by
                rw [← hsS.head_eq_bot, ← hsS.last_eq_top]
                exact congrArg sS (Fin.ext (by simp [hlen]))
              have : Nontrivial ↥S := hSna.toIsSimpleGroup.toNontrivial
              exact bot_ne_top hbot_eq_top
            let iLast : Fin sS.length := ⟨sS.length - 1, by omega⟩
            have htop : sS iLast.succ = ⊤ := by
              have hlast : iLast.succ = Fin.last sS.length := Fin.ext (by simp [iLast]; omega)
              rw [hlast]; exact hsS.last_eq_top
            have hnorm_prev : (sS iLast.castSucc).Normal := by
              have hsub : ((sS iLast.castSucc).subgroupOf (sS iLast.succ)).Normal :=
                sS.instNormalSubgroupOfStep iLast
              refine ⟨fun x hx g ↦ ?_⟩
              have hg : g ∈ sS iLast.succ := htop.symm ▸ Subgroup.mem_top g
              exact hsub.conj_mem ⟨x, htop.symm ▸ Subgroup.mem_top x⟩ hx ⟨g, hg⟩
            have hbot : sS iLast.castSucc = ⊥ := by
              rcases hSna.toIsSimpleGroup.eq_bot_or_eq_top_of_normal (sS iLast.castSucc) with
                hb | ht
              · exact hb
              · exfalso
                have hnt := (sS.step iLast).2.toNontrivial
                have heq : (sS iLast.castSucc).subgroupOf (sS iLast.succ) = ⊤ := by
                  rw [ht, htop]; ext x; simp
                exact (QuotientGroup.nontrivial_iff.mp hnt) heq
            refine ⟨iLast, ⟨?_⟩⟩
            have hker : (sS iLast.castSucc).subgroupOf (sS iLast.succ) = ⊥ := by
              rw [hbot]; ext x; simp
            exact (QuotientGroup.quotientMulEquivOfEq hker).trans
              ((QuotientGroup.quotientBot (G := ↥(sS iLast.succ))).trans
                ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv))
          obtain ⟨i, ⟨ei⟩⟩ := hex_i
          rcases hstepS i with hcomm | hT
          · exfalso
            exact hS_nonab (.of_comm fun a b ↦ ei.symm.injective (by
              rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _))
          · obtain ⟨eT⟩ := hT
            exact ⟨ei.symm.trans eT⟩
        obtain ⟨eST⟩ := hST
        let eNT : ↥N ≃* (Fin k → T) := eNS.trans (MulEquiv.piCongrRight fun _ ↦ eST)
        -- Pick an element $g \in H$ of order $p$.
        obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card' p
          (Group.mem_primeSpectrum_iff_dvd_natCard.mp hpH).2
        let α : MulAut (Fin k → T) := Subgroup.conjFinPiHom eNT g
        have hα_pow : α ^ p = 1 := by
          rw [← map_pow (Subgroup.conjFinPiHom eNT) g p, ← hg_ord, pow_orderOf_eq_one, map_one]
        let σ : Equiv.Perm (Fin k) := MulAut.coordPermHom α
        have hσ_pow : σ ^ p = 1 := by
          rw [← map_pow MulAut.coordPermHom α p, hα_pow, map_one]
        by_cases hfix : ∃ i : Fin k, σ i = i
        · -- Subcase 2a: $\sigma$ fixes some coordinate $i$. Then `coordAut α i` has order
          -- dividing $p$, hence equals $1$ since $p \notin \pi(\mathrm{Aut}(T))$.
          obtain ⟨i, hi⟩ := hfix
          have hpow_coord : ∀ m : ℕ, MulAut.coordAut (α ^ m) i = (MulAut.coordAut α i) ^ m ∧
              MulAut.coordPermHom (α ^ m) i = i := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              have hperm : MulAut.coordPermHom (α ^ (m + 1)) i = i := by
                rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ihm.2]
                exact hi
              refine ⟨?_, hperm⟩
              rw [pow_succ', MulAut.coordAut_mul, ihm.2, ihm.1, pow_succ']
          have hca_pow : (MulAut.coordAut α i) ^ p = 1 := by
            have h1 := (hpow_coord p).1
            rw [hα_pow, MulAut.coordAut_one] at h1
            exact h1.symm
          have hca_one : MulAut.coordAut α i = 1 := by
            have hdvd : orderOf (MulAut.coordAut α i) ∣ p := orderOf_dvd_of_pow_eq_one hca_pow
            rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
            · exact orderOf_eq_one_iff.mp h1
            · exfalso
              apply hpT
              rw [hAut]
              exact ⟨⟨MulAut.coordAut α i, isOfFinOrder_of_finite _, hp_eq⟩, hp⟩
          obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card' r
            (Group.mem_primeSpectrum_iff_dvd_natCard.mp hrT).2
          let w : Fin k → T := MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t
          have hαw : α w = w := by
            rw [MulAut.apply_mulSingle_eq_mulSingle_coordAut, show MulAut.coordPermHom α i = i
              from hi, hca_one]
            rfl
          let u : H := (eNT.symm w : H)
          have hcomm : Commute u g := by
            have h1 : Subgroup.conjFinPiHom eNT g (eNT (eNT.symm w)) =
                eNT ⟨g * u * g⁻¹, hN.normal.conj_mem u (eNT.symm w).2 g⟩ :=
              Subgroup.conjFinPiHom_apply eNT g (eNT.symm w)
            rw [MulEquiv.apply_symm_apply] at h1
            have h2 : eNT ⟨g * u * g⁻¹, hN.normal.conj_mem u (eNT.symm w).2 g⟩ =
                eNT (eNT.symm w) := by
              rw [MulEquiv.apply_symm_apply, ← h1]; exact hαw
            have hconj : g * u * g⁻¹ = u := congrArg Subtype.val (eNT.injective h2)
            exact Commute.symm (eq_mul_inv_iff_mul_eq.mp hconj.symm).symm
          have hu_ord : orderOf u = r := by
            have h1 : orderOf u = orderOf (eNT.symm w) := Subgroup.orderOf_coe (eNT.symm w)
            rw [h1, eNT.symm.orderOf_eq w]
            have h2 : orderOf w = orderOf t := by
              apply dvd_antisymm
              · refine orderOf_dvd_of_pow_eq_one (funext fun j ↦ ?_)
                rw [Pi.pow_apply, Pi.one_apply]
                by_cases hji : j = i
                · subst hji; simp [w, pow_orderOf_eq_one]
                · simp [w, hji]
              · refine orderOf_dvd_of_pow_eq_one ?_
                have h := congrFun (pow_orderOf_eq_one w) i
                simpa [w] using h
            rw [h2, ht_ord]
          exact mul_mem_orderSpectrum_of_commute_of_dvd_orderOf hr hp hrp hcomm
            (hu_ord ▸ dvd_rfl) (hg_ord ▸ dvd_rfl)
        · -- Subcase 2b: $\sigma$ has no fixed points on `Fin k`. Form an $\alpha$-invariant
          -- orbit element supported on the $\langle \sigma \rangle$-orbit of $i_0$.
          push Not at hfix
          let i₀ : Fin k := ⟨0, hk⟩
          obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card' r
            (Group.mem_primeSpectrum_iff_dvd_natCard.mp hrT).2
          have hσ_inj : ∀ j₁ j₂ : Fin p, (σ ^ (j₁ : ℕ)) i₀ = (σ ^ (j₂ : ℕ)) i₀ → j₁ = j₂ := by
            intro j₁ j₂ heq
            by_contra hne
            have hdiff : ∃ d : ℕ, 0 < d ∧ d < p ∧ (σ ^ d) i₀ = i₀ := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · refine ⟨j₂.1 - j₁.1, by omega, by omega, ?_⟩
                have h1 : (σ ^ (j₂.1 - j₁.1)) ((σ ^ j₁.1) i₀) = (σ ^ j₂.1) i₀ := by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
                rw [← heq] at h1
                exact (σ ^ j₁.1).injective (by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
                    h1])
              · refine ⟨j₁.1 - j₂.1, by omega, by omega, ?_⟩
                have h1 : (σ ^ (j₁.1 - j₂.1)) ((σ ^ j₂.1) i₀) = (σ ^ j₁.1) i₀ := by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hgt.le]
                rw [heq] at h1
                exact (σ ^ j₂.1).injective (by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
                    h1])
            obtain ⟨d, hd0, hdp, hσd⟩ := hdiff
            have hbez : ∃ a b : ℕ, a * d = p * b + 1 := by
              have hd_ne : (d : ZMod p) ≠ 0 := by
                intro h0
                have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
                have := Nat.le_of_dvd hd0 hdvd; omega
              let a := ((d : ZMod p)⁻¹).val
              have hmod : (a * d) % p = 1 % p := by
                have h1 : ((a * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
                  push_cast
                  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hd_ne]
                exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
              rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
              have hdiv := Nat.div_add_mod (a * d) p
              rw [hmod] at hdiv
              exact ⟨a, (a * d) / p, hdiv.symm⟩
            obtain ⟨a, b, hab⟩ := hbez
            have hpow_fix : ∀ m : ℕ, (σ ^ (m * d)) i₀ = i₀ := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hσd, ihm]
            have h1 := hpow_fix a
            rw [hab, pow_add, pow_mul, hσ_pow, one_pow, one_mul, pow_one] at h1
            exact hfix i₀ h1
          let w : Fin k → T := fun j ↦
            if h : ∃ m : Fin p, (σ ^ (m : ℕ)) i₀ = j then
              MulAut.coordAut (α ^ (h.choose : ℕ)) i₀ t
            else 1
          have hw_at : ∀ m : Fin p,
              w ((σ ^ (m : ℕ)) i₀) = MulAut.coordAut (α ^ (m : ℕ)) i₀ t := fun m ↦ by
            have hex : ∃ m' : Fin p, (σ ^ (m' : ℕ)) i₀ = (σ ^ (m : ℕ)) i₀ := ⟨m, rfl⟩
            have hch : hex.choose = m := hσ_inj hex.choose m hex.choose_spec
            dsimp only [w]
            rw [dite_eq_left hex, hch]
          have hαw : α w = w := funext fun j ↦ by
            rw [MulAut.apply_eq_coordAut]
            change MulAut.coordAut α (σ⁻¹ j) (w (σ⁻¹ j)) = w j
            by_cases hex : ∃ m : Fin p, (σ ^ (m : ℕ)) i₀ = j
            · obtain ⟨m, rfl⟩ := hex
              let m' : Fin p := ⟨(m.1 + p - 1) % p, Nat.mod_lt _ hp.pos⟩
              have hmod : m'.1 + 1 ≡ m.1 [MOD p] := by
                change ((m.1 + p - 1) % p + 1) % p = m.1 % p
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have h1 : m.1 + p - 1 + 1 = m.1 + p := by omega
                rw [h1, Nat.add_mod_right]
              have hσ_eq : σ ^ (m'.1 + 1) = σ ^ m.1 := pow_eq_of_modEq hσ_pow hmod
              have hα_eq : α ^ (m'.1 + 1) = α ^ m.1 := pow_eq_of_modEq hα_pow hmod
              have hσ_m' : (σ ^ (m' : ℕ)) i₀ = σ⁻¹ ((σ ^ (m : ℕ)) i₀) := by
                apply σ.injective
                rw [← Equiv.Perm.mul_apply, ← pow_succ', hσ_eq, ← Equiv.Perm.mul_apply,
                  mul_inv_cancel, Equiv.Perm.one_apply]
              rw [← hσ_m', hw_at m', hw_at m]
              have hcomp : MulAut.coordAut α ((σ ^ (m' : ℕ)) i₀) *
                  MulAut.coordAut (α ^ (m' : ℕ)) i₀ = MulAut.coordAut (α ^ (m'.1 + 1)) i₀ := by
                rw [pow_succ', MulAut.coordAut_mul, map_pow]
              have h2 := MulEquiv.congr_fun hcomp t
              simp only [MulAut.mul_apply] at h2
              rw [h2, hα_eq]
            · have hex' : ¬ ∃ m : Fin p, (σ ^ (m : ℕ)) i₀ = σ⁻¹ j := by
                rintro ⟨m, hm⟩
                apply hex
                refine ⟨⟨(m.1 + 1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
                have hpow_eq : σ ^ ((m.1 + 1) % p) = σ ^ (m.1 + 1) :=
                  pow_eq_of_modEq hσ_pow (Nat.mod_modEq _ _)
                rw [hpow_eq, pow_succ', Equiv.Perm.mul_apply, hm, ← Equiv.Perm.mul_apply,
                  mul_inv_cancel, Equiv.Perm.one_apply]
              dsimp only [w]
              rw [dite_eq_right hex', dite_eq_right hex, map_one]
          let u : H := (eNT.symm w : H)
          have hcomm : Commute u g := by
            have h1 : Subgroup.conjFinPiHom eNT g (eNT (eNT.symm w)) =
                eNT ⟨g * u * g⁻¹, hN.normal.conj_mem u (eNT.symm w).2 g⟩ :=
              Subgroup.conjFinPiHom_apply eNT g (eNT.symm w)
            rw [MulEquiv.apply_symm_apply] at h1
            have h2 : eNT ⟨g * u * g⁻¹, hN.normal.conj_mem u (eNT.symm w).2 g⟩ =
                eNT (eNT.symm w) := by
              rw [MulEquiv.apply_symm_apply, ← h1]; exact hαw
            have hconj : g * u * g⁻¹ = u := congrArg Subtype.val (eNT.injective h2)
            exact Commute.symm (eq_mul_inv_iff_mul_eq.mp hconj.symm).symm
          have hu_ord : orderOf u = r := by
            have h1 : orderOf u = orderOf (eNT.symm w) := Subgroup.orderOf_coe (eNT.symm w)
            rw [h1, eNT.symm.orderOf_eq w]
            apply dvd_antisymm
            · refine orderOf_dvd_of_pow_eq_one (funext fun j ↦ ?_)
              rw [Pi.pow_apply, Pi.one_apply]
              dsimp only [w]
              split_ifs with h
              · rw [← map_pow, ← ht_ord, pow_orderOf_eq_one, map_one]
              · exact one_pow r
            · have h0 := congrFun (pow_orderOf_eq_one w) i₀
              have hw0 : w i₀ = t := by
                have := hw_at ⟨0, hp.pos⟩
                simpa using this
              rw [Pi.pow_apply, Pi.one_apply, hw0] at h0
              exact ht_ord ▸ orderOf_dvd_of_pow_eq_one h0
          exact mul_mem_orderSpectrum_of_commute_of_dvd_orderOf hr hp hrp hcomm
            (hu_ord ▸ dvd_rfl) (hg_ord ▸ dvd_rfl)
      · -- Solvable radical nontrivial: pick a minimal normal subgroup $N \le \mathrm{Sol}(H)$.
        obtain ⟨N, hN, hNle⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hsol
        have hN_norm : N.Normal := hN.normal
        have hN_sol : Group.IsSolvable N := by
          have : Group.IsSolvable (N.subgroupOf (Subgroup.solvableRadical H)) := inferInstance
          exact Group.isSolvable_of_surjective
            (f := (Subgroup.subgroupOfEquivOfLe hNle).toMonoidHom)
            (Subgroup.subgroupOfEquivOfLe hNle).surjective
        have hN_comm : IsMulCommutative N :=
          (hN.isMulCommutative_or_isPerfect_and_center_eq_bot).resolve_right fun ⟨hperf, _⟩ ↦ by
            have hder_top : ∀ k : ℕ, Subgroup.derivedSeries N k = ⊤ := fun k ↦ by
              induction k with
              | zero => rfl
              | succ k ihk =>
                rw [Subgroup.derivedSeries_succ, ihk]
                exact hperf.commutator_eq_top
            obtain ⟨k, hk⟩ := hN_sol.solvable
            have hbot_eq_top : (⊥ : Subgroup N) = ⊤ := hk.symm.trans (hder_top k)
            have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
            exact bot_ne_top hbot_eq_top
        obtain ⟨q, hq, hNp⟩ :=
          exists_prime_isPGroup_of_isMinimalNormal_of_isMulCommutative hN hN_comm
        have hq_fact : Fact q.Prime := ⟨hq⟩
        have hN_not_strict : ¬ Group.IsStrictlyTSolvable T N := by
          intro hst
          have hts : Group.IsTSolvable T N := hst.1
          exact (Group.isStrictlyTSolvable_iff_not_isSolvable_of_isTSolvable hts).mp hst hN_sol
        have hQ_strict : Group.IsStrictlyTSolvable T (H ⧸ N) :=
          ((Group.isStrictlyTSolvable_of_normal_or_quotient N hH.1).mp hH).resolve_left
            hN_not_strict
        by_cases hpQ : p ∈ Monoid.primeSpectrum (H ⧸ N)
        · -- Subcase 1a: $p \in \pi(H / N)$. Apply IH to $H / N$ and lift $r p$ through the
          -- $q$-group $N$.
          have hQ_lt : Nat.card (H ⧸ N) < n := by
            rw [← hHcard, ← Subgroup.index_eq_card]
            have hmul := Subgroup.card_mul_index N
            have h1lt : 1 < Nat.card N := by
              have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
              exact Finite.one_lt_card
            have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero fun h0 ↦ by
              rw [h0, mul_zero] at hmul; exact Nat.card_pos.ne' hmul.symm
            nlinarith
          have hrpQ : r * p ∈ Monoid.orderSpectrum (H ⧸ N) :=
            ih (Nat.card (H ⧸ N)) hQ_lt (H ⧸ N) rfl hQ_strict hpQ
          exact mul_mem_orderSpectrum_of_quotient_of_isPGroup hr hp hrp hNp hrpQ
        · -- Subcase 1b: $p \notin \pi(H / N)$. Then $p \mid |N|$, so $q = p$.
          have hp_dvd_N : p ∣ Nat.card N := by
            have hdvd := (Group.mem_primeSpectrum_iff_dvd_natCard.mp hpH).2
            rw [← Subgroup.card_mul_index N, Subgroup.index_eq_card] at hdvd
            rcases hp.dvd_mul.mp hdvd with h1 | h2
            · exact h1
            · exfalso; exact hpQ (Group.mem_primeSpectrum_iff_dvd_natCard.mpr ⟨hp, h2⟩)
          have hqp : q = p := by
            obtain ⟨k, hk⟩ := hNp.exists_card_eq
            rw [hk] at hp_dvd_N
            exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd_N)).symm
          subst hqp
          -- Extract a section $A \trianglelefteq B \le H / N$ with $T \simeq^* B / A$.
          obtain ⟨B, A, hAnorm, ⟨eT⟩⟩ := hQ_strict.exists_section_mulEquiv
          let π : H →* H ⧸ N := QuotientGroup.mk' N
          let K : Subgroup H := B.comap π
          let f : K →* T :=
            eT.symm.toMonoidHom.comp ((QuotientGroup.mk' A).comp
              ((π.comp K.subtype).codRestrict B (fun x ↦ x.2)))
          have hf_surj : Function.Surjective f := by
            refine eT.symm.surjective.comp ((QuotientGroup.mk'_surjective A).comp ?_)
            intro ⟨b, hb⟩
            obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N b
            exact ⟨⟨h, hb⟩, rfl⟩
          obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r K))
          obtain ⟨R_T, hRT_eq⟩ := exists_sylow_eq_map_of_surjective f hf_surj R
          -- `R` acts on `N` by conjugation.
          let φ : R.1 →* MulAut N :=
            { toFun := fun g ↦ MulAut.conjNormal (H := N) (g.1.1 : H)
              map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by
                change (1 : H) * x.1 * (1 : H)⁻¹ = x.1
                simp)
              map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun x ↦ Subtype.ext (by
                change (g₁.1.1 * g₂.1.1) * x.1 * (g₁.1.1 * g₂.1.1)⁻¹ = _
                simp [mul_assoc]) }
          by_cases hfpf : ∀ g : R.1, g ≠ 1 → ∀ x : N, φ g x = x → x = 1
          · -- Fixed-point-free action: Burnside gives `SatisfiesFrobeniusCriterion R`,
            -- which descends to the quotient `R_T`, contradicting `hFrob`.
            exfalso
            have hN_nt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
            have hR_frob : Group.SatisfiesFrobeniusCriterion R.1 :=
              IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act hrp R.isPGroup hNp φ hfpf
            let gR : R.1 →* R_T.1 := (f.comp R.1.subtype).codRestrict R_T.1 (fun x ↦ by
              rw [hRT_eq]; exact ⟨x.1, x.2, rfl⟩)
            have hgR_surj : Function.Surjective gR := fun ⟨y, hy⟩ ↦ by
              rw [hRT_eq] at hy
              obtain ⟨x, hx, rfl⟩ := hy
              exact ⟨⟨x, hx⟩, rfl⟩
            exact hFrob R_T (hR_frob.of_surjective gR hgR_surj)
          · -- Some nonidentity `g ∈ R` fixes a nonidentity `x ∈ N`: commuting elements of
            -- $r$-power and $q$-power orders yield an element of order $r q$.
            push Not at hfpf
            obtain ⟨g, hg1, x, hfix, hx1⟩ := hfpf
            have hcomm : Commute (g.1.1 : H) (x.1 : H) := by
              have hconj : g.1.1 * x.1 * (g.1.1)⁻¹ = x.1 := congrArg Subtype.val hfix
              exact (eq_mul_inv_iff_mul_eq.mp hconj.symm).symm
            have hr_dvd : r ∣ orderOf (g.1.1 : H) := by
              have hord_g : orderOf (g.1.1 : H) = orderOf g :=
                (Subgroup.orderOf_coe g.1).trans (Subgroup.orderOf_coe g)
              rw [hord_g]
              obtain ⟨m, hm⟩ := R.isPGroup g
              obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hm)
              have hk0 : k ≠ 0 := fun h0 ↦ hg1 (orderOf_eq_one_iff.mp (by simpa [h0] using hk))
              rw [hk]
              exact dvd_pow_self r hk0
            have hq_dvd : q ∣ orderOf (x.1 : H) := by
              rw [Subgroup.orderOf_coe]
              obtain ⟨m, hm⟩ := hNp x
              obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm)
              have hk0 : k ≠ 0 := fun h0 ↦ hx1 (orderOf_eq_one_iff.mp (by simpa [h0] using hk))
              rw [hk]
              exact dvd_pow_self q hk0
            exact mul_mem_orderSpectrum_of_commute_of_dvd_orderOf hr hp hrp hcomm hr_dvd hq_dvd
  exact hmain (Nat.card G) G rfl hG hpG

end FrobeniusObstruction

/-! ### Concrete `[Nontrivial]` Witnesses on $A_7$ and $C_{11} \times A_7$ -/

section AlternatingSevenWitnesses

/-- Concrete `[Nontrivial]` witness: every Sylow $3$-subgroup of $A_7$ fails the Frobenius
criterion (since $A_7$ contains $C_3 \times C_3$, generated by the disjoint $3$-cycles
$(0\,1\,2)$ and $(3\,4\,5)$). -/
private theorem witness_alternatingGroup_fin_seven_not_satisfiesFrobeniusCriterion_sylow_three :
    Nontrivial (alternatingGroup (Fin 7)) ∧
      Monoid.primeSpectrum (alternatingGroup (Fin 7)) =
        Monoid.primeSpectrum (MulAut (alternatingGroup (Fin 7))) ∧
      ∀ R : Sylow 3 (alternatingGroup (Fin 7)), ¬ Group.SatisfiesFrobeniusCriterion R := by
  have h3_fact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨inferInstance,
    alternatingGroup.primeSpectrum_eq_primeSpectrum_mulAut le_rfl, fun R hR ↦ ?_⟩
  let c₁ : Equiv.Perm (Fin 7) := Equiv.swap 0 1 * Equiv.swap 0 2
  let c₂ : Equiv.Perm (Fin 7) := Equiv.swap 3 4 * Equiv.swap 3 5
  have hc₁_mem : c₁ ∈ alternatingGroup (Fin 7) :=
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
      (by decide)).mem_alternatingGroup
  have hc₂_mem : c₂ ∈ alternatingGroup (Fin 7) :=
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
      (by decide)).mem_alternatingGroup
  let a : alternatingGroup (Fin 7) := ⟨c₁, hc₁_mem⟩
  let b : alternatingGroup (Fin 7) := ⟨c₂, hc₂_mem⟩
  have hab : a * b = b * a := Subtype.ext (by change c₁ * c₂ = c₂ * c₁; decide)
  have ha3 : a ^ 3 = 1 := Subtype.ext (by change c₁ ^ 3 = 1; decide)
  have hb3 : b ^ 3 = 1 := Subtype.ext (by change c₂ ^ 3 = 1; decide)
  let φ : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) →* alternatingGroup (Fin 7) :=
    { toFun := fun p ↦ a ^ (Multiplicative.toAdd p.1).val * b ^ (Multiplicative.toAdd p.2).val
      map_one' := by simp
      map_mul' := fun p q ↦ by
        have hmod : ∀ (x : alternatingGroup (Fin 7)), x ^ 3 = 1 → ∀ u v : ZMod 3,
            x ^ (u + v).val = x ^ u.val * x ^ v.val := fun x hx u v ↦ by
          rw [← pow_add]
          have h1 : (u + v).val = (u.val + v.val) % 3 := ZMod.val_add u v
          rw [h1]
          have hdiv := Nat.div_add_mod (u.val + v.val) 3
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hx, one_pow, one_mul]
        have hcomm_pow : ∀ m n : ℕ, b ^ m * a ^ n = a ^ n * b ^ m := fun m n ↦
          (((show Commute b a from hab.symm).pow_left m).pow_right n).eq
        change a ^ (Multiplicative.toAdd p.1 + Multiplicative.toAdd q.1).val *
            b ^ (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2).val = _
        rw [hmod a ha3, hmod b hb3, mul_assoc, ← mul_assoc (a ^ (Multiplicative.toAdd q.1).val),
          ← hcomm_pow (Multiplicative.toAdd p.2).val (Multiplicative.toAdd q.1).val, mul_assoc,
          ← mul_assoc (a ^ (Multiplicative.toAdd p.1).val)] }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hval : (φ p : Equiv.Perm (Fin 7)) = (φ q : Equiv.Perm (Fin 7)) :=
      congrArg Subtype.val hpq
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    have hval' : c₁ ^ (Multiplicative.toAdd p₁).val * c₂ ^ (Multiplicative.toAdd p₂).val =
        c₁ ^ (Multiplicative.toAdd q₁).val * c₂ ^ (Multiplicative.toAdd q₂).val := hval
    have hdec : ∀ u₁ u₂ v₁ v₂ : ZMod 3,
        c₁ ^ u₁.val * c₂ ^ u₂.val = c₁ ^ v₁.val * c₂ ^ v₂.val → u₁ = v₁ ∧ u₂ = v₂ := by decide
    have hp1 := hdec _ _ _ _ hval'
    exact Prod.ext (Multiplicative.toAdd.injective hp1.1) (Multiplicative.toAdd.injective hp1.2)
  have hP3 : IsPGroup 3 φ.range := by
    rw [IsPGroup.iff_card]
    refine ⟨2, ?_⟩
    rw [Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
      ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm]
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  obtain ⟨R', hR'_le⟩ := hP3.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin 7)) R R'
  have hR'_eq : (R' : Subgroup (alternatingGroup (Fin 7))) =
      R.1.map (MulAut.conj g).toMonoidHom := by
    rw [← hg]
    ext x
    change x ∈ ((g • R : Sylow 3 (alternatingGroup (Fin 7))) : Set (alternatingGroup (Fin 7))) ↔ _
    rw [Sylow.coe_smul]
    rfl
  have hR'_frob : Group.SatisfiesFrobeniusCriterion R' :=
    hR.of_mulEquiv ((Subgroup.equivMapOfInjective R.1 (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hR'_eq.symm))
  have hrange_frob : Group.SatisfiesFrobeniusCriterion φ.range :=
    (hR'_frob.subgroup (φ.range.subgroupOf R'.1)).of_mulEquiv (Subgroup.subgroupOfEquivOfLe hR'_le)
  have hE_frob : Group.SatisfiesFrobeniusCriterion
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :=
    hrange_frob.of_mulEquiv
      (MulEquiv.ofBijective φ.rangeRestrict
        ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
  exact Group.witness_satisfiesFrobeniusCriterion_separation.2.2.2 hE_frob

-- Concrete `[Nontrivial]` witness exercising
-- `primeGraphCompl_not_adj_of_not_satisfiesFrobeniusCriterion` on the strictly $A_7$-solvable
-- group $G = C_{11} \times A_7$: $3$ and $11$ are non-adjacent in $\overline{\Gamma}(G)$.
example :
    ∃ (h3 : 3 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 11) × alternatingGroup (Fin 7)))
      (h11 : 11 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 11) × alternatingGroup (Fin 7))),
      ¬ (Monoid.primeGraphCompl (Multiplicative (ZMod 11) × alternatingGroup (Fin 7))).Adj
        ⟨3, h3⟩ ⟨11, h11⟩ := by
  have hsim : IsSimpleGroup (alternatingGroup (Fin 7)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hna : Group.IsNonabelianSimple (alternatingGroup (Fin 7)) :=
    ⟨by
      intro hcomm
      let c₁ : Equiv.Perm (Fin 7) := Equiv.swap 0 1 * Equiv.swap 0 2
      let c₂ : Equiv.Perm (Fin 7) := Equiv.swap 0 1 * Equiv.swap 0 3
      have h123 : c₁ ∈ alternatingGroup (Fin 7) :=
        (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
          (by decide)).mem_alternatingGroup
      have h124 : c₂ ∈ alternatingGroup (Fin 7) :=
        (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
          (by decide)).mem_alternatingGroup
      have hc : c₁ * c₂ = c₂ * c₁ :=
        congrArg Subtype.val (hcomm.is_comm.comm ⟨c₁, h123⟩ ⟨c₂, h124⟩)
      have h0 : (c₁ * c₂) 0 = (c₂ * c₁) 0 := congrArg (fun σ : Equiv.Perm (Fin 7) ↦ σ 0) hc
      revert h0; decide⟩
  have hG : Group.IsStrictlyTSolvable (alternatingGroup (Fin 7))
      (Multiplicative (ZMod 11) × alternatingGroup (Fin 7)) :=
    Group.isStrictlyTSolvable_prod_iff.mpr
      ⟨Group.IsTSolvable.of_isSolvable, (Group.IsStrictlyTSolvable.of_self).1,
        Or.inr Group.IsStrictlyTSolvable.of_self⟩
  have hcardA7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 7))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
    have hfac : Nat.factorial 7 = 5040 := by decide
    change Nat.card (alternatingGroup (Fin 7)) * 2 = Nat.factorial 7 at hmul
    omega
  have h3T : 3 ∈ Monoid.primeSpectrum (alternatingGroup (Fin 7)) :=
    Group.mem_primeSpectrum_iff_dvd_natCard.mpr ⟨Nat.prime_three, by rw [hcardA7]; decide⟩
  have h11T : 11 ∉ Monoid.primeSpectrum (alternatingGroup (Fin 7)) := fun h ↦ by
    have hdvd := (Group.mem_primeSpectrum_iff_dvd_natCard.mp h).2
    rw [hcardA7] at hdvd
    revert hdvd; decide
  have h11G : 11 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 11) × alternatingGroup (Fin 7)) := by
    rw [Group.mem_primeSpectrum_iff_dvd_natCard, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact ⟨by decide, dvd_mul_right 11 _⟩
  exact ⟨hG.primeSpectrum_subset h3T, h11G,
    primeGraphCompl_not_adj_of_not_satisfiesFrobeniusCriterion hG
      (alternatingGroup.primeSpectrum_eq_primeSpectrum_mulAut le_rfl) h3T
      witness_alternatingGroup_fin_seven_not_satisfiesFrobeniusCriterion_sylow_three.2.2 h11G h11T⟩

end AlternatingSevenWitnesses

end PaperLib.GroupTheory.OrderOfElement
