module

public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Frobenius Counting, Totient Cyclicity Criteria, and EPPO Groups

This module builds on the canonical order spectrum (`Monoid.orderSpectrum`), prime spectrum
(`Monoid.primeSpectrum`), and Gruenberg–Kegel prime graph (`Monoid.primeGraph`) from
`PaperLib.GroupTheory.Order.Spectrum` to establish Frobenius's power-solution divisibility
theorem, Euler-totient characterizations of finite cyclic groups, and spectral/prime-graph
characterizations of finite $p$-groups and EPPO groups, proved entirely under standard Lean axioms.

## Main definitions

- `PaperLib.GroupTheory.OrderOfElement.solutionCount`:
  `solutionCount M n = Nat.card {g : M | g ^ n = 1}`.
- `PaperLib.GroupTheory.OrderOfElement.orderCount`:
  `orderCount M d = Nat.card {g : M | orderOf g = d}`.
- `PaperLib.GroupTheory.OrderOfElement.IsEPPOGroup`:
  a group `G` in which every non-identity element has prime-power order.

## Main results

- **Frobenius counting (`solutionCount`, `orderCount`)**:
  Frobenius's theorem `solutionCount_pow_eq_one_dvd_gcd`
  (`Nat.gcd n (Nat.card G) ∣ solutionCount G n`) and `solutionCount_pow_eq_one_dvd_of_dvd`,
  positivity, divisor-sum decomposition, totient divisibility `totient_dvd_orderCount`, product
  multiplicativity, and isomorphism invariance.
- **Euler-totient cyclicity characterizations**:
  `cyclic_iff_totient_orderCount`, `cyclic_iff_eq_totient_orderCount`,
  `cyclic_iff_solutionCount_le`, and `cyclic_iff_solutionCount_eq`.
- **EPPO and finite $p$-group characterizations**:
  `isEPPOGroup_def`, `isEPPOGroup_iff_orderSpectrum`,
  `isEPPOGroup_iff_primeGraph_eq_bot`, `isEPPOGroup_subgroup`, `isEPPOGroup_congr`,
  `isPGroup_iff_primeSpectrum_subset_singleton`, `isPGroup_iff_orderSpectrum_subset_pow`, and
  `isPGroup_implies_isEPPOGroup`.
- **Sharpness and separation examples**:
  Internal unnamed `example` verifications on `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 6)`, and
  `DihedralGroup 4`.

## References

- P. Hall, *On a theorem of Frobenius*, Proc. London Math. Soc. (2) 40 (1936), 468–501,
  doi:10.1112/plms/s2-40.1.468.
- G. Higman, *Finite groups in which every element has prime power order*, J. London Math. Soc. 32
  (1957), 335–342, doi:10.1112/jlms/s1-32.3.335.
- J. S. Williams, *Prime graph components of finite groups*, J. Algebra 69 (1981), no. 2,
  487–513, doi:10.1016/0021-8693(81)90218-0.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing, vol. 301, 2007, ISBN 978-0-8218-4342-0.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics, vol. 92, American
  Mathematical Society, 2008, doi:10.1090/gsm/092.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### 1. Frobenius's Theorem on Power Solutions and Exact-Order Counts -/

section FrobeniusAndOrderCount

variable {M M₁ M₂ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂]

variable (M) in
/-- The number of elements `g : M` satisfying `g ^ n = 1`. -/
@[expose] noncomputable def solutionCount (n : ℕ) : ℕ :=
  Nat.card {g : M | g ^ n = 1}

variable (M) in
/-- Definitional expansion of `solutionCount`. -/
theorem solutionCount_def (n : ℕ) :
    solutionCount M n = Nat.card {g : M | g ^ n = 1} :=
  rfl

variable (M) in
/-- The number of elements `g : M` of exact multiplicative order `d`. -/
@[expose] noncomputable def orderCount (d : ℕ) : ℕ :=
  Nat.card {g : M | orderOf g = d}

variable (M) in
/-- Definitional expansion of `orderCount`. -/
theorem orderCount_def (d : ℕ) :
    orderCount M d = Nat.card {g : M | orderOf g = d} :=
  rfl

private abbrev powSolSet (n : ℕ) (N : Type*) [Monoid N] : Set N :=
  {x : N | x ^ n = 1}

private abbrev orderSlice (d : ℕ) (N : Type*) [Monoid N] : Set N :=
  {x : N | orderOf x = d}

private theorem solutionCount_eq_natCard_powSolSet (N : Type*) [Monoid N] (n : ℕ) :
    solutionCount N n = Nat.card (powSolSet n N) :=
  rfl

private theorem orderCount_eq_natCard_orderSlice (N : Type*) [Monoid N] (d : ℕ) :
    orderCount N d = Nat.card (orderSlice d N) :=
  rfl

variable (M) in
/-- `solutionCount M 0 = Nat.card M`. -/
@[simp]
theorem solutionCount_zero : solutionCount M 0 = Nat.card M := by
  have huniv : powSolSet 0 M = Set.univ := by ext; simp
  rw [solutionCount_eq_natCard_powSolSet, huniv, Nat.card_coe_set_eq, Set.ncard_univ]

variable (M) in
/-- `solutionCount M 1 = 1`. -/
@[simp]
theorem solutionCount_one : solutionCount M 1 = 1 := by
  have h1 : powSolSet 1 M = {1} := by ext; simp
  rw [solutionCount_eq_natCard_powSolSet, h1, Nat.card_coe_set_eq, Set.ncard_singleton]

variable (M) in
/-- `orderCount M 1 = 1`. -/
@[simp]
theorem orderCount_one : orderCount M 1 = 1 := by
  have h1 : orderSlice 1 M = {1} := by ext; simp
  rw [orderCount_eq_natCard_orderSlice, h1, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- In a finite group `G`, `orderCount G 0 = 0` since every element has finite order. -/
@[simp]
theorem orderCount_zero_of_finite (G : Type*) [Group G] [Finite G] :
    orderCount G 0 = 0 := by
  rw [orderCount_eq_natCard_orderSlice]
  have hemp : orderSlice 0 G = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (orderOf_pos x).ne'
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- Monoid isomorphisms preserve `solutionCount`. -/
theorem solutionCount_congr (e : M₁ ≃* M₂) (n : ℕ) :
    solutionCount M₁ n = solutionCount M₂ n :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by rw [Set.mem_ofPred_eq, ← map_pow, x.2, map_one]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [Set.mem_ofPred_eq, ← map_pow, y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- Monoid isomorphisms preserve `orderCount`. -/
theorem orderCount_congr (e : M₁ ≃* M₂) (d : ℕ) :
    orderCount M₁ d = orderCount M₂ d :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by rw [Set.mem_ofPred_eq, e.orderOf_eq, x.2]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [Set.mem_ofPred_eq, e.symm.orderOf_eq, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

variable (M₁ M₂) in
/-- Product multiplicativity of `solutionCount`:
`solutionCount (M₁ × M₂) n = solutionCount M₁ n * solutionCount M₂ n`. -/
theorem solutionCount_prod (n : ℕ) :
    solutionCount (M₁ × M₂) n = solutionCount M₁ n * solutionCount M₂ n := by
  have hprod : powSolSet n (M₁ × M₂) = powSolSet n M₁ ×ˢ powSolSet n M₂ := by
    ext ⟨x₁, x₂⟩
    simp [Prod.ext_iff]
  rw [solutionCount_eq_natCard_powSolSet, solutionCount_eq_natCard_powSolSet,
    solutionCount_eq_natCard_powSolSet, hprod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powSolSet n M₁) (powSolSet n M₂))

variable (M) in
/-- Divisor-slice decomposition for a finite monoid `M`: for `n ≠ 0`,
`solutionCount M n = ∑ d ∈ n.divisors, orderCount M d`. -/
theorem solutionCount_eq_sum_orderCount [Finite M] {n : ℕ} (hn : n ≠ 0) :
    solutionCount M n = ∑ d ∈ n.divisors, orderCount M d := by
  classical
  let _ := Fintype.ofFinite M
  have hpow : solutionCount M n = (Finset.univ.filter fun x : M ↦ x ^ n = 1).card := by
    rw [solutionCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card (powSolSet n M)]
    congr 1; ext; simp
  have hslice : ∀ d : ℕ,
      orderCount M d = (Finset.univ.filter fun x : M ↦ orderOf x = d).card := by
    intro d
    rw [orderCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card (orderSlice d M)]
    congr 1; ext; simp
  have hsum := sum_card_orderOf_eq_card_pow_eq_one (G := M) hn
  rw [hpow, ← hsum]
  exact Finset.sum_congr rfl fun d _ ↦ (hslice d).symm

/-- For any finite group `G` and `n : ℕ`, `solutionCount G n` is strictly positive. -/
theorem solutionCount_pow_eq_one_pos (G : Type*) [Group G] [Finite G] (n : ℕ) :
    0 < solutionCount G n := by
  rw [solutionCount_def]
  have : Nonempty (powSolSet n G) := ⟨⟨1, by simp⟩⟩
  exact Nat.card_pos

private lemma card_orderSlice_cyclic (H : Type*) [Group H] [IsCyclic H] [Finite H]
    {d : ℕ} (hd : d ∣ Nat.card H) :
    Nat.card (orderSlice d H) = d.totient := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hd ⊢
  rw [← Set.toFinset_card (orderSlice d H)]
  have heq : (orderSlice d H).toFinset = Finset.univ.filter fun x : H ↦ orderOf x = d := by
    ext; simp
  rw [heq]
  exact IsCyclic.card_orderOf_eq_totient hd

private lemma eq_zpowers_iff_of_orderOf_eq {G : Type*} [Group G] {H : Subgroup G} [Finite H]
    {d : ℕ} (hd : Nat.card H = d) {x : G} :
    (Subgroup.zpowers x = H ∧ orderOf x = d) ↔ x ∈ H ∧ orderOf x = d := by
  refine ⟨fun ⟨hH, hx⟩ ↦ ⟨hH ▸ Subgroup.mem_zpowers x, hx⟩, fun ⟨hxH, hx⟩ ↦ ⟨?_, hx⟩⟩
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_
  rw [Nat.card_zpowers, hx, hd]

/-- In any finite group `G` and for every `d : ℕ`, `Nat.totient d` divides `orderCount G d`. -/
theorem totient_dvd_orderCount (G : Type*) [Group G] [Finite G] (d : ℕ) :
    Nat.totient d ∣ orderCount G d := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · rw [Nat.totient_zero, orderCount_zero_of_finite]
  · classical
    have hfin : (orderSlice d G).Finite := Set.toFinite _
    let s : Finset G := hfin.toFinset
    have hcard : orderCount G d = s.card := by
      let _ : Fintype (orderSlice d G) := hfin.fintype
      rw [orderCount_def, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
    have hpart : s = (s.image fun x ↦ Subgroup.zpowers x).biUnion
        (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Subgroup.zpowers x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hdisj : (s.image fun x ↦ Subgroup.zpowers x : Set (Subgroup G)).PairwiseDisjoint
        (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hcard, hpart, Finset.card_biUnion hdisj]
    refine Finset.dvd_sum fun H hH ↦ ?_
    obtain ⟨x₀, hx₀s, rfl⟩ := Finset.mem_image.mp hH
    have hx₀ : orderOf x₀ = d := hfin.mem_toFinset.mp hx₀s
    have hcardH : Nat.card (Subgroup.zpowers x₀) = d := by rw [Nat.card_zpowers, hx₀]
    have hfib : (s.filter fun x ↦ Subgroup.zpowers x = Subgroup.zpowers x₀).card =
        Nat.card (orderSlice d (Subgroup.zpowers x₀)) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun y ↦
            have hy_ord : orderOf y.1 = d := hfin.mem_toFinset.mp (Finset.mem_filter.mp y.2).1
            ⟨⟨y.1, ((eq_zpowers_iff_of_orderOf_eq hcardH).mp
              ⟨(Finset.mem_filter.mp y.2).2, hy_ord⟩).1⟩,
              by rw [Set.mem_ofPred_eq, ← Subgroup.orderOf_coe]; exact hy_ord⟩
          invFun := fun z ↦
            have hz_ord : orderOf z.1.1 = d := by rw [Subgroup.orderOf_coe]; exact z.2
            ⟨z.1.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hz_ord,
              ((eq_zpowers_iff_of_orderOf_eq hcardH).mpr ⟨z.1.2, hz_ord⟩).1⟩⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
    rw [hfib, card_orderSlice_cyclic (Subgroup.zpowers x₀) hcardH.symm.dvd]

section FrobeniusProof

open scoped Pointwise

private lemma powSolSet_eq_powSolSet_gcd_natCard {G : Type*} [Group G] (n : ℕ) :
    powSolSet n G = powSolSet (Nat.gcd n (Nat.card G)) G := by
  ext x
  simp only [Set.mem_ofPred_eq, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun hx ↦ Nat.dvd_gcd hx (orderOf_dvd_natCard x),
    fun hx ↦ hx.trans (Nat.gcd_dvd_left n (Nat.card G))⟩

private lemma bijOn_mk_powSolSet_of_le_center_of_coprime {G : Type*} [Group G]
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    Set.BijOn (QuotientGroup.mk' P) (powSolSet m G) (powSolSet m (G ⧸ P)) := by
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [← map_pow, hs, map_one]
  · have hz : s₁⁻¹ * s₂ ∈ P := by
      rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hq
    have hz_card : (s₁⁻¹ * s₂) ^ Nat.card P = 1 := by
      have hzP : (⟨s₁⁻¹ * s₂, hz⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hzP
    have hcomm : Commute s₁ (s₁⁻¹ * s₂) := Subgroup.mem_center_iff.mp (hP hz) s₁
    have hz_m : (s₁⁻¹ * s₂) ^ m = 1 := by
      have hmul : (s₁ * (s₁⁻¹ * s₂)) ^ m = 1 := by
        rw [mul_inv_cancel_left]
        exact hs₂
      rwa [hcomm.mul_pow, hs₁, one_mul] at hmul
    have hdvd : orderOf (s₁⁻¹ * s₂) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_card) (orderOf_dvd_of_pow_eq_one hz_m)
    exact inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P q
    have hxm : x ^ m ∈ P := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
      exact hq
    have hx_card : x ^ (m * Nat.card P) = 1 := by
      rw [pow_mul]
      have hP_pow : (⟨x ^ m, hxm⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hP_pow
    let k : ℕ := Nat.card P
    let s : G := x ^ ((k : ℤ) * Nat.gcdA k m)
    have hbez : (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m = 1 := by
      have h := (Nat.gcd_eq_gcd_ab k m).symm
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at h
    refine ⟨s, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← zpow_natCast]
      dsimp only [s]
      rw [← zpow_mul, show (k : ℤ) * Nat.gcdA k m * m = ((m * k : ℕ) : ℤ) * Nat.gcdA k m by
        push_cast; ring, zpow_mul, zpow_natCast, hx_card, one_zpow]
    · have hxs : x = s * (x ^ m) ^ Nat.gcdB k m := by
        dsimp only [s]
        rw [← zpow_natCast x m, ← zpow_mul, ← zpow_add, hbez, zpow_one]
      conv_rhs => rw [hxs]
      rw [map_mul, QuotientGroup.mk'_apply P ((x ^ m) ^ _),
        (QuotientGroup.eq_one_iff _).mpr (zpow_mem hxm _), mul_one]

private lemma solutionCount_quotient_of_le_center_of_coprime {G : Type*} [Group G]
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    solutionCount G m = solutionCount (G ⧸ P) m :=
  Nat.card_congr (bijOn_mk_powSolSet_of_le_center_of_coprime P hP hcop).equiv

private lemma orderOf_pPart_eq_pow_succ_and_pFreePart_pow_eq_one
    {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : G}
    (hx_pn : x ∈ powSolSet (p * n) G) (hx_n : x ∉ powSolSet n G) :
    orderOf (TauCeti.pPart p x) = p ^ (n.factorization p + 1) ∧
      TauCeti.pFreePart p x ∈ Subgroup.centralizer {TauCeti.pPart p x} ∧
      TauCeti.pFreePart p x ^ (ordCompl[p] n) = 1 := by
  have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  have hdvd_pn : orderOf x ∣ p * n := orderOf_dvd_of_pow_eq_one hx_pn
  have hndvd_n : ¬ orderOf x ∣ n := by rwa [orderOf_dvd_iff_pow_eq_one]
  have hcompl_pn : ordCompl[p] (p * n) = ordCompl[p] n := by
    rw [Nat.ordCompl_mul, hp.factorization_self, pow_one, Nat.div_self hp.pos, one_mul]
  have hs_dvd : orderOf (TauCeti.pFreePart p x) ∣ ordCompl[p] n := by
    rw [TauCeti.orderOf_pFreePart p x, ← hcompl_pn]
    exact Nat.ordCompl_dvd_ordCompl_of_dvd hdvd_pn p
  have hu_dvd : orderOf (TauCeti.pPart p x) ∣ p ^ (n.factorization p + 1) := by
    rw [TauCeti.orderOf_pPart p x]
    have hproj := Nat.ordProj_dvd_ordProj_of_dvd hpn0 hdvd_pn p
    rwa [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization_self,
      add_comm 1] at hproj
  have hu_ndvd : ¬ orderOf (TauCeti.pPart p x) ∣ p ^ n.factorization p := fun hle ↦ by
    apply hndvd_n
    rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf x) p, ← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [TauCeti.orderOf_pPart p x] at hle
    rw [TauCeti.orderOf_pFreePart p x] at hs_dvd
    exact mul_dvd_mul hle hs_dvd
  have hu_eq : orderOf (TauCeti.pPart p x) = p ^ (n.factorization p + 1) := by
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hu_dvd
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hkeq
    · exact False.elim (hu_ndvd (hkeq ▸ pow_dvd_pow p (Nat.lt_succ_iff.mp hlt)))
  refine ⟨hu_eq, ?_, orderOf_dvd_iff_pow_eq_one.mp hs_dvd⟩
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact (TauCeti.commute_pFreePart_pPart p x).symm.eq

private lemma mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ
    {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (u : orderSlice (p ^ (n.factorization p + 1)) G)
    (s : powSolSet (ordCompl[p] n) (Subgroup.centralizer {(u : G)})) :
    ((s.1 : G) * (u : G) ∈ powSolSet (p * n) G \ powSolSet n G) ∧
      TauCeti.pPart p ((s.1 : G) * (u : G)) = (u : G) ∧
      TauCeti.pFreePart p ((s.1 : G) * (u : G)) = (s.1 : G) := by
  let a := n.factorization p
  let m := ordCompl[p] n
  have hcomm : Commute (s.1 : G) (u : G) := (Subgroup.mem_centralizer_iff.mp s.1.2 u.1 rfl).symm
  have hs_pow : (s.1 : G) ^ m = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val s.2
  have hs_dvd : orderOf (s.1 : G) ∣ m := orderOf_dvd_of_pow_eq_one hs_pow
  have hs_not_p : ¬ p ∣ orderOf (s.1 : G) :=
    fun hp_dvd ↦ Nat.not_dvd_ordCompl hp hn (hp_dvd.trans hs_dvd)
  have hu_ord : orderOf (u : G) = p ^ (a + 1) := u.2
  have heq_s : (s.1 : G) = TauCeti.pFreePart p ((s.1 : G) * (u : G)) :=
    TauCeti.eq_pFreePart hp hcomm rfl hs_not_p hu_ord
  have heq_u : (u : G) = TauCeti.pPart p ((s.1 : G) * (u : G)) :=
    TauCeti.eq_pPart hp hcomm rfl hs_not_p hu_ord
  have hcop : Nat.Coprime (orderOf (s.1 : G)) (orderOf (u : G)) := by
    rw [hu_ord]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs_not_p).symm.pow_right _
  have hord_mul : orderOf ((s.1 : G) * (u : G)) = orderOf (s.1 : G) * p ^ (a + 1) := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hu_ord]
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpnm : m * p ^ (a + 1) = p * n := by rw [mul_comm, pow_succ', mul_assoc, hnm]
  have hmem_pn : (s.1 : G) * (u : G) ∈ powSolSet (p * n) G := by
    rw [Set.mem_ofPred_eq, ← orderOf_dvd_iff_pow_eq_one, hord_mul, ← hpnm]
    exact mul_dvd_mul_right hs_dvd _
  have hnot_n : (s.1 : G) * (u : G) ∉ powSolSet n G := by
    rw [Set.mem_ofPred_eq, ← orderOf_dvd_iff_pow_eq_one, hord_mul]
    intro hdvd
    have hp_dvd : p ^ (a + 1) ∣ p ^ a * m :=
      hnm.symm ▸ (dvd_mul_left _ (orderOf (s.1 : G))).trans hdvd
    have hcop_pow : Nat.Coprime (p ^ (a + 1)) m := (Nat.coprime_ordCompl hp hn).pow_left _
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hcop_pow.dvd_of_dvd_mul_right hp_dvd)
    exact Nat.not_succ_le_self a ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)
  exact ⟨⟨hmem_pn, hnot_n⟩, heq_u.symm, heq_s.symm⟩

private lemma sigma_heq_mk {G : Type*} [Group G] {d m : ℕ}
    {u₁ u₂ : orderSlice d G}
    {s₁ : powSolSet m (Subgroup.centralizer {(u₁ : G)})}
    {s₂ : powSolSet m (Subgroup.centralizer {(u₂ : G)})}
    (hu : (u₁ : G) = (u₂ : G)) (hs : (s₁.1 : G) = (s₂.1 : G)) :
    (⟨u₁, s₁⟩ : Σ u : orderSlice d G,
      powSolSet m (Subgroup.centralizer {(u : G)})) = ⟨u₂, s₂⟩ := by
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hu'
  exact congrArg (Sigma.mk u₁) (Subtype.ext (Subtype.ext hs))

private noncomputable def diffPowSolSetEquivSigma {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) :
    ↥(powSolSet (p * n) G \ powSolSet n G) ≃
      Σ u : orderSlice (p ^ (n.factorization p + 1)) G,
        powSolSet (ordCompl[p] n) (Subgroup.centralizer {(u : G)}) where
  toFun x :=
    let h := orderOf_pPart_eq_pow_succ_and_pFreePart_pow_eq_one hp hn x.2.1 x.2.2
    ⟨⟨TauCeti.pPart p x.1, h.1⟩,
      ⟨⟨TauCeti.pFreePart p x.1, h.2.1⟩, Set.mem_ofPred_eq.mpr (Subtype.ext h.2.2)⟩⟩
  invFun us := ⟨(us.2.1 : G) * (us.1 : G),
    (mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ hp hn us.1 us.2).1⟩
  left_inv x := Subtype.ext (TauCeti.pFreePart_mul_pPart p x.1)
  right_inv us := by
    obtain ⟨_, hu, hs⟩ := mul_mem_diff_powSolSet_of_orderOf_eq_pow_succ hp hn us.1 us.2
    exact sigma_heq_mk hu hs

private lemma natCard_sigma_eq_sum_finset {α : Type*} (s : Finset α) (β : α → Type*)
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : {x // x ∈ s}, β a.1) = ∑ a ∈ s, Nat.card (β a) := by
  classical
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  exact Finset.sum_coe_sort s (fun a ↦ Nat.card (β a))

private lemma natCard_diff_powSolSet_eq_sum_cyclicSubgroups {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ C : Finset (Subgroup G),
      (∀ P : Subgroup G, P ∈ C ↔ IsCyclic P ∧ Nat.card P = p ^ (n.factorization p + 1)) ∧
      Nat.card ↥(powSolSet (p * n) G \ powSolSet n G) =
        ∑ P ∈ C, p ^ n.factorization p * (p - 1) *
          solutionCount (Subgroup.centralizer (P : Set G)) (ordCompl[p] n) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  let a := n.factorization p
  let m := ordCompl[p] n
  let Ω : Finset G := Finset.univ.filter fun u : G ↦ orderOf u = p ^ (a + 1)
  let C : Finset (Subgroup G) :=
    Finset.univ.filter fun P : Subgroup G ↦ IsCyclic P ∧ Nat.card P = p ^ (a + 1)
  refine ⟨C, fun P ↦ by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rfl, ?_⟩
  have hsum1 : Nat.card ↥(powSolSet (p * n) G \ powSolSet n G) =
      ∑ u ∈ Ω, solutionCount (Subgroup.centralizer {u}) m := by
    simp_rw [solutionCount_eq_natCard_powSolSet]
    rw [Nat.card_congr (diffPowSolSetEquivSigma hp hn),
      ← natCard_sigma_eq_sum_finset Ω (fun u ↦ powSolSet m (Subgroup.centralizer {u}))]
    refine Nat.card_congr
      { toFun := fun us ↦ ⟨⟨us.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, us.1.2⟩⟩, us.2⟩
        invFun := fun us ↦ ⟨⟨us.1.1, (Finset.mem_filter.mp us.1.2).2⟩, us.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hsum1]
  have hmaps : ∀ u ∈ Ω, Subgroup.zpowers u ∈ C := fun u hu ↦ by
    have hu_ord : orderOf u = p ^ (a + 1) := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, by rw [Nat.card_zpowers, hu_ord]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨_, hP_cyc, hP_card⟩ := Finset.mem_filter.mp hP
  have hcent_eq : ∀ u ∈ Ω.filter (fun u ↦ Subgroup.zpowers u = P),
      solutionCount (Subgroup.centralizer {u}) m =
        solutionCount (Subgroup.centralizer (P : Set G)) m := fun u hu ↦ by
    have huP : Subgroup.zpowers u = P := (Finset.mem_filter.mp hu).2
    have hcent : Subgroup.centralizer ({u} : Set G) = Subgroup.centralizer (P : Set G) := by
      rw [← huP, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    rw [hcent]
  rw [Finset.sum_congr rfl hcent_eq, Finset.sum_const, smul_eq_mul]
  congr 1
  have hfib_card : (Ω.filter fun u ↦ Subgroup.zpowers u = P).card =
      Nat.card (orderSlice (p ^ (a + 1)) P) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun u ↦
          have hu_ord : orderOf u.1 = p ^ (a + 1) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp u.2).1).2
          ⟨⟨u.1, ((eq_zpowers_iff_of_orderOf_eq hP_card).mp
            ⟨(Finset.mem_filter.mp u.2).2, hu_ord⟩).1⟩,
            by rw [Set.mem_ofPred_eq, ← Subgroup.orderOf_coe]; exact hu_ord⟩
        invFun := fun z ↦
          have hz_ord : orderOf z.1.1 = p ^ (a + 1) := by rw [Subgroup.orderOf_coe]; exact z.2
          ⟨z.1.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ord⟩,
              ((eq_zpowers_iff_of_orderOf_eq hP_card).mpr ⟨z.1.2, hz_ord⟩).1⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  rw [hfib_card, @card_orderSlice_cyclic P _ hP_cyc _ _ hP_card.symm.dvd,
    Nat.totient_prime_pow_succ hp]

private lemma natCard_orbit_conjAct_subgroup {G : Type*} [Group G] (P : Subgroup G) :
    Nat.card (MulAction.orbit (ConjAct G) P) = (Subgroup.normalizer (P : Set G)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) P) = Subgroup.normalizer (P : Set G) :=
    Subgroup.ext fun _ ↦ Subgroup.conjAct_pointwise_smul_iff
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) P)).index =
      (MulAction.stabilizer (ConjAct G) P).index :=
    Subgroup.index_comap_of_surjective (MulAction.stabilizer (ConjAct G) P)
      ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) P)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct G) P)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

private lemma dvd_sum_conjAct_invariant {G : Type*} [Group G]
    (s : Finset (Subgroup G)) (hs : ∀ (g : ConjAct G), ∀ P ∈ s, g • P ∈ s)
    (f : Subgroup G → ℕ) (hf : ∀ (g : ConjAct G), ∀ P ∈ s, f (g • P) = f P)
    {n : ℕ} (hdvd : ∀ P ∈ s, n ∣ (Subgroup.normalizer (P : Set G)).index * f P) :
    n ∣ ∑ P ∈ s, f P := by
  classical
  let Ω : Finset (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) :=
    s.image (Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)))
  have hmaps : ∀ P ∈ s, Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) P ∈ Ω :=
    fun P hP ↦ Finset.mem_image_of_mem _ hP
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨P, hPs, rfl⟩ := Finset.mem_image.mp hω
  let fib := s.filter fun Q ↦
    Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) Q =
      Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) P
  have hmem_fib : ∀ Q, Q ∈ fib ↔ Q ∈ MulAction.orbit (ConjAct G) P := fun Q ↦ by
    simp only [fib, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg ▸ hs g P hPs, ⟨g, hg⟩⟩⟩
  have hconst : ∀ Q ∈ fib, f Q = f P := fun Q hQ ↦ by
    obtain ⟨g, rfl⟩ := (hmem_fib Q).mp hQ
    exact hf g P hPs
  have hcard_fib : fib.card = (Subgroup.normalizer (P : Set G)).index := by
    rw [← natCard_orbit_conjAct_subgroup P, ← Fintype.card_coe fib, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_fib]
  exact hdvd P hPs

private lemma centralizer_conjAct_smul {G : Type*} [Group G] (g : ConjAct G) (P : Subgroup G) :
    Subgroup.centralizer ((g • P : Subgroup G) : Set G) =
      g • Subgroup.centralizer (P : Set G) := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_centralizer_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hgy : g • y ∈ (g • P : Subgroup G) := Subgroup.smul_mem_pointwise_smul y g P hy
    simpa only [smul_mul', inv_smul_smul] using congrArg (g⁻¹ • ·) (hx (g • y) hgy)
  · have hinv : g⁻¹ • y ∈ P := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy
    simpa only [smul_mul', smul_inv_smul] using congrArg (g • ·) (hx (g⁻¹ • y) hinv)

private lemma solutionCount_centralizer_conjAct_smul {G : Type*} [Group G]
    (g : ConjAct G) (P : Subgroup G) (m : ℕ) :
    solutionCount (Subgroup.centralizer ((g • P : Subgroup G) : Set G)) m =
      solutionCount (Subgroup.centralizer (P : Set G)) m := by
  rw [centralizer_conjAct_smul]
  exact (solutionCount_congr (Subgroup.equivSMul g (Subgroup.centralizer (P : Set G))) m).symm

private lemma index_centralizer_dvd_index_normalizer_mul_totient {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) [IsCyclic P] :
    (Subgroup.centralizer (P : Set G)).index ∣
      (Subgroup.normalizer (P : Set G)).index * (Nat.card P).totient := by
  have hrel : (Subgroup.centralizer (P : Set G)).relIndex (Subgroup.normalizer (P : Set G)) ∣
      (Nat.card P).totient := by
    rw [← IsCyclic.card_mulAut P]
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex] at key
  have hle : Subgroup.centralizer (P : Set G) ≤ Subgroup.normalizer (P : Set G) :=
    Subgroup.centralizer_le_normalizer (P : Set G)
  rw [← Subgroup.relIndex_mul_index hle, mul_comm]
  exact mul_dvd_mul_left (Subgroup.normalizer (P : Set G)).index hrel

private lemma dvd_orbit_term_of_ih.{u} {N : ℕ}
    (ih_outer : ∀ k < N, ∀ {H : Type u} [Group H] [Finite H], Nat.card H = k →
      (∀ d : ℕ, d ∣ Nat.card H → d ∣ solutionCount H d) ∧
      (∀ d : ℕ, Nat.gcd d (Nat.card H) ∣ solutionCount H d))
    {G : Type u} [Group G] [Finite G] (hN : Nat.card G = N)
    {p n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) (hn : n ∣ N) (hpn_dvd : p * n ∣ N)
    (P : Subgroup G) (hP_cyc : IsCyclic P) (hP_card : Nat.card P = p ^ (n.factorization p + 1)) :
    n ∣ (Subgroup.normalizer (P : Set G)).index *
      (p ^ n.factorization p * (p - 1) *
        solutionCount (Subgroup.centralizer (P : Set G)) (ordCompl[p] n)) := by
  let a := n.factorization p
  let m := ordCompl[p] n
  let T := (Subgroup.normalizer (P : Set G)).index *
    (p ^ a * (p - 1) * solutionCount (Subgroup.centralizer (P : Set G)) m)
  change n ∣ T
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop_pm : Nat.Coprime (p ^ a) m := (Nat.coprime_ordCompl hp hn0).pow_left a
  rw [← hnm]
  refine hcop_pm.mul_dvd_of_dvd_of_dvd ?_ ?_
  · exact ⟨(Subgroup.normalizer (P : Set G)).index * (p - 1) *
      solutionCount (Subgroup.centralizer (P : Set G)) m, by dsimp only [T]; ring⟩
  · have hidx_dvd : (Subgroup.centralizer (P : Set G)).index *
        solutionCount (Subgroup.centralizer (P : Set G)) m ∣ T := by
      have htot : (Nat.card P).totient = p ^ a * (p - 1) := by
        rw [hP_card, Nat.totient_prime_pow_succ hp]
      have h1 := @index_centralizer_dvd_index_normalizer_mul_totient G _ _ P hP_cyc
      rw [htot] at h1
      dsimp only [T]
      rw [← mul_assoc]
      exact mul_dvd_mul_right h1 _
    by_cases hcent_top : Subgroup.centralizer (P : Set G) = ⊤
    · have hP_cent : P ≤ Subgroup.center G := by
        rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← hcent_top]
        exact Subgroup.le_centralizer_iff.mp le_rfl
      let _ : P.Normal := Subgroup.normal_of_le_center hP_cent
      have hcard_lt : Nat.card (G ⧸ P) < N := by
        have hmul_quot := Subgroup.card_eq_card_quotient_mul_card_subgroup P
        rw [hN, hP_card] at hmul_quot
        have hp_gt : 1 < p ^ (a + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
        have hq_pos' : 0 < Nat.card (G ⧸ P) := Nat.card_pos
        nlinarith
      have hm_dvd_quot : m ∣ Nat.card (G ⧸ P) := by
        have hmul_quot := Subgroup.card_eq_card_quotient_mul_card_subgroup P
        rw [hN, hP_card] at hmul_quot
        have hpnm : p ^ (a + 1) * m = p * n := by rw [pow_succ', mul_assoc, hnm]
        have hdvd' : p ^ (a + 1) * m ∣ Nat.card (G ⧸ P) * p ^ (a + 1) := by
          rw [← hmul_quot, hpnm]
          exact hpn_dvd
        rw [mul_comm (Nat.card (G ⧸ P))] at hdvd'
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (a + 1))).mp hdvd'
      have hcop_Pm : Nat.Coprime (Nat.card P) m := by
        rw [hP_card]
        exact (Nat.coprime_ordCompl hp hn0).pow_left (a + 1)
      have hm_dvd_Q : m ∣ solutionCount (G ⧸ P) m :=
        (ih_outer (Nat.card (G ⧸ P)) hcard_lt rfl).1 m hm_dvd_quot
      have heq_G : solutionCount G m = solutionCount (G ⧸ P) m :=
        solutionCount_quotient_of_le_center_of_coprime P hP_cent hcop_Pm
      have heq_cent : solutionCount (Subgroup.centralizer (P : Set G)) m = solutionCount G m := by
        rw [hcent_top]
        exact solutionCount_congr Subgroup.topEquiv m
      refine (hm_dvd_Q.trans ?_).trans hidx_dvd
      rw [← heq_G, ← heq_cent]
      exact dvd_mul_left _ _
    · have hcard_lt : Nat.card (Subgroup.centralizer (P : Set G)) < N := by
        have hmul_idx := Subgroup.card_mul_index (Subgroup.centralizer (P : Set G))
        rw [hN] at hmul_idx
        have hidx_ne_one : (Subgroup.centralizer (P : Set G)).index ≠ 1 :=
          mt Subgroup.index_eq_one.mp hcent_top
        have hidx_pos : 0 < (Subgroup.centralizer (P : Set G)).index := Subgroup.index_pos
        have hc_pos : 0 < Nat.card (Subgroup.centralizer (P : Set G)) := Nat.card_pos
        have hidx_gt : 1 < (Subgroup.centralizer (P : Set G)).index := by omega
        nlinarith
      have hgcd_dvd : Nat.gcd m (Nat.card (Subgroup.centralizer (P : Set G))) ∣
          solutionCount (Subgroup.centralizer (P : Set G)) m :=
        (ih_outer _ hcard_lt rfl).2 m
      have hmul_gcd := mul_dvd_mul_left (Subgroup.centralizer (P : Set G)).index hgcd_dvd
      rw [← Nat.gcd_mul_left, mul_comm (Subgroup.centralizer (P : Set G)).index
        (Nat.card (Subgroup.centralizer (P : Set G))), Subgroup.card_mul_index, hN] at hmul_gcd
      have hm_dvd_gcd : m ∣ Nat.gcd ((Subgroup.centralizer (P : Set G)).index * m) N :=
        Nat.dvd_gcd (dvd_mul_left m _) ((Nat.ordCompl_dvd n p).trans hn)
      exact (hm_dvd_gcd.trans hmul_gcd).trans hidx_dvd

private lemma frobenius_aux.{u} :
    ∀ (N : ℕ), ∀ {G : Type u} [Group G] [Finite G], Nat.card G = N →
      (∀ n : ℕ, n ∣ Nat.card G → n ∣ solutionCount G n) ∧
      (∀ n : ℕ, Nat.gcd n (Nat.card G) ∣ solutionCount G n) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih_outer =>
    intro G _ _ hN
    suffices ha : ∀ n : ℕ, n ∣ Nat.card G → n ∣ solutionCount G n by
      exact ⟨ha, fun n ↦ by
        have heq : solutionCount G n = solutionCount G (Nat.gcd n (Nat.card G)) := by
          rw [solutionCount_eq_natCard_powSolSet, solutionCount_eq_natCard_powSolSet,
            powSolSet_eq_powSolSet_gcd_natCard]
        rw [heq]
        exact ha _ (Nat.gcd_dvd_right n (Nat.card G))⟩
    have hN_pos : 0 < N := hN ▸ Nat.card_pos
    suffices hq_ind : ∀ q : ℕ, ∀ n : ℕ, n ∣ N → N / n = q → n ∣ solutionCount G n by
      intro n hn
      rw [hN] at hn
      exact hq_ind (N / n) n hn rfl
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih_inner =>
      intro n hn hq_eq
      have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hN_pos.ne' hn
      have hq_pos : 0 < q := hq_eq ▸ Nat.div_pos (Nat.le_of_dvd hN_pos hn) hn0.bot_lt
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq_pos.ne') with hq1 | hq_gt
      · have hn_eq_N : n = N := by
          have hmul := Nat.div_mul_cancel hn
          rwa [hq_eq, ← hq1, one_mul] at hmul
        subst hn_eq_N
        have huniv : powSolSet (Nat.card G) G = Set.univ := by ext; simp [pow_card_eq_one']
        rw [solutionCount_eq_natCard_powSolSet, ← hN, huniv, Nat.card_coe_set_eq, Set.ncard_univ]
      · obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_gt.ne'
        have hpn_dvd : p * n ∣ N := by
          have hmul := Nat.div_mul_cancel hn
          rw [hq_eq] at hmul
          obtain ⟨r, hr⟩ := hp_dvd_q
          exact ⟨r, by rw [← hmul, hr]; ring⟩
        have hq_div_lt : N / (p * n) < q := by
          rw [mul_comm p n, ← Nat.div_div_eq_div_mul, hq_eq]
          exact Nat.div_lt_self hq_pos hp.one_lt
        have hn_dvd_pn_sol : n ∣ solutionCount G (p * n) :=
          (dvd_mul_left n p).trans (ih_inner (N / (p * n)) hq_div_lt (p * n) hpn_dvd rfl)
        have hsub : powSolSet n G ⊆ powSolSet (p * n) G := fun x hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [mul_comm, pow_mul, hx, one_pow]
        have hcard_add : solutionCount G (p * n) =
            solutionCount G n + Nat.card ↥(powSolSet (p * n) G \ powSolSet n G) := by
          rw [solutionCount_def, solutionCount_def, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
            Nat.card_coe_set_eq, ← Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _),
            add_comm]
        suffices hdiff : n ∣ Nat.card ↥(powSolSet (p * n) G \ powSolSet n G) by
          exact (Nat.dvd_add_iff_left hdiff).mpr (hcard_add ▸ hn_dvd_pn_sol)
        obtain ⟨C, hC_mem, hC_sum⟩ :=
          natCard_diff_powSolSet_eq_sum_cyclicSubgroups (G := G) hp hn0
        rw [hC_sum]
        have hC_inv : ∀ (g : ConjAct G), ∀ P ∈ C, g • P ∈ C := fun g P hP ↦ by
          obtain ⟨hP_cyc, hP_card⟩ := (hC_mem P).mp hP
          exact (hC_mem (g • P)).mpr ⟨(Subgroup.equivSMul g P).isCyclic.mp hP_cyc,
            by rw [← Nat.card_congr (Subgroup.equivSMul g P).toEquiv, hP_card]⟩
        refine dvd_sum_conjAct_invariant C hC_inv
          (fun P ↦ p ^ n.factorization p * (p - 1) *
            solutionCount (Subgroup.centralizer (P : Set G)) (ordCompl[p] n))
          (fun g P _ ↦ by rw [solutionCount_centralizer_conjAct_smul]) fun P hP ↦ ?_
        obtain ⟨hP_cyc, hP_card⟩ := (hC_mem P).mp hP
        exact dvd_orbit_term_of_ih ih_outer hN hp hn0 hn hpn_dvd P hP_cyc hP_card

end FrobeniusProof

/-- **Frobenius's theorem (divisor form)**: for a finite group `G` and any `n ∣ Nat.card G`,
`n` divides `solutionCount G n`. -/
theorem solutionCount_pow_eq_one_dvd_of_dvd {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ solutionCount G n :=
  (frobenius_aux (Nat.card G) rfl).1 n hn

/-- **Frobenius's theorem (unconditional gcd form)**: for a finite group `G` and every `n : ℕ`,
`Nat.gcd n (Nat.card G)` divides `solutionCount G n`. -/
theorem solutionCount_pow_eq_one_dvd_gcd (G : Type*) [Group G] [Finite G] (n : ℕ) :
    Nat.gcd n (Nat.card G) ∣ solutionCount G n :=
  (frobenius_aux (Nat.card G) rfl).2 n

/-- Extremal Frobenius lower bound: for `n ∣ Nat.card G`, `n ≤ solutionCount G n`. -/
theorem solutionCount_le_self_of_dvd {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : n ∣ Nat.card G) :
    n ≤ solutionCount G n :=
  Nat.le_of_dvd (solutionCount_pow_eq_one_pos G n) (solutionCount_pow_eq_one_dvd_of_dvd hn)

end FrobeniusAndOrderCount

/-! ### 4. Euler-Totient and Power-Solution Characterizations of Finite Cyclic Groups -/

section Cyclicity

variable (G : Type*) [Group G] [Finite G]

private lemma orderCount_eq_card_filter_orderOf (H : Type*) [Group H] [Fintype H] (d : ℕ) :
    orderCount H d = (Finset.univ.filter fun g : H ↦ orderOf g = d).card := by
  classical
  rw [orderCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext g
  simp

private lemma solutionCount_eq_card_filter_pow (H : Type*) [Group H] [Fintype H] (n : ℕ)
    [DecidablePred fun g : H ↦ g ^ n = 1] :
    solutionCount H n = (Finset.univ.filter fun g : H ↦ g ^ n = 1).card := by
  classical
  rw [solutionCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext g
  simp

/-- A finite group `G` is cyclic if and only if `solutionCount G n = n` for every divisor
`n ∣ Nat.card G`. -/
theorem cyclic_iff_solutionCount_eq :
    IsCyclic G ↔ ∀ n : ℕ, n ∣ Nat.card G → solutionCount G n = n := by
  classical
  let _ := Fintype.ofFinite G
  refine ⟨fun _ n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn Nat.card_pos
    have hle : solutionCount G n ≤ n := by
      rw [solutionCount_eq_card_filter_pow]
      exact IsCyclic.card_pow_eq_one_le hn_pos
    exact le_antisymm hle (solutionCount_le_self_of_dvd hn)
  · refine isCyclic_of_card_pow_eq_one_le fun k hk ↦ ?_
    have heq : solutionCount G k = solutionCount G (Nat.gcd k (Nat.card G)) := by
      rw [solutionCount_eq_natCard_powSolSet, solutionCount_eq_natCard_powSolSet,
        powSolSet_eq_powSolSet_gcd_natCard]
    rw [← solutionCount_eq_card_filter_pow, heq, h _ (Nat.gcd_dvd_right k (Nat.card G))]
    exact Nat.gcd_le_left (Nat.card G) hk

/-- A finite group `G` is cyclic if and only if `solutionCount G n ≤ n` for every divisor
`n ∣ Nat.card G`. -/
theorem cyclic_iff_solutionCount_le :
    IsCyclic G ↔ ∀ n : ℕ, n ∣ Nat.card G → solutionCount G n ≤ n := by
  classical
  let _ := Fintype.ofFinite G
  constructor
  · intro hcyc n hn
    rw [solutionCount_eq_card_filter_pow]
    exact IsCyclic.card_pow_eq_one_le (Nat.pos_of_dvd_of_pos hn Nat.card_pos)
  · intro h
    refine (cyclic_iff_solutionCount_eq G).mpr fun n hn ↦ ?_
    exact le_antisymm (h n hn) (solutionCount_le_self_of_dvd hn)

/-- **Euler-totient characterization of finite cyclic groups (equality form)**: a finite group
`G` is cyclic if and only if `orderCount G d = Nat.totient d` for every `d ∣ Nat.card G`. -/
theorem cyclic_iff_eq_totient_orderCount :
    IsCyclic G ↔ ∀ d : ℕ, d ∣ Nat.card G → orderCount G d = Nat.totient d := by
  classical
  let _ := Fintype.ofFinite G
  constructor
  · intro hcyc d hd
    rw [orderCount_eq_card_filter_orderOf]
    rw [Nat.card_eq_fintype_card] at hd
    exact @IsCyclic.card_orderOf_eq_totient G _ hcyc _ d hd
  · intro h
    refine (cyclic_iff_solutionCount_eq G).mpr fun n hn ↦ ?_
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hn
    rw [solutionCount_eq_sum_orderCount G hn0]
    calc
      ∑ d ∈ n.divisors, orderCount G d
          = ∑ d ∈ n.divisors, Nat.totient d := by
        refine Finset.sum_congr rfl fun d hd ↦ h d ?_
        exact (Nat.dvd_of_mem_divisors hd).trans hn
      _ = n := Nat.sum_totient n

/-- **Euler-totient characterization of finite cyclic groups (inequality form)**: a finite
group `G` is cyclic if and only if `orderCount G d ≤ Nat.totient d` for every
`d ∣ Nat.card G`. -/
theorem cyclic_iff_totient_orderCount :
    IsCyclic G ↔ ∀ d : ℕ, d ∣ Nat.card G → orderCount G d ≤ Nat.totient d := by
  constructor
  · intro hcyc d hd
    exact le_of_eq ((cyclic_iff_eq_totient_orderCount G).mp hcyc d hd)
  · intro hle
    refine (cyclic_iff_solutionCount_le G).mpr fun n hn ↦ ?_
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hn
    rw [solutionCount_eq_sum_orderCount G hn0]
    calc
      ∑ d ∈ n.divisors, orderCount G d
          ≤ ∑ d ∈ n.divisors, Nat.totient d := by
        refine Finset.sum_le_sum fun d hd ↦ hle d ?_
        exact (Nat.dvd_of_mem_divisors hd).trans hn
      _ = n := Nat.sum_totient n

end Cyclicity

/-! ### 3. EPPO Groups and Finite $p$-Group Characterizations -/

section EPPOAndPGroup

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- A group `G` is an **EPPO group** (*Every element has Prime-Power Order*) if every
non-identity element `g ≠ 1` has `IsPrimePow (orderOf g)`. -/
@[expose] def IsEPPOGroup : Prop :=
  ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g)

variable (G) in
/-- Definitional expansion of `IsEPPOGroup`. -/
theorem isEPPOGroup_def :
    IsEPPOGroup G ↔ ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g) :=
  Iff.rfl

/-- Spectral characterization of `IsEPPOGroup` for torsion groups: a torsion group `G` is an
EPPO group if and only if every `n ∈ Monoid.orderSpectrum G` satisfies `n = 1 ∨ IsPrimePow n`. -/
theorem isEPPOGroup_iff_orderSpectrum_of_isMulTorsion (hG : ∀ g : G, IsOfFinOrder g) :
    IsEPPOGroup G ↔ ∀ n ∈ Monoid.orderSpectrum G, n = 1 ∨ IsPrimePow n := by
  constructor
  · rintro h n ⟨g, _, rfl⟩
    by_cases hg : g = 1
    · exact Or.inl (by rw [hg, orderOf_one])
    · exact Or.inr (h g hg)
  · intro h g hg
    have hg_fin : IsOfFinOrder g := hG g
    rcases h (orderOf g) ⟨g, hg_fin, rfl⟩ with h1 | hpp
    · exact False.elim (hg (orderOf_eq_one_iff.mp h1))
    · exact hpp

/-- Spectral characterization of `IsEPPOGroup` for finite groups: a finite group `G` is an EPPO
group if and only if every `n ∈ Monoid.orderSpectrum G` satisfies `n = 1 ∨ IsPrimePow n`. -/
theorem isEPPOGroup_iff_orderSpectrum [Finite G] :
    IsEPPOGroup G ↔ ∀ n ∈ Monoid.orderSpectrum G, n = 1 ∨ IsPrimePow n :=
  isEPPOGroup_iff_orderSpectrum_of_isMulTorsion fun g ↦ isOfFinOrder_of_finite g

/-- Gruenberg–Kegel characterization of finite EPPO groups: a finite group `G` is an EPPO group
if and only if `Monoid.primeGraph G = ⊥` (no two distinct primes multiply to an element
order). -/
theorem isEPPOGroup_iff_primeGraph_eq_bot [Finite G] :
    IsEPPOGroup G ↔ Monoid.primeGraph G = ⊥ := by
  constructor
  · intro hEPPO
    ext u v
    simp only [Monoid.primeGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and]
    intro hne hmul
    rcases hmul with ⟨g, _, hord⟩
    have hg1 : g ≠ 1 := by
      intro hg1
      rw [hg1, orderOf_one] at hord
      have hgt : 1 < (u : ℕ) * (v : ℕ) :=
        Nat.one_lt_mul_iff.mpr ⟨u.2.2.pos, v.2.2.pos, Or.inl u.2.2.one_lt⟩
      omega
    have hpp : IsPrimePow ((u : ℕ) * (v : ℕ)) := hord ▸ hEPPO g hg1
    obtain ⟨r, k, hr, _, hrk⟩ := (isPrimePow_nat_iff _).mp hpp
    have hru : r ∣ (u : ℕ) * (v : ℕ) := hrk ▸ dvd_pow_self r (by omega)
    rcases hr.dvd_mul.mp hru with hru' | hrv'
    · have hu_eq : r = (u : ℕ) :=
        ((Nat.dvd_prime u.2.2).mp hru').resolve_left hr.ne_one
      have hvp : (v : ℕ) ∣ r ^ k := hrk.symm ▸ dvd_mul_left _ _
      have hv_eq : (v : ℕ) = r :=
        ((Nat.dvd_prime hr).mp (v.2.2.dvd_of_dvd_pow hvp)).resolve_left v.2.2.ne_one
      exact hne (hu_eq.symm.trans hv_eq.symm)
    · have hv_eq : r = (v : ℕ) :=
        ((Nat.dvd_prime v.2.2).mp hrv').resolve_left hr.ne_one
      have hup : (u : ℕ) ∣ r ^ k := hrk.symm ▸ dvd_mul_right _ _
      have hu_eq : (u : ℕ) = r :=
        ((Nat.dvd_prime hr).mp (u.2.2.dvd_of_dvd_pow hup)).resolve_left u.2.2.ne_one
      exact hne (hu_eq.trans hv_eq)
  · intro hbot g hg
    have hg_fin : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
    rcases isPrimePow_or_exists_prime_mul_dvd_of_ne_one hne1 with
      hpp | ⟨p, q, hp, hq, hne, hpq⟩
    · exact hpp
    · exfalso
      have hp_mem : p ∈ Monoid.primeSpectrum G :=
        ⟨Monoid.mem_orderSpectrum_of_dvd (Monoid.orderOf_mem_orderSpectrum hg_fin)
          ((dvd_mul_right p q).trans hpq), hp⟩
      have hq_mem : q ∈ Monoid.primeSpectrum G :=
        ⟨Monoid.mem_orderSpectrum_of_dvd (Monoid.orderOf_mem_orderSpectrum hg_fin)
          ((dvd_mul_left q p).trans hpq), hq⟩
      have hpq_mem : p * q ∈ Monoid.orderSpectrum G :=
        Monoid.mem_orderSpectrum_of_dvd (Monoid.orderOf_mem_orderSpectrum hg_fin) hpq
      have hadj : (Monoid.primeGraph G).Adj ⟨p, hp_mem⟩ ⟨q, hq_mem⟩ := ⟨hne, hpq_mem⟩
      rw [hbot] at hadj
      exact hadj
where
  isPrimePow_or_exists_prime_mul_dvd_of_ne_one {n : ℕ} (hn1 : n ≠ 1) :
      IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ n := by
    by_cases hpp : IsPrimePow n
    · exact Or.inl hpp
    · right
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
      have hnot_pp : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p := by
        by_contra hnone
        push Not at hnone
        apply hpp
        rw [isPrimePow_iff_unique_prime_dvd]
        exact ⟨p, ⟨hp, hp_dvd⟩, fun q ⟨hq, hqd⟩ ↦ hnone q hq hqd⟩
      obtain ⟨q, hq, hq_dvd, hqp⟩ := hnot_pp
      have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.symm
      exact ⟨p, q, hp, hq, hqp.symm, hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd⟩

/-- Subgroups of EPPO groups are EPPO. -/
theorem isEPPOGroup_subgroup (hG : IsEPPOGroup G) (K : Subgroup G) :
    IsEPPOGroup K := by
  intro x hx
  have hx1 : (x : G) ≠ 1 := fun h ↦ hx (Subtype.ext h)
  simpa only [Subgroup.orderOf_coe] using hG (x : G) hx1

/-- Group isomorphisms preserve `IsEPPOGroup`. -/
theorem isEPPOGroup_congr (e : G ≃* H) :
    IsEPPOGroup G ↔ IsEPPOGroup H := by
  constructor
  · intro hG y hy
    have h1 : e.symm y ≠ 1 := fun h ↦ hy (by simpa using congrArg e h)
    simpa [e.symm.orderOf_eq] using hG (e.symm y) h1
  · intro hH x hx
    have h1 : e x ≠ 1 := fun h ↦ hx (e.injective (by simpa using h))
    simpa [e.orderOf_eq] using hH (e x) h1

/-- Every `p`-group for a prime `p` is an EPPO group. -/
theorem isPGroup_implies_isEPPOGroup {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsEPPOGroup G := by
  have : Fact p.Prime := ⟨hp⟩
  intro g hg
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk0', pow_zero] at hk
    exact hg (orderOf_eq_one_iff.mp hk)
  rw [hk]
  exact hp.isPrimePow.pow hk_pos.ne'

/-- **Prime-spectrum characterization of finite `p`-groups**: for a prime `p` and a finite
group `G`, `IsPGroup p G` holds if and only if `Monoid.primeSpectrum G ⊆ {p}`. -/
theorem isPGroup_iff_primeSpectrum_subset_singleton [Finite G] {p : ℕ} (hp : p.Prime) :
    IsPGroup p G ↔ Monoid.primeSpectrum G ⊆ {p} := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hG q ⟨⟨g, _, hg_ord⟩, hq⟩
    obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
    have hqp : q ∣ p ^ k := hg_ord ▸ hk ▸ dvd_rfl
    exact Set.mem_singleton_iff.mpr
      (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqp)).resolve_left hq.ne_one)
  · intro hsub
    refine (isPGroup_iff_card_dvd_pow (p := p) (G := G)).mpr ?_
    rw [Nat.exists_dvd_pow_iff Nat.card_pos.ne' hp.ne_zero]
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq
    have hq_mem : q ∈ Monoid.primeSpectrum G :=
      Group.mem_primeSpectrum_iff_dvd_natCard.mpr ⟨hq_prime, hq_dvd⟩
    have hqp : q = p := Set.mem_singleton_iff.mp (hsub hq_mem)
    rw [hqp]
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩

/-- **Order-spectrum characterization of finite `p`-groups**: for a prime `p` and a finite
group `G`, `IsPGroup p G` holds if and only if every element of `Monoid.orderSpectrum G` is a
power of `p`. -/
theorem isPGroup_iff_orderSpectrum_subset_pow [Finite G] {p : ℕ} (hp : p.Prime) :
    IsPGroup p G ↔ ∀ n ∈ Monoid.orderSpectrum G, ∃ k : ℕ, n = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro hG n ⟨g, _, rfl⟩
    exact hG.exists_orderOf_eq_pow g
  · intro h
    refine IsPGroup.iff_orderOf.mpr fun g ↦ ?_
    exact h (orderOf g) (Monoid.orderOf_mem_orderSpectrum (isOfFinOrder_of_finite g))

end EPPOAndPGroup

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma natCard_solutionCount_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) [DecidablePred fun x : M ↦ x ^ n = 1] :
    solutionCount M n = (Finset.univ.filter fun x : M ↦ x ^ n = 1).card := by
  classical
  rw [solutionCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext; simp

/- Witness 1: `Equiv.Perm (Fin 3)` is a finite non-cyclic EPPO group that is not a `p`-group
for any prime `p`, with `Monoid.orderSpectrum = {1, 2, 3}`, `Monoid.primeGraph = ⊥`,
`solutionCount 2 = 4`, and `orderCount 2 = 3 > Nat.totient 2`. -/
example :
    ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
    IsEPPOGroup (Equiv.Perm (Fin 3)) ∧
    (∀ p : ℕ, p.Prime → ¬ IsPGroup p (Equiv.Perm (Fin 3))) ∧
    Monoid.orderSpectrum (Equiv.Perm (Fin 3)) = {1, 2, 3} ∧
    Monoid.primeGraph (Equiv.Perm (Fin 3)) = ⊥ ∧
    solutionCount (Equiv.Perm (Fin 3)) 2 = 4 ∧
    orderCount (Equiv.Perm (Fin 3)) 2 = 3 ∧
    Nat.totient 2 < orderCount (Equiv.Perm (Fin 3)) 2 := by
  have hnc : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
    intro hcyc
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    exact hne (hcyc.commGroup.mul_comm _ _)
  have hswap2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
    refine orderOf_eq_prime ?_ (by decide)
    decide
  have hcyc3 : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 := by
    refine orderOf_eq_prime ?_ (by decide)
    decide
  have hordSpec : Monoid.orderSpectrum (Equiv.Perm (Fin 3)) = {1, 2, 3} := by
    ext n
    simp only [Monoid.mem_orderSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, _, rfl⟩
      have hdvd : orderOf g ∣ 6 := by
        have h := orderOf_dvd_natCard g
        rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
      have hne6 : orderOf g ≠ 6 := fun h6 ↦
        six_notMem_orderSpectrum_perm_fin_three ⟨g, isOfFinOrder_of_finite g, h6⟩
      have hle6 : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf g <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, IsOfFinOrder.one, orderOf_one⟩
      · exact ⟨Equiv.swap 0 1, isOfFinOrder_of_finite _, hswap2⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, isOfFinOrder_of_finite _, hcyc3⟩
  have hEPPO : IsEPPOGroup (Equiv.Perm (Fin 3)) := by
    rw [isEPPOGroup_iff_orderSpectrum, hordSpec]
    rintro n (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr Nat.prime_two.isPrimePow
    · exact Or.inr Nat.prime_three.isPrimePow
  have hnotP : ∀ p : ℕ, p.Prime → ¬ IsPGroup p (Equiv.Perm (Fin 3)) := by
    intro p hp hP
    have hsub := (isPGroup_iff_primeSpectrum_subset_singleton hp).mp hP
    have h2 : 2 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
      rw [primeSpectrum_perm_fin_three]; simp
    have h3 : 3 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
      rw [primeSpectrum_perm_fin_three]; simp
    have h2p : 2 = p := Set.mem_singleton_iff.mp (hsub h2)
    have h3p : 3 = p := Set.mem_singleton_iff.mp (hsub h3)
    omega
  have hbot : Monoid.primeGraph (Equiv.Perm (Fin 3)) = ⊥ :=
    isEPPOGroup_iff_primeGraph_eq_bot.mp hEPPO
  have hsol2 : solutionCount (Equiv.Perm (Fin 3)) 2 = 4 := by
    rw [natCard_solutionCount_eq_card_filter]
    decide
  have hord2 : orderCount (Equiv.Perm (Fin 3)) 2 = 3 := by
    have hsum := solutionCount_eq_sum_orderCount (Equiv.Perm (Fin 3)) (by decide : 2 ≠ 0)
    rw [hsol2, (by decide : Nat.divisors 2 = {1, 2}), Finset.sum_pair (by decide),
      orderCount_one] at hsum
    omega
  refine ⟨hnc, hEPPO, hnotP, hordSpec, hbot, hsol2, hord2, ?_⟩
  rw [hord2]
  decide

/- Witness 2: `Multiplicative (ZMod 6)` is a finite cyclic non-EPPO group with
`6 ∈ Monoid.orderSpectrum (Multiplicative (ZMod 6))`, `Monoid.primeGraph = ⊤`, and
`orderCount (Multiplicative (ZMod 6)) d = Nat.totient d` for every `d ∣ 6`. -/
example :
    IsCyclic (Multiplicative (ZMod 6)) ∧
    ¬ IsEPPOGroup (Multiplicative (ZMod 6)) ∧
    6 ∈ Monoid.orderSpectrum (Multiplicative (ZMod 6)) ∧
    Monoid.primeGraph (Multiplicative (ZMod 6)) = ⊤ ∧
    ∀ d : ℕ, d ∣ 6 → orderCount (Multiplicative (ZMod 6)) d = Nat.totient d := by
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) := isAddCyclic_additive_iff.mp inferInstance
  have h6 : 6 ∈ Monoid.orderSpectrum (Multiplicative (ZMod 6)) :=
    six_mem_orderSpectrum_multiplicative_zmod_six
  have hnotEPPO : ¬ IsEPPOGroup (Multiplicative (ZMod 6)) := by
    intro hEPPO
    have h := (isEPPOGroup_iff_orderSpectrum.mp hEPPO) 6 h6
    rcases h with h1 | hpp
    · omega
    · have : ¬ IsPrimePow 6 := by decide
      exact this hpp
  have htop : Monoid.primeGraph (Multiplicative (ZMod 6)) = ⊤ :=
    CommGroup.primeGraph_eq_top (Multiplicative (ZMod 6))
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨hcyc, hnotEPPO, h6, htop, fun d hd ↦ ?_⟩
  exact (cyclic_iff_eq_totient_orderCount (Multiplicative (ZMod 6))).mp hcyc d (hcard.symm ▸ hd)

/- Witness 3: `DihedralGroup 4` is a finite non-abelian `2`-group (hence EPPO), with
`Monoid.primeSpectrum (DihedralGroup 4) = {2}` and
`Monoid.orderSpectrum (DihedralGroup 4) = {1, 2, 4}`. -/
example :
    IsPGroup 2 (DihedralGroup 4) ∧
    IsEPPOGroup (DihedralGroup 4) ∧
    Monoid.primeSpectrum (DihedralGroup 4) = {2} ∧
    Monoid.orderSpectrum (DihedralGroup 4) = {1, 2, 4} := by
  have hcard : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have hP2 : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [hcard]; norm_num)
  have hEPPO : IsEPPOGroup (DihedralGroup 4) :=
    isPGroup_implies_isEPPOGroup Nat.prime_two hP2
  have hprimeSpec : Monoid.primeSpectrum (DihedralGroup 4) = {2} := by
    ext p
    rw [Group.mem_primeSpectrum_iff_dvd_natCard, hcard]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hdvd⟩
      have h23 : p ∣ 2 ^ 3 := by simpa using hdvd
      exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h23)).resolve_left hp.ne_one
    · rintro rfl
      exact ⟨Nat.prime_two, by decide⟩
  have hordSpec : Monoid.orderSpectrum (DihedralGroup 4) = {1, 2, 4} := by
    ext n
    simp only [Monoid.mem_orderSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, _, rfl⟩
      rcases g with i | i
      · have hord_dvd : orderOf (DihedralGroup.r i : DihedralGroup 4) ∣ 4 := by
          rw [orderOf_dvd_iff_pow_eq_one, DihedralGroup.r_pow]
          have hi : i * (4 : ℕ) = 0 := by
            rw [ZMod.natCast_self, mul_zero]
          rw [hi, DihedralGroup.r_zero]
        have hpos : 0 < orderOf (DihedralGroup.r i : DihedralGroup 4) :=
          (isOfFinOrder_of_finite _).orderOf_pos
        have hle : orderOf (DihedralGroup.r i : DihedralGroup 4) ≤ 4 :=
          Nat.le_of_dvd (by decide) hord_dvd
        interval_cases orderOf (DihedralGroup.r i : DihedralGroup 4) <;> simp_all
      · have hord2 : orderOf (DihedralGroup.sr i : DihedralGroup 4) = 2 :=
          DihedralGroup.orderOf_sr i
        exact Or.inr (Or.inl hord2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, IsOfFinOrder.one, orderOf_one⟩
      · exact ⟨DihedralGroup.sr 0, isOfFinOrder_of_finite _, DihedralGroup.orderOf_sr 0⟩
      · exact ⟨DihedralGroup.r (1 : ZMod 4), isOfFinOrder_of_finite _, DihedralGroup.orderOf_r_one⟩
  exact ⟨hP2, hEPPO, hprimeSpec, hordSpec⟩

end Witnesses

end PaperLib.GroupTheory.OrderOfElement
