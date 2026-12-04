module

public import PaperLib.GroupTheory.PGroup.Extraspecial

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# $p$-Groups of Maximal Nilpotency Class

By `IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow`, any group $G$ of prime-power order
$|G| = p^n$ ($p$ prime, $n \ge 2$) satisfies $\mathrm{cl}(G) \le n - 1$. Following Blackburn, a
group $G$ has *maximal nilpotency class* as a $p$-group (`IsMaximalClassPGroup p G`) when
$|G| = p^n$ for some $n \ge 3$ and $\mathrm{cl}(G) = n - 1$, where noncommutative extremal rigidity
begins.

We establish the structural theory of maximal-class $p$-groups and their canonical infinite and
prime-indexed families:

1. **Predicate, isomorphism invariance, and core projections**: `IsMaximalClassPGroup p G`,
   its subtraction-free characterization $|G| = p^{c+1}$ with $\mathrm{cl}(G) = c \ge 2$,
   transfer along `MulEquiv`, and direct projections to `IsPGroup`, `Finite`, `Group.FG`,
   `Group.IsNilpotent`, `Nontrivial`, $2 \le \mathrm{cl}(G)$, noncommutativity, and exponent
   extraction from $|G| = p^n$.
2. **Prime-cube characterization and central quotient descent**: a group of order $p^3$ has
   maximal class if and only if it is extraspecial, if and only if it is noncommutative; every
   maximal-class $p$-group has center of
   exact prime order $|Z(G)| = p$, and for $n \ge 4$ the central quotient $G / Z(G)$ is again a
   maximal-class $p$-group of order $p^{n-1}$ and nilpotency class $n - 2$.
3. **Coincidence and exact orders of the upper and lower central series**: in a maximal-class
   $p$-group of order $p^n$, $|Z_j(G)| = p^j$ for $0 \le j \le n - 2$ with $Z_{n-1}(G) = \top$,
   $|\gamma_k(G)| = p^{n-1-k}$ for $1 \le k \le n - 1$, and the two central series coincide via
   $Z_j(G) = \gamma_{n-1-j}(G)$ for $0 \le j \le n - 2$. Consequently $|[G, G]| = p^{n-2}$,
   $[G : [G, G]] = |G / [G, G]| = p^2$, $\Phi(G) = [G, G]$, and $\mathrm{rank}(G) = 2$.
4. **Dihedral $2$-groups, Heisenberg $p$-groups, and non-maximal-class separation**: for all
   $n \in \mathbb{N}$ and $k \ge 1$, the lower central series of `DihedralGroup n` satisfies
   $\gamma_k(D_{2n}) = \langle r^{2^k} \rangle$, giving $\mathrm{cl}(D_{2^{m+1}}) = m$ and
   `IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m))` for every $m \ge 2$; for every prime $p$,
   `TauCeti.HeisenbergGroup (ZMod p)` has maximal class of order $p^3$, whereas
   `TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` is a noncommutative $p$-group of
   order $p^4$ and nilpotency class $2 < 3$, hence not of maximal class.

## Main declarations

* `IsMaximalClassPGroup`, `isMaximalClassPGroup_def`, `isMaximalClassPGroup_iff`,
  `isMaximalClassPGroup_iff_exists_add_one`, `IsMaximalClassPGroup.of_mulEquiv`,
  `isMaximalClassPGroup_congr`: predicate and equivalence-transfer API for maximal-class
  $p$-groups.
* `IsMaximalClassPGroup.isPGroup`, `IsMaximalClassPGroup.finite`, `IsMaximalClassPGroup.fg`,
  `IsMaximalClassPGroup.isNilpotent`, `IsMaximalClassPGroup.nontrivial`,
  `IsMaximalClassPGroup.two_le_nilpotencyClass`, `IsMaximalClassPGroup.not_isMulCommutative`,
  `IsMaximalClassPGroup.three_le_of_natCard_eq_pow`,
  `IsMaximalClassPGroup.nilpotencyClass_eq_of_natCard_eq_pow`: foundational projections.
* `isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube`,
  `isMaximalClassPGroup_iff_isExtraspecialPGroup_of_natCard_eq_prime_cube`,
  `IsMaximalClassPGroup.natCard_center`, `IsMaximalClassPGroup.natCard_quotient_center`,
  `IsMaximalClassPGroup.nilpotencyClass_quotient_center`,
  `IsMaximalClassPGroup.quotient_center`: order-$p^3$ criterion and central quotient descent.
* `IsMaximalClassPGroup.natCard_upperCentralSeries`,
  `IsMaximalClassPGroup.upperCentralSeries_pred_eq_top`,
  `IsMaximalClassPGroup.upperCentralSeries_eq_lowerCentralSeries`,
  `IsMaximalClassPGroup.natCard_lowerCentralSeries`,
  `IsMaximalClassPGroup.natCard_commutator`,
  `IsMaximalClassPGroup.natCard_quotient_commutator`,
  `IsMaximalClassPGroup.index_commutator`, `IsMaximalClassPGroup.frattini_eq_commutator`,
  `IsMaximalClassPGroup.rank_eq_two`, `IsMaximalClassPGroup.rank_eq_two'`: coincidence and exact
  cardinalities of the upper and lower central series, commutator, Frattini subgroup, and rank.
* `DihedralGroup.commutator_eq_zpowers_r_two`,
  `DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow`,
  `nilpotencyClass_dihedralGroup_two_pow`, `isMaximalClassPGroup_two_dihedralGroup_two_pow`,
  `isMaximalClassPGroup_heisenbergGroup_zmod`, `isPGroup_heisenbergGroup_prod_zmod`,
  `natCard_heisenbergGroup_prod_zmod`, `not_isMulCommutative_heisenbergGroup_prod_zmod`,
  `nilpotencyClass_heisenbergGroup_prod_zmod`,
  `not_isMaximalClassPGroup_heisenbergGroup_prod_zmod`: positive and negative domain-authentic
  witnesses across dihedral $2$-groups and Heisenberg groups over $\mathbb{Z} / p\mathbb{Z}$.
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Definition, Isomorphism Invariance, and Foundational Projections -/

section Definition

private lemma nilpotencyClass_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.nilpotencyClass G = Group.nilpotencyClass H := by
  by_cases hG : Group.IsNilpotent G
  · have : Group.IsNilpotent H := Group.nilpotent_of_mulEquiv e
    exact le_antisymm
      (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
      (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
  · rw [Group.nilpotencyClass_of_not_nilpotent hG,
      Group.nilpotencyClass_of_not_nilpotent (mt (Group.isNilpotent_congr e).mpr hG)]

/-- For $p \in \mathbb{N}$, a group $G$ has **maximal nilpotency class** as a $p$-group if there
exists $n \ge 3$ such that $|G| = p^n$ and $\mathrm{cl}(G) = n - 1$. -/
def IsMaximalClassPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nat.card G = p ^ n ∧ Group.nilpotencyClass G = n - 1

/-- Unfolding equation for `IsMaximalClassPGroup`. -/
theorem isMaximalClassPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsMaximalClassPGroup p G =
      (∃ n : ℕ, 3 ≤ n ∧ Nat.card G = p ^ n ∧ Group.nilpotencyClass G = n - 1) :=
  (rfl)

/-- Characterization of `IsMaximalClassPGroup p G` as the existence of $n \ge 3$ with
$|G| = p^n$ and $\mathrm{cl}(G) = n - 1$. -/
@[simp, grind =]
theorem isMaximalClassPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsMaximalClassPGroup p G ↔
      ∃ n : ℕ, 3 ≤ n ∧ Nat.card G = p ^ n ∧ Group.nilpotencyClass G = n - 1 :=
  Iff.rfl

/-- Subtraction-free characterization of `IsMaximalClassPGroup` indexed by the nilpotency class
$c = n - 1 \ge 2$. -/
theorem isMaximalClassPGroup_iff_exists_add_one {p : ℕ} {G : Type*} [Group G] :
    IsMaximalClassPGroup p G ↔
      ∃ c : ℕ, 2 ≤ c ∧ Nat.card G = p ^ (c + 1) ∧ Group.nilpotencyClass G = c := by
  rw [isMaximalClassPGroup_iff]
  refine ⟨fun ⟨n, hn, hcard, hcl⟩ ↦ ⟨n - 1, by omega, ?_, hcl⟩,
    fun ⟨c, hc, hcard, hcl⟩ ↦ ⟨c + 1, by omega, hcard, hcl⟩⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- Maximal nilpotency class transfers along multiplicative group equivalences. -/
theorem IsMaximalClassPGroup.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsMaximalClassPGroup p G) (e : G ≃* H) : IsMaximalClassPGroup p H := by
  have ⟨n, hn, hcard, hcl⟩ := hG
  exact ⟨n, hn, (Nat.card_congr e.toEquiv.symm).trans hcard,
    (nilpotencyClass_congr e.symm).trans hcl⟩

/-- Isomorphic groups have maximal nilpotency class as $p$-groups simultaneously. -/
theorem isMaximalClassPGroup_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMaximalClassPGroup p G ↔ IsMaximalClassPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end Definition

namespace IsMaximalClassPGroup

section UnconditionalProjections

variable {p : ℕ} {G : Type*} [Group G]

/-- Any group satisfying `IsMaximalClassPGroup p G` is a $p$-group (`IsPGroup p G`). -/
theorem isPGroup (hG : IsMaximalClassPGroup p G) : IsPGroup p G := by
  obtain ⟨_, -, hcard, -⟩ := hG
  exact IsPGroup.of_card hcard

/-- Every maximal-class $p$-group has nilpotency class at least $2$. -/
theorem two_le_nilpotencyClass (hG : IsMaximalClassPGroup p G) :
    2 ≤ Group.nilpotencyClass G := by
  obtain ⟨n, hn, -, hcl⟩ := hG
  omega

/-- Every maximal-class $p$-group is nilpotent (since its nilpotency class is nonzero). -/
theorem isNilpotent (hG : IsMaximalClassPGroup p G) : Group.IsNilpotent G := by
  by_contra hnot
  have h0 := Group.nilpotencyClass_of_not_nilpotent hnot
  have h2 := hG.two_le_nilpotencyClass
  omega

/-- Every maximal-class $p$-group is noncommutative. -/
theorem not_isMulCommutative (hG : IsMaximalClassPGroup p G) : ¬ IsMulCommutative G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  rw [← Group.IsNilpotent.nilpotencyClass_le_one_iff]
  have h2 := hG.two_le_nilpotencyClass
  omega

/-- Every maximal-class $p$-group is nontrivial. -/
theorem nontrivial (hG : IsMaximalClassPGroup p G) : Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hG.not_isMulCommutative inferInstance

end UnconditionalProjections

section PrimeProjections

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- For prime $p$, every maximal-class $p$-group is finite. -/
theorem finite (hG : IsMaximalClassPGroup p G) : Finite G := by
  obtain ⟨n, -, hcard, -⟩ := hG
  exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n (Fact.out : p.Prime).ne_zero)

/-- For prime $p$, every maximal-class $p$-group is finitely generated. -/
theorem fg (hG : IsMaximalClassPGroup p G) : Group.FG G := by
  have : Finite G := hG.finite
  infer_instance

/-- For prime $p$, if a maximal-class $p$-group satisfies $|G| = p^n$, then $3 \le n$. -/
theorem three_le_of_natCard_eq_pow (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) : 3 ≤ n := by
  obtain ⟨m, hm, hcard', -⟩ := hG
  have hnm : n = m := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard.symm.trans hcard')
  omega

/-- For prime $p$, if a maximal-class $p$-group satisfies $|G| = p^n$, then
$\mathrm{cl}(G) = n - 1$. -/
theorem nilpotencyClass_eq_of_natCard_eq_pow (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) : Group.nilpotencyClass G = n - 1 := by
  obtain ⟨m, -, hcard', hcl⟩ := hG
  have hnm : n = m := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard.symm.trans hcard')
  exact hnm ▸ hcl

end PrimeProjections

end IsMaximalClassPGroup

/-! ### 2. Prime-Cube Equivalence and Central Quotient Descent -/

/-- A group $G$ of prime-cube order $|G| = p^3$ ($p$ prime) has maximal nilpotency class if and
only if $G$ is noncommutative. -/
theorem isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) :
    IsMaximalClassPGroup p G ↔ ¬ IsMulCommutative G := by
  refine ⟨IsMaximalClassPGroup.not_isMulCommutative, fun hnot ↦ ⟨3, le_rfl, hcard, ?_⟩⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
  have hle : Group.nilpotencyClass G ≤ 2 :=
    IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by decide : 2 ≤ 3) hcard
  have hnle : ¬ Group.nilpotencyClass G ≤ 1 :=
    mt Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hnot
  omega

/-- A group $G$ of prime-cube order $|G| = p^3$ ($p$ prime) has maximal nilpotency class if and
only if $G$ is an extraspecial $p$-group. -/
theorem isMaximalClassPGroup_iff_isExtraspecialPGroup_of_natCard_eq_prime_cube
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) :
    IsMaximalClassPGroup p G ↔ IsExtraspecialPGroup p G :=
  (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).trans
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).symm

namespace IsMaximalClassPGroup

section CentralQuotientAndSeries

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Every maximal-class $p$-group ($p$ prime) has center of exact prime order $|Z(G)| = p$. -/
theorem natCard_center (hG : IsMaximalClassPGroup p G) :
    Nat.card ↥(Subgroup.center G) = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have ⟨n, hn, hcard, hcl⟩ := hG
  obtain ⟨c, hc_pos, hc⟩ := IsPGroup.card_center_eq_prime_pow hcard (by omega)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [hcard, hc] at hmul
  obtain ⟨q, -, hq⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ c, hmul⟩
  rw [hq, ← pow_add] at hmul
  have hqc : q + c = n := Nat.pow_right_injective hp.two_le hmul.symm
  have hc1 : c = 1 := by
    by_contra hc_ne
    have hc2 : 2 ≤ c := by omega
    by_cases hq2 : q < 2
    · have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
        interval_cases q
        · have : Subsingleton (G ⧸ Subgroup.center G) :=
            Finite.card_le_one_iff_subsingleton.mp (by simp [hq])
          infer_instance
        · exact isCyclic_of_prime_card (p := p) (by simpa using hq)
      exact hG.not_isMulCommutative (isMulCommutative_of_isCyclic_quotient_center_self G)
    · push Not at hq2
      have hqcl := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow hq2 hq
      rw [Group.nilpotencyClass_quotient_center, hcl] at hqcl
      omega
  simpa [hc1] using hc

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), the central quotient
$G / Z(G)$ has order $p^{n-1}$. -/
theorem natCard_quotient_center (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) : Nat.card (G ⧸ Subgroup.center G) = p ^ (n - 1) := by
  have : Finite G := hG.finite
  have hn : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [hcard, hG.natCard_center,
    show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hmul.symm

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), the central quotient
$G / Z(G)$ has nilpotency class $n - 2$. -/
theorem nilpotencyClass_quotient_center (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) :
    Group.nilpotencyClass (G ⧸ Subgroup.center G) = n - 2 := by
  rw [Group.nilpotencyClass_quotient_center, hG.nilpotencyClass_eq_of_natCard_eq_pow hcard]
  omega

/-- **Central quotient descent**: if $G$ is a maximal-class $p$-group ($p$ prime) of order $p^n$
with $n \ge 4$, then $G / Z(G)$ is again a maximal-class $p$-group. -/
theorem quotient_center (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    IsMaximalClassPGroup p (G ⧸ Subgroup.center G) :=
  ⟨n - 1, by omega, hG.natCard_quotient_center hcard, by
    rw [hG.nilpotencyClass_quotient_center hcard]; omega⟩

/-! ### 3. Coincidence and Exact Orders of the Upper and Lower Central Series -/

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), every upper central series term
$Z_j(G)$ with $j \le n - 2$ has exact order $p^j$. -/
theorem natCard_upperCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {j : ℕ} (hj : j ≤ n - 2) :
    Nat.card ↥(upperCentralSeries G j) = p ^ j := by
  induction j generalizing G n with
  | zero => simp
  | succ j ih =>
    rcases j with _ | j
    · rw [Subgroup.upperCentralSeries_one, pow_one]
      exact hG.natCard_center
    · have hn4 : 4 ≤ n := by omega
      have : Finite G := hG.finite
      let f := QuotientGroup.mk' (Subgroup.center G)
      let K := upperCentralSeries G (j + 2)
      have hcomap : (upperCentralSeries (G ⧸ Subgroup.center G) (j + 1)).comap f = K :=
        Subgroup.comap_upperCentralSeries_quotient_center (j + 1)
      have hZK : Subgroup.center G ≤ K :=
        hcomap ▸ QuotientGroup.le_comap_mk' (Subgroup.center G) _
      have hrel := Subgroup.relIndex_ker f (K := K)
      rw [QuotientGroup.ker_mk', ← hcomap,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
        ih (hG.quotient_center hcard hn4) (hG.natCard_quotient_center hcard) (by omega)] at hrel
      rw [hcomap] at hrel
      have hmul := Subgroup.relIndex_mul_card (H := Subgroup.center G) (K := K)
      rw [inf_of_le_left hZK, hrel, hG.natCard_center, ← pow_succ] at hmul
      exact hmul.symm

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), $Z_{n-1}(G) = \top$. -/
theorem upperCentralSeries_pred_eq_top (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) : upperCentralSeries G (n - 1) = ⊤ := by
  have : Group.IsNilpotent G := hG.isNilpotent
  rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard, Subgroup.upperCentralSeries_nilpotencyClass]

private lemma lowerCentralSeries_le_upperCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (j : ℕ) :
    lowerCentralSeries (⊤ : Subgroup G) (n - 1 - j) ≤ upperCentralSeries G j := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hbot : lowerCentralSeries (⊤ : Subgroup G) (n - 1) = ⊥ := by
    rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
      Subgroup.lowerCentralSeries_nilpotencyClass]
  exact Subgroup.ascending_central_series_le_upper
    (fun m ↦ lowerCentralSeries (⊤ : Subgroup G) (n - 1 - m))
    (Subgroup.is_ascending_rev_series_of_is_descending G hbot
      Subgroup.lowerCentralSeries_isDescendingCentralSeries) j

private lemma lowerCentralSeries_succ_lt (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {k : ℕ} (hk : k < n - 1) :
    lowerCentralSeries (⊤ : Subgroup G) (k + 1) < lowerCentralSeries (⊤ : Subgroup G) k := by
  refine lt_of_le_of_ne (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ k)) fun heq ↦ ?_
  have hstab : ∀ d : ℕ, lowerCentralSeries (⊤ : Subgroup G) (k + d) =
      lowerCentralSeries (⊤ : Subgroup G) k := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, Subgroup.lowerCentralSeries_succ, ih,
        ← Subgroup.lowerCentralSeries_succ, heq.symm]
  have : Group.IsNilpotent G := hG.isNilpotent
  have hbot : lowerCentralSeries (⊤ : Subgroup G) k = ⊥ := by
    rw [← hstab (n - 1 - k), Nat.add_sub_of_le (by omega),
      ← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
      Subgroup.lowerCentralSeries_nilpotencyClass]
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  rw [hG.nilpotencyClass_eq_of_natCard_eq_pow hcard] at hle
  omega

private lemma exists_le_natCard_lowerCentralSeries_eq_pow (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {j : ℕ} (hj : j ≤ n - 1) :
    ∃ a : ℕ, j ≤ a ∧ Nat.card ↥(lowerCentralSeries (⊤ : Subgroup G) (n - 1 - j)) = p ^ a := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  induction j with
  | zero =>
    have : Group.IsNilpotent G := hG.isNilpotent
    refine ⟨0, le_rfl, ?_⟩
    rw [Nat.sub_zero, ← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
      Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.card_bot, pow_zero]
  | succ j ih =>
    obtain ⟨a, hja, ha⟩ := ih (by omega)
    let k := n - 1 - (j + 1)
    have hk_succ : k + 1 = n - 1 - j := by omega
    obtain ⟨b, hb⟩ :=
      (hG.isPGroup.to_subgroup (lowerCentralSeries (⊤ : Subgroup G) k)).exists_card_eq
    have hlt : lowerCentralSeries (⊤ : Subgroup G) (k + 1) <
        lowerCentralSeries (⊤ : Subgroup G) k :=
      hG.lowerCentralSeries_succ_lt hcard (by omega)
    have hab : a < b := by
      by_contra hba
      push Not at hba
      have hcard_ge : Nat.card ↥(lowerCentralSeries (⊤ : Subgroup G) k) ≤
          Nat.card ↥(lowerCentralSeries (⊤ : Subgroup G) (k + 1)) := by
        rw [hb, hk_succ, ha]
        exact Nat.pow_le_pow_right hp.pos hba
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hcard_ge)
    exact ⟨b, by omega, hb⟩

/-- **Coincidence of upper and lower central series in maximal class**: for a maximal-class
$p$-group $G$ of order $p^n$ ($p$ prime) and any $j \le n - 2$,
$Z_j(G) = \gamma_{n-1-j}(G)$. -/
theorem upperCentralSeries_eq_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {j : ℕ} (hj : j ≤ n - 2) :
    upperCentralSeries G j = lowerCentralSeries (⊤ : Subgroup G) (n - 1 - j) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hle := hG.lowerCentralSeries_le_upperCentralSeries hcard j
  obtain ⟨a, hja, ha⟩ := hG.exists_le_natCard_lowerCentralSeries_eq_pow hcard (by omega : j ≤ n - 1)
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hG.natCard_upperCentralSeries hcard hj, ha]
  exact Nat.pow_le_pow_right hp.pos hja

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), every lower central series term
$\gamma_k(G)$ with $1 \le k \le n - 1$ has exact order $p^{n-1-k}$. -/
theorem natCard_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    Nat.card ↥(lowerCentralSeries (⊤ : Subgroup G) k) = p ^ (n - 1 - k) := by
  have hn : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  have hk_eq : k = n - 1 - (n - 1 - k) := by omega
  nth_rw 1 [hk_eq]
  rw [← hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
    hG.natCard_upperCentralSeries hcard (by omega)]

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime), the commutator subgroup $[G, G]$
has exact order $p^{n-2}$. -/
theorem natCard_commutator (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) : Nat.card ↥(commutator G) = p ^ (n - 2) := by
  have hn : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  rw [← Subgroup.top_lowerCentralSeries_one, hG.natCard_lowerCentralSeries hcard le_rfl (by omega),
    Nat.sub_sub]

/-- In a maximal-class $p$-group $G$ ($p$ prime), the abelianization quotient $G / [G, G]$ has
exact order $p^2$. -/
theorem natCard_quotient_commutator (hG : IsMaximalClassPGroup p G) :
    Nat.card (G ⧸ commutator G) = p ^ 2 := by
  have : Finite G := hG.finite
  obtain ⟨n, hn, hcard, -⟩ := id hG
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)
  rw [hcard, hG.natCard_commutator hcard,
    show p ^ n = p ^ 2 * p ^ (n - 2) by rw [← pow_add, Nat.add_sub_of_le (by omega)]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) hmul.symm

/-- In a maximal-class $p$-group $G$ ($p$ prime), $[G : [G, G]] = p^2$. -/
theorem index_commutator (hG : IsMaximalClassPGroup p G) : (commutator G).index = p ^ 2 :=
  (commutator G).index_eq_card.trans hG.natCard_quotient_commutator

/-- In a maximal-class $p$-group $G$ ($p$ prime), the Frattini subgroup coincides with the
commutator subgroup: $\Phi(G) = [G, G]$. -/
theorem frattini_eq_commutator (hG : IsMaximalClassPGroup p G) : frattini G = commutator G := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hnot_cyc : ¬ IsCyclic G := fun hcyc ↦ hG.not_isMulCommutative hcyc.isMulCommutative
  have hidx_gt : p < (frattini G).index := by
    have hnot_le := mt hG.isPGroup.isCyclic_iff_index_frattini_le.mpr hnot_cyc
    omega
  rw [hG.isPGroup.index_frattini_eq_pow_rank] at hidx_gt
  have hrank : 2 ≤ Group.rank G := by
    by_contra hlt
    have hle1 : Group.rank G ≤ 1 := by omega
    have hpow := Nat.pow_le_pow_right hp.pos hle1
    rw [pow_one] at hpow
    omega
  have hidx_ge : p ^ 2 ≤ (frattini G).index := by
    rw [hG.isPGroup.index_frattini_eq_pow_rank]
    exact Nat.pow_le_pow_right hp.pos hrank
  have hmul_frat := (frattini G).card_mul_index
  have hmul_comm := (commutator G).card_mul_index
  rw [hG.index_commutator] at hmul_comm
  have hcard_le : Nat.card ↥(frattini G) ≤ Nat.card ↥(commutator G) := by
    have hprod : Nat.card ↥(frattini G) * p ^ 2 ≤ Nat.card ↥(commutator G) * p ^ 2 :=
      calc
        Nat.card ↥(frattini G) * p ^ 2 ≤ Nat.card ↥(frattini G) * (frattini G).index :=
          Nat.mul_le_mul_left _ hidx_ge
        _ = Nat.card ↥(commutator G) * p ^ 2 := hmul_frat.trans hmul_comm.symm
    exact Nat.le_of_mul_le_mul_right hprod (pow_pos hp.pos 2)
  exact (Subgroup.eq_of_le_of_card_ge hG.isPGroup.commutator_le_frattini hcard_le).symm

/-- Every maximal-class $p$-group $G$ ($p$ prime) has generator rank $\mathrm{rank}(G) = 2$. -/
theorem rank_eq_two [Group.FG G] (hG : IsMaximalClassPGroup p G) : Group.rank G = 2 := by
  have : Finite G := hG.finite
  have hidx := hG.isPGroup.index_frattini_eq_pow_rank
  rw [hG.frattini_eq_commutator, hG.index_commutator] at hidx
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hidx).symm

/-- `Group.FG`-free form of `IsMaximalClassPGroup.rank_eq_two` evaluated at `hG.fg`. -/
theorem rank_eq_two' (hG : IsMaximalClassPGroup p G) : @Group.rank G _ hG.fg = 2 :=
  @rank_eq_two p _ G _ hG.fg hG

end CentralQuotientAndSeries

end IsMaximalClassPGroup

/-! ### 4. Dihedral $2$-Groups, Heisenberg $p$-Groups, and Non-Maximal-Class Separation -/

namespace DihedralGroup

private lemma r_mul_mem_zpowers_r {n : ℕ} (a t : ZMod n) :
    r (a * t) ∈ Subgroup.zpowers (r a) :=
  Subgroup.mem_zpowers_iff.mpr ⟨ZMod.cast t, by rw [r_zpow, ZMod.intCast_zmod_cast]⟩

private lemma commutator_zpowers_r_top {n : ℕ} (a : ZMod n) :
    ⁅Subgroup.zpowers (r a), (⊤ : Subgroup (DihedralGroup n))⁆ =
      Subgroup.zpowers (r (2 * a)) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x hx y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [r_zpow]
    rcases y with j | j
    · have h1 : ⁅r (a * (z : ZMod n)), r j⁆ = 1 := by
        simp only [commutatorElement_def, r_mul_r, inv_r, one_def, r.injEq]
        ring
      rw [h1]
      exact one_mem _
    · have h2 : ⁅r (a * (z : ZMod n)), sr j⁆ = r ((2 * a) * (z : ZMod n)) := by
        simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr, r.injEq]
        ring
      rw [h2]
      exact r_mul_mem_zpowers_r (2 * a) (z : ZMod n)
  · have hcomm : ⁅r a, sr (0 : ZMod n)⁆ = r (2 * a) := by
      simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr, r.injEq]
      ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers _) (Subgroup.mem_top _)

/-- For every $n \in \mathbb{N}$ (including the infinite dihedral group at $n = 0$), the commutator
subgroup of `DihedralGroup n` is generated by `r 2`. -/
theorem commutator_eq_zpowers_r_two (n : ℕ) :
    commutator (DihedralGroup n) = Subgroup.zpowers (r 2) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x _ y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · rcases x with i | i <;> rcases y with j | j
    · have h : ⁅r i, r j⁆ = r (2 * 0) := by
        simp only [commutatorElement_def, r_mul_r, inv_r, r.injEq]; ring
      exact h ▸ r_mul_mem_zpowers_r 2 0
    · have h : ⁅r i, sr j⁆ = r (2 * i) := by
        simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr, r.injEq]
        ring
      exact h ▸ r_mul_mem_zpowers_r 2 i
    · have h : ⁅sr i, r j⁆ = r (2 * (-j)) := by
        simp only [commutatorElement_def, sr_mul_r, inv_sr, inv_r, sr_mul_sr, r_mul_r, r.injEq]
        ring
      exact h ▸ r_mul_mem_zpowers_r 2 (-j)
    · have h : ⁅sr i, sr j⁆ = r (2 * (j - i)) := by
        simp only [commutatorElement_def, sr_mul_sr, inv_sr, r_mul_sr, r.injEq]; ring
      exact h ▸ r_mul_mem_zpowers_r 2 (j - i)
  · have hcomm : ⁅r (1 : ZMod n), sr (0 : ZMod n)⁆ = r 2 := by
      simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr, r.injEq]
      ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For every $n \in \mathbb{N}$ and $k \ge 1$, the $k$-th term of the lower central series of
`DihedralGroup n` is generated by `r ((2 : ZMod n) ^ k)`. -/
theorem lowerCentralSeries_top_eq_zpowers_r_two_pow {n k : ℕ} (hk : 1 ≤ k) :
    lowerCentralSeries (⊤ : Subgroup (DihedralGroup n)) k =
      Subgroup.zpowers (r ((2 : ZMod n) ^ k)) := by
  refine Nat.le_induction ?_ (fun j _ ih ↦ ?_) k hk
  · rw [Subgroup.top_lowerCentralSeries_one, pow_one, commutator_eq_zpowers_r_two]
  · rw [Subgroup.lowerCentralSeries_succ, ih, pow_succ', commutator_zpowers_r_top]

end DihedralGroup

section Witnesses

/-- For every $m \ge 2$, the dihedral $2$-group `DihedralGroup (2 ^ m)` of order $2^{m+1}$ has
nilpotency class $m$. -/
theorem nilpotencyClass_dihedralGroup_two_pow {m : ℕ} (hm : 2 ≤ m) :
    Group.nilpotencyClass (DihedralGroup (2 ^ m)) = m := by
  have hbot : lowerCentralSeries (⊤ : Subgroup (DihedralGroup (2 ^ m))) m = ⊥ := by
    rw [DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (by omega),
      show ((2 : ZMod (2 ^ m)) ^ m) = 0 by norm_cast; exact ZMod.natCast_self (2 ^ m),
      DihedralGroup.r_zero, Subgroup.zpowers_one_eq_bot]
  have : Group.IsNilpotent (DihedralGroup (2 ^ m)) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m, hbot⟩
  have hle : Group.nilpotencyClass (DihedralGroup (2 ^ m)) ≤ m :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (DihedralGroup (2 ^ m)) ≤ m - 1 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (by omega), Subgroup.zpowers_eq_bot,
      DihedralGroup.one_def, DihedralGroup.r.injEq]
    intro hzero
    have hdvd : 2 ^ m ∣ 2 ^ (m - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact_mod_cast hzero
    have hmle : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  omega

/-- For every $m \ge 2$, `DihedralGroup (2 ^ m)` is a maximal-class $2$-group of order $2^{m+1}$. -/
theorem isMaximalClassPGroup_two_dihedralGroup_two_pow {m : ℕ} (hm : 2 ≤ m) :
    IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) :=
  ⟨m + 1, by omega, by rw [DihedralGroup.nat_card, pow_succ'],
    nilpotencyClass_dihedralGroup_two_pow hm⟩

/-- For every prime $p$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` of order $p^3$ is
a maximal-class $p$-group. -/
theorem isMaximalClassPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p)) := by
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  refine (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr
    fun hcomm ↦ ?_
  have hz := congrArg TauCeti.HeisenbergGroup.z
    (mul_comm' (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ⟨0, 1, 0⟩)
  simp only [TauCeti.HeisenbergGroup.mul_z, zero_add, mul_one, mul_zero] at hz
  exact one_ne_zero hz

/-- For any $p \in \mathbb{N}$, `TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` has
cardinality $p^4$ (taking the value $0 = 0^4$ at $p = 0$). -/
theorem natCard_heisenbergGroup_prod_zmod {p : ℕ} :
    Nat.card (TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)) = p ^ 4 := by
  rw [Nat.card_prod, TauCeti.HeisenbergGroup.card_eq, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]
  ring

/-- For any $p \in \mathbb{N}$, `TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` is a
$p$-group. -/
theorem isPGroup_heisenbergGroup_prod_zmod {p : ℕ} :
    IsPGroup p (TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)) :=
  IsPGroup.of_card natCard_heisenbergGroup_prod_zmod

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` is
noncommutative. -/
theorem not_isMulCommutative_heisenbergGroup_prod_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)) := by
  intro hcomm
  have h := congrArg (fun u ↦ u.1.z)
    (mul_comm' ((⟨1, 0, 0⟩, 1) : TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p))
      (⟨0, 1, 0⟩, 1))
  simp only [Prod.fst_mul, TauCeti.HeisenbergGroup.mul_z, zero_add, mul_one, mul_zero] at h
  exact one_ne_zero h

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` has
nilpotency class $2$. -/
theorem nilpotencyClass_heisenbergGroup_prod_zmod {p : ℕ} [Fact p.Prime] :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)) = 2 := by
  have hH : IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
    isMaximalClassPGroup_heisenbergGroup_zmod
  have : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod p)) := hH.isNilpotent
  have hclH : Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod p)) = 2 :=
    hH.nilpotencyClass_eq_of_natCard_eq_pow
      (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])
  have hclZ : Group.nilpotencyClass (Multiplicative (ZMod p)) ≤ 1 :=
    CommGroup.nilpotencyClass_le_one
  rw [Group.nilpotencyClass_prod, hclH]
  omega

/-- Separation witness: for every prime $p$,
`TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)` is a noncommutative $p$-group of order
$p^4$ that does not have maximal nilpotency class. -/
theorem not_isMaximalClassPGroup_heisenbergGroup_prod_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p) × Multiplicative (ZMod p)) := by
  intro hmax
  have hcl := hmax.nilpotencyClass_eq_of_natCard_eq_pow natCard_heisenbergGroup_prod_zmod
  rw [nilpotencyClass_heisenbergGroup_prod_zmod] at hcl
  omega

end Witnesses

end
