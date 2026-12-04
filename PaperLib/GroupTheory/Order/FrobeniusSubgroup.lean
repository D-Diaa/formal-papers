module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.Meta.Megatheorem

/-!
# Subgroup Realizations of Power-Solution Loci and the Iiyori–Yamaki Theorem

This module develops the subgroup realization theory for power-solution loci
$S_n(G) = \{x \in G \mid x^n = 1\}$ (`Monoid.powSolSet n G`), complementing the counting theory
in `PaperLib.GroupTheory.Order.FrobeniusCount`:

1. **Structural API for subgroup realizations (under standard Lean axioms)**:
   multiplicative-closure equivalence (`Group.exists_subgroup_coe_eq_powSolSet_iff_mul_mem`),
   uniqueness (`Subgroup.eq_of_coe_eq_powSolSet`), characteristicity and normality
   (`Subgroup.characteristic_of_coe_eq_powSolSet`, `Subgroup.normal_of_coe_eq_powSolSet`),
   `MulEquiv` transport (`MulEquiv.map_eq_of_coe_eq_powSolSet`), exact cardinality and index
   formulas, and when $\gcd(n, |G| / n) = 1$, the normal Hall property, $\pi$-core identity
   $H = O_\pi(G)$, $\pi$-subgroup containment, and Schur–Zassenhaus complement existence.
2. **Unconditional base cases (under standard Lean axioms)**:
   characteristic power-solution subgroups for arbitrary (possibly infinite) commutative groups
   (`IsMulCommutative.powSolSubgroup`), finite groups admitting a subgroup of order $n$
   (`Group.exists_subgroup_coe_eq_powSolSet_of_exists_card_eq`), finite nilpotent groups
   (`Group.IsNilpotent.exists_subgroup_coe_eq_powSolSet`), finite $p$-groups
   (`IsPGroup.exists_subgroup_coe_eq_powSolSet`), and the boundary exponents $n = 1$ and
   $n = |G|$.
3. **Canonical Iiyori–Yamaki megatheorem and `@[megatheorem_corollary]` `powSolSubgroup` API**:
   Frobenius's 1895 subgroup conjecture proved by N. Iiyori and H. Yamaki (1991/1993) via CFSG
   (`Group.exists_subgroup_coe_eq_powSolSet`), together with the canonical subgroup
   `Group.powSolSubgroup` and its characteristic, normal, Hall, $\pi$-core, and splitting
   corollaries.
4. **Non-abelian nilpotent witness and sharpness counterexamples (under standard Lean axioms)**:
   the quaternion group `QuaternionGroup 2` ($Q_8$) at $n = 2$, and sharpness counterexamples
   on `Equiv.Perm (Fin 3)` ($S_3$) at $n = 4 \nmid 6$ and $n = 2 \mid 6$.

## Main declarations

- `Group.exists_subgroup_coe_eq_powSolSet_iff_mul_mem`, `Subgroup.eq_of_coe_eq_powSolSet`,
  `Subgroup.characteristic_of_coe_eq_powSolSet`, `Subgroup.normal_of_coe_eq_powSolSet`,
  `MulEquiv.map_eq_of_coe_eq_powSolSet`, `Subgroup.natCard_of_coe_eq_powSolSet`,
  `Subgroup.index_of_coe_eq_powSolSet`, `Subgroup.isHallSubgroup_of_coe_eq_powSolSet`,
  `Subgroup.isHallPiSubgroup_of_coe_eq_powSolSet`, `Subgroup.le_of_coe_eq_powSolSet_of_isPiGroup`,
  `Subgroup.eq_piCore_of_coe_eq_powSolSet`,
  `Subgroup.exists_right_complement'_of_coe_eq_powSolSet`.
- `IsMulCommutative.powSolSubgroup`, `IsMulCommutative.powSolSubgroup_def`,
  `IsMulCommutative.coe_powSolSubgroup`, `IsMulCommutative.mem_powSolSubgroup_iff`,
  `IsMulCommutative.instCharacteristicPowSolSubgroup`,
  `IsMulCommutative.exists_subgroup_coe_eq_powSolSet`.
- `Group.exists_subgroup_coe_eq_powSolSet_of_exists_card_eq`,
  `Group.IsNilpotent.exists_subgroup_coe_eq_powSolSet`,
  `IsPGroup.exists_subgroup_coe_eq_powSolSet`, `Group.coe_bot_eq_powSolSet_one`,
  `Group.coe_top_eq_powSolSet_natCard`.
- `Group.exists_subgroup_coe_eq_powSolSet` (canonical `megatheorem`), `Group.powSolSubgroup`,
  `Group.powSolSubgroup_def`, `Group.coe_powSolSubgroup`, `Group.mem_powSolSubgroup_iff`,
  `Group.characteristic_powSolSubgroup`, `Group.normal_powSolSubgroup`,
  `Group.natCard_powSolSubgroup`, `Group.index_powSolSubgroup`,
  `Group.isHallSubgroup_powSolSubgroup`, `Group.isHallPiSubgroup_powSolSubgroup`,
  `Group.eq_piCore_powSolSubgroup`, `Group.exists_right_complement'_powSolSubgroup`.
- `QuaternionGroup.witness_powSolSubgroup_two`,
  `Equiv.Perm.not_exists_subgroup_coe_eq_powSolSet_four_fin_three`,
  `Equiv.Perm.not_exists_subgroup_coe_eq_powSolSet_two_fin_three`.
-/

@[expose] public section

/-! ### 1. Structural API for Subgroup Realizations of $S_n(G)$ -/

section SubgroupStructure

/-- A power-solution locus $S_n(G)$ is the underlying set of a subgroup of $G$ if and only if
$S_n(G)$ is closed under multiplication. -/
theorem Group.exists_subgroup_coe_eq_powSolSet_iff_mul_mem {G : Type*} [Group G] (n : ℕ) :
    (∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G) ↔
      ∀ x y : G, x ^ n = 1 → y ^ n = 1 → (x * y) ^ n = 1 := by
  refine ⟨fun ⟨H, hH⟩ x y hx hy ↦ ?_, fun hmul ↦ ?_⟩
  · have hxH : x ∈ H := by rw [← SetLike.mem_coe, hH, Monoid.mem_powSolSet_iff]; exact hx
    have hyH : y ∈ H := by rw [← SetLike.mem_coe, hH, Monoid.mem_powSolSet_iff]; exact hy
    have hxyH : x * y ∈ H := H.mul_mem hxH hyH
    rw [← SetLike.mem_coe, hH, Monoid.mem_powSolSet_iff] at hxyH
    exact hxyH
  · refine ⟨{
      carrier := Monoid.powSolSet n G
      one_mem' := one_pow n
      mul_mem' := fun hx hy ↦ hmul _ _ hx hy
      inv_mem' := fun hx ↦ by rw [Monoid.mem_powSolSet_iff, inv_pow, hx, inv_one] }, rfl⟩

/-- Uniqueness of subgroup realization: any two subgroups of $G$ having underlying set $S_n(G)$
are equal. -/
theorem Subgroup.eq_of_coe_eq_powSolSet {G : Type*} [Group G] {n : ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : (H₁ : Set G) = Monoid.powSolSet n G) (h₂ : (H₂ : Set G) = Monoid.powSolSet n G) :
    H₁ = H₂ :=
  SetLike.coe_injective (h₁.trans h₂.symm)

/-- Any subgroup of $G$ whose underlying set is $S_n(G)$ is characteristic in $G$. -/
theorem Subgroup.characteristic_of_coe_eq_powSolSet {G : Type*} [Group G] {n : ℕ} {H : Subgroup G}
    (hH : (H : Set G) = Monoid.powSolSet n G) : H.Characteristic := by
  refine Subgroup.characteristic_iff_comap_eq.mpr fun φ ↦ ?_
  ext x
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, ← SetLike.mem_coe, hH,
    Monoid.mem_powSolSet_iff, ← map_pow, map_eq_one_iff _ φ.injective, ← Monoid.mem_powSolSet_iff,
    ← hH, SetLike.mem_coe]

/-- Any subgroup of $G$ whose underlying set is $S_n(G)$ is normal in $G$. -/
theorem Subgroup.normal_of_coe_eq_powSolSet {G : Type*} [Group G] {n : ℕ} {H : Subgroup G}
    (hH : (H : Set G) = Monoid.powSolSet n G) : H.Normal :=
  @Subgroup.normal_of_characteristic G _ H (Subgroup.characteristic_of_coe_eq_powSolSet hH)

/-- Multiplicative equivalences transport subgroup realizations of $S_n$: if $H_1 \le G_1$ and
$H_2 \le G_2$ realize $S_n(G_1)$ and $S_n(G_2)$, then $e(H_1) = H_2$. -/
theorem MulEquiv.map_eq_of_coe_eq_powSolSet {G₁ G₂ : Type*} [Group G₁] [Group G₂] {n : ℕ}
    (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (h₁ : (H₁ : Set G₁) = Monoid.powSolSet n G₁) (h₂ : (H₂ : Set G₂) = Monoid.powSolSet n G₂) :
    H₁.map e.toMonoidHom = H₂ := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, h₁, MulEquiv.coe_toMonoidHom, e.image_powSolSet, h₂]

/-- If $H \le G$ has underlying set $S_n(G)$, then $|H| = |S_n(G)|$. -/
theorem Subgroup.natCard_of_coe_eq_powSolSet {G : Type*} [Group G] {n : ℕ} {H : Subgroup G}
    (hH : (H : Set G) = Monoid.powSolSet n G) :
    Nat.card H = Nat.card (Monoid.powSolSet n G) := by
  rw [← SetLike.coe_sort_coe, hH]

/-- If $G$ is finite, $H \le G$ has underlying set $S_n(G)$, and $|S_n(G)| = n$, then
$[G : H] = |G| / n$. -/
theorem Subgroup.index_of_coe_eq_powSolSet {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    H.index = Nat.card G / n := by
  have hHcard : Nat.card H = n := (Subgroup.natCard_of_coe_eq_powSolSet hH).trans hcard
  have hpos : 0 < n := hHcard ▸ Nat.card_pos
  have hmul : n * H.index = Nat.card G := by
    rw [← hHcard]
    exact Subgroup.card_mul_index H
  exact (Nat.mul_div_right H.index hpos).symm.trans (congrArg (· / n) hmul)

/-- In a finite group $G$, if $H \le G$ has underlying set $S_n(G)$ with $|S_n(G)| = n$ and
$\gcd(n, |G| / n) = 1$, then $H$ is a Hall subgroup of $G$. -/
theorem Subgroup.isHallSubgroup_of_coe_eq_powSolSet {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) (hcop : Nat.Coprime n (Nat.card G / n)) :
    H.IsHallSubgroup := by
  rw [Subgroup.isHallSubgroup_iff_of_finite, (Subgroup.natCard_of_coe_eq_powSolSet hH).trans hcard,
    Subgroup.index_of_coe_eq_powSolSet hH hcard]
  exact hcop

/-- In a finite group $G$, if $H \le G$ has underlying set $S_n(G)$ with $|S_n(G)| = n$ and
$\gcd(n, |G| / n) = 1$, then $H$ is a Hall $\{p \mid p \mid n\}$-subgroup of $G$. -/
theorem Subgroup.isHallPiSubgroup_of_coe_eq_powSolSet {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) (hcop : Nat.Coprime n (Nat.card G / n)) :
    H.IsHallPiSubgroup {p : ℕ | p ∣ n} := by
  have hhall : H.IsHallSubgroup := Subgroup.isHallSubgroup_of_coe_eq_powSolSet hH hcard hcop
  have hHcard : Nat.card H = n := (Subgroup.natCard_of_coe_eq_powSolSet hH).trans hcard
  simpa [hHcard] using hhall.isHallPiSubgroup_setOf_dvd

/-- If $G$ is finite, $H \le G$ realizes $S_n(G)$ with $|S_n(G)| = n$ and $\gcd(n, |G|/n) = 1$,
then every $\{p \mid p \mid n\}$-subgroup $K \le G$ is contained in $H$. -/
theorem Subgroup.le_of_coe_eq_powSolSet_of_isPiGroup {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H K : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) (hcop : Nat.Coprime n (Nat.card G / n))
    (hK : IsPiGroup {p : ℕ | p ∣ n} K) : K ≤ H := by
  let _ : H.Normal := Subgroup.normal_of_coe_eq_powSolSet hH
  have hhall : H.IsHallPiSubgroup {p : ℕ | p ∣ n} :=
    Subgroup.isHallPiSubgroup_of_coe_eq_powSolSet hH hcard hcop
  intro x hx
  have hdvd_ord : orderOf (QuotientGroup.mk' H x) ∣ orderOf x :=
    orderOf_map_dvd (QuotientGroup.mk' H) x
  have hdvd_idx : orderOf (QuotientGroup.mk' H x) ∣ H.index := by
    rw [Subgroup.index_eq_card]
    exact _root_.orderOf_dvd_natCard (QuotientGroup.mk' H x)
  have hcop_ord : Nat.Coprime (orderOf x) H.index := by
    refine Nat.coprime_of_dvd fun p hp hpx hpidx ↦ ?_
    have hpK : p ∣ orderOf (⟨x, hx⟩ : K) := by rwa [Subgroup.orderOf_mk]
    exact hhall.not_dvd_index hp (hK.mem_of_prime_dvd_orderOf hp hpK) hpidx
  have hdvd_one : orderOf (QuotientGroup.mk' H x) ∣ 1 :=
    hcop_ord.gcd_eq_one ▸ Nat.dvd_gcd hdvd_ord hdvd_idx
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd_one))

/-- In a finite group $G$, if $H \le G$ has underlying set $S_n(G)$ with $|S_n(G)| = n$ and
$\gcd(n, |G| / n) = 1$, then $H$ equals the $\pi$-core $O_\pi(G)$ for
$\pi = \{p \in \mathbb{N} \mid p \mid n\}$. -/
theorem Subgroup.eq_piCore_of_coe_eq_powSolSet {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) (hcop : Nat.Coprime n (Nat.card G / n)) :
    H = Subgroup.piCore {p : ℕ | p ∣ n} G := by
  let _ : H.Normal := Subgroup.normal_of_coe_eq_powSolSet hH
  have hhall : H.IsHallPiSubgroup {p : ℕ | p ∣ n} :=
    Subgroup.isHallPiSubgroup_of_coe_eq_powSolSet hH hcard hcop
  refine le_antisymm (Subgroup.le_piCore_of_isPiGroup hhall.isPiGroup) ?_
  exact Subgroup.le_of_coe_eq_powSolSet_of_isPiGroup hH hcard hcop
    (Subgroup.isPiGroup_piCore {p : ℕ | p ∣ n} G)

/-- In a finite group $G$, if $H \le G$ has underlying set $S_n(G)$ with $|S_n(G)| = n$ and
$\gcd(n, |G| / n) = 1$, then $H$ admits a subgroup complement $K \le G$. -/
theorem Subgroup.exists_right_complement'_of_coe_eq_powSolSet {G : Type*} [Group G] [Finite G]
    {n : ℕ} {H : Subgroup G} (hH : (H : Set G) = Monoid.powSolSet n G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) (hcop : Nat.Coprime n (Nat.card G / n)) :
    ∃ K : Subgroup G, H.IsComplement' K := by
  let _ : H.Normal := Subgroup.normal_of_coe_eq_powSolSet hH
  have hcopH : Nat.Coprime (Nat.card H) H.index := by
    rw [(Subgroup.natCard_of_coe_eq_powSolSet hH).trans hcard,
      Subgroup.index_of_coe_eq_powSolSet hH hcard]
    exact hcop
  exact Subgroup.exists_right_complement'_of_coprime hcopH

end SubgroupStructure

/-! ### 2. Unconditional Realizations under standard Lean axioms -/

section CommutativeRealization

namespace IsMulCommutative

/-- In any commutative group $G$ (not necessarily finite) and for any $n \in \mathbb{N}$, the
power-solution locus $S_n(G) = \{x \in G \mid x^n = 1\}$ forms a subgroup of $G$. -/
def powSolSubgroup (n : ℕ) (G : Type*) [Group G] [IsMulCommutative G] : Subgroup G where
  carrier := Monoid.powSolSet n G
  one_mem' := one_pow n
  mul_mem' {x y} hx hy := by
    rw [Monoid.mem_powSolSet_iff] at hx hy ⊢
    rw [(Commute.mul_pow (IsMulCommutative.is_comm.comm x y)), hx, hy, one_mul]
  inv_mem' {x} hx := by
    rw [Monoid.mem_powSolSet_iff] at hx ⊢
    rw [inv_pow, hx, inv_one]

/-- Definitional expansion of `IsMulCommutative.powSolSubgroup`. -/
theorem powSolSubgroup_def (n : ℕ) (G : Type*) [Group G] [IsMulCommutative G] :
    (powSolSubgroup n G : Set G) = Monoid.powSolSet n G := rfl

/-- Underlying set of `IsMulCommutative.powSolSubgroup n G`. -/
@[simp]
theorem coe_powSolSubgroup (n : ℕ) (G : Type*) [Group G] [IsMulCommutative G] :
    (powSolSubgroup n G : Set G) = Monoid.powSolSet n G := rfl

/-- Membership characterization for `IsMulCommutative.powSolSubgroup`. -/
@[simp, grind =]
theorem mem_powSolSubgroup_iff {G : Type*} [Group G] [IsMulCommutative G] {n : ℕ} {x : G} :
    x ∈ powSolSubgroup n G ↔ x ^ n = 1 := Iff.rfl

/-- `IsMulCommutative.powSolSubgroup n G` is a characteristic subgroup of $G$. -/
instance instCharacteristicPowSolSubgroup (n : ℕ) (G : Type*) [Group G] [IsMulCommutative G] :
    (powSolSubgroup n G).Characteristic :=
  Subgroup.characteristic_of_coe_eq_powSolSet (coe_powSolSubgroup n G)

/-- Every commutative group $G$ unconditionally admits a subgroup realizing $S_n(G)$ for every
$n \in \mathbb{N}$. -/
theorem exists_subgroup_coe_eq_powSolSet (n : ℕ) (G : Type*) [Group G] [IsMulCommutative G] :
    ∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G :=
  ⟨powSolSubgroup n G, coe_powSolSubgroup n G⟩

end IsMulCommutative

end CommutativeRealization

section FiniteSubgroupAndNilpotent

/-- In any finite group $G$, if $G$ admits at least one subgroup of cardinality $n$ and
$|S_n(G)| = n$, then $S_n(G)$ is the underlying set of a subgroup of $G$. -/
theorem Group.exists_subgroup_coe_eq_powSolSet_of_exists_card_eq {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hH : ∃ K : Subgroup G, Nat.card K = n)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    ∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G := by
  obtain ⟨K, hK⟩ := hH
  have hsub : (K : Set G) ⊆ Monoid.powSolSet n G := by
    intro x hx
    rw [Monoid.mem_powSolSet_iff, ← hK]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
  have hKcard : (K : Set G).ncard = n := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hK]
  have hScard : (Monoid.powSolSet n G).ncard = n := by
    rw [← Nat.card_coe_set_eq, hcard]
  have heq : (K : Set G) = Monoid.powSolSet n G :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hKcard, hScard]) (Set.toFinite _)
  exact ⟨K, heq⟩

/-- **Finite nilpotent case (unconditional)**: in any finite nilpotent group $G$, if $n \mid |G|$
and $|S_n(G)| = n$, then $S_n(G)$ is the underlying set of a subgroup of $G$. -/
theorem Group.IsNilpotent.exists_subgroup_coe_eq_powSolSet {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {n : ℕ} (hdvd : n ∣ Nat.card G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    ∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G := by
  obtain ⟨K, hK, _⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hdvd
  exact Group.exists_subgroup_coe_eq_powSolSet_of_exists_card_eq ⟨K, hK⟩ hcard

/-- **Finite $p$-group case (unconditional)**: in any finite $p$-group $G$ ($p$ prime), if
$n \mid |G|$ and $|S_n(G)| = n$, then $S_n(G)$ is the underlying set of a subgroup of $G$. -/
theorem IsPGroup.exists_subgroup_coe_eq_powSolSet {G : Type*} [Group G] [Finite G]
    {p n : ℕ} [Fact p.Prime] (hP : IsPGroup p G) (hdvd : n ∣ Nat.card G)
    (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    ∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G := by
  have _ : Group.IsNilpotent G := hP.isNilpotent
  exact Group.IsNilpotent.exists_subgroup_coe_eq_powSolSet hdvd hcard

/-- Boundary exponent $n = 1$: the trivial subgroup $\bot \le G$ realizes $S_1(G)$ in every
group $G$. -/
theorem Group.coe_bot_eq_powSolSet_one (G : Type*) [Group G] :
    ((⊥ : Subgroup G) : Set G) = Monoid.powSolSet 1 G := by
  rw [Monoid.powSolSet_one, Subgroup.coe_bot]

/-- Boundary exponent $n = |G|$: the whole subgroup $\top \le G$ realizes $S_{|G|}(G)$ in every
group $G$ (including infinite groups, where `Nat.card G = 0` and $S_0(G) = G$). -/
theorem Group.coe_top_eq_powSolSet_natCard (G : Type*) [Group G] :
    ((⊤ : Subgroup G) : Set G) = Monoid.powSolSet (Nat.card G) G := by
  by_cases hfin : Finite G
  · ext x
    simp [Monoid.mem_powSolSet_iff, pow_card_eq_one']
  · have _ : Infinite G := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite, Monoid.powSolSet_zero, Subgroup.coe_top]

end FiniteSubgroupAndNilpotent

/-! ### 3. Canonical Iiyori–Yamaki Megatheorem and `powSolSubgroup` API -/

section IiyoriYamakiMegatheorem

universe u

/-- **Iiyori–Yamaki Theorem (Frobenius's 1895 Conjecture)**: in any finite group $G$, if
$n \mid |G|$ and $|S_n(G)| = |\{x \in G \mid x^n = 1\}| = n$, then $S_n(G)$ is the underlying set
of a subgroup of $G$.

References: N. Iiyori and H. Yamaki, *On a conjecture of Frobenius*, Bull. Amer. Math. Soc.
(N.S.) **25** (1991), 413–416, Theorem; N. Iiyori and H. Yamaki, *Prime graph components of the
simple groups of Lie type over the field of even characteristic*, J. Algebra **155** (1993),
335–343. -/
megatheorem Group.exists_subgroup_coe_eq_powSolSet {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    ∃ H : Subgroup G, (H : Set G) = Monoid.powSolSet n G

/-- The canonical subgroup of $G$ whose underlying set is $S_n(G) = \{x \in G \mid x^n = 1\}$,
obtained from the Iiyori–Yamaki theorem whenever $n \mid |G|$ and $|S_n(G)| = n$. -/
@[megatheorem_corollary]
def Group.powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    Subgroup G where
  carrier := Monoid.powSolSet n G
  one_mem' := one_pow n
  mul_mem' {x y} hx hy := by
    obtain ⟨H, hH⟩ := Group.exists_subgroup_coe_eq_powSolSet hdvd hcard
    rw [← hH] at hx hy ⊢
    exact H.mul_mem hx hy
  inv_mem' {x} hx := by
    rw [Monoid.mem_powSolSet_iff, inv_pow, hx, inv_one]

attribute [megatheorem_corollary] Group.powSolSubgroup.congr_simp

/-- Definitional expansion of `Group.powSolSubgroup`. -/
@[megatheorem_corollary]
theorem Group.powSolSubgroup_def {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    (Group.powSolSubgroup hdvd hcard : Set G) = Monoid.powSolSet n G :=
  rfl

/-- Underlying set of `Group.powSolSubgroup hdvd hcard`. -/
@[simp, megatheorem_corollary]
theorem Group.coe_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    (Group.powSolSubgroup hdvd hcard : Set G) = Monoid.powSolSet n G :=
  rfl

/-- Membership characterization for `Group.powSolSubgroup`. -/
@[simp, grind =, megatheorem_corollary]
theorem Group.mem_powSolSubgroup_iff {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) (x : G) :
    x ∈ Group.powSolSubgroup hdvd hcard ↔ x ^ n = 1 :=
  Iff.rfl

/-- The Frobenius subgroup `Group.powSolSubgroup hdvd hcard` is characteristic in $G$. -/
@[megatheorem_corollary]
theorem Group.characteristic_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    (Group.powSolSubgroup hdvd hcard).Characteristic :=
  Subgroup.characteristic_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard)

/-- The Frobenius subgroup `Group.powSolSubgroup hdvd hcard` is normal in $G$. -/
@[megatheorem_corollary]
theorem Group.normal_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    (Group.powSolSubgroup hdvd hcard).Normal :=
  Subgroup.normal_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard)

/-- The Frobenius subgroup `Group.powSolSubgroup hdvd hcard` has cardinality $n$. -/
@[megatheorem_corollary]
theorem Group.natCard_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    Nat.card (Group.powSolSubgroup hdvd hcard) = n :=
  (Subgroup.natCard_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard)).trans hcard

/-- The Frobenius subgroup `Group.powSolSubgroup hdvd hcard` has index $|G| / n$ in $G$. -/
@[megatheorem_corollary]
theorem Group.index_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n) :
    (Group.powSolSubgroup hdvd hcard).index = Nat.card G / n :=
  Subgroup.index_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard) hcard

/-- When $\gcd(n, |G| / n) = 1$, `Group.powSolSubgroup hdvd hcard` is a Hall subgroup of $G$. -/
@[megatheorem_corollary]
theorem Group.isHallSubgroup_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n)
    (hcop : Nat.Coprime n (Nat.card G / n)) :
    (Group.powSolSubgroup hdvd hcard).IsHallSubgroup :=
  Subgroup.isHallSubgroup_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard) hcard hcop

/-- When $\gcd(n, |G| / n) = 1$, `Group.powSolSubgroup hdvd hcard` is a Hall
$\{p \mid p \mid n\}$-subgroup of $G$. -/
@[megatheorem_corollary]
theorem Group.isHallPiSubgroup_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n)
    (hcop : Nat.Coprime n (Nat.card G / n)) :
    (Group.powSolSubgroup hdvd hcard).IsHallPiSubgroup {p : ℕ | p ∣ n} :=
  Subgroup.isHallPiSubgroup_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard) hcard hcop

/-- When $\gcd(n, |G| / n) = 1$, `Group.powSolSubgroup hdvd hcard` coincides with the $\pi$-core
$O_\pi(G)$ for $\pi = \{p \in \mathbb{N} \mid p \mid n\}$. -/
@[megatheorem_corollary]
theorem Group.eq_piCore_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n)
    (hcop : Nat.Coprime n (Nat.card G / n)) :
    Group.powSolSubgroup hdvd hcard = Subgroup.piCore {p : ℕ | p ∣ n} G :=
  Subgroup.eq_piCore_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard) hcard hcop

/-- When $\gcd(n, |G| / n) = 1$, `Group.powSolSubgroup hdvd hcard` admits a subgroup complement
in $G$. -/
@[megatheorem_corollary]
theorem Group.exists_right_complement'_powSolSubgroup {G : Type u} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card (Monoid.powSolSet n G) = n)
    (hcop : Nat.Coprime n (Nat.card G / n)) :
    ∃ K : Subgroup G, (Group.powSolSubgroup hdvd hcard).IsComplement' K :=
  Subgroup.exists_right_complement'_of_coe_eq_powSolSet (Group.coe_powSolSubgroup hdvd hcard)
    hcard hcop

end IiyoriYamakiMegatheorem

/-! ### 4. Non-Abelian Nilpotent Witness and Sharpness Counterexamples -/

section Witnesses

/-- Non-abelian nilpotent base-case witness (under standard Lean axioms): `QuaternionGroup 2`
($Q_8$) is non-abelian of order $8 = 2^3$, satisfies $2 \mid 8$ and $|S_2(Q_8)| = 2$, and admits
a characteristic subgroup $H \le Q_8$ with underlying set $S_2(Q_8)$ and $|H| = 2$. -/
theorem QuaternionGroup.witness_powSolSubgroup_two :
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
      IsPGroup 2 (QuaternionGroup 2) ∧
      2 ∣ Nat.card (QuaternionGroup 2) ∧
      Nat.card (Monoid.powSolSet 2 (QuaternionGroup 2)) = 2 ∧
      ∃ H : Subgroup (QuaternionGroup 2),
        (H : Set (QuaternionGroup 2)) = Monoid.powSolSet 2 (QuaternionGroup 2) ∧
        H.Characteristic ∧
        Nat.card H = 2 := by
  have hnc : ¬ IsMulCommutative (QuaternionGroup 2) := by
    intro hcomm
    have hmul := hcomm.is_comm.comm (QuaternionGroup.a (1 : ZMod 4)) (QuaternionGroup.xa 0)
    exact (by decide :
      (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1) hmul
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    decide
  have hP : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card hcardQ8
  have hdvd : 2 ∣ Nat.card (QuaternionGroup 2) := by rw [hcardQ8]; decide
  have hS2 : Nat.card (Monoid.powSolSet 2 (QuaternionGroup 2)) = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powSolSet 2 (QuaternionGroup 2))]
    have hfilter : (Monoid.powSolSet 2 (QuaternionGroup 2)).toFinset =
        Finset.univ.filter fun x : QuaternionGroup 2 ↦ x ^ 2 = 1 := by
      ext x; simp [Monoid.mem_powSolSet_iff]
    rw [hfilter]
    decide
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := IsPGroup.exists_subgroup_coe_eq_powSolSet hP hdvd hS2
  refine ⟨hnc, hP, hdvd, hS2, H, hH, Subgroup.characteristic_of_coe_eq_powSolSet hH, ?_⟩
  exact (Subgroup.natCard_of_coe_eq_powSolSet hH).trans hS2

/-- Sharpness of the divisibility hypothesis $n \mid |G|$: in $S_3$ (`Equiv.Perm (Fin 3)` of
order $6$), $4 \nmid 6$ and $|S_4(S_3)| = 4$, yet $S_4(S_3)$ is not the underlying set of any
subgroup of $S_3$. -/
theorem Equiv.Perm.not_exists_subgroup_coe_eq_powSolSet_four_fin_three :
    ¬ (4 ∣ Nat.card (Equiv.Perm (Fin 3))) ∧
      Nat.card (Monoid.powSolSet 4 (Equiv.Perm (Fin 3))) = 4 ∧
      ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
        (H : Set (Equiv.Perm (Fin 3))) = Monoid.powSolSet 4 (Equiv.Perm (Fin 3)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hndvd : ¬ (4 ∣ Nat.card (Equiv.Perm (Fin 3))) := by rw [hcardS3]; decide
  have hS4_eq : Monoid.powSolSet 4 (Equiv.Perm (Fin 3)) =
      Monoid.powSolSet 2 (Equiv.Perm (Fin 3)) := by
    ext σ
    simp only [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
    have hord_dvd : orderOf σ ∣ 6 := hcardS3 ▸ orderOf_dvd_natCard σ
    constructor
    · intro h4
      have hgcd : orderOf σ ∣ Nat.gcd 4 6 := Nat.dvd_gcd h4 hord_dvd
      simpa using hgcd
    · intro h2
      exact h2.trans (by decide : 2 ∣ 4)
  have hS4_card : Nat.card (Monoid.powSolSet 4 (Equiv.Perm (Fin 3))) = 4 := by
    rw [hS4_eq]
    exact Group.natCard_powSolSet_perm_fin_three.2.2.1
  refine ⟨hndvd, hS4_card, ?_⟩
  rw [Group.exists_subgroup_coe_eq_powSolSet_iff_mul_mem]
  intro hmul
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs01 : s01 ^ 4 = 1 := by decide
  have hs12 : s12 ^ 4 = 1 := by decide
  have hprod : (s01 * s12) ^ 4 = 1 := hmul s01 s12 hs01 hs12
  exact (by decide : (s01 * s12) ^ 4 ≠ 1) hprod

/-- Sharpness of the cardinality hypothesis $|S_n(G)| = n$: in $S_3$ (`Equiv.Perm (Fin 3)` of
order $6$), $2 \mid 6$ and $|S_2(S_3)| = 4 \neq 2$, and $S_2(S_3)$ is not the underlying set of
any subgroup of $S_3$. -/
theorem Equiv.Perm.not_exists_subgroup_coe_eq_powSolSet_two_fin_three :
    2 ∣ Nat.card (Equiv.Perm (Fin 3)) ∧
      Nat.card (Monoid.powSolSet 2 (Equiv.Perm (Fin 3))) = 4 ∧
      ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
        (H : Set (Equiv.Perm (Fin 3))) = Monoid.powSolSet 2 (Equiv.Perm (Fin 3)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hdvd : 2 ∣ Nat.card (Equiv.Perm (Fin 3)) := by rw [hcardS3]; decide
  refine ⟨hdvd, Group.natCard_powSolSet_perm_fin_three.2.2.1, ?_⟩
  rw [Group.exists_subgroup_coe_eq_powSolSet_iff_mul_mem]
  intro hmul
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs01 : s01 ^ 2 = 1 := by decide
  have hs12 : s12 ^ 2 = 1 := by decide
  have hprod : (s01 * s12) ^ 2 = 1 := hmul s01 s12 hs01 hs12
  exact (by decide : (s01 * s12) ^ 2 ≠ 1) hprod

end Witnesses
