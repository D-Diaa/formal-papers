/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.Nat.Factorization.PrimePow
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.MaximalClass
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Element Breadth, Subgroup Covering Bounds, and the Class--Breadth Conjecture

For a group $G$, an element $x \in G$, and a prime $p$, the **$p$-breadth** (or element breadth)
$\mathrm{eb}_p(x)$ (`Group.elemBreadth p x`) is the $p$-adic valuation of the conjugacy class size
$[G : C_G(x)]$. In a finite $p$-group $G$, $[G : C_G(x)] = p^{\mathrm{eb}_p(x)}$ equals the
cardinality of the left and right commutator sets $\{[a, x] \mid a \in G\}$ and
$\{[x, a] \mid a \in G\}$, and the **breadth** $\mathrm{b}_p(G)$ (`Group.breadth p G`) is the
maximum of $\mathrm{eb}_p(x)$ over $x \in G$.

We develop:
1. **Left and right commutator sets**: `Subgroup.commSetLeft` and `Subgroup.commSetRight`
   attached to a subgroup $A \le G$ and element $x \in G$, with membership characterizations and
   unconditional cardinality equalities $|[A, x]| = |[x, A]| = [A : C_A(x)]$ (`relIndex`).
2. **Relative, element, and group breadth**: `Subgroup.relBreadth`, `Group.elemBreadth`, and
   `Group.breadth`, with prime-power index and commutator-set identities, subgroup monotonicity
   (`relBreadth_mono`, `elemBreadth_le_of_subgroup`, `breadth_subgroup_le`), `MulEquiv`
   invariance, and the commutativity criterion `breadth p G = 0 ↔ IsMulCommutative G`.
3. **Subgroup covering bounds and covering breadth**: no group is the union of two proper
   subgroups (`Subgroup.exists_notMem_two_of_ne_top`); in a finite $p$-group ($p$ prime), at most
   $p$ proper subgroups never cover $G$ (`IsPGroup.iUnion_ne_univ_of_card_le`), so for odd primes
   $p > 2$ three proper subgroups never cover $G$ (`IsPGroup.exists_notMem_three_of_lt_top`); and
   the two-subgroup covering breadth `Group.coveringBreadth p G` satisfies
   `coveringBreadth p G ≤ breadth p G`.
4. **Class--Breadth Conjecture and sharpness examples**: the conjecture predicates
   `Group.ClassBreadthConjecture` and `Group.OddPrimeClassBreadthConjecture`
   ($\mathrm{cl}(G) \le \mathrm{b}_p(G) + 1$ for finite $p$-groups; known to fail at $p = 2$ by
   Felsch--Neubüser--Plesken while remaining open for odd primes $p > 2$), together with equality
   examples on abelian groups `Multiplicative (ZMod p)` ($\mathrm{b}_p = 0$), `DihedralGroup 4`
   at $p = 2$, and `TauCeti.HeisenbergGroup (ZMod p)` ($\mathrm{b}_p = \mathrm{cb}_p = 1$,
   $\mathrm{cl} = 2 = \mathrm{b}_p + 1$).

## Main definitions

* `Subgroup.commSetLeft`, `Subgroup.commSetRight`: left and right commutator sets
  $\{[a, x] \mid a \in A\}$ and $\{[x, a] \mid a \in A\}$.
* `Subgroup.relBreadth`, `Group.elemBreadth`, `Group.breadth`: relative $p$-breadth, element
  $p$-breadth $\mathrm{eb}_p(x)$, and group $p$-breadth $\mathrm{b}_p(G)$.
* `Group.coveringBreadth`: two-subgroup covering $p$-breadth $\mathrm{cb}_p(G)$.
* `Group.ClassBreadthConjecture`, `Group.OddPrimeClassBreadthConjecture`: conjecture predicates
  asserting $\mathrm{cl}(G) \le \mathrm{b}_p(G) + 1$ for finite $p$-groups.

## Main results

* `Subgroup.card_commSetLeft_eq_relIndex`, `Subgroup.card_commSetRight_eq_relIndex`,
  `Subgroup.card_commSetLeft_top_eq_index`, `Subgroup.card_commSetRight_top_eq_index`:
  unconditional cardinality equalities $|[A, x]| = |[x, A]| = [A : A \cap C_G(x)]$.
* `Subgroup.pow_relBreadth_eq_relIndex`, `Subgroup.relBreadth_eq_iff_relIndex_eq_pow`,
  `Subgroup.relBreadth_mono`, `Subgroup.relBreadth_top`, `Subgroup.relBreadth_subtype`,
  `Subgroup.pow_relBreadth_eq_card_commSetLeft`,
  `Subgroup.pow_relBreadth_eq_card_commSetRight`: relative breadth API and monotonicity.
* `Group.elemBreadth_one`, `Group.pow_elemBreadth_eq_index`,
  `Group.elemBreadth_eq_iff_index_eq_pow`, `Group.elemBreadth_eq_zero_iff_mem_center`,
  `Group.elemBreadth_le_of_subgroup`, `MulEquiv.elemBreadth_eq`,
  `Group.pow_elemBreadth_eq_card_commSetLeft`, `Group.pow_elemBreadth_eq_card_commSetRight`,
  `Group.elemBreadth_le_breadth`, `Group.exists_elemBreadth_eq_breadth`, `Group.breadth_le_iff`,
  `Group.breadth_eq_zero_iff`, `MulEquiv.breadth_eq`, `Group.breadth_subgroup_le`: element and
  group breadth identities, isomorphism invariance, commutativity criterion, and subgroup
  monotonicity.
* `Subgroup.exists_notMem_two_of_ne_top`, `IsPGroup.iUnion_ne_univ_of_card_le`,
  `IsPGroup.exists_notMem_of_card_le`, `IsPGroup.exists_notMem_three_of_lt_top`: two-subgroup and
  finite $p$-group covering obstructions.
* `Group.coveringBreadth_le_of_exists`, `Group.coveringBreadth_spec`,
  `Group.coveringBreadth_le_breadth`, `MulEquiv.coveringBreadth_eq`: covering breadth attainment,
  bound $\mathrm{cb}_p(G) \le \mathrm{b}_p(G)$, and isomorphism invariance.
* `Group.ClassBreadthConjecture.nilpotencyClass_le`,
  `Group.OddPrimeClassBreadthConjecture.nilpotencyClass_le`,
  `Group.nilpotencyClass_le_breadth_add_one_of_isMulCommutative`: conditional Class--Breadth
  projections and unconditional commutative case.
* `Group.breadth_multiplicative_zmod`, `Group.coveringBreadth_multiplicative_zmod`,
  `Group.nilpotencyClass_multiplicative_zmod`, `Group.breadth_eq_one_of_natCard_eq_prime_cube`,
  `Group.coveringBreadth_eq_one_of_natCard_eq_prime_cube`, `Group.breadth_two_dihedralGroup_four`,
  `Group.coveringBreadth_two_dihedralGroup_four`,
  `Group.nilpotencyClass_dihedralGroup_four_eq_breadth_add_one`,
  `Group.breadth_heisenbergGroup_zmod`, `Group.coveringBreadth_heisenbergGroup_zmod`,
  `Group.nilpotencyClass_heisenbergGroup_zmod`,
  `Group.nilpotencyClass_heisenbergGroup_zmod_eq_breadth_add_one`,
  `Group.breadth_three_heisenbergGroup_zmod_three`,
  `Group.coveringBreadth_three_heisenbergGroup_zmod_three`,
  `Group.nilpotencyClass_heisenbergGroup_zmod_three`,
  `Group.nilpotencyClass_heisenbergGroup_zmod_three_eq_breadth_add_one`: witnesses on
  $\mathbb{Z}/p\mathbb{Z}$, prime-cube groups, $D_8$, and $H_3(\mathbb{Z}/3\mathbb{Z})$.

## References

* C. R. Leedham-Green, P. M. Neumann, and J. Wiegold, *The Breadth and the Class of a Finite
  $p$-Group*, J. London Math. Soc. (1969), doi:10.1112/jlms/s2-1.1.409.
* G. Parmeggiani and B. Stellmacher, *$p$-Groups of Small Breadth*, J. Algebra (1999),
  doi:10.1006/jabr.1998.7660.
* Y. Berkovich and Z. Janko, *Groups of Prime Power Order, Volume 1*, De Gruyter, 2008,
  doi:10.1515/9783110208221.

## Tags

p-group, element breadth, group breadth, covering breadth, commutator set, class-breadth conjecture
-/

public section

open scoped commutatorElement

/-! ### 1. Left and Right Commutator Sets -/

namespace Subgroup

section CommutatorSets

variable {G : Type*} [Group G]

/-- The **left commutator set** $\{[a, x] \mid a \in A\}$ of a subgroup $A \le G$ against
$x \in G$. -/
@[expose]
def commSetLeft (A : Subgroup G) (x : G) : Set G :=
  (fun a : G ↦ ⁅a, x⁆) '' (A : Set G)

/-- The **right commutator set** $\{[x, a] \mid a \in A\}$ of $x \in G$ against a subgroup
$A \le G$. -/
@[expose]
def commSetRight (x : G) (A : Subgroup G) : Set G :=
  (fun a : G ↦ ⁅x, a⁆) '' (A : Set G)

/-- Unfolding equation for `Subgroup.commSetLeft`. -/
theorem commSetLeft_def (A : Subgroup G) (x : G) :
    A.commSetLeft x = (fun a : G ↦ ⁅a, x⁆) '' (A : Set G) :=
  rfl

/-- Unfolding equation for `Subgroup.commSetRight`. -/
theorem commSetRight_def (x : G) (A : Subgroup G) :
    commSetRight x A = (fun a : G ↦ ⁅x, a⁆) '' (A : Set G) :=
  rfl

/-- Membership characterization for `Subgroup.commSetLeft`. -/
theorem mem_commSetLeft_iff {A : Subgroup G} {x y : G} :
    y ∈ A.commSetLeft x ↔ ∃ a ∈ A, ⁅a, x⁆ = y :=
  Iff.rfl

/-- Membership characterization for `Subgroup.commSetRight`. -/
theorem mem_commSetRight_iff {x : G} {A : Subgroup G} {y : G} :
    y ∈ commSetRight x A ↔ ∃ a ∈ A, ⁅x, a⁆ = y :=
  Iff.rfl

private lemma natCard_image_eq_relIndex (A H : Subgroup G) (φ : G → G)
    (hcompat : ∀ a b : A, φ a = φ b ↔ (a : G)⁻¹ * (b : G) ∈ H) :
    Nat.card (φ '' (A : Set G)) = H.relIndex A := by
  let H' := H.subgroupOf A
  let f : A → φ '' (A : Set G) := fun a ↦ ⟨φ a, a, a.2, rfl⟩
  have hf : ∀ a b : A, f a = f b ↔ QuotientGroup.leftRel H' a b := by
    intro a b
    rw [Subtype.ext_iff, QuotientGroup.leftRel_apply]
    exact hcompat a b
  let qf : A ⧸ H' → φ '' (A : Set G) := Quotient.lift f fun a b h ↦ (hf a b).mpr h
  have hbij : Function.Bijective qf := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨_, a, ha, rfl⟩ ↦ ⟨(⟨a, ha⟩ : A), rfl⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp ((hf a b).mp h))
  exact (Nat.card_congr (Equiv.ofBijective qf hbij)).symm

private lemma conj_eq_conj_iff_inv_mul_mem_centralizer (a b x : G) :
    a * x * a⁻¹ = b * x * b⁻¹ ↔ a⁻¹ * b ∈ centralizer ({x} : Set G) := by
  rw [mem_centralizer_singleton_iff]
  constructor <;> intro h
  · calc
      a⁻¹ * b * x = a⁻¹ * (b * x * b⁻¹) * b := by group
      _ = a⁻¹ * (a * x * a⁻¹) * b := by rw [← h]
      _ = x * (a⁻¹ * b) := by group
  · have hconj : b * x * b⁻¹ = a * x * a⁻¹ := by
      calc
        b * x * b⁻¹ = a * (a⁻¹ * b * x) * b⁻¹ := by group
        _ = a * (x * (a⁻¹ * b)) * b⁻¹ := by rw [h]
        _ = a * x * a⁻¹ := by group
    exact hconj.symm

/-- For any subgroup $A \le G$ and element $x \in G$, the left commutator set
$\{[a, x] \mid a \in A\}$ has cardinality $[A : A \cap C_G(x)] = \mathrm{relIndex}(C_G(x), A)$. -/
theorem card_commSetLeft_eq_relIndex (A : Subgroup G) (x : G) :
    Nat.card (A.commSetLeft x) = (centralizer ({x} : Set G)).relIndex A := by
  refine natCard_image_eq_relIndex A (centralizer ({x} : Set G)) (fun a ↦ ⁅a, x⁆) fun a b ↦ ?_
  rw [← conj_eq_conj_iff_inv_mul_mem_centralizer]
  simp only [commutatorElement_def]
  exact ⟨mul_right_cancel, fun h ↦ by rw [h]⟩

/-- For any subgroup $A \le G$ and element $x \in G$, the right commutator set
$\{[x, a] \mid a \in A\}$ has cardinality $[A : A \cap C_G(x)] = \mathrm{relIndex}(C_G(x), A)$. -/
theorem card_commSetRight_eq_relIndex (x : G) (A : Subgroup G) :
    Nat.card (commSetRight x A) = (centralizer ({x} : Set G)).relIndex A := by
  refine natCard_image_eq_relIndex A (centralizer ({x} : Set G)) (fun a ↦ ⁅x, a⁆) fun a b ↦ ?_
  have hcent : (a : G)⁻¹ * (b : G) ∈ centralizer ({x⁻¹} : Set G) ↔
      (a : G)⁻¹ * (b : G) ∈ centralizer ({x} : Set G) := by
    simp only [mem_centralizer_singleton_iff, Commute.inv_right_iff]
  rw [← hcent, ← conj_eq_conj_iff_inv_mul_mem_centralizer]
  simp only [commutatorElement_def, mul_assoc]
  exact ⟨mul_left_cancel, fun h ↦ by rw [h]⟩

/-- For $A = \top$, $|[G, x]| = [G : C_G(x)]$. -/
theorem card_commSetLeft_top_eq_index (x : G) :
    Nat.card ((⊤ : Subgroup G).commSetLeft x) = (centralizer ({x} : Set G)).index := by
  rw [card_commSetLeft_eq_relIndex, relIndex_top_right]

/-- For $A = \top$, $|[x, G]| = [G : C_G(x)]$. -/
theorem card_commSetRight_top_eq_index (x : G) :
    Nat.card (commSetRight x (⊤ : Subgroup G)) = (centralizer ({x} : Set G)).index := by
  rw [card_commSetRight_eq_relIndex, relIndex_top_right]

end CommutatorSets

end Subgroup

/-! ### 2. Relative Breadth, Element Breadth, and Group Breadth -/

namespace Subgroup

/-- The **$p$-breadth of $x \in G$ relative to a subgroup $H \le G$**: the $p$-adic valuation
`Nat.factorization _ p` of the relative index $[H : H \cap C_G(x)]$. -/
@[expose]
noncomputable def relBreadth {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) (x : G) : ℕ :=
  ((centralizer ({x} : Set G)).relIndex H).factorization p

/-- Unfolding equation for `Subgroup.relBreadth`. -/
theorem relBreadth_def {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) (x : G) :
    relBreadth p H x = ((centralizer ({x} : Set G)).relIndex H).factorization p :=
  rfl

end Subgroup

namespace Group

section ElemBreadth

variable {G : Type*} [Group G]

/-- The **element $p$-breadth** $\mathrm{eb}_p(x)$ of $x \in G$: the $p$-adic valuation
`Nat.factorization _ p` of the centralizer index $[G : C_G(x)]$. -/
@[expose]
noncomputable def elemBreadth (p : ℕ) (x : G) : ℕ :=
  ((Subgroup.centralizer ({x} : Set G)).index).factorization p

/-- Unfolding equation for `Group.elemBreadth`. -/
theorem elemBreadth_def (p : ℕ) (x : G) :
    elemBreadth p x = ((Subgroup.centralizer ({x} : Set G)).index).factorization p :=
  rfl

/-- The identity element has breadth $0$ in every group. -/
@[simp]
theorem elemBreadth_one (p : ℕ) : elemBreadth p (1 : G) = 0 := by
  have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (one_mem _))
  rw [elemBreadth_def, htop, Subgroup.index_top, Nat.factorization_one, Finsupp.coe_zero,
    Pi.zero_apply]

/-- For a finite $p$-group $G$ ($p$ prime), $p^{\mathrm{eb}_p(x)} = [G : C_G(x)]$. -/
theorem pow_elemBreadth_eq_index {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G) (x : G) :
    p ^ elemBreadth p x = (Subgroup.centralizer ({x} : Set G)).index := by
  obtain ⟨k, hk⟩ := hG.index (Subgroup.centralizer ({x} : Set G))
  rw [elemBreadth_def, hk, Nat.factorization_pow_self Fact.out]

/-- In a finite $p$-group $G$ ($p$ prime), $\mathrm{eb}_p(x) = k$ if and only if
$[G : C_G(x)] = p^k$. -/
theorem elemBreadth_eq_iff_index_eq_pow {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (x : G) {k : ℕ} :
    elemBreadth p x = k ↔ (Subgroup.centralizer ({x} : Set G)).index = p ^ k := by
  constructor
  · intro h
    rw [← h, pow_elemBreadth_eq_index hG x]
  · intro h
    rw [elemBreadth_def, h, Nat.factorization_pow_self Fact.out]

/-- In a finite $p$-group $G$ ($p$ prime), $\mathrm{eb}_p(x) = 0$ if and only if $x \in Z(G)$. -/
theorem elemBreadth_eq_zero_iff_mem_center {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (x : G) : elemBreadth p x = 0 ↔ x ∈ Subgroup.center G := by
  rw [elemBreadth_eq_iff_index_eq_pow hG x, pow_zero, Subgroup.index_eq_one,
    Subgroup.centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe]

/-- In a finite $p$-group $G$ ($p$ prime), $p^{\mathrm{eb}_p(x)} = |[G, x]|$. -/
theorem pow_elemBreadth_eq_card_commSetLeft {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (x : G) : p ^ elemBreadth p x = Nat.card ((⊤ : Subgroup G).commSetLeft x) := by
  rw [pow_elemBreadth_eq_index hG x, Subgroup.card_commSetLeft_top_eq_index]

/-- In a finite $p$-group $G$ ($p$ prime), $p^{\mathrm{eb}_p(x)} = |[x, G]|$. -/
theorem pow_elemBreadth_eq_card_commSetRight {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (x : G) : p ^ elemBreadth p x = Nat.card (Subgroup.commSetRight x (⊤ : Subgroup G)) := by
  rw [pow_elemBreadth_eq_index hG x, Subgroup.card_commSetRight_top_eq_index]

end ElemBreadth

end Group

namespace Subgroup

section RelBreadth

variable {G : Type*} [Group G]

/-- Relative breadth with respect to the whole group $\top$ equals `Group.elemBreadth`. -/
theorem relBreadth_top (p : ℕ) (x : G) :
    relBreadth p (⊤ : Subgroup G) x = Group.elemBreadth p x := by
  rw [relBreadth_def, relIndex_top_right, Group.elemBreadth_def]

/-- Relative breadth of $x \in H$ with respect to $H \le G$ equals the element breadth of $x$
inside the subgroup $H$. -/
theorem relBreadth_subtype (p : ℕ) {H : Subgroup G} (x : H) :
    relBreadth p H (x : G) = Group.elemBreadth p x := by
  rw [relBreadth_def, Group.elemBreadth_def, relIndex]
  have hcent : (centralizer ({(x : G)} : Set G)).subgroupOf H = centralizer ({x} : Set H) := by
    ext y
    simp only [mem_subgroupOf, mem_centralizer_singleton_iff, commute_iff_eq, Subtype.ext_iff,
      coe_mul]
  rw [hcent]

/-- If $H \le G$ is a finite $p$-subgroup ($p$ prime), then
$p^{\mathrm{rb}_p(H, x)} = [H : H \cap C_G(x)]$. -/
theorem pow_relBreadth_eq_relIndex {p : ℕ} [Fact p.Prime] {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (x : G) :
    p ^ relBreadth p H x = (centralizer ({x} : Set G)).relIndex H := by
  obtain ⟨k, hk⟩ := hH.index ((centralizer ({x} : Set G)).subgroupOf H)
  rw [relBreadth_def, relIndex, hk, Nat.factorization_pow_self Fact.out]

/-- If $H \le G$ is a finite $p$-subgroup ($p$ prime), then $\mathrm{rb}_p(H, x) = k$ if and only
if $[H : H \cap C_G(x)] = p^k$. -/
theorem relBreadth_eq_iff_relIndex_eq_pow {p : ℕ} [Fact p.Prime] {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (x : G) {k : ℕ} :
    relBreadth p H x = k ↔ (centralizer ({x} : Set G)).relIndex H = p ^ k := by
  constructor
  · intro h
    rw [← h, pow_relBreadth_eq_relIndex hH x]
  · intro h
    rw [relBreadth_def, h, Nat.factorization_pow_self Fact.out]

/-- Monotonicity of relative $p$-breadth along subgroup inclusions $H \le K$ inside a finite
$p$-subgroup $K \le G$ ($p$ prime). -/
theorem relBreadth_mono {p : ℕ} [Fact p.Prime] {H K : Subgroup G} [Finite K] (hK : IsPGroup p K)
    (hHK : H ≤ K) (x : G) : relBreadth p H x ≤ relBreadth p K x := by
  have hH : IsPGroup p H := hK.of_injective (inclusion hHK) (inclusion_injective hHK)
  have : Finite H := Finite.of_injective (inclusion hHK) (inclusion_injective hHK)
  have hne : (centralizer ({x} : Set G)).relIndex K ≠ 0 :=
    ((centralizer ({x} : Set G)).subgroupOf K).index_ne_zero_of_finite
  have hle : (centralizer ({x} : Set G)).relIndex H ≤ (centralizer ({x} : Set G)).relIndex K :=
    relIndex_le_of_le_right hHK hne
  rw [← pow_relBreadth_eq_relIndex hH x, ← pow_relBreadth_eq_relIndex hK x] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle

/-- If $H \le G$ is a finite $p$-subgroup ($p$ prime), then $p^{\mathrm{rb}_p(H, x)} = |[H, x]|$. -/
theorem pow_relBreadth_eq_card_commSetLeft {p : ℕ} [Fact p.Prime] {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (x : G) :
    p ^ relBreadth p H x = Nat.card (H.commSetLeft x) := by
  rw [pow_relBreadth_eq_relIndex hH x, card_commSetLeft_eq_relIndex]

/-- If $H \le G$ is a finite $p$-subgroup ($p$ prime), then $p^{\mathrm{rb}_p(H, x)} = |[x, H]|$. -/
theorem pow_relBreadth_eq_card_commSetRight {p : ℕ} [Fact p.Prime] {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (x : G) :
    p ^ relBreadth p H x = Nat.card (commSetRight x H) := by
  rw [pow_relBreadth_eq_relIndex hH x, card_commSetRight_eq_relIndex]

end RelBreadth

end Subgroup

namespace Group

/-- In a finite $p$-group $G$ ($p$ prime), the element breadth of $x \in H$ inside any subgroup
$H \le G$ is at most its ambient element breadth in $G$. -/
theorem elemBreadth_le_of_subgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Subgroup G} (x : H) :
    elemBreadth p x ≤ elemBreadth p (x : G) := by
  rw [← Subgroup.relBreadth_subtype p x, ← Subgroup.relBreadth_top p (x : G)]
  exact Subgroup.relBreadth_mono (hG.to_subgroup ⊤) le_top (x : G)

end Group

namespace MulEquiv

/-- Multiplicative group equivalences preserve element $p$-breadth. -/
@[simp]
theorem elemBreadth_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) (x : G) :
    Group.elemBreadth p (e x) = Group.elemBreadth p x := by
  have hmap : (Subgroup.centralizer ({x} : Set G)).map (e : G →* H) =
      Subgroup.centralizer ({e x} : Set H) := by
    ext y
    simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, Subgroup.mem_centralizer_singleton_iff,
      commute_iff_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [← map_mul, ← map_mul, hg]
    · intro hy
      refine ⟨e.symm y, e.injective ?_, e.apply_symm_apply y⟩
      rw [map_mul, map_mul, e.apply_symm_apply, hy]
  rw [Group.elemBreadth_def, Group.elemBreadth_def, ← hmap, Subgroup.index_map_equiv _ e]

end MulEquiv

namespace Group

section Breadth

/-- The **$p$-breadth** $\mathrm{b}_p(G)$ of a group $G$: the supremum of $\mathrm{eb}_p(x)$ over
all $x \in G$. For finite $p$-groups this attains its maximum and equals $\max_{x \in G}
\log_p [G : C_G(x)]$. -/
@[expose]
noncomputable def breadth (p : ℕ) (G : Type*) [Group G] : ℕ :=
  sSup (Set.range (elemBreadth p : G → ℕ))

/-- Unfolding equation for `Group.breadth`. -/
theorem breadth_def (p : ℕ) (G : Type*) [Group G] :
    breadth p G = sSup (Set.range (elemBreadth p : G → ℕ)) :=
  rfl

/-- Every element of a finite group $G$ satisfies $\mathrm{eb}_p(x) \le \mathrm{b}_p(G)$. -/
theorem elemBreadth_le_breadth {G : Type*} [Group G] [Finite G] (p : ℕ) (x : G) :
    elemBreadth p x ≤ breadth p G :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self x)

/-- Every finite group $G$ attains its breadth at some element $x \in G$. -/
theorem exists_elemBreadth_eq_breadth (p : ℕ) (G : Type*) [Group G] [Finite G] :
    ∃ x : G, elemBreadth p x = breadth p G :=
  Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range _).bddAbove

/-- For a finite group $G$, $\mathrm{b}_p(G) \le k$ if and only if $\mathrm{eb}_p(x) \le k$ for
all $x \in G$. -/
theorem breadth_le_iff {G : Type*} [Group G] [Finite G] {p k : ℕ} :
    breadth p G ≤ k ↔ ∀ x : G, elemBreadth p x ≤ k :=
  ⟨fun h x ↦ (elemBreadth_le_breadth p x).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)⟩

variable {G : Type*} [Group G]

/-- A finite $p$-group $G$ ($p$ prime) has breadth $0$ if and only if $G$ is commutative. -/
theorem breadth_eq_zero_iff {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    breadth p G = 0 ↔ IsMulCommutative G := by
  rw [← Nat.le_zero, breadth_le_iff, ← Subgroup.center_eq_top_iff, Subgroup.eq_top_iff']
  refine forall_congr' fun x ↦ ?_
  rw [Nat.le_zero, elemBreadth_eq_zero_iff_mem_center hG x]

/-- For any finite $p$-group $G$ ($p$ prime) and subgroup $H \le G$,
$\mathrm{b}_p(H) \le \mathrm{b}_p(G)$. -/
theorem breadth_subgroup_le {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (H : Subgroup G) : breadth p H ≤ breadth p G := by
  rw [breadth_le_iff]
  intro x
  exact (elemBreadth_le_of_subgroup hG x).trans (elemBreadth_le_breadth p (x : G))

end Breadth

end Group

namespace MulEquiv

/-- Multiplicative group equivalences preserve group $p$-breadth. -/
theorem breadth_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    Group.breadth p G = Group.breadth p H := by
  have hrange : Set.range (Group.elemBreadth p : G → ℕ) =
      Set.range (Group.elemBreadth p : H → ℕ) := by
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, e.elemBreadth_eq p x⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, (e.elemBreadth_eq p (e.symm y)).symm.trans (by simp)⟩
  rw [Group.breadth_def, Group.breadth_def, hrange]

end MulEquiv

/-! ### 3. Subgroup Covering Bounds and Two-Subgroup Covering Breadth -/

namespace Subgroup

/-- No group $G$ is the union of two proper subgroups $H \neq \top$ and $K \neq \top$. -/
theorem exists_notMem_two_of_ne_top {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H ≠ ⊤) (hK : K ≠ ⊤) : ∃ x : G, x ∉ H ∧ x ∉ K := by
  by_cases hHK : H ≤ K
  · obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top K hK
    exact ⟨x, fun hxH ↦ hx (hHK hxH), hx⟩
  · by_cases hKH : K ≤ H
    · obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top H hH
      exact ⟨x, hx, fun hxK ↦ hx (hKH hxK)⟩
    · obtain ⟨a, haH, haK⟩ := IsConcreteLE.not_le_iff_exists.mp hHK
      obtain ⟨b, hbK, hbH⟩ := IsConcreteLE.not_le_iff_exists.mp hKH
      refine ⟨a * b, fun habH ↦ hbH ?_, fun habK ↦ haK ?_⟩
      · simpa using mul_mem (inv_mem haH) habH
      · simpa using mul_mem habK (inv_mem hbK)

end Subgroup

namespace IsPGroup

section CoveringBounds

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- In a finite $p$-group $G$ ($p$ prime), the union of any family `s` of at most $p$ proper
subgroups cannot cover $G$. -/
theorem iUnion_ne_univ_of_card_le (hG : IsPGroup p G) {s : Finset (Subgroup G)}
    (hs : s.card ≤ p) (hproper : ∀ H ∈ s, H < ⊤) :
    (⋃ H ∈ s, (H : Set G)) ≠ Set.univ := by
  classical
  have hp : p.Prime := Fact.out
  intro huniv
  -- Step 1: Deduce nontriviality of G and prime divisibility p ∣ |G|.
  have h1 : (1 : G) ∈ ⋃ H ∈ s, (H : Set G) := by
    rw [huniv]
    exact Set.mem_univ (1 : G)
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at h1
  obtain ⟨H₀, hH₀s, -⟩ := h1
  have hH₀lt : H₀ < ⊤ := hproper H₀ hH₀s
  obtain ⟨x₀, hx₀⟩ := SetLike.exists_notMem_of_ne_top H₀ hH₀lt.ne
  have hnt : Nontrivial G := ⟨⟨x₀, 1, fun h ↦ hx₀ (h ▸ one_mem H₀)⟩⟩
  obtain ⟨n, hn_pos, hn_card⟩ := hG.nontrivial_iff_card.mp hnt
  have hp_dvd : p ∣ Nat.card G := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    rw [hn_card, pow_succ']
    exact dvd_mul_right p _
  -- Step 2: Bound |H| ≤ |G| / p for every proper subgroup H ∈ s.
  have hsub_le : ∀ H ∈ s, Nat.card H ≤ Nat.card G / p := by
    intro H hHs
    obtain ⟨k, hk⟩ := hG.index H
    have hidx_gt : 1 < H.index := Subgroup.one_lt_index_of_ne_top (hproper H hHs).ne
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      omega
    have hp_le_idx : p ≤ H.index := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [hk, hm, pow_succ']
      exact Nat.le_mul_of_pos_right p (pow_pos hp.pos m)
    have hmul : p * Nat.card H ≤ Nat.card G := by
      calc
        p * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hp_le_idx
        _ = Nat.card G := H.index_mul_card
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmul)
  -- Step 3: Count non-identity elements covered by s to force p ≤ 1.
  have : Fintype G := Fintype.ofFinite G
  let U : Finset G := Finset.univ.erase 1
  have hU_card : U.card = Nat.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hU_sub : U ⊆ s.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 1 := by
    intro g hg
    obtain ⟨hg1, -⟩ := Finset.mem_erase.mp hg
    have hg_mem : g ∈ ⋃ H ∈ s, (H : Set G) := by rw [huniv]; exact Set.mem_univ g
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hg_mem
    obtain ⟨H, hHs, hgH⟩ := hg_mem
    exact Finset.mem_biUnion.mpr ⟨H, hHs, Finset.mem_erase.mpr
      ⟨hg1, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgH⟩⟩⟩
  have hbound : Nat.card G - 1 ≤ s.card * (Nat.card G / p - 1) := by
    calc
      Nat.card G - 1 = U.card := hU_card.symm
      _ ≤ (s.biUnion fun H ↦ (Finset.univ.filter (· ∈ H)).erase 1).card :=
          Finset.card_le_card hU_sub
      _ ≤ ∑ H ∈ s, ((Finset.univ.filter (· ∈ H)).erase 1).card := Finset.card_biUnion_le
      _ = ∑ H ∈ s, (Nat.card H - 1) := by
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_mem H⟩),
            Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ ∑ _H ∈ s, (Nat.card G / p - 1) :=
          Finset.sum_le_sum fun H hHs ↦ Nat.sub_le_sub_right (hsub_le H hHs) 1
      _ = s.card * (Nat.card G / p - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hprod : p * (Nat.card G / p - 1) = Nat.card G - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_div_cancel' hp_dvd]
  have hle_sub : Nat.card G - 1 ≤ Nat.card G - p :=
    hbound.trans ((Nat.mul_le_mul_right _ hs).trans_eq hprod)
  have hp_le_card : p ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hp_dvd
  have hp1 : p ≤ 1 := by omega
  exact hp.one_lt.not_ge hp1

/-- Elementwise form of `IsPGroup.iUnion_ne_univ_of_card_le`: in a finite $p$-group $G$ ($p$
prime), any family `s` of at most $p$ proper subgroups leaves at least one element of $G$
uncovered. -/
theorem exists_notMem_of_card_le (hG : IsPGroup p G) {s : Finset (Subgroup G)}
    (hs : s.card ≤ p) (hproper : ∀ H ∈ s, H < ⊤) : ∃ x : G, ∀ H ∈ s, x ∉ H := by
  have hne := hG.iUnion_ne_univ_of_card_le hs hproper
  obtain ⟨x, hx⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hne
  exact ⟨x, fun H hHs hxH ↦ hx (Set.mem_iUnion₂.mpr ⟨H, hHs, hxH⟩)⟩

/-- In a finite $p$-group $G$ for an odd prime $p$ ($2 < p$), any three proper subgroups
$H_1, H_2, H_3 < \top$ fail to cover $G$. -/
theorem exists_notMem_three_of_lt_top (hG : IsPGroup p G) (hp : 2 < p) {H₁ H₂ H₃ : Subgroup G}
    (h₁ : H₁ < ⊤) (h₂ : H₂ < ⊤) (h₃ : H₃ < ⊤) :
    ∃ x : G, x ∉ H₁ ∧ x ∉ H₂ ∧ x ∉ H₃ := by
  classical
  let s : Finset (Subgroup G) := {H₁, H₂, H₃}
  have hcard : s.card ≤ p := by
    have hle3 : s.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    omega
  have hprop : ∀ H ∈ s, H < ⊤ := by
    intro H hHs
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hHs
    rcases hHs with rfl | rfl | rfl <;> assumption
  obtain ⟨x, hx⟩ := hG.exists_notMem_of_card_le hcard hprop
  exact ⟨x, hx H₁ (by simp [s]), hx H₂ (by simp [s]), hx H₃ (by simp [s])⟩

end CoveringBounds

end IsPGroup

namespace Group

section CoveringBreadth

/-- The **two-subgroup covering $p$-breadth** $\mathrm{cb}_p(G)$ of a group $G$: the least
$k \in \mathbb{N}$ for which there exist proper subgroups $Q_1, Q_2 < \top$ both containing
$[G, G]$ such that every element $x \in G$ with $\mathrm{eb}_p(x) > k$ lies in $Q_1 \cup Q_2$.
If no proper subgroup of $G$ contains $[G, G]$ (for example, when $G$ is trivial or perfect), the
defining set is empty and `sInf` takes the default value `0`. -/
@[expose]
noncomputable def coveringBreadth (p : ℕ) (G : Type*) [Group G] : ℕ :=
  sInf { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
    _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
    ∀ x : G, k < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ }

/-- Unfolding equation for `Group.coveringBreadth`. -/
theorem coveringBreadth_def (p : ℕ) (G : Type*) [Group G] :
    coveringBreadth p G = sInf { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
      _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
      ∀ x : G, k < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ } :=
  rfl

/-- Upper bound criterion for `Group.coveringBreadth`. -/
theorem coveringBreadth_le_of_exists {p k : ℕ} {G : Type*} [Group G] {Q₁ Q₂ : Subgroup G}
    (hQ₁ : Q₁ < ⊤) (hQ₂ : Q₂ < ⊤) (hc₁ : _root_.commutator G ≤ Q₁)
    (hc₂ : _root_.commutator G ≤ Q₂) (hcov : ∀ x : G, k < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂) :
    coveringBreadth p G ≤ k :=
  Nat.sInf_le ⟨Q₁, Q₂, hQ₁, hQ₂, hc₁, hc₂, hcov⟩

private lemma exists_lt_top_commutator_le {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) :
    ∃ M : Subgroup G, M < ⊤ ∧ _root_.commutator G ≤ M := by
  obtain ⟨M, hM, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left
    bot_ne_top
  exact ⟨M, hM.lt_top, hG.commutator_le_frattini.trans (frattini_le_coatom hM)⟩

/-- In any nontrivial finite $p$-group $G$ ($p$ prime), the defining infimum of
`Group.coveringBreadth` is attained by two proper subgroups $Q_1, Q_2 < \top$ containing
$[G, G]$. -/
theorem coveringBreadth_spec {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hG : IsPGroup p G) :
    ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
      _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
      ∀ x : G, coveringBreadth p G < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ := by
  obtain ⟨M, hMlt, hMcomm⟩ := exists_lt_top_commutator_le hG
  have hne : { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
      _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
      ∀ x : G, k < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ }.Nonempty :=
    ⟨breadth p G, M, M, hMlt, hMlt, hMcomm, hMcomm, fun x hx ↦
      False.elim ((elemBreadth_le_breadth p x).not_gt hx)⟩
  exact Nat.sInf_mem hne

/-- In any finite group $G$, $\mathrm{cb}_p(G) \le \mathrm{b}_p(G)$. -/
theorem coveringBreadth_le_breadth (p : ℕ) (G : Type*) [Group G] [Finite G] :
    coveringBreadth p G ≤ breadth p G := by
  by_cases h : ∃ Q : Subgroup G, Q < ⊤ ∧ _root_.commutator G ≤ Q
  · obtain ⟨Q, hQlt, hQcomm⟩ := h
    exact coveringBreadth_le_of_exists hQlt hQlt hQcomm hQcomm fun x hx ↦
      False.elim ((elemBreadth_le_breadth p x).not_gt hx)
  · have hempty : { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
        _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
        ∀ x : G, k < elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ } = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Q₁, _, hQ₁, _, hc₁, _⟩
      exact h ⟨Q₁, hQ₁, hc₁⟩
    rw [coveringBreadth_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le _

end CoveringBreadth

end Group

namespace MulEquiv

private lemma coveringBreadth_set_subset {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
      _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
      ∀ x : G, k < Group.elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ } ⊆
    { k : ℕ | ∃ Q₁ Q₂ : Subgroup H, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
      _root_.commutator H ≤ Q₁ ∧ _root_.commutator H ≤ Q₂ ∧
      ∀ y : H, k < Group.elemBreadth p y → y ∈ Q₁ ∨ y ∈ Q₂ } := by
  rintro k ⟨Q₁, Q₂, hQ₁, hQ₂, hc₁, hc₂, hcov⟩
  have hcomm : (_root_.commutator G).map e.toMonoidHom = _root_.commutator H := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hlt : ∀ Q : Subgroup G, Q < ⊤ → Q.map e.toMonoidHom < ⊤ := fun Q hQ ↦ by
    refine lt_of_le_of_ne le_top fun heq ↦ hQ.ne ?_
    exact Subgroup.map_injective e.injective
      (heq.trans (Subgroup.map_top_of_surjective _ e.surjective).symm)
  refine ⟨Q₁.map e.toMonoidHom, Q₂.map e.toMonoidHom, hlt Q₁ hQ₁, hlt Q₂ hQ₂,
    hcomm ▸ Subgroup.map_mono hc₁, hcomm ▸ Subgroup.map_mono hc₂, fun y hy ↦ ?_⟩
  have hy' : k < Group.elemBreadth p (e.symm y) := by
    rwa [← e.elemBreadth_eq p (e.symm y), e.apply_symm_apply]
  rcases hcov (e.symm y) hy' with h1 | h2
  · left; exact ⟨e.symm y, h1, e.apply_symm_apply y⟩
  · right; exact ⟨e.symm y, h2, e.apply_symm_apply y⟩

/-- Multiplicative group equivalences preserve `Group.coveringBreadth`. -/
theorem coveringBreadth_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    Group.coveringBreadth p G = Group.coveringBreadth p H := by
  have hset :
      { k : ℕ | ∃ Q₁ Q₂ : Subgroup G, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
        _root_.commutator G ≤ Q₁ ∧ _root_.commutator G ≤ Q₂ ∧
        ∀ x : G, k < Group.elemBreadth p x → x ∈ Q₁ ∨ x ∈ Q₂ } =
      { k : ℕ | ∃ Q₁ Q₂ : Subgroup H, Q₁ < ⊤ ∧ Q₂ < ⊤ ∧
        _root_.commutator H ≤ Q₁ ∧ _root_.commutator H ≤ Q₂ ∧
        ∀ y : H, k < Group.elemBreadth p y → y ∈ Q₁ ∨ y ∈ Q₂ } :=
    Set.Subset.antisymm (coveringBreadth_set_subset e p) (coveringBreadth_set_subset e.symm p)
  rw [Group.coveringBreadth_def, Group.coveringBreadth_def, hset]

end MulEquiv

/-! ### 4. Class--Breadth Conjecture Predicates -/

namespace Group

/-- **Class--Breadth Conjecture** at prime $p$ (Wiegold, Sims, Leedham-Green--Neumann--Wiegold
1969): every finite $p$-group $G$ satisfies $\mathrm{cl}(G) \le \mathrm{b}_p(G) + 1$.
Known to be false at $p = 2$ (Felsch--Neubüser--Plesken 1981, starting at order $2^{10}$), and
open for odd primes $p > 2$ (`Group.OddPrimeClassBreadthConjecture`). -/
@[expose]
def ClassBreadthConjecture.{u} (p : ℕ) : Prop :=
  p.Prime → ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G →
    Group.nilpotencyClass G ≤ Group.breadth p G + 1

/-- Unfolding equality for `Group.ClassBreadthConjecture`. -/
theorem classBreadthConjecture_def.{u} (p : ℕ) :
    ClassBreadthConjecture.{u} p =
      (p.Prime → ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G →
        Group.nilpotencyClass G ≤ Group.breadth p G + 1) :=
  rfl

/-- Logical equivalence unfolding `Group.ClassBreadthConjecture`. -/
theorem classBreadthConjecture_iff.{u} {p : ℕ} :
    ClassBreadthConjecture.{u} p ↔
      (p.Prime → ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G →
        Group.nilpotencyClass G ≤ Group.breadth p G + 1) :=
  Iff.rfl

/-- **Odd-Prime Class--Breadth Conjecture**: for every odd prime $p > 2$ and every finite
$p$-group $G$, $\mathrm{cl}(G) \le \mathrm{b}_p(G) + 1$. Still open in full generality (verified
for $b \le 3$ by Vaughan-Lee 1974 and for $b = 4$, $p \ge 5$ by Parmeggiani--Stellmacher 1999). -/
@[expose]
def OddPrimeClassBreadthConjecture.{u} : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ClassBreadthConjecture.{u} p

/-- Unfolding equality for `Group.OddPrimeClassBreadthConjecture`. -/
theorem oddPrimeClassBreadthConjecture_def.{u} :
    OddPrimeClassBreadthConjecture.{u} =
      (∀ p : ℕ, p.Prime → 2 < p → ClassBreadthConjecture.{u} p) :=
  rfl

/-- Logical equivalence unfolding `Group.OddPrimeClassBreadthConjecture`. -/
theorem oddPrimeClassBreadthConjecture_iff.{u} :
    OddPrimeClassBreadthConjecture.{u} ↔
      ∀ p : ℕ, p.Prime → 2 < p → ClassBreadthConjecture.{u} p :=
  Iff.rfl

/-- Conditional projection from `Group.ClassBreadthConjecture p` to the nilpotency class bound. -/
theorem ClassBreadthConjecture.nilpotencyClass_le.{u} {p : ℕ}
    (hconj : ClassBreadthConjecture.{u} p) (hp : p.Prime) {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) : Group.nilpotencyClass G ≤ Group.breadth p G + 1 :=
  hconj hp G hG

/-- Conditional projection from `Group.OddPrimeClassBreadthConjecture` to the nilpotency class
bound at any odd prime $p > 2$. -/
theorem OddPrimeClassBreadthConjecture.nilpotencyClass_le.{u}
    (hconj : OddPrimeClassBreadthConjecture.{u}) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) :
    Group.nilpotencyClass G ≤ Group.breadth p G + 1 :=
  hconj p hp hp2 hp G hG

/-- Unconditional verification of the Class--Breadth inequality for every commutative group. -/
theorem nilpotencyClass_le_breadth_add_one_of_isMulCommutative (p : ℕ) (G : Type*) [Group G]
    [IsMulCommutative G] : Group.nilpotencyClass G ≤ Group.breadth p G + 1 := by
  have : Group.IsNilpotent G :=
    ⟨⟨1, by rw [Subgroup.upperCentralSeries_one, Subgroup.center_eq_top]⟩⟩
  exact (Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr inferInstance).trans
    (Nat.le_add_left 1 _)

end Group

/-! ### 5. Sharpness Examples -/

namespace Group

section Witnesses

private lemma one_le_coveringBreadth_of_center_le_commutator {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G)
    (hzc : Subgroup.center G ≤ _root_.commutator G) :
    1 ≤ Group.coveringBreadth p G := by
  by_contra hlt
  have hzero : Group.coveringBreadth p G = 0 := by omega
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hc₁, _, hcov⟩ := Group.coveringBreadth_spec (p := p) hG
  rw [hzero] at hcov
  obtain ⟨x, hx₁, hx₂⟩ := Subgroup.exists_notMem_two_of_ne_top hQ₁.ne hQ₂.ne
  have hxz : x ∉ Subgroup.center G := fun hmem ↦ hx₁ (hc₁ (hzc hmem))
  have hpos : 0 < Group.elemBreadth p x :=
    Nat.pos_of_ne_zero (mt (Group.elemBreadth_eq_zero_iff_mem_center hG x).mp hxz)
  rcases hcov x hpos with h1 | h2
  · exact hx₁ h1
  · exact hx₂ h2

/-- For every prime $p$, the abelian $p$-group `Multiplicative (ZMod p)` has breadth $0$. -/
theorem breadth_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    Group.breadth p (Multiplicative (ZMod p)) = 0 := by
  have hG : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  exact (Group.breadth_eq_zero_iff hG).mpr inferInstance

/-- For every prime $p$, `Multiplicative (ZMod p)` has covering breadth $0$. -/
theorem coveringBreadth_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    Group.coveringBreadth p (Multiplicative (ZMod p)) = 0 :=
  Nat.eq_zero_of_le_zero ((Group.coveringBreadth_le_breadth p _).trans_eq
    (breadth_multiplicative_zmod p))

/-- For every prime $p$, `Multiplicative (ZMod p)` has nilpotency class $1 = \mathrm{b}_p + 1$,
witnessing equality in `Group.ClassBreadthConjecture` for nontrivial abelian $p$-groups. -/
theorem nilpotencyClass_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    Group.nilpotencyClass (Multiplicative (ZMod p)) =
      Group.breadth p (Multiplicative (ZMod p)) + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Nontrivial (Multiplicative (ZMod p)) :=
    Equiv.nontrivial Multiplicative.toAdd
  have hle : Group.nilpotencyClass (Multiplicative (ZMod p)) ≤ 1 :=
    Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr inferInstance
  have hne0 : Group.nilpotencyClass (Multiplicative (ZMod p)) ≠ 0 := by
    intro h0
    have := Group.nilpotencyClass_zero_iff_subsingleton.mp h0
    exact false_of_nontrivial_of_subsingleton (Multiplicative (ZMod p))
  rw [breadth_multiplicative_zmod p]
  omega

private lemma elemBreadth_le_one_of_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (hcard : Nat.card G = p ^ 3)
    (hZc : Nat.card (Subgroup.center G) = p) (x : G) :
    Group.elemBreadth p x ≤ 1 := by
  have hp : p.Prime := Fact.out
  by_cases hxz : x ∈ Subgroup.center G
  · rw [(Group.elemBreadth_eq_zero_iff_mem_center hG x).mpr hxz]
    exact Nat.zero_le 1
  · have hC_lt : Subgroup.center G < Subgroup.centralizer ({x} : Set G) :=
      lt_of_le_of_ne (Subgroup.center_le_centralizer _) fun heq ↦
        hxz (heq ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hcard_lt : Nat.card (Subgroup.center G) <
        Nat.card (Subgroup.centralizer ({x} : Set G)) := Subgroup.card_lt_of_lt hC_lt
    obtain ⟨k, hk⟩ := (hG.to_subgroup (Subgroup.centralizer ({x} : Set G))).exists_card_eq
    rw [hZc, hk] at hcard_lt
    have hk2 : 2 ≤ k := by
      by_contra hk1
      have hk1' : k ≤ 1 := by omega
      exact hcard_lt.not_ge (by simpa using Nat.pow_le_pow_right hp.pos hk1')
    have hp2_le : p ^ 2 ≤ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
      rw [hk]
      exact Nat.pow_le_pow_right hp.pos hk2
    have hmul := (Subgroup.centralizer ({x} : Set G)).index_mul_card
    rw [hcard] at hmul
    have hidx_mul : (Subgroup.centralizer ({x} : Set G)).index * p ^ 2 ≤ p * p ^ 2 := by
      calc
        (Subgroup.centralizer ({x} : Set G)).index * p ^ 2
            ≤ (Subgroup.centralizer ({x} : Set G)).index *
                Nat.card (Subgroup.centralizer ({x} : Set G)) := Nat.mul_le_mul_left _ hp2_le
        _ = p ^ 3 := hmul
        _ = p * p ^ 2 := by ring
    have hidx_le : (Subgroup.centralizer ({x} : Set G)).index ≤ p :=
      Nat.le_of_mul_le_mul_right hidx_mul (pow_pos hp.pos 2)
    rw [← Group.pow_elemBreadth_eq_index hG x] at hidx_le
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by simpa using hidx_le)

/-- Every noncommutative group $G$ of prime-cube order $p^3$ ($p$ prime) has breadth
$\mathrm{b}_p(G) = 1$. -/
theorem breadth_eq_one_of_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 3) (hnoncomm : ¬ IsMulCommutative G) : Group.breadth p G = 1 := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hmax : IsMaximalClassPGroup p G :=
    (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnoncomm
  have hle1 : Group.breadth p G ≤ 1 := Group.breadth_le_iff.mpr
    (elemBreadth_le_one_of_natCard_eq_prime_cube hG hcard hmax.natCard_center)
  have hne0 : Group.breadth p G ≠ 0 := by
    rw [ne_eq, Group.breadth_eq_zero_iff hG]
    exact hnoncomm
  omega

/-- Every noncommutative group $G$ of prime-cube order $p^3$ ($p$ prime) has covering breadth
$\mathrm{cb}_p(G) = 1$. -/
theorem coveringBreadth_eq_one_of_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hcard : Nat.card G = p ^ 3) (hnoncomm : ¬ IsMulCommutative G) :
    Group.coveringBreadth p G = 1 := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hE : IsExtraspecialPGroup p G :=
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnoncomm
  have hG : IsPGroup p G := (isExtraspecialPGroup_iff.mp hE).1
  have hzc : Subgroup.center G ≤ _root_.commutator G := (isExtraspecialPGroup_iff.mp hE).2.2.1.ge
  have hnt : Nontrivial G := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnoncomm inferInstance
  have h1 : 1 ≤ Group.coveringBreadth p G :=
    one_le_coveringBreadth_of_center_le_commutator hG hzc
  have hle1 : Group.coveringBreadth p G ≤ 1 :=
    (Group.coveringBreadth_le_breadth p G).trans_eq
      (Group.breadth_eq_one_of_natCard_eq_prime_cube hcard hnoncomm)
  omega

/-- Non-abelian $p = 2$ breadth witness: `DihedralGroup 4` ($D_8$, order $8$) has breadth $1$. -/
theorem breadth_two_dihedralGroup_four : Group.breadth 2 (DihedralGroup 4) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.breadth_eq_one_of_natCard_eq_prime_cube
    (by rw [DihedralGroup.nat_card]; decide) IsPGroup.not_isMulCommutative_dihedralGroup_four

/-- Non-abelian $p = 2$ covering-breadth witness: `DihedralGroup 4` ($D_8$) has covering breadth
$1$. -/
theorem coveringBreadth_two_dihedralGroup_four :
    Group.coveringBreadth 2 (DihedralGroup 4) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.coveringBreadth_eq_one_of_natCard_eq_prime_cube
    (by rw [DihedralGroup.nat_card]; decide) IsPGroup.not_isMulCommutative_dihedralGroup_four

/-- Sharpness witness at $p = 2$: `DihedralGroup 4` attains equality
$\mathrm{cl}(D_8) = 2 = \mathrm{b}_2(D_8) + 1$ in `Group.ClassBreadthConjecture 2`. -/
theorem nilpotencyClass_dihedralGroup_four_eq_breadth_add_one :
    Group.nilpotencyClass (DihedralGroup 4) = Group.breadth 2 (DihedralGroup 4) + 1 := by
  rw [IsPGroup.nilpotencyClass_dihedralGroup_four, breadth_two_dihedralGroup_four]

/-- For every prime $p$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` (order $p^3$)
has breadth $1$. -/
theorem breadth_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    Group.breadth p (TauCeti.HeisenbergGroup (ZMod p)) = 1 :=
  Group.breadth_eq_one_of_natCard_eq_prime_cube
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])
    (isMaximalClassPGroup_heisenbergGroup_zmod.not_isMulCommutative)

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` has covering breadth $1$. -/
theorem coveringBreadth_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    Group.coveringBreadth p (TauCeti.HeisenbergGroup (ZMod p)) = 1 :=
  Group.coveringBreadth_eq_one_of_natCard_eq_prime_cube
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])
    (isMaximalClassPGroup_heisenbergGroup_zmod.not_isMulCommutative)

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` has nilpotency class $2$. -/
theorem nilpotencyClass_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod p)) = 2 :=
  isMaximalClassPGroup_heisenbergGroup_zmod (p := p) |>.nilpotencyClass_eq_of_natCard_eq_pow
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` attains equality
$\mathrm{cl} = 2 = \mathrm{b}_p + 1$. -/
theorem nilpotencyClass_heisenbergGroup_zmod_eq_breadth_add_one (p : ℕ) [Fact p.Prime] :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod p)) =
      Group.breadth p (TauCeti.HeisenbergGroup (ZMod p)) + 1 := by
  rw [nilpotencyClass_heisenbergGroup_zmod p, breadth_heisenbergGroup_zmod p]

/-- Odd-prime ($p = 3 > 2$) non-abelian breadth witness: `TauCeti.HeisenbergGroup (ZMod 3)` has
breadth $1$. -/
theorem breadth_three_heisenbergGroup_zmod_three :
    Group.breadth 3 (TauCeti.HeisenbergGroup (ZMod 3)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact breadth_heisenbergGroup_zmod 3

/-- Odd-prime ($p = 3 > 2$) non-abelian covering-breadth witness:
`TauCeti.HeisenbergGroup (ZMod 3)` has covering breadth $1$. -/
theorem coveringBreadth_three_heisenbergGroup_zmod_three :
    Group.coveringBreadth 3 (TauCeti.HeisenbergGroup (ZMod 3)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact coveringBreadth_heisenbergGroup_zmod 3

/-- Odd-prime ($p = 3 > 2$) nilpotency class witness: `TauCeti.HeisenbergGroup (ZMod 3)` has
nilpotency class $2$. -/
theorem nilpotencyClass_heisenbergGroup_zmod_three :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact nilpotencyClass_heisenbergGroup_zmod 3

/-- Odd-prime ($p = 3 > 2$) sharpness witness for `Group.OddPrimeClassBreadthConjecture`:
`TauCeti.HeisenbergGroup (ZMod 3)` attains equality $\mathrm{cl} = 2 = \mathrm{b}_3 + 1$. -/
theorem nilpotencyClass_heisenbergGroup_zmod_three_eq_breadth_add_one :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) =
      Group.breadth 3 (TauCeti.HeisenbergGroup (ZMod 3)) + 1 := by
  rw [nilpotencyClass_heisenbergGroup_zmod_three, breadth_three_heisenbergGroup_zmod_three]

end Witnesses

end Group

end
