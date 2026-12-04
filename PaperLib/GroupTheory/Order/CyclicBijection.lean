module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.OrderOfElement.PPart

import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.OrderOfElement.OrderBijection

/-!
# Order-Dividing Bijections onto Cyclic Groups and Totient Divisor Partitions

This module formalizes order-dividing bijections from finite groups onto cyclic groups of the same
cardinality ($\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for all $x \in G$), their equivalence with
totient divisor partitions, unconditional theorems for cyclic, $p$-group, nilpotent, solvable, and
simple ($A_5$) groups as well as unconditional $p$-part order-dividing cyclic bijections for
arbitrary finite groups, sharpness and reverse-divisibility counterexamples, and Isaacs's Kourovka
Notebook Problem 18.1 (`Group.IsaacsCyclicBijectionConjecture`).

## Main declarations

- **Core predicates and equivalences (`Monoid`, `MulEquiv`, `Group`)**:
  - `Monoid.HasOrderDvdCyclicBijection`, `Monoid.hasOrderDvdCyclicBijection_def`,
    `Monoid.hasOrderDvdCyclicBijection_iff`, `MulEquiv.hasOrderDvdCyclicBijection_iff`.
  - `Group.HasOrderDvdCyclicBijection.prod_of_coprime`,
    `Group.HasOrderDvdCyclicBijection.pi_of_pairwise_coprime`.
  - `Group.IsTotientDivisorPartition`, `Group.isTotientDivisorPartition_def`,
    `Group.isTotientDivisorPartition_iff`, `Group.totientDivisorPartitionOfEquiv`,
    `Group.totientDivisorPartitionOfEquiv_def`, `Group.totientDivisorPartitionOfEquiv_of_mem`,
    `Group.totientDivisorPartitionOfEquiv_of_notMem`,
    `Group.mem_totientDivisorPartitionOfEquiv_iff`,
    `Group.bijOn_totientDivisorPartitionOfEquiv`,
    `Group.isTotientDivisorPartition_totientDivisorPartitionOfEquiv`,
    `Group.hasOrderDvdCyclicBijection_of_isTotientDivisorPartition`,
    `Group.hasOrderDvdCyclicBijection_iff_exists_isTotientDivisorPartition`.
  - `Group.elementOrderSum_le_cyclicElementOrderSum_of_orderOf_dvd`,
    `Group.elementOrderSum_eq_cyclicElementOrderSum_iff_of_orderOf_dvd`,
    `Group.forall_orderOf_eq_iff_isCyclic_of_orderOf_dvd`.
- **Unconditional theorems**:
  - `IsCyclic.hasOrderDvdCyclicBijection`: all cyclic groups (finite or infinite).
  - `Finite.exists_equiv_le_of_card_sublevel_le`: sublevel-domination bijection lemma.
  - `IsPGroup.hasOrderDvdCyclicBijection`: all finite $p$-groups via sublevel domination.
  - `Group.IsNilpotent.hasOrderDvdCyclicBijection`: all finite nilpotent groups via Sylow products.
  - `Group.IsSolvable.hasOrderDvdCyclicBijection`: Ladisch's theorem for all finite solvable groups.
  - `Group.hasOrderDvdCyclicBijection_perm_fin_three` and
    `Group.hasOrderDvdCyclicBijection_alternatingGroup_fin_five`: non-nilpotent ($S_3$) and
    non-solvable ($A_5$) witnesses.
  - `Group.exists_equiv_zmod_orderOf_pPart_dvd`: unconditional $p$-part order-dividing bijection
    $\mathrm{ord}(x_p) \mid \mathrm{ord}(f(x)_p)$ for every finite group $G$ and prime $p$.
- **Sharpness, reverse-divisibility, and power-map counterexamples**:
  - `Monoid.not_hasOrderDvdCyclicBijection_zmod_two`: dropping `Group` to `Monoid`.
  - `Group.not_hasOrderDvdCyclicBijection_nat_arrow_zmod_two`: dropping `[Finite G]`.
  - `Group.exists_not_orderOf_eq_of_not_isCyclic`: non-existence of order-preserving bijections on
    non-cyclic finite groups.
  - `Group.isCyclic_iff_exists_equiv_zmod_orderOf_map_dvd`,
    `Group.not_exists_equiv_zmod_orderOf_map_dvd_of_not_isCyclic`,
    `Group.not_exists_equiv_zmod_orderOf_map_dvd_zmod_six_prod`,
    `Group.not_exists_equiv_zmod_orderOf_map_dvd_alternatingGroup_fin_five`: refutation of reverse
    divisibility $\mathrm{ord}(f(x)) \mid \mathrm{ord}(x)$ on non-cyclic finite groups, with
    concrete witnesses $C_6 \times C_6$ and $A_5$.
  - `Group.not_exists_equiv_zmod_map_sq_zmod_two_prod`: refutation of square-commuting bijections
    $f(x^2) = f(x)^2$ from $C_2 \times C_2$ onto $C_4$.
  - `Group.elementOrderSum_perm_fin_three_lt_cyclic`,
    `Group.elementOrderSum_zmod_two_prod_lt_cyclic`: explicit non-cyclic witnesses
    $\psi(S_3) = 13 < 21 = \psi(C_6)$ and $\psi(C_2 \times C_2) = 7 < 11 = \psi(C_4)$.
- **Isaacs's Kourovka Problem 18.1 and conditional general-group corollaries**:
  - `Group.IsaacsCyclicBijectionConjecture`, `Group.isaacsCyclicBijectionConjecture_def`,
    `Group.isaacsCyclicBijectionConjecture_iff`.
  - `Group.exists_equiv_zmod_and_isTotientDivisorPartition_of_hasOrderDvdCyclicBijection`,
    `Group.IsSolvable.exists_equiv_zmod_and_isTotientDivisorPartition`,
    `Group.elementOrderSum_le_cyclicElementOrderSum_of_hasOrderDvdCyclicBijection`.
-/

@[expose] public section

/-! ### 1. Order-Dividing Cyclic Bijections, Coprime Products, and Totient Partitions -/

namespace Monoid

/-- A monoid $M$ admits an order-dividing cyclic bijection if there exists a bijection
$f : M \simeq \mathrm{Multiplicative}(\mathbb{Z}/|M|\mathbb{Z})$ such that
$\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for every $x \in M$.

Note: this predicate is intended for finite monoids (where `Nat.card M > 0`). For an infinite
monoid, `Nat.card M = 0` and every non-identity element of `Multiplicative (ZMod 0)` has
`orderOf = 0`, so divisibility `orderOf x ∣ 0` holds vacuously for any bijection mapping `1` to
`1` on a countable infinite monoid. -/
def HasOrderDvdCyclicBijection (M : Type*) [Monoid M] : Prop :=
  ∃ f : M ≃ Multiplicative (ZMod (Nat.card M)), ∀ x : M, orderOf x ∣ orderOf (f x)

/-- Definitional expansion of `Monoid.HasOrderDvdCyclicBijection`. -/
theorem hasOrderDvdCyclicBijection_def (M : Type*) [Monoid M] :
    HasOrderDvdCyclicBijection M =
      ∃ f : M ≃ Multiplicative (ZMod (Nat.card M)), ∀ x : M, orderOf x ∣ orderOf (f x) :=
  rfl

/-- Characterization of `Monoid.HasOrderDvdCyclicBijection`. -/
theorem hasOrderDvdCyclicBijection_iff (M : Type*) [Monoid M] :
    HasOrderDvdCyclicBijection M ↔
      ∃ f : M ≃ Multiplicative (ZMod (Nat.card M)), ∀ x : M, orderOf x ∣ orderOf (f x) :=
  Iff.rfl

end Monoid

namespace MulEquiv

/-- Multiplicative isomorphisms preserve `Monoid.HasOrderDvdCyclicBijection`. -/
theorem hasOrderDvdCyclicBijection_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) :
    Monoid.HasOrderDvdCyclicBijection M₁ ↔ Monoid.HasOrderDvdCyclicBijection M₂ := by
  have hcard : Nat.card M₁ = Nat.card M₂ := Nat.card_congr e.toEquiv
  rw [Monoid.hasOrderDvdCyclicBijection_iff, Monoid.hasOrderDvdCyclicBijection_iff, ← hcard]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨e.symm.toEquiv.trans f, fun x ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨e.toEquiv.trans f, fun x ↦ ?_⟩⟩
  · simpa [e.symm.orderOf_eq] using hf (e.symm x)
  · simpa [e.orderOf_eq] using hf (e x)

end MulEquiv

namespace Group

section CoprimeProducts

private def mulZModProdEquiv (n₁ n₂ : ℕ) :
    Multiplicative (ZMod n₁) × Multiplicative (ZMod n₂) ≃* Multiplicative (ZMod n₁ × ZMod n₂) where
  toFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  invFun q := (Multiplicative.ofAdd q.toAdd.1, Multiplicative.ofAdd q.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma natCard_multiplicative_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Binary coprime direct-product closure for `Monoid.HasOrderDvdCyclicBijection`: if finite groups
$G_1$ and $G_2$ have coprime cardinalities and admit order-dividing cyclic bijections, then
$G_1 \times G_2$ admits an order-dividing cyclic bijection. -/
theorem HasOrderDvdCyclicBijection.prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂))
    (h₁ : Monoid.HasOrderDvdCyclicBijection G₁) (h₂ : Monoid.HasOrderDvdCyclicBijection G₂) :
    Monoid.HasOrderDvdCyclicBijection (G₁ × G₂) := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  let n₁ := Nat.card G₁
  let n₂ := Nat.card G₂
  have : NeZero n₁ := ⟨Nat.card_pos.ne'⟩
  have : NeZero n₂ := ⟨Nat.card_pos.ne'⟩
  let ψ : Multiplicative (ZMod n₁) × Multiplicative (ZMod n₂) ≃*
      Multiplicative (ZMod (n₁ * n₂)) :=
    (mulZModProdEquiv n₁ n₂).trans (ZMod.chineseRemainder hcop).symm.toAddEquiv.toMultiplicative
  rw [Monoid.hasOrderDvdCyclicBijection_iff, Nat.card_prod]
  refine ⟨(f₁.prodCongr f₂).trans ψ.toEquiv, fun ⟨x₁, x₂⟩ ↦ ?_⟩
  have hx_cop : Nat.Coprime (orderOf x₁) (orderOf x₂) :=
    (hcop.coprime_dvd_left (orderOf_dvd_natCard x₁)).coprime_dvd_right (orderOf_dvd_natCard x₂)
  have hy_dvd₁ : orderOf (f₁ x₁) ∣ n₁ := by
    simpa only [natCard_multiplicative_zmod] using orderOf_dvd_natCard (f₁ x₁)
  have hy_dvd₂ : orderOf (f₂ x₂) ∣ n₂ := by
    simpa only [natCard_multiplicative_zmod] using orderOf_dvd_natCard (f₂ x₂)
  have hy_cop : Nat.Coprime (orderOf (f₁ x₁)) (orderOf (f₂ x₂)) :=
    (hcop.coprime_dvd_left hy_dvd₁).coprime_dvd_right hy_dvd₂
  change orderOf (x₁, x₂) ∣ orderOf (ψ (f₁ x₁, f₂ x₂))
  rw [ψ.orderOf_eq, Prod.orderOf_mk, Prod.orderOf_mk, hx_cop.lcm_eq_mul, hy_cop.lcm_eq_mul]
  exact mul_dvd_mul (hf₁ x₁) (hf₂ x₂)

/-- Finite indexed coprime direct-product closure for `Monoid.HasOrderDvdCyclicBijection`: if a
finite family $\{G_i\}_{i \in \iota}$ of finite groups has pairwise coprime cardinalities and each
$G_i$ admits an order-dividing cyclic bijection, then $\prod_i G_i$ admits an order-dividing cyclic
bijection. -/
theorem HasOrderDvdCyclicBijection.pi_of_pairwise_coprime {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j)))
    (hG : ∀ i, Monoid.HasOrderDvdCyclicBijection (G i)) :
    Monoid.HasOrderDvdCyclicBijection (∀ i, G i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hs : ∀ s : Finset ι, Monoid.HasOrderDvdCyclicBijection (∀ i : ↥s, G i.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Subsingleton (∀ i : ↥(∅ : Finset ι), G i.1) :=
        ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ absurd hi (Finset.notMem_empty _)⟩
      rw [Monoid.hasOrderDvdCyclicBijection_iff, Nat.card_unique]
      let e0 : (∀ i : ↥(∅ : Finset ι), G i.1) ≃ Multiplicative (ZMod 1) :=
        { toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      refine ⟨e0, fun x ↦ ?_⟩
      rw [Subsingleton.elim x 1, orderOf_one]
      exact one_dvd _
    | insert a s ha ih =>
      have eSplit : (∀ i : ↥(insert a s), G i.1) ≃* G a × (∀ i : ↥s, G i.1) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦
            if h : i.1 = a then cast (congrArg G h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f ↦ funext fun ⟨v, hv⟩ ↦ by
            dsimp only
            split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨v, hv⟩ ↦ by
            have hne : v ≠ a := fun heq ↦ ha (heq ▸ hv)
            simp [hne])
          map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
      have hcop_prod : (Nat.card (G a)).Coprime (Nat.card (∀ i : ↥s, G i.1)) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_right fun i _ ↦ hcop (fun heq ↦ ha (heq ▸ i.2))
      exact (eSplit.hasOrderDvdCyclicBijection_iff).mpr
        (HasOrderDvdCyclicBijection.prod_of_coprime hcop_prod (hG a) ih)
  have eUniv : (∀ i : ↥(Finset.univ : Finset ι), G i.1) ≃* (∀ i : ι, G i) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i ↦ f i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (eUniv.hasOrderDvdCyclicBijection_iff).mp (hs Finset.univ)

end CoprimeProducts

section TotientDivisorPartition

/-- A family `L : ℕ → Set G` is a totient divisor partition of a group `G` if `L d = ∅` outside
the positive divisor finset `(Nat.card G).divisors`, the sets `L d` (`d ∈ (Nat.card G).divisors`)
form a pairwise disjoint cover of `Set.univ`, and each `L d` has cardinality `d.totient` and
consists of solutions to `x ^ d = 1`. -/
def IsTotientDivisorPartition (G : Type*) [Group G] (L : ℕ → Set G) : Prop :=
  (∀ d ∉ (Nat.card G).divisors, L d = ∅) ∧
    (⋃ d ∈ (Nat.card G).divisors, L d) = Set.univ ∧
    ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint L ∧
    ∀ d ∈ (Nat.card G).divisors, Nat.card (L d) = d.totient ∧ ∀ x ∈ L d, x ^ d = 1

/-- Definitional expansion of `Group.IsTotientDivisorPartition`. -/
theorem isTotientDivisorPartition_def (G : Type*) [Group G] (L : ℕ → Set G) :
    IsTotientDivisorPartition G L =
      ((∀ d ∉ (Nat.card G).divisors, L d = ∅) ∧
        (⋃ d ∈ (Nat.card G).divisors, L d) = Set.univ ∧
        ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint L ∧
        ∀ d ∈ (Nat.card G).divisors, Nat.card (L d) = d.totient ∧ ∀ x ∈ L d, x ^ d = 1) :=
  rfl

/-- Characterization of `Group.IsTotientDivisorPartition`. -/
theorem isTotientDivisorPartition_iff (G : Type*) [Group G] (L : ℕ → Set G) :
    IsTotientDivisorPartition G L ↔
      (∀ d ∉ (Nat.card G).divisors, L d = ∅) ∧
        (⋃ d ∈ (Nat.card G).divisors, L d) = Set.univ ∧
        ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint L ∧
        ∀ d ∈ (Nat.card G).divisors, Nat.card (L d) = d.totient ∧ ∀ x ∈ L d, x ^ d = 1 :=
  Iff.rfl

/-- The totient divisor partition of `G` obtained by pulling back the exact-order slices
`Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))` along an equivalence
`f : G ≃ Multiplicative (ZMod (Nat.card G))`. -/
noncomputable def totientDivisorPartitionOfEquiv {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) : ℕ → Set G :=
  fun d ↦ if d ∈ (Nat.card G).divisors then
    f ⁻¹' Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))
  else ∅

/-- Definitional expansion of `Group.totientDivisorPartitionOfEquiv`. -/
theorem totientDivisorPartitionOfEquiv_def {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) (d : ℕ) :
    totientDivisorPartitionOfEquiv f d =
      if d ∈ (Nat.card G).divisors then
        f ⁻¹' Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))
      else ∅ :=
  rfl

/-- Evaluation of `Group.totientDivisorPartitionOfEquiv` at a positive divisor of `|G|`. -/
@[simp, grind =]
theorem totientDivisorPartitionOfEquiv_of_mem {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) {d : ℕ} (hd : d ∈ (Nat.card G).divisors) :
    totientDivisorPartitionOfEquiv f d =
      f ⁻¹' Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G))) := by
  dsimp only [totientDivisorPartitionOfEquiv]
  split_ifs
  rfl

/-- Evaluation of `Group.totientDivisorPartitionOfEquiv` outside `(Nat.card G).divisors`. -/
@[simp, grind =]
theorem totientDivisorPartitionOfEquiv_of_notMem {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) {d : ℕ} (hd : d ∉ (Nat.card G).divisors) :
    totientDivisorPartitionOfEquiv f d = ∅ := by
  dsimp only [totientDivisorPartitionOfEquiv]
  split_ifs
  rfl

/-- Membership characterization for `Group.totientDivisorPartitionOfEquiv`. -/
@[simp, grind =]
theorem mem_totientDivisorPartitionOfEquiv_iff {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) {d : ℕ} {x : G} :
    x ∈ totientDivisorPartitionOfEquiv f d ↔ d ∈ (Nat.card G).divisors ∧ orderOf (f x) = d := by
  by_cases hd : d ∈ (Nat.card G).divisors <;> simp [hd, Monoid.mem_orderSlice_iff]

/-- For every `d ∈ (Nat.card G).divisors`, `f` restricts to a bijection from
`Group.totientDivisorPartitionOfEquiv f d` onto
`Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))`. -/
theorem bijOn_totientDivisorPartitionOfEquiv {G : Type*}
    (f : G ≃ Multiplicative (ZMod (Nat.card G))) {d : ℕ} (hd : d ∈ (Nat.card G).divisors) :
    Set.BijOn f (totientDivisorPartitionOfEquiv f d)
      (Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))) := by
  refine ⟨fun x hx ↦ ?_, fun _ _ _ _ h ↦ f.injective h, fun y hy ↦ ⟨f.symm y, ?_, by simp⟩⟩
  · exact (mem_totientDivisorPartitionOfEquiv_iff f).mp hx |>.2
  · exact (mem_totientDivisorPartitionOfEquiv_iff f).mpr ⟨hd, by simpa using hy⟩

private lemma natCard_orderSlice_cyclic_zmod {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) :
    Nat.card (Monoid.orderSlice d (Multiplicative (ZMod N))) = d.totient := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hcyc : IsCyclic (Multiplicative (ZMod N)) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Fintype.card (Multiplicative (ZMod N)) = N := by
    rw [Fintype.card_multiplicative, ZMod.card N]
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d _)]
  have heq : (Monoid.orderSlice d (Multiplicative (ZMod N))).toFinset =
      Finset.univ.filter fun y : Multiplicative (ZMod N) ↦ orderOf y = d := by
    ext; simp
  rw [heq]
  exact IsCyclic.card_orderOf_eq_totient (hcard.symm ▸ hd)

/-- Pulling back exact-order slices along an order-dividing bijection
`f : G ≃ Multiplicative (ZMod (Nat.card G))` produces a totient divisor partition of `G`. -/
theorem isTotientDivisorPartition_totientDivisorPartitionOfEquiv {G : Type*} [Group G]
    [Finite G] {f : G ≃ Multiplicative (ZMod (Nat.card G))}
    (hf : ∀ x : G, orderOf x ∣ orderOf (f x)) :
    IsTotientDivisorPartition G (totientDivisorPartitionOfEquiv f) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  refine ⟨fun d hd ↦ totientDivisorPartitionOfEquiv_of_notMem f hd, ?_, ?_, fun d hd ↦ ⟨?_, ?_⟩⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    have hd_dvd : orderOf (f x) ∣ Nat.card G := by
      simpa only [natCard_multiplicative_zmod] using orderOf_dvd_natCard (f x)
    have hd_mem : orderOf (f x) ∈ (Nat.card G).divisors :=
      Nat.mem_divisors.mpr ⟨hd_dvd, Nat.card_pos.ne'⟩
    exact Set.mem_iUnion₂.mpr ⟨orderOf (f x), hd_mem,
      (mem_totientDivisorPartitionOfEquiv_iff f).mpr ⟨hd_mem, rfl⟩⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    dsimp only [Function.onFun]
    rw [totientDivisorPartitionOfEquiv_of_mem f (Finset.mem_coe.mp hd₁),
      totientDivisorPartitionOfEquiv_of_mem f (Finset.mem_coe.mp hd₂)]
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne (Eq.trans (Monoid.mem_orderSlice_iff.mp hx₁).symm (Monoid.mem_orderSlice_iff.mp hx₂))
  · rw [Nat.card_congr (bijOn_totientDivisorPartitionOfEquiv f hd).equiv]
    exact natCard_orderSlice_cyclic_zmod Nat.card_pos (Nat.dvd_of_mem_divisors hd)
  · intro x hx
    have hord : orderOf (f x) = d := (mem_totientDivisorPartitionOfEquiv_iff f).mp hx |>.2
    exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ hf x)

private noncomputable def sigmaEquivOfPartition {α ι : Type*} {s : Set ι} {A : ι → Set α}
    (hcov : (⋃ i ∈ s, A i) = Set.univ) (hdisj : s.PairwiseDisjoint A) :
    α ≃ Σ i : s, A i.1 where
  toFun x :=
    have hx : ∃ i ∈ s, x ∈ A i := by
      have hmem : x ∈ ⋃ i ∈ s, A i := hcov ▸ Set.mem_univ x
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨i, hi, hxi⟩
    ⟨⟨hx.choose, hx.choose_spec.1⟩, ⟨x, hx.choose_spec.2⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨x, hx⟩⟩
    have hx' : ∃ j ∈ s, x ∈ A j := by
      have hmem : x ∈ ⋃ j ∈ s, A j := hcov ▸ Set.mem_univ x
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨j, hj, hxj⟩
    have hji : hx'.choose = i :=
      hdisj.eq hx'.choose_spec.1 hi (Set.not_disjoint_iff.mpr ⟨x, hx'.choose_spec.2, hx⟩)
    have hsub : (⟨hx'.choose, hx'.choose_spec.1⟩ : s) = ⟨i, hi⟩ := Subtype.ext hji
    have helper : ∀ (j' : s) (hj' : x ∈ A j'.1),
        j' = ⟨i, hi⟩ → (⟨j', ⟨x, hj'⟩⟩ : Σ k : s, A k.1) = ⟨⟨i, hi⟩, ⟨x, hx⟩⟩ := by
      intro j' hj' h; cases h; rfl
    exact helper ⟨hx'.choose, hx'.choose_spec.1⟩ hx'.choose_spec.2 hsub

/-- Any finite group admitting a totient divisor partition admits an order-dividing cyclic
bijection onto `Multiplicative (ZMod (Nat.card G))`. -/
theorem hasOrderDvdCyclicBijection_of_isTotientDivisorPartition {G : Type*} [Group G] [Finite G]
    {L : ℕ → Set G} (hL : IsTotientDivisorPartition G L) :
    Monoid.HasOrderDvdCyclicBijection G := by
  classical
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let C := Multiplicative (ZMod (Nat.card G))
  have hcovC : (⋃ d ∈ ((Nat.card G).divisors : Set ℕ), Monoid.orderSlice d C) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_coe, Nat.mem_divisors, Monoid.mem_orderSlice_iff,
      Set.mem_univ, iff_true]
    refine ⟨orderOf y, ⟨?_, Nat.card_pos.ne'⟩, rfl⟩
    simpa only [C, natCard_multiplicative_zmod] using orderOf_dvd_natCard y
  have hdisjC : ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint (fun d ↦ Monoid.orderSlice d C) :=
    (Monoid.pairwiseDisjoint_orderSlice C).subset (Set.subset_univ _)
  let eG : G ≃ Σ d : ((Nat.card G).divisors : Set ℕ), L d.1 :=
    sigmaEquivOfPartition (by simpa using hL.2.1) hL.2.2.1
  let eC : C ≃ Σ d : ((Nat.card G).divisors : Set ℕ), Monoid.orderSlice d C :=
    sigmaEquivOfPartition hcovC hdisjC
  let eSlice (d : ((Nat.card G).divisors : Set ℕ)) : L d.1 ≃ Monoid.orderSlice d.1 C := by
    let _ := Fintype.ofFinite (L d.1)
    let _ := Fintype.ofFinite (Monoid.orderSlice d.1 C)
    refine Fintype.equivOfCardEq ?_
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      (hL.2.2.2 d.1 (Finset.mem_coe.mp d.2)).1,
      natCard_orderSlice_cyclic_zmod Nat.card_pos (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp d.2))]
  let f : G ≃ C := (eG.trans (Equiv.sigmaCongrRight eSlice)).trans eC.symm
  refine ⟨f, fun x ↦ ?_⟩
  have hx_pow : x ^ (eG x).1.1 = 1 :=
    (hL.2.2.2 (eG x).1.1 (Finset.mem_coe.mp (eG x).1.2)).2 x (eG x).2.2
  have hfx_ord : orderOf (f x) = (eG x).1.1 := (eSlice (eG x).1 (eG x).2).2
  exact hfx_ord ▸ orderOf_dvd_of_pow_eq_one hx_pow

/-- A finite group $G$ admits an order-dividing cyclic bijection onto
`Multiplicative (ZMod (Nat.card G))` if and only if $G$ admits a totient divisor partition. -/
theorem hasOrderDvdCyclicBijection_iff_exists_isTotientDivisorPartition {G : Type*} [Group G]
    [Finite G] :
    Monoid.HasOrderDvdCyclicBijection G ↔ ∃ L : ℕ → Set G, IsTotientDivisorPartition G L :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨_, isTotientDivisorPartition_totientDivisorPartitionOfEquiv hf⟩,
    fun ⟨_, hL⟩ ↦ hasOrderDvdCyclicBijection_of_isTotientDivisorPartition hL⟩

end TotientDivisorPartition

section ElementOrderSumConsequence

/-- Any order-dividing bijection `f : G ≃ Multiplicative (ZMod (Nat.card G))` yields the
element-order-sum inequality $\psi(G) \le \psi(C_{|G|})$. -/
theorem elementOrderSum_le_cyclicElementOrderSum_of_orderOf_dvd {G : Type*} [Group G] [Finite G]
    {f : G ≃ Multiplicative (ZMod (Nat.card G))} (hf : ∀ x : G, orderOf x ∣ orderOf (f x)) :
    Monoid.elementOrderSum G ≤ Nat.cyclicElementOrderSum (Nat.card G) := by
  let _ := Fintype.ofFinite G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [Monoid.elementOrderSum_eq_sum, Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum,
    ← Fintype.sum_equiv f (fun x : G ↦ orderOf (f x)) (fun y ↦ orderOf y) fun _ ↦ rfl]
  exact Finset.sum_le_sum fun x _ ↦ Nat.le_of_dvd (orderOf_pos (f x)) (hf x)

/-- Equality $\psi(G) = \psi(C_{|G|})$ holds along an order-dividing cyclic bijection $f$ if and
only if $\mathrm{ord}(x) = \mathrm{ord}(f(x))$ for every $x \in G$. -/
theorem elementOrderSum_eq_cyclicElementOrderSum_iff_of_orderOf_dvd {G : Type*} [Group G]
    [Finite G] {f : G ≃ Multiplicative (ZMod (Nat.card G))}
    (hf : ∀ x : G, orderOf x ∣ orderOf (f x)) :
    Monoid.elementOrderSum G = Nat.cyclicElementOrderSum (Nat.card G) ↔
      ∀ x : G, orderOf x = orderOf (f x) := by
  let _ := Fintype.ofFinite G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [Monoid.elementOrderSum_eq_sum, Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum,
    ← Fintype.sum_equiv f (fun x : G ↦ orderOf (f x)) (fun y ↦ orderOf y) fun _ ↦ rfl,
    Finset.sum_eq_sum_iff_of_le (fun x _ ↦ Nat.le_of_dvd (orderOf_pos (f x)) (hf x))]
  simp

/-- Along any order-dividing cyclic bijection $f : G \simeq C_{|G|}$, equality
$\mathrm{ord}(x) = \mathrm{ord}(f(x))$ holds for every $x \in G$ if and only if $G$ is cyclic. -/
theorem forall_orderOf_eq_iff_isCyclic_of_orderOf_dvd {G : Type*} [Group G] [Finite G]
    {f : G ≃ Multiplicative (ZMod (Nat.card G))} (hf : ∀ x : G, orderOf x ∣ orderOf (f x)) :
    (∀ x : G, orderOf x = orderOf (f x)) ↔ IsCyclic G := by
  rw [← elementOrderSum_eq_cyclicElementOrderSum_iff_of_orderOf_dvd hf,
    Monoid.elementOrderSum_eq_cyclicElementOrderSum_iff G]

end ElementOrderSumConsequence

end Group

/-! ### 2. Unconditional Base Cases -/

section BaseCases

/-- Every cyclic group (finite or infinite) admits an order-dividing cyclic bijection onto
`Multiplicative (ZMod (Nat.card G))`. -/
theorem IsCyclic.hasOrderDvdCyclicBijection {G : Type*} [Group G] [IsCyclic G] :
    Monoid.HasOrderDvdCyclicBijection G := by
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv ‹IsCyclic G›).symm
  exact ⟨e.toEquiv, fun x ↦ by have h := e.orderOf_eq x; exact dvd_of_eq h.symm⟩

private lemma natCard_ne_sub_one {γ : Type*} [Finite γ] (c : γ) :
    Nat.card {z : γ // z ≠ c} = Nat.card γ - 1 := by
  classical
  let _ := Fintype.ofFinite γ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquivRight (fun z ↦
      ⟨fun h ↦ Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩,
        fun h ↦ (Finset.mem_erase.mp h).1⟩)),
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]

/-- Sublevel-domination bijection lemma: for finite types $\alpha, \beta$ of equal cardinality $N$
with weights $k_1 : \alpha \to \mathbb{N}$ and $k_2 : \beta \to \mathbb{N}$ satisfying
$|\{y \in \beta \mid k_2(y) \le t\}| \le |\{x \in \alpha \mid k_1(x) \le t\}|$ for all
$t \in \mathbb{N}$, there exists a bijection $e : \alpha \simeq \beta$ with
$k_1(x) \le k_2(e(x))$ for every $x \in \alpha$. -/
theorem Finite.exists_equiv_le_of_card_sublevel_le :
    ∀ (N : ℕ) {α β : Type*} [Finite α] [Finite β],
      Nat.card α = N → Nat.card β = N →
      ∀ (k₁ : α → ℕ) (k₂ : β → ℕ),
        (∀ t : ℕ, Nat.card {y : β // k₂ y ≤ t} ≤ Nat.card {x : α // k₁ x ≤ t}) →
        ∃ e : α ≃ β, ∀ x : α, k₁ x ≤ k₂ (e x)
  | 0, α, β, _, _, hα, hβ, k₁, k₂, _ => by
    have : IsEmpty α := by
      by_contra h
      rw [not_isEmpty_iff] at h
      exact absurd hα Nat.card_pos.ne'
    have : IsEmpty β := by
      by_contra h
      rw [not_isEmpty_iff] at h
      exact absurd hβ Nat.card_pos.ne'
    exact ⟨Equiv.equivOfIsEmpty α β, fun x ↦ isEmptyElim x⟩
  | N + 1, α, β, _, _, hα, hβ, k₁, k₂, hsub => by
    classical
    have : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [Nat.card_of_isEmpty] at hα
      exact Nat.succ_ne_zero N hα.symm
    have : Nonempty β := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [Nat.card_of_isEmpty] at hβ
      exact Nat.succ_ne_zero N hβ.symm
    let _ := Fintype.ofFinite α
    let _ := Fintype.ofFinite β
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image (Finset.univ : Finset α) k₁ Finset.univ_nonempty
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_min_image (Finset.univ : Finset β) k₂ Finset.univ_nonempty
    have hk_min : k₁ x₀ ≤ k₂ y₀ := by
      by_contra hlt
      push Not at hlt
      have hemp : IsEmpty {x : α // k₁ x ≤ k₂ y₀} :=
        ⟨fun ⟨x, hx⟩ ↦ absurd (hx₀ x (Finset.mem_univ x)) (by omega)⟩
      have h0 : Nat.card {x : α // k₁ x ≤ k₂ y₀} = 0 := Nat.card_of_isEmpty
      have _ : Nonempty {y : β // k₂ y ≤ k₂ y₀} := ⟨⟨y₀, le_rfl⟩⟩
      have hpos : 0 < Nat.card {y : β // k₂ y ≤ k₂ y₀} := Nat.card_pos
      have := hsub (k₂ y₀)
      omega
    let α' := {x : α // x ≠ x₀}
    let β' := {y : β // y ≠ y₀}
    have hα' : Nat.card α' = N := by
      dsimp only [α']; rw [natCard_ne_sub_one x₀, hα]; omega
    have hβ' : Nat.card β' = N := by
      dsimp only [β']; rw [natCard_ne_sub_one y₀, hβ]; omega
    have hsub' : ∀ t : ℕ, Nat.card {y : β' // k₂ y.1 ≤ t} ≤ Nat.card {x : α' // k₁ x.1 ≤ t} := by
      intro t
      by_cases ht : t < k₂ y₀
      · have hemp : IsEmpty {y : β' // k₂ y.1 ≤ t} :=
          ⟨fun ⟨y, hy⟩ ↦ absurd (hy₀ y.1 (Finset.mem_univ y.1)) (by omega)⟩
        rw [Nat.card_of_isEmpty]
        exact Nat.zero_le _
      · have hle_y : k₂ y₀ ≤ t := not_lt.mp ht
        have hle_x : k₁ x₀ ≤ t := hk_min.trans hle_y
        have eA : Option {x : α' // k₁ x.1 ≤ t} ≃ {x : α // k₁ x ≤ t} :=
          { toFun := fun o ↦ match o with
              | none => ⟨x₀, hle_x⟩
              | some x => ⟨x.1.1, x.2⟩
            invFun := fun x ↦ if h : x.1 = x₀ then none else some ⟨⟨x.1, h⟩, x.2⟩
            left_inv := fun o ↦ by
              cases o with
              | none => simp
              | some x =>
                dsimp only
                split_ifs with h
                · exact absurd h x.1.2
                · rfl
            right_inv := fun x ↦ by
              dsimp only
              split_ifs with h
              · exact Subtype.ext h.symm
              · rfl }
        have eB : Option {y : β' // k₂ y.1 ≤ t} ≃ {y : β // k₂ y ≤ t} :=
          { toFun := fun o ↦ match o with
              | none => ⟨y₀, hle_y⟩
              | some y => ⟨y.1.1, y.2⟩
            invFun := fun y ↦ if h : y.1 = y₀ then none else some ⟨⟨y.1, h⟩, y.2⟩
            left_inv := fun o ↦ by
              cases o with
              | none => simp
              | some y =>
                dsimp only
                split_ifs with h
                · exact absurd h y.1.2
                · rfl
            right_inv := fun y ↦ by
              dsimp only
              split_ifs with h
              · exact Subtype.ext h.symm
              · rfl }
        have h1 := Nat.card_congr eA
        have h2 := Nat.card_congr eB
        rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at h1 h2
        have := hsub t
        omega
    obtain ⟨e', he'⟩ := Finite.exists_equiv_le_of_card_sublevel_le N hα' hβ'
      (fun x ↦ k₁ x.1) (fun y ↦ k₂ y.1) hsub'
    refine ⟨{ toFun := fun x ↦ if h : x = x₀ then y₀ else (e' ⟨x, h⟩).1
              invFun := fun y ↦ if h : y = y₀ then x₀ else (e'.symm ⟨y, h⟩).1
              left_inv := fun x ↦ by
                by_cases h : x = x₀
                · simp [h]
                · simp [h, (e' ⟨x, h⟩).2]
              right_inv := fun y ↦ by
                by_cases h : y = y₀
                · simp [h]
                · simp [h, (e'.symm ⟨y, h⟩).2] }, fun x ↦ ?_⟩
    by_cases h : x = x₀
    · simpa [h] using hk_min
    · simpa [h] using he' ⟨x, h⟩

/-- Every finite $p$-group admits an order-dividing cyclic bijection onto
`Multiplicative (ZMod (Nat.card G))`. -/
theorem IsPGroup.hasOrderDvdCyclicBijection {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) : Monoid.HasOrderDvdCyclicBijection G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hG
  let C := Multiplicative (ZMod (Nat.card G))
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hcardC : Nat.card C = Nat.card G := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hC : IsPGroup p C := IsPGroup.of_card (by rw [hcardC, ha])
  let k₁ : G → ℕ := fun x ↦ (orderOf x).factorization p
  let k₂ : C → ℕ := fun y ↦ (orderOf y).factorization p
  have hpowG : ∀ x : G, orderOf x = p ^ k₁ x := fun x ↦ by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG x
    dsimp only [k₁]; rw [hk, Nat.factorization_pow_self hp]
  have hpowC : ∀ y : C, orderOf y = p ^ k₂ y := fun y ↦ by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hC y
    dsimp only [k₂]; rw [hk, Nat.factorization_pow_self hp]
  have hleG : ∀ x : G, k₁ x ≤ a := fun x ↦
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (by rw [← hpowG x, ← ha]; exact orderOf_dvd_natCard x)
  have hleC : ∀ y : C, k₂ y ≤ a := fun y ↦ by
    have hdvdC : orderOf y ∣ p ^ a :=
      dvd_trans (orderOf_dvd_natCard y) (dvd_of_eq (hcardC.trans ha))
    rw [hpowC y] at hdvdC
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvdC
  have hsub : ∀ t : ℕ, Nat.card {y : C // k₂ y ≤ t} ≤ Nat.card {x : G // k₁ x ≤ t} := by
    intro t
    by_cases ht : t < a
    · have hpow_dvd : p ^ t ∣ Nat.card G := ha ▸ pow_dvd_pow p ht.le
      have e₁ : {x : G // k₁ x ≤ t} ≃ Monoid.powSolSet (p ^ t) G :=
        Equiv.subtypeEquivRight fun x ↦ by
          rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one, hpowG x,
            Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      have e₂ : {y : C // k₂ y ≤ t} ≃ Monoid.powSolSet (p ^ t) C :=
        Equiv.subtypeEquivRight fun y ↦ by
          rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one, hpowC y,
            Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      have hcyc : IsCyclic C := isAddCyclic_additive_iff.mp inferInstance
      rw [Nat.card_congr e₁, Nat.card_congr e₂,
        Group.isCyclic_iff_forall_dvd_natCard_powSolSet.mp hcyc (p ^ t) (hcardC.symm ▸ hpow_dvd)]
      exact Group.le_natCard_powSolSet hpow_dvd
    · have ha_le : a ≤ t := not_lt.mp ht
      have e₁ : {x : G // k₁ x ≤ t} ≃ G :=
        ⟨Subtype.val, fun x ↦ ⟨x, (hleG x).trans ha_le⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have e₂ : {y : C // k₂ y ≤ t} ≃ C :=
        ⟨Subtype.val, fun y ↦ ⟨y, (hleC y).trans ha_le⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e₁, Nat.card_congr e₂, hcardC]
  obtain ⟨e, he⟩ := Finite.exists_equiv_le_of_card_sublevel_le (Nat.card G) rfl hcardC k₁ k₂ hsub
  refine ⟨e, fun x ↦ ?_⟩
  rw [hpowG x, hpowC (e x)]
  exact pow_dvd_pow p (he x)

/-- Every finite nilpotent group admits an order-dividing cyclic bijection onto
`Multiplicative (ZMod (Nat.card G))`. -/
theorem Group.IsNilpotent.hasOrderDvdCyclicBijection {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] : Monoid.HasOrderDvdCyclicBijection G := by
  classical
  let P : (p : (Nat.card G).primeFactors) → Sylow p.1 G := fun p ↦ by
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩; exact default
  rw [← (Group.IsNilpotent.sylowChoiceDirectProductEquiv P).hasOrderDvdCyclicBijection_iff]
  refine Group.HasOrderDvdCyclicBijection.pi_of_pairwise_coprime (fun p q hpq ↦ ?_) fun p ↦ ?_
  · have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    exact IsPGroup.coprime_card_of_ne p.1 q.1 (fun h ↦ hpq (Subtype.ext h)) _ _
      (P p).isPGroup (P q).isPGroup
  · exact IsPGroup.hasOrderDvdCyclicBijection (Nat.prime_of_mem_primeFactors p.2) (P p).isPGroup

/-- Explicit non-nilpotent witness: the symmetric group `Equiv.Perm (Fin 3)` of order $6$ admits
an order-dividing cyclic bijection onto `Multiplicative (ZMod 6)`. -/
theorem Group.hasOrderDvdCyclicBijection_perm_fin_three :
    Monoid.HasOrderDvdCyclicBijection (Equiv.Perm (Fin 3)) := by
  let L : ℕ → Set (Equiv.Perm (Fin 3))
    | 1 => {1}
    | 2 => {Equiv.swap 1 2}
    | 3 => {Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1}
    | 6 => {Equiv.swap 0 1, Equiv.swap 0 2}
    | _ => ∅
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdiv : (Nat.card (Equiv.Perm (Fin 3))).divisors = {1, 2, 3, 6} := by
    rw [hcard]; decide
  refine Group.hasOrderDvdCyclicBijection_of_isTotientDivisorPartition (L := L) ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [hdiv] at hd
    have h1 : d ≠ 1 := fun h ↦ hd (by simp [h])
    have h2 : d ≠ 2 := fun h ↦ hd (by simp [h])
    have h3 : d ≠ 3 := fun h ↦ hd (by simp [h])
    have h6 : d ≠ 6 := fun h ↦ hd (by simp [h])
    rcases d with _ | _ | _ | _ | _ | _ | _ | d <;> simp [L] at *
  · ext x
    simp only [Set.mem_iUnion, hdiv, Finset.mem_insert, Finset.mem_singleton, Set.mem_univ,
      iff_true]
    have hcases : ∀ y : Equiv.Perm (Fin 3),
        y = 1 ∨ y = Equiv.swap 1 2 ∨
          y = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ y = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
          y = Equiv.swap 0 1 ∨ y = Equiv.swap 0 2 := by decide
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
    · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
    · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_coe, hdiv] at hd₁ hd₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (
        dsimp only [Function.onFun, L]
        rw [Set.disjoint_left]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        decide)
  · intro d hd
    rw [hdiv] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · refine ⟨by simp [L], fun x hx ↦ ?_⟩
      change x ∈ ({1} : Set (Equiv.Perm (Fin 3))) at hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx, one_pow]
    · refine ⟨by simp [L], fun x hx ↦ ?_⟩
      change x ∈ ({Equiv.swap (1 : Fin 3) 2} : Set (Equiv.Perm (Fin 3))) at hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      decide
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · change Nat.card
          ({Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
            Set (Equiv.Perm (Fin 3))) = (3 : ℕ).totient
        rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
        decide
      · simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> decide
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · change Nat.card
          ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 3))) = (6 : ℕ).totient
        rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
        decide
      · simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> decide

/-- **Ladisch's Solvable Cyclic Bijection Theorem**: every finite solvable group $G$ admits an
order-dividing cyclic bijection onto `Multiplicative (ZMod (Nat.card G))`. -/
theorem Group.IsSolvable.hasOrderDvdCyclicBijection {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : Monoid.HasOrderDvdCyclicBijection G := by
  obtain ⟨f, hf⟩ := PaperLib.Group.exists_equiv_orderOf_dvd_of_isSolvable G
  exact ⟨f, fun x ↦ hf x⟩

/-- Explicit non-solvable simple group witness: the alternating group `alternatingGroup (Fin 5)`
($A_5$, of order $60$) admits an order-dividing cyclic bijection onto
`Multiplicative (ZMod 60)`. -/
theorem Group.hasOrderDvdCyclicBijection_alternatingGroup_fin_five :
    Monoid.HasOrderDvdCyclicBijection (alternatingGroup (Fin 5)) := by
  obtain ⟨f, hf⟩ := PaperLib.Group.exists_equiv_orderOf_dvd_alternatingGroup_fin_five
  exact ⟨f, fun x ↦ hf x⟩

/-- **Unconditional $p$-part Order-Dividing Cyclic Bijection**: for every finite group $G$
(solvable or non-solvable) and every prime $p$, there exists a bijection
$f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ such that
$\mathrm{ord}(x_p) \mid \mathrm{ord}(f(x)_p)$ for all $x \in G$, proved via Frobenius's
power-solution counting theorem and sublevel domination. -/
theorem Group.exists_equiv_zmod_orderOf_pPart_dvd (G : Type*) [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) :
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)),
      ∀ x : G, orderOf (TauCeti.pPart p x) ∣ orderOf (TauCeti.pPart p (f x)) := by
  let N := Nat.card G
  have hN_pos : 0 < N := Nat.card_pos
  have hN0 : N ≠ 0 := hN_pos.ne'
  have : NeZero N := ⟨hN0⟩
  let n := N.factorization p
  let m := ordCompl[p] N
  have hNm : p ^ n * m = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop_pm : p.Coprime m := Nat.coprime_ordCompl hp hN0
  let C := Multiplicative (ZMod N)
  have hcardC : Nat.card C = N := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let k₁ : G → ℕ := fun x ↦ (orderOf x).factorization p
  let k₂ : C → ℕ := fun y ↦ (orderOf y).factorization p
  have hpowG : ∀ x : G, orderOf (TauCeti.pPart p x) = p ^ k₁ x :=
    TauCeti.orderOf_pPart p
  have hpowC : ∀ y : C, orderOf (TauCeti.pPart p y) = p ^ k₂ y :=
    TauCeti.orderOf_pPart p
  have hleG : ∀ x : G, k₁ x ≤ n := fun x ↦
    (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' hN0).mpr (orderOf_dvd_natCard x) p
  have hleC : ∀ y : C, k₂ y ≤ n := fun y ↦ by
    have hydvd : orderOf y ∣ N := by
      have hd := orderOf_dvd_natCard y
      rwa [hcardC] at hd
    exact (Nat.factorization_le_iff_dvd (orderOf_pos y).ne' hN0).mpr hydvd p
  have hcomplG : ∀ x : G, ordCompl[p] (orderOf x) ∣ m := fun x ↦ by
    have hdvd : ordCompl[p] (orderOf x) ∣ p ^ n * m := by
      rw [hNm]
      exact (Nat.ordCompl_dvd (orderOf x) p).trans (orderOf_dvd_natCard x)
    exact ((Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm.pow_right n).dvd_of_dvd_mul_left hdvd
  have hcomplC : ∀ y : C, ordCompl[p] (orderOf y) ∣ m := fun y ↦ by
    have hydvd : orderOf y ∣ N := by
      have hd := orderOf_dvd_natCard y
      rwa [hcardC] at hd
    have hdvd : ordCompl[p] (orderOf y) ∣ p ^ n * m := by
      rw [hNm]
      exact (Nat.ordCompl_dvd (orderOf y) p).trans hydvd
    exact ((Nat.coprime_ordCompl hp (orderOf_pos y).ne').symm.pow_right n).dvd_of_dvd_mul_left hdvd
  have hsub : ∀ t : ℕ, Nat.card {y : C // k₂ y ≤ t} ≤ Nat.card {x : G // k₁ x ≤ t} := by
    intro t
    by_cases ht : t < n
    · have hptm_dvd : p ^ t * m ∣ N := by
        rw [← hNm]
        exact mul_dvd_mul_right (pow_dvd_pow p ht.le) m
      have hptm_dvdC : p ^ t * m ∣ Nat.card C := by
        rwa [hcardC]
      have e₁ : {x : G // k₁ x ≤ t} ≃ Monoid.powSolSet (p ^ t * m) G :=
        Equiv.subtypeEquivRight fun x ↦ by
          rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
          refine ⟨fun hk ↦ ?_, fun hdvd ↦ ?_⟩
          · rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf x) p]
            exact mul_dvd_mul (pow_dvd_pow p hk) (hcomplG x)
          · have hp_dvd : p ^ k₁ x ∣ p ^ t * m :=
              (Nat.ordProj_dvd (orderOf x) p).trans hdvd
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
              ((hcop_pm.pow_left (k₁ x)).dvd_of_dvd_mul_right hp_dvd)
      have e₂ : {y : C // k₂ y ≤ t} ≃ Monoid.powSolSet (p ^ t * m) C :=
        Equiv.subtypeEquivRight fun y ↦ by
          rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
          refine ⟨fun hk ↦ ?_, fun hdvd ↦ ?_⟩
          · rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf y) p]
            exact mul_dvd_mul (pow_dvd_pow p hk) (hcomplC y)
          · have hp_dvd : p ^ k₂ y ∣ p ^ t * m :=
              (Nat.ordProj_dvd (orderOf y) p).trans hdvd
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
              ((hcop_pm.pow_left (k₂ y)).dvd_of_dvd_mul_right hp_dvd)
      have hcyc : IsCyclic C := isAddCyclic_additive_iff.mp inferInstance
      rw [Nat.card_congr e₁, Nat.card_congr e₂,
        Group.isCyclic_iff_forall_dvd_natCard_powSolSet.mp hcyc (p ^ t * m) hptm_dvdC]
      exact Group.le_natCard_powSolSet hptm_dvd
    · have hn_le : n ≤ t := not_lt.mp ht
      have e₁ : {x : G // k₁ x ≤ t} ≃ G :=
        ⟨Subtype.val, fun x ↦ ⟨x, (hleG x).trans hn_le⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have e₂ : {y : C // k₂ y ≤ t} ≃ C :=
        ⟨Subtype.val, fun y ↦ ⟨y, (hleC y).trans hn_le⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e₁, Nat.card_congr e₂, hcardC]
  obtain ⟨f, hf⟩ := Finite.exists_equiv_le_of_card_sublevel_le N rfl hcardC k₁ k₂ hsub
  refine ⟨f, fun x ↦ ?_⟩
  rw [hpowG x, hpowC (f x)]
  exact pow_dvd_pow p (hf x)

end BaseCases

/-! ### 3. Hypothesis-Sharpness and Reverse-Divisibility Counterexamples -/

section Sharpness

/-- Hypothesis-sharpness counterexample (dropping `Group` to `Monoid`): under multiplication, the
finite commutative monoid `ZMod 2` fails `Monoid.HasOrderDvdCyclicBijection`, because `0` has
multiplicative order `0` whereas every element of `Multiplicative (ZMod 2)` has positive order. -/
theorem Monoid.not_hasOrderDvdCyclicBijection_zmod_two :
    ¬ Monoid.HasOrderDvdCyclicBijection (ZMod 2) := by
  rintro ⟨f, hf⟩
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have : NeZero (Nat.card (ZMod 2)) := ⟨by omega⟩
  have hpos : 0 < orderOf (f (0 : ZMod 2)) := orderOf_pos _
  have hdvd := hf 0
  rw [orderOf_zero, zero_dvd_iff] at hdvd
  omega

/-- Hypothesis-sharpness counterexample (dropping `[Finite G]`): the infinite Boolean group
`ℕ → Multiplicative (ZMod 2)` fails `Monoid.HasOrderDvdCyclicBijection`, because it is
uncountable while `Multiplicative (ZMod 0)` is countable. -/
theorem Group.not_hasOrderDvdCyclicBijection_nat_arrow_zmod_two :
    ¬ Monoid.HasOrderDvdCyclicBijection (ℕ → Multiplicative (ZMod 2)) := by
  classical
  rintro ⟨f, _⟩
  have hinf : Infinite (ℕ → Multiplicative (ZMod 2)) :=
    Infinite.of_injective (fun n k ↦ if k = n then Multiplicative.ofAdd 1 else 1) fun m n h ↦ by
      have hm := congr_fun h m
      by_contra hne
      simp [hne] at hm
  have hcard : Nat.card (ℕ → Multiplicative (ZMod 2)) = 0 := Nat.card_eq_zero_of_infinite
  rw [hcard] at f
  have hcnt0 : Countable (Multiplicative (ZMod 0)) := by
    have : Countable ℤ := inferInstance
    exact (Multiplicative.toAdd : Multiplicative (ZMod 0) ≃ ℤ).countable_iff.mpr this
  have hcnt : Countable (ℕ → Multiplicative (ZMod 2)) := f.countable_iff.mpr hcnt0
  obtain ⟨g, hg⟩ := @exists_surjective_nat (ℕ → Multiplicative (ZMod 2)) _ hcnt
  refine Function.cantor_surjective (fun n : ℕ ↦ {k : ℕ | g n k = 1}) fun S ↦ ?_
  obtain ⟨n, hn⟩ := hg fun k ↦ if k ∈ S then 1 else Multiplicative.ofAdd 1
  refine ⟨n, Set.ext fun k ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hn]
  by_cases hk : k ∈ S <;> simp [hk]

/-- Reverse-divisibility characterization: a finite group $G$ admits a bijection
$f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ satisfying
$\mathrm{ord}(f(x)) \mid \mathrm{ord}(x)$ for every $x \in G$ if and only if $G$ is cyclic. -/
theorem Group.isCyclic_iff_exists_equiv_zmod_orderOf_map_dvd {G : Type*} [Group G] [Finite G] :
    IsCyclic G ↔
      ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf (f x) ∣ orderOf x := by
  refine ⟨fun hcyc ↦ ?_, ?_⟩
  · let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv hcyc).symm
    exact ⟨e.toEquiv, fun x ↦ dvd_of_eq (e.orderOf_eq x)⟩
  · rintro ⟨f, hf⟩
    have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    have hcycC : IsCyclic (Multiplicative (ZMod (Nat.card G))) :=
      isAddCyclic_additive_iff.mp inferInstance
    obtain ⟨y, hy⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcycC
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hy
    refine isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨f.symm y, ?_⟩
    refine Nat.dvd_antisymm (orderOf_dvd_natCard _) ?_
    have hdvd := hf (f.symm y)
    rwa [f.apply_symm_apply, hy] at hdvd

/-- Direction-sharpness refutation: for every non-cyclic finite group $G$, there is no bijection
$f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ with
$\mathrm{ord}(f(x)) \mid \mathrm{ord}(x)$ for all $x \in G$. -/
theorem Group.not_exists_equiv_zmod_orderOf_map_dvd_of_not_isCyclic {G : Type*} [Group G]
    [Finite G] (hG : ¬ IsCyclic G) :
    ¬ ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf (f x) ∣ orderOf x :=
  fun hex ↦ hG (Group.isCyclic_iff_exists_equiv_zmod_orderOf_map_dvd.mpr hex)

/-- Concrete abelian witness $C_6 \times C_6$: `Multiplicative (ZMod 6 × ZMod 6)` of order $36$
admits a forward order-dividing cyclic bijection ($\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$), yet
admits no reverse order-dividing cyclic bijection ($\mathrm{ord}(f(x)) \mid \mathrm{ord}(x)$). -/
theorem Group.not_exists_equiv_zmod_orderOf_map_dvd_zmod_six_prod :
    Monoid.HasOrderDvdCyclicBijection (Multiplicative (ZMod 6 × ZMod 6)) ∧
      ¬ ∃ f : Multiplicative (ZMod 6 × ZMod 6) ≃
          Multiplicative (ZMod (Nat.card (Multiplicative (ZMod 6 × ZMod 6)))),
        ∀ x : Multiplicative (ZMod 6 × ZMod 6), orderOf (f x) ∣ orderOf x := by
  refine ⟨Group.IsSolvable.hasOrderDvdCyclicBijection,
    Group.not_exists_equiv_zmod_orderOf_map_dvd_of_not_isCyclic fun hcyc ↦ ?_⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hcard : Nat.card (Multiplicative (ZMod 6 × ZMod 6)) = 36 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
  have hpow6 : g ^ 6 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    have h6 : ∀ a : ZMod 6, 6 • a = 0 := by decide
    exact Prod.ext (h6 _) (h6 _)
  have hdvd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hpow6
  rw [hg, hcard] at hdvd6
  exact absurd hdvd6 (by decide)

/-- Concrete non-solvable simple witness $A_5$: `alternatingGroup (Fin 5)` of order $60$ admits a
forward order-dividing cyclic bijection ($\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$), yet admits no
reverse order-dividing cyclic bijection ($\mathrm{ord}(f(x)) \mid \mathrm{ord}(x)$). -/
theorem Group.not_exists_equiv_zmod_orderOf_map_dvd_alternatingGroup_fin_five :
    Monoid.HasOrderDvdCyclicBijection (alternatingGroup (Fin 5)) ∧
      ¬ ∃ f : alternatingGroup (Fin 5) ≃
          Multiplicative (ZMod (Nat.card (alternatingGroup (Fin 5)))),
        ∀ x : alternatingGroup (Fin 5), orderOf (f x) ∣ orderOf x := by
  refine ⟨Group.hasOrderDvdCyclicBijection_alternatingGroup_fin_five,
    Group.not_exists_equiv_zmod_orderOf_map_dvd_of_not_isCyclic fun hcyc ↦ ?_⟩
  have hcomm := hcyc.isMulCommutative
  let g₁ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let g₂ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have heq : g₁ * g₂ = g₂ * g₁ := hcomm.is_comm.comm g₁ g₂
  exact absurd heq (by decide)

/-- Power-compatibility counterexample on $C_2 \times C_2$: although $C_2 \times C_2$ admits an
order-dividing bijection onto $C_4$, no bijection
$f : \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) \simeq
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ commutes with squaring ($f(x^2) = f(x)^2$). -/
theorem Group.not_exists_equiv_zmod_map_sq_zmod_two_prod :
    ¬ ∃ f : Multiplicative (ZMod 2 × ZMod 2) ≃ Multiplicative (ZMod 4),
      ∀ x : Multiplicative (ZMod 2 × ZMod 2), f (x ^ 2) = f x ^ 2 := by
  rintro ⟨f, hf⟩
  have hsq1 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
    exact Prod.ext (h2 _) (h2 _)
  have hf1 : f 1 = 1 := by
    have h := hf 1
    rw [one_pow, sq] at h
    exact mul_left_cancel ((h.symm).trans (mul_one (f 1)).symm)
  let y : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hy_sq : y ^ 2 = 1 := by
    have h := hf (f.symm y)
    rw [hsq1, hf1, f.apply_symm_apply] at h
    exact h.symm
  exact absurd hy_sq (by decide)

/-- No bijection from a non-cyclic finite group $G$ onto
`Multiplicative (ZMod (Nat.card G))` preserves all element orders. -/
theorem Group.exists_not_orderOf_eq_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hG : ¬ IsCyclic G) (f : G ≃ Multiplicative (ZMod (Nat.card G))) :
    ∃ x : G, orderOf x ≠ orderOf (f x) := by
  by_contra hall
  push Not at hall
  let _ := Fintype.ofFinite G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hsum : Monoid.elementOrderSum G = Nat.cyclicElementOrderSum (Nat.card G) := by
    rw [Monoid.elementOrderSum_eq_sum, Nat.cyclicElementOrderSum_def,
      Monoid.elementOrderSum_eq_sum,
      ← Fintype.sum_equiv f (fun x ↦ orderOf (f x)) (fun y ↦ orderOf y) fun _ ↦ rfl]
    exact Finset.sum_congr rfl fun x _ ↦ hall x
  exact hG ((Monoid.elementOrderSum_eq_cyclicElementOrderSum_iff G).mp hsum)

/-- Strict non-cyclic witness on $S_3$: $\psi(S_3) = 13 < 21 = \psi(C_6)$. -/
theorem Group.elementOrderSum_perm_fin_three_lt_cyclic :
    Monoid.elementOrderSum (Equiv.Perm (Fin 3)) = 13 ∧
      Nat.cyclicElementOrderSum 6 = 21 ∧
      Monoid.elementOrderSum (Equiv.Perm (Fin 3)) < Nat.cyclicElementOrderSum 6 := by
  rw [Group.elementOrderSum_perm_fin_three, Nat.cyclicElementOrderSum_six]
  decide

/-- Strict non-cyclic witness on $C_2 \times C_2$: $\psi(C_2 \times C_2) = 7 < 11 = \psi(C_4)$. -/
theorem Group.elementOrderSum_zmod_two_prod_lt_cyclic :
    Monoid.elementOrderSum (Multiplicative (ZMod 2 × ZMod 2)) = 7 ∧
      Nat.cyclicElementOrderSum 4 = 11 ∧
      Monoid.elementOrderSum (Multiplicative (ZMod 2 × ZMod 2)) < Nat.cyclicElementOrderSum 4 := by
  have h1 : Monoid.elementOrderSum (Multiplicative (ZMod 2 × ZMod 2)) = 7 := by
    classical
    rw [Monoid.elementOrderSum_eq_sum]
    have ha : ∀ a : ZMod 2, a + a = 0 := by decide
    have hord : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
        orderOf x = if x = 1 then 1 else 2 := fun x ↦ by
      split_ifs with hx
      · subst hx; simp
      · have hsq : x ^ 2 = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, two_nsmul, Prod.ext_iff]
          exact ⟨ha _, ha _⟩
        exact orderOf_eq_prime (p := 2) hsq hx
    rw [Finset.sum_congr rfl fun x _ ↦ hord x, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc1 : (Finset.univ.filter fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ x = 1).card = 1 := by
      rw [Finset.filter_eq' _ 1]; simp
    have hfilt2 : (Finset.univ.filter fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ ¬ x = 1) =
        (Finset.univ : Finset (Multiplicative (ZMod 2 × ZMod 2))).erase 1 := by
      ext x; simp
    have hc2 :
        (Finset.univ.filter fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ ¬ x = 1).card = 3 := by
      have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
      rw [hfilt2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    rw [hc1, hc2]
  have h2 : Nat.cyclicElementOrderSum 4 = 11 := by
    simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
  rw [h1, h2]
  decide

end Sharpness

/-! ### 4. Isaacs's Kourovka Problem 18.1 and Partition Corollaries -/

section IsaacsConjectureAndCorollaries

universe u

/-- **Isaacs's Cyclic Bijection Conjecture** (I. M. Isaacs, Problem 18.1 in V. D. Mazurov and
E. I. Khukhro, *The Kourovka Notebook: Unsolved Problems in Group Theory*, 2014): every finite
group $G$ in `Type u` admits an order-dividing bijection
$f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ satisfying
$\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for all $x \in G$. -/
def Group.IsaacsCyclicBijectionConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Monoid.HasOrderDvdCyclicBijection G

/-- Definitional expansion of `Group.IsaacsCyclicBijectionConjecture`. -/
theorem Group.isaacsCyclicBijectionConjecture_def :
    Group.IsaacsCyclicBijectionConjecture.{u} =
      ∀ (G : Type u) [Group G] [Finite G], Monoid.HasOrderDvdCyclicBijection G :=
  rfl

/-- Characterization of `Group.IsaacsCyclicBijectionConjecture`. -/
@[simp, grind =]
theorem Group.isaacsCyclicBijectionConjecture_iff :
    Group.IsaacsCyclicBijectionConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G],
        ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf x ∣ orderOf (f x) :=
  Iff.rfl

/-- Any finite group $G$ satisfying `Monoid.HasOrderDvdCyclicBijection G` simultaneously admits an
order-dividing cyclic bijection $f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$
and a compatible totient divisor partition $L : \mathbb{N} \to \mathrm{Set}\, G$ such that $f$ maps
$L(d)$ bijectively onto `Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))` for every
positive divisor $d \mid |G|$. -/
theorem Group.exists_equiv_zmod_and_isTotientDivisorPartition_of_hasOrderDvdCyclicBijection
    {G : Type u} [Group G] [Finite G] (hG : Monoid.HasOrderDvdCyclicBijection G) :
    ∃ (f : G ≃ Multiplicative (ZMod (Nat.card G))) (L : ℕ → Set G),
      (∀ x : G, orderOf x ∣ orderOf (f x)) ∧
      Group.IsTotientDivisorPartition G L ∧
      ∀ d ∈ (Nat.card G).divisors,
        Set.BijOn f (L d) (Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))) := by
  obtain ⟨f, hf⟩ := hG
  exact ⟨f, Group.totientDivisorPartitionOfEquiv f, hf,
    Group.isTotientDivisorPartition_totientDivisorPartitionOfEquiv hf,
    fun d hd ↦ Group.bijOn_totientDivisorPartitionOfEquiv f hd⟩

/-- Every finite solvable group $G$ unconditionally admits a compatible order-dividing cyclic
bijection and totient divisor partition (proved under standard Lean axioms via Ladisch's theorem).
-/
theorem Group.IsSolvable.exists_equiv_zmod_and_isTotientDivisorPartition
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ (f : G ≃ Multiplicative (ZMod (Nat.card G))) (L : ℕ → Set G),
      (∀ x : G, orderOf x ∣ orderOf (f x)) ∧
      Group.IsTotientDivisorPartition G L ∧
      ∀ d ∈ (Nat.card G).divisors,
        Set.BijOn f (L d) (Monoid.orderSlice d (Multiplicative (ZMod (Nat.card G)))) :=
  Group.exists_equiv_zmod_and_isTotientDivisorPartition_of_hasOrderDvdCyclicBijection
    Group.IsSolvable.hasOrderDvdCyclicBijection

/-- Any finite group $G$ satisfying `Monoid.HasOrderDvdCyclicBijection G` satisfies the
element-order sum bound $\psi(G) \le \psi(C_{|G|})$ directly along its cyclic bijection. -/
theorem Group.elementOrderSum_le_cyclicElementOrderSum_of_hasOrderDvdCyclicBijection
    {G : Type u} [Group G] [Finite G] (hG : Monoid.HasOrderDvdCyclicBijection G) :
    Monoid.elementOrderSum G ≤ Nat.cyclicElementOrderSum (Nat.card G) := by
  obtain ⟨_, hf⟩ := hG
  exact Group.elementOrderSum_le_cyclicElementOrderSum_of_orderOf_dvd hf

end IsaacsConjectureAndCorollaries
