module

public import PaperLib.GroupTheory.Nilpotent.LowerFittingSeries

import PaperLib.GroupTheory.Finite.FrobeniusCriterion
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Transfer
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Coprime Commutators and the Lower Fitting Series

This module develops the $\delta_k^*$-commutators of Acciarri, Shumyatsky, and
Thillaisundaram, their powers, the characteristic subgroups $\delta_k^*(G)$, finite
surjective lifting of $\delta_k^*$-commutators, the general finite identity
$\delta_1^*(G) = \gamma_\infty(G)$, the finite solvable equality
$\delta_k^*(G) = \gamma_\infty^{(k)}(G)$, and the Sylow intersection theorem
$P \cap \delta_k^*(G) = \langle c \in P \mid c \text{ is a } \delta_k^*\text{-commutator} \rangle$
(together with its $n$-th power formulation for $|G| = p^a n$ with $p \nmid n$), plus
concrete `[Nontrivial]` witnesses on $\mathrm{Sym}(3)$, $\mathrm{Sym}(4)$, and $A_5$.
All results are proved under standard Lean axioms.

## Main declarations

- `Group.IsDeltaStarCommutator`, `Group.IsDeltaStarPower`, `Subgroup.deltaStarSubgroup`,
  `Subgroup.instCharacteristicDeltaStarSubgroup`, `Subgroup.instNormalDeltaStarSubgroup`,
  `Subgroup.deltaStarSubgroup_antitone`, `Subgroup.map_deltaStarSubgroup_le`,
  `MulEquiv.map_deltaStarSubgroup`.
- `Group.exists_isDeltaStarCommutator_map_eq`, `Group.exists_isDeltaStarPower_map_eq_dvd`,
  `Subgroup.map_deltaStarSubgroup_of_surjective`, `Subgroup.deltaStarSubgroup_quotient_eq`.
- `Group.commute_of_coprime_orderOf_of_isNilpotent`,
  `Subgroup.deltaStarSubgroup_one_eq_nilpotentResidual`.
- `Subgroup.deltaStarSubgroup_eq_lowerFittingSeries_of_isSolvable`,
  `Subgroup.sylow_inf_deltaStarSubgroup_eq_closure`,
  `Subgroup.sylow_inf_deltaStarSubgroup_eq_closure_pow`.
- Concrete witnesses on `Equiv.Perm (Fin 3)`, `Equiv.Perm (Fin 4)`, and
  `alternatingGroup (Fin 5)`.
-/

public section

open scoped commutatorElement

/-! ### 1. $\delta_k^*$-commutators, powers, and subgroups -/

namespace Group

/-- An element $g \in G$ is a *$\delta_k^*$-commutator* if $k = 0$ or $g = [a, b]$ where
$a, b$ are integer powers of $\delta_{k-1}^*$-commutators with coprime orders. -/
def IsDeltaStarCommutator (G : Type*) [Group G] : ℕ → G → Prop
  | 0, _ => True
  | k + 1, g =>
    ∃ a b : G,
      (∃ c₁ : G, ∃ m₁ : ℤ, IsDeltaStarCommutator G k c₁ ∧ a = c₁ ^ m₁) ∧
      (∃ c₂ : G, ∃ m₂ : ℤ, IsDeltaStarCommutator G k c₂ ∧ b = c₂ ^ m₂) ∧
      (orderOf a).Coprime (orderOf b) ∧ g = ⁅a, b⁆

/-- An element $a \in G$ is a *$\delta_k^*$-power* if $a = c^m$ for some
$\delta_k^*$-commutator $c$ and $m \in \mathbb{Z}$. -/
def IsDeltaStarPower (G : Type*) [Group G] (k : ℕ) (a : G) : Prop :=
  ∃ c : G, ∃ m : ℤ, IsDeltaStarCommutator G k c ∧ a = c ^ m

/-- Every element of $G$ is a $\delta_0^*$-commutator. -/
@[simp]
theorem isDeltaStarCommutator_zero (G : Type*) [Group G] (g : G) :
    IsDeltaStarCommutator G 0 g := trivial

/-- Recursive characterization of $\delta_{k+1}^*$-commutators via $\delta_k^*$-powers. -/
theorem isDeltaStarCommutator_succ (G : Type*) [Group G] (k : ℕ) (g : G) :
    IsDeltaStarCommutator G (k + 1) g ↔
      ∃ a b : G, IsDeltaStarPower G k a ∧ IsDeltaStarPower G k b ∧
        (orderOf a).Coprime (orderOf b) ∧ g = ⁅a, b⁆ := Iff.rfl

/-- Definitional expansion of `Group.IsDeltaStarPower`. -/
theorem isDeltaStarPower_def (G : Type*) [Group G] (k : ℕ) (a : G) :
    IsDeltaStarPower G k a = ∃ c : G, ∃ m : ℤ, IsDeltaStarCommutator G k c ∧ a = c ^ m := by rfl

/-- Characterization of `Group.IsDeltaStarPower`. -/
theorem isDeltaStarPower_iff {G : Type*} [Group G] {k : ℕ} {a : G} :
    IsDeltaStarPower G k a ↔ ∃ c : G, ∃ m : ℤ, IsDeltaStarCommutator G k c ∧ a = c ^ m :=
  Iff.rfl

/-- The identity element is a $\delta_k^*$-commutator for every $k \in \mathbb{N}$. -/
@[simp]
theorem IsDeltaStarCommutator.one (G : Type*) [Group G] (k : ℕ) :
    IsDeltaStarCommutator G k (1 : G) := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    exact (isDeltaStarCommutator_succ G k 1).mpr
      ⟨1, 1, ⟨1, 1, ih, by simp⟩, ⟨1, 1, ih, by simp⟩, by simp, by simp⟩

variable {G H : Type*} [Group G] [Group H]

/-- Every $\delta_k^*$-commutator is a $\delta_k^*$-power. -/
theorem IsDeltaStarCommutator.isDeltaStarPower {k : ℕ} {c : G}
    (hc : IsDeltaStarCommutator G k c) : IsDeltaStarPower G k c :=
  ⟨c, 1, hc, (zpow_one c).symm⟩

/-- Integer powers of $\delta_k^*$-powers are again $\delta_k^*$-powers. -/
theorem IsDeltaStarPower.zpow {k : ℕ} {a : G} (ha : IsDeltaStarPower G k a) (n : ℤ) :
    IsDeltaStarPower G k (a ^ n) := by
  rcases ha with ⟨c, m, hc, rfl⟩; exact ⟨c, m * n, hc, (zpow_mul c m n).symm⟩

/-- Homomorphisms preserve $\delta_k^*$-commutators. -/
theorem IsDeltaStarCommutator.map (f : G →* H) {k : ℕ} {g : G}
    (hg : IsDeltaStarCommutator G k g) : IsDeltaStarCommutator H k (f g) := by
  induction k generalizing g with
  | zero => exact trivial
  | succ k ih =>
    rcases (isDeltaStarCommutator_succ G k g).mp hg with ⟨a, b, ha, hb, hcop, rfl⟩
    refine (isDeltaStarCommutator_succ H k (f ⁅a, b⁆)).mpr ⟨f a, f b, ?_, ?_, ?_,
      map_commutatorElement f a b⟩
    · rcases ha with ⟨c, m, hc, rfl⟩; exact ⟨f c, m, ih hc, map_zpow f c m⟩
    · rcases hb with ⟨c, m, hc, rfl⟩; exact ⟨f c, m, ih hc, map_zpow f c m⟩
    · exact (hcop.coprime_dvd_left (orderOf_map_dvd f a)).coprime_dvd_right (orderOf_map_dvd f b)

/-- Homomorphisms preserve $\delta_k^*$-powers. -/
theorem IsDeltaStarPower.map (f : G →* H) {k : ℕ} {a : G}
    (ha : IsDeltaStarPower G k a) : IsDeltaStarPower H k (f a) := by
  rcases ha with ⟨c, m, hc, rfl⟩; exact ⟨f c, m, hc.map f, map_zpow f c m⟩

/-- Conjugates of $\delta_k^*$-commutators are $\delta_k^*$-commutators. -/
theorem IsDeltaStarCommutator.conj {k : ℕ} {g : G}
    (hg : IsDeltaStarCommutator G k g) (x : G) :
    IsDeltaStarCommutator G k (x * g * x⁻¹) :=
  hg.map (MulAut.conj x : G →* G)

/-- Conjugates of $\delta_k^*$-powers are $\delta_k^*$-powers. -/
theorem IsDeltaStarPower.conj {k : ℕ} {a : G}
    (ha : IsDeltaStarPower G k a) (x : G) :
    IsDeltaStarPower G k (x * a * x⁻¹) :=
  ha.map (MulAut.conj x : G →* G)

/-- $\delta_1^*$-commutators are precisely commutators of elements of coprime order. -/
theorem isDeltaStarCommutator_one_iff {g : G} :
    IsDeltaStarCommutator G 1 g ↔
      ∃ a b : G, (orderOf a).Coprime (orderOf b) ∧ g = ⁅a, b⁆ := by
  rw [isDeltaStarCommutator_succ]
  exact ⟨fun ⟨a, b, _, _, hcop, h⟩ ↦ ⟨a, b, hcop, h⟩, fun ⟨a, b, hcop, h⟩ ↦
    ⟨a, b, (isDeltaStarCommutator_zero G a).isDeltaStarPower,
      (isDeltaStarCommutator_zero G b).isDeltaStarPower, hcop, h⟩⟩

end Group

namespace Subgroup

/-- The subgroup $\delta_k^*(G)$ generated by all $\delta_k^*$-commutators in $G$. -/
def deltaStarSubgroup (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | Group.IsDeltaStarCommutator G k g}

/-- Definitional expansion of `Subgroup.deltaStarSubgroup`. -/
theorem deltaStarSubgroup_def (G : Type*) [Group G] (k : ℕ) :
    deltaStarSubgroup G k = Subgroup.closure {g : G | Group.IsDeltaStarCommutator G k g} := by rfl

/-- The zeroth $\delta^*$-subgroup is $\top$. -/
@[simp, grind =]
theorem deltaStarSubgroup_zero (G : Type*) [Group G] : deltaStarSubgroup G 0 = ⊤ := by
  rw [deltaStarSubgroup_def, eq_top_iff]
  exact fun g _ ↦ subset_closure (Group.isDeltaStarCommutator_zero G g)

/-- Every $\delta_k^*$-commutator belongs to `Subgroup.deltaStarSubgroup G k`. -/
theorem isDeltaStarCommutator_mem_deltaStarSubgroup {G : Type*} [Group G] {k : ℕ} {g : G}
    (hg : Group.IsDeltaStarCommutator G k g) : g ∈ deltaStarSubgroup G k :=
  subset_closure hg

/-- Every $\delta_k^*$-power belongs to `Subgroup.deltaStarSubgroup G k`. -/
theorem isDeltaStarPower_mem_deltaStarSubgroup {G : Type*} [Group G] {k : ℕ} {a : G}
    (ha : Group.IsDeltaStarPower G k a) : a ∈ deltaStarSubgroup G k := by
  rcases ha with ⟨c, m, hc, rfl⟩
  exact zpow_mem (isDeltaStarCommutator_mem_deltaStarSubgroup hc) m

/-- `deltaStarSubgroup G k` is equally generated by all $\delta_k^*$-powers. -/
theorem deltaStarSubgroup_eq_closure_isDeltaStarPower (G : Type*) [Group G] (k : ℕ) :
    deltaStarSubgroup G k = Subgroup.closure {a : G | Group.IsDeltaStarPower G k a} :=
  le_antisymm (by rw [deltaStarSubgroup_def, closure_le]; exact fun _ hc ↦
    subset_closure hc.isDeltaStarPower)
    (by rw [closure_le]; exact fun _ ha ↦ isDeltaStarPower_mem_deltaStarSubgroup ha)

/-- Homomorphisms map `deltaStarSubgroup G k` into `deltaStarSubgroup H k`. -/
theorem map_deltaStarSubgroup_le {G H : Type*} [Group G] [Group H] (f : G →* H) (k : ℕ) :
    (deltaStarSubgroup G k).map f ≤ deltaStarSubgroup H k := by
  rw [deltaStarSubgroup_def, MonoidHom.map_closure, closure_le]
  rintro _ ⟨g, hg, rfl⟩; exact isDeltaStarCommutator_mem_deltaStarSubgroup (hg.map f)

end Subgroup

/-- Group isomorphisms preserve `Subgroup.deltaStarSubgroup`. -/
@[simp, grind =]
theorem MulEquiv.map_deltaStarSubgroup {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    (Subgroup.deltaStarSubgroup G k).map (e : G →* H) = Subgroup.deltaStarSubgroup H k := by
  refine le_antisymm (Subgroup.map_deltaStarSubgroup_le (e : G →* H) k) ?_
  calc Subgroup.deltaStarSubgroup H k
      = ((Subgroup.deltaStarSubgroup H k).map (e.symm : H →* G)).map (e : G →* H) := by
          simp [Subgroup.map_map]
    _ ≤ (Subgroup.deltaStarSubgroup G k).map (e : G →* H) :=
          Subgroup.map_mono (Subgroup.map_deltaStarSubgroup_le (e.symm : H →* G) k)

namespace Subgroup

/-- Every `Subgroup.deltaStarSubgroup G k` is characteristic in $G$. -/
instance instCharacteristicDeltaStarSubgroup {G : Type*} [Group G] (k : ℕ) :
    (deltaStarSubgroup G k).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_deltaStarSubgroup k

/-- Every `Subgroup.deltaStarSubgroup G k` is normal in $G$. -/
instance instNormalDeltaStarSubgroup {G : Type*} [Group G] (k : ℕ) :
    (deltaStarSubgroup G k).Normal :=
  normal_of_characteristic _

/-- The $\delta^*$-subgroups form an antitone chain in $k$. -/
theorem deltaStarSubgroup_antitone (G : Type*) [Group G] : Antitone (deltaStarSubgroup G) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [deltaStarSubgroup_def, closure_le]; intro g hg
    rcases (Group.isDeltaStarCommutator_succ G k g).mp hg with ⟨a, b, ha, hb, _, rfl⟩
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem (isDeltaStarPower_mem_deltaStarSubgroup ha)
      (isDeltaStarPower_mem_deltaStarSubgroup hb))
      (inv_mem (isDeltaStarPower_mem_deltaStarSubgroup ha)))
      (inv_mem (isDeltaStarPower_mem_deltaStarSubgroup hb))

end Subgroup

/-! ### 2. Finite surjective lifting of $\delta_k^*$-commutators -/

namespace Group

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {f : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hdvd)).elim
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma exists_zpow_map_eq_and_prime_dvd {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (x : G) :
    ∃ t : ℤ, f (x ^ t) = f x ∧
      ∀ p : ℕ, p.Prime → p ∣ orderOf (x ^ t) → p ∣ orderOf (f x) := by
  classical
  set a := orderOf x; set n := orderOf (f x); have ha_ne : a ≠ 0 := (orderOf_pos x).ne'
  set d := ∏ p ∈ a.primeFactors.filter (· ∣ n), p ^ (a.factorization p)
  set e := ∏ p ∈ a.primeFactors.filter (fun p ↦ ¬ p ∣ n), p ^ (a.factorization p)
  have hde : d * e = a := by
    rw [Finset.prod_filter_mul_prod_filter_not]; exact Nat.prod_factorization_pow_eq_self ha_ne
  have hcop : e.Coprime n := Nat.coprime_of_dvd fun p hp hpe hpn ↦ by
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpe
    have hqm := Finset.mem_filter.mp hq
    exact hqm.2 (((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors hqm.1)).mp (hp.dvd_of_dvd_pow hpq)) ▸ hpn)
  have hbez : (e : ℤ) * Nat.gcdA e n + (n : ℤ) * Nat.gcdB e n = 1 := by
    have h := Nat.gcd_eq_gcd_ab e n; rw [hcop.gcd_eq_one] at h; exact h.symm
  refine ⟨(e : ℤ) * Nat.gcdA e n, ?_, fun p hp hpdvd ↦ ?_⟩
  · rw [map_zpow, show (e : ℤ) * Nat.gcdA e n = 1 + (n : ℤ) * (-Nat.gcdB e n) by linarith,
      zpow_add, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  · have hxpow : (x ^ ((e : ℤ) * Nat.gcdA e n)) ^ d = 1 := by
      rw [← zpow_natCast, ← zpow_mul, show (e : ℤ) * Nat.gcdA e n * (d : ℤ) =
          (a : ℤ) * Nat.gcdA e n by rw [← hde]; push_cast; ring,
        zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp
      (hpdvd.trans (orderOf_dvd_of_pow_eq_one hxpow))
    have hqm := Finset.mem_filter.mp hq
    exact ((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors hqm.1)).mp (hp.dvd_of_dvd_pow hpq)) ▸ hqm.2

private lemma exists_isDeltaStarCommutator_and_power_lift {G H : Type*} [Group G] [Group H]
    [Finite G] {f : G →* H} (hf : Function.Surjective f) :
    ∀ k : ℕ,
      (∀ {y : H}, IsDeltaStarCommutator H k y →
        ∃ x : G, IsDeltaStarCommutator G k x ∧ f x = y) ∧
      (∀ {y : H}, IsDeltaStarPower H k y →
        ∃ x : G, IsDeltaStarPower G k x ∧ f x = y ∧
          ∀ p : ℕ, p.Prime → p ∣ orderOf x → p ∣ orderOf y) := fun k ↦ by
  induction k with
  | zero =>
    refine ⟨fun {y} _ ↦ let ⟨x, hx⟩ := hf y; ⟨x, trivial, hx⟩, fun {y} _ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := hf y
    obtain ⟨t, hft, hprime⟩ := exists_zpow_map_eq_and_prime_dvd f x₀
    exact ⟨x₀ ^ t, (isDeltaStarCommutator_zero G (x₀ ^ t)).isDeltaStarPower, hft, hprime⟩
  | succ k ih =>
    have hcomm : ∀ {y : H}, IsDeltaStarCommutator H (k + 1) y →
        ∃ x : G, IsDeltaStarCommutator G (k + 1) x ∧ f x = y := fun {y} hy ↦ by
      rcases (isDeltaStarCommutator_succ H k y).mp hy with ⟨a', b', ha', hb', hcop', rfl⟩
      obtain ⟨a, ha, rfl, hpa⟩ := ih.2 ha'; obtain ⟨b, hb, rfl, hpb⟩ := ih.2 hb'
      exact ⟨⁅a, b⁆, (isDeltaStarCommutator_succ G k ⁅a, b⁆).mpr
        ⟨a, b, ha, hb, Nat.coprime_of_dvd fun p hp hda hdb ↦
          hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd (hpa p hp hda) (hpb p hp hdb)), rfl⟩,
        map_commutatorElement f a b⟩
    refine ⟨hcomm, fun {y} ⟨c', m, hc', hy⟩ ↦ ?_⟩
    subst hy; obtain ⟨c, hc, rfl⟩ := hcomm hc'
    obtain ⟨t, hft, hprime⟩ := exists_zpow_map_eq_and_prime_dvd f (c ^ m)
    exact ⟨(c ^ m) ^ t, ⟨c, m * t, hc, (zpow_mul c m t).symm⟩, by rw [hft, map_zpow],
      fun p hp hdvd ↦ (map_zpow f c m) ▸ hprime p hp hdvd⟩

/-- Surjective homomorphisms from finite groups lift $\delta_k^*$-commutators. -/
theorem exists_isDeltaStarCommutator_map_eq {G H : Type*} [Group G] [Group H] [Finite G]
    {f : G →* H} (hf : Function.Surjective f) (k : ℕ) {y : H}
    (hy : IsDeltaStarCommutator H k y) :
    ∃ x : G, IsDeltaStarCommutator G k x ∧ f x = y :=
  (exists_isDeltaStarCommutator_and_power_lift hf k).1 hy

/-- Surjective homomorphisms from finite groups lift $\delta_k^*$-powers without
introducing new prime divisors in the element order. -/
theorem exists_isDeltaStarPower_map_eq_dvd {G H : Type*} [Group G] [Group H] [Finite G]
    {f : G →* H} (hf : Function.Surjective f) (k : ℕ) {y : H}
    (hy : IsDeltaStarPower H k y) :
    ∃ x : G, IsDeltaStarPower G k x ∧ f x = y ∧
      ∀ p : ℕ, p.Prime → p ∣ orderOf x → p ∣ orderOf y :=
  (exists_isDeltaStarCommutator_and_power_lift hf k).2 hy

end Group

namespace Subgroup

/-- Surjective homomorphisms from finite groups preserve `Subgroup.deltaStarSubgroup`. -/
theorem map_deltaStarSubgroup_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    {f : G →* H} (hf : Function.Surjective f) (k : ℕ) :
    (deltaStarSubgroup G k).map f = deltaStarSubgroup H k := by
  refine le_antisymm (map_deltaStarSubgroup_le f k) ?_
  rw [deltaStarSubgroup_def, closure_le]; intro y hy
  obtain ⟨x, hx, rfl⟩ := Group.exists_isDeltaStarCommutator_map_eq hf k hy
  exact mem_map_of_mem f (isDeltaStarCommutator_mem_deltaStarSubgroup hx)

/-- In a finite group, $\delta_k^*(G / N)$ is the image of $\delta_k^*(G)$. -/
theorem deltaStarSubgroup_quotient_eq {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (k : ℕ) :
    (deltaStarSubgroup G k).map (QuotientGroup.mk' N) = deltaStarSubgroup (G ⧸ N) k :=
  map_deltaStarSubgroup_of_surjective (QuotientGroup.mk'_surjective N) k

end Subgroup

/-! ### 3. General finite group identity for $k = 1$ -/

namespace Group

private lemma orderOf_zpow_dvd' {G : Type*} [Group G] (a : G) (m : ℤ) :
    orderOf (a ^ m) ∣ orderOf a :=
  orderOf_dvd_of_pow_eq_one <| by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- In a finite nilpotent group, elements of coprime order commute. -/
theorem commute_of_coprime_orderOf_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {a b : G} (hcop : (orderOf a).Coprime (orderOf b)) :
    Commute a b := by
  let π : Set ℕ := {p : ℕ | p ∣ orderOf a}
  have ha : a ∈ Subgroup.piCore π G := by
    rw [Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent, isPiGroup_iff]
    rintro ⟨_, hx⟩; rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, rfl⟩
    refine ⟨isOfFinOrder_of_finite _, fun p _ hdvd ↦ ?_⟩
    rw [← Subgroup.orderOf_coe] at hdvd; exact hdvd.trans (orderOf_zpow_dvd' a m)
  have hb : b ∈ Subgroup.piCore πᶜ G := by
    rw [Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent, isPiGroup_iff]
    rintro ⟨_, hx⟩; rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, rfl⟩
    refine ⟨isOfFinOrder_of_finite _, fun p hp hdvd hpa ↦ ?_⟩
    rw [← Subgroup.orderOf_coe] at hdvd
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (hdvd.trans (orderOf_zpow_dvd' b m)))
  have hcomm : Commute (⟨a, ha⟩, (1 : Subgroup.piCore πᶜ G))
      ((1 : Subgroup.piCore π G), ⟨b, hb⟩) := by simp [Commute, SemiconjBy]
  simpa [Subgroup.piCoreProdComplMulEquiv_apply] using
    hcomm.map (Subgroup.piCoreProdComplMulEquiv π G)

end Group

namespace Subgroup

/-- For every finite group $G$, $\delta_1^*(G) = \gamma_\infty(G)$. -/
theorem deltaStarSubgroup_one_eq_nilpotentResidual {G : Type*} [Group G] [Finite G] :
    deltaStarSubgroup G 1 = nilpotentResidual G := by
  refine le_antisymm ?_ ?_
  · rw [deltaStarSubgroup_def, closure_le]; intro g hg
    rcases Group.isDeltaStarCommutator_one_iff.mp hg with ⟨a, b, hcop, rfl⟩
    let q := QuotientGroup.mk' (nilpotentResidual G)
    have _ : Group.IsNilpotent (G ⧸ nilpotentResidual G) := isNilpotent_quotient_nilpotentResidual
    have hcomm := Group.commute_of_coprime_orderOf_of_isNilpotent
      ((hcop.coprime_dvd_left (orderOf_map_dvd q a)).coprime_dvd_right (orderOf_map_dvd q b))
    change ⁅a, b⁆ ∈ nilpotentResidual G; rw [← QuotientGroup.eq_one_iff]; change q ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact hcomm
  · rw [nilpotentResidual_le_iff, Group.isNilpotent_iff_forall_isPNilpotent]
    intro p hp; have _ : Fact p.Prime := ⟨hp⟩; by_contra hnot
    obtain ⟨_, b, _, hHp, _, hbcop, t, ht, hne⟩ :=
      Group.exists_isPGroup_normalizer_commutator_ne_one_of_not_isPNilpotent hp hnot
    rcases (IsPGroup.iff_orderOf.mp hHp) ⟨t, ht⟩ with ⟨r, hr⟩
    rw [← Subgroup.orderOf_coe] at hr
    have hmem : ⁅b, t⁆ ∈ deltaStarSubgroup (G ⧸ deltaStarSubgroup G 1) 1 :=
      isDeltaStarCommutator_mem_deltaStarSubgroup
        (Group.isDeltaStarCommutator_one_iff.mpr ⟨b, t, hr ▸ hbcop.pow_right r, rfl⟩)
    have hbot : deltaStarSubgroup (G ⧸ deltaStarSubgroup G 1) 1 = ⊥ := by
      rw [← deltaStarSubgroup_quotient_eq, map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hne (mem_bot.mp (hbot ▸ hmem))

end Subgroup

/-! ### 4. Structural lemmas for the solvable Sylow intersection theorem -/

namespace Subgroup

private lemma card_sup_mul_card_inf_of_normal {G : Type*} [Group G] (H K : Subgroup G) [K.Normal] :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have h1 : (K.subgroupOf H).index = (K.subgroupOf (H ⊔ K)).index := by
    rw [index_eq_card, index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient H K).toEquiv
  have hK_inf : Nat.card (K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [show K.subgroupOf H = (H ⊓ K).subgroupOf H from by ext; simp]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  have hK_sup : Nat.card (K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv
  calc Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)
      = Nat.card K * (K.subgroupOf (H ⊔ K)).index * Nat.card ↥(H ⊓ K) := by
          rw [← hK_sup, Subgroup.card_mul_index]
    _ = Nat.card K * (Nat.card (K.subgroupOf H) * (K.subgroupOf H).index) := by
          rw [← h1, hK_inf]; ring
    _ = Nat.card H * Nat.card K := by rw [Subgroup.card_mul_index, mul_comm]

private lemma sylow_inf_normal_isHall {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (K : Subgroup G) [K.Normal] :
    (((P : Subgroup G) ⊓ K).subgroupOf K).IsHallPiSubgroup {p} := by
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_singleton_iff_isPGroup.mpr ((P.isPGroup.to_le inf_le_left).of_equiv
    (subgroupOfEquivOfLe (inf_le_right : (P : Subgroup G) ⊓ K ≤ K)).symm), fun q _ hqp hdvd ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hqp; subst hqp
  have hidx_eq : (((P : Subgroup G) ⊓ K).subgroupOf K).index =
      ((P : Subgroup G).subgroupOf ((P : Subgroup G) ⊔ K)).index := by
    have h1 := Subgroup.card_mul_index (((P : Subgroup G) ⊓ K).subgroupOf K)
    have h2 := Subgroup.card_mul_index ((P : Subgroup G).subgroupOf ((P : Subgroup G) ⊔ K))
    rw [Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv] at h1
    rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv] at h2
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.card_pos (α := ↥((P : Subgroup G) ⊓ K)))
      (Nat.card_pos (α := P)))
    calc Nat.card ↥((P : Subgroup G) ⊓ K) * Nat.card P *
          (((P : Subgroup G) ⊓ K).subgroupOf K).index
        = Nat.card P * Nat.card K := by rw [← h1]; ring
      _ = Nat.card ↥((P : Subgroup G) ⊔ K) * Nat.card ↥((P : Subgroup G) ⊓ K) :=
          (card_sup_mul_card_inf_of_normal (P : Subgroup G) K).symm
      _ = Nat.card ↥((P : Subgroup G) ⊓ K) * Nat.card P *
          ((P : Subgroup G).subgroupOf ((P : Subgroup G) ⊔ K)).index := by rw [← h2]; ring
  exact (isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).not_dvd_index hp.out (Set.mem_singleton q)
    (hdvd.trans (hidx_eq ▸ ⟨((P : Subgroup G) ⊔ K).index,
      (Subgroup.relIndex_mul_index (le_sup_left : (P : Subgroup G) ≤ (P : Subgroup G) ⊔ K)).symm⟩))

private lemma sylow_inf_normal_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (K : Subgroup G) [K.Normal] :
    Nat.card ↥((P : Subgroup G) ⊓ K) = p ^ (Nat.card K).factorization p := by
  obtain ⟨Q, hQ⟩ := isHallPiSubgroup_singleton_iff.mp (sylow_inf_normal_isHall P K)
  rw [← Nat.card_congr (subgroupOfEquivOfLe (inf_le_right : (P : Subgroup G) ⊓ K ≤ K)).toEquiv,
    ← hQ, Q.card_eq_multiplicity]

private lemma mem_closure_of_prime_parts {G : Type*} [Group G] [Finite G]
    {S : Subgroup G} {x : G} (hx : ∀ p : ℕ, p.Prime → p ∣ orderOf x → TauCeti.pPart p x ∈ S) :
    x ∈ S := by
  classical
  have hord : orderOf x ≠ 0 := (orderOf_pos x).ne'
  suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ orderOf x) →
      x ^ (∏ p ∈ (orderOf x).primeFactors \ s, p ^ ((orderOf x).factorization p)) ∈ S by
    simpa using h (orderOf x).primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro _
    have hprod : ∏ p ∈ (orderOf x).primeFactors, p ^ ((orderOf x).factorization p) = orderOf x :=
      Nat.prod_factorization_pow_eq_self hord
    rw [Finset.sdiff_empty, hprod, pow_orderOf_eq_one]; exact S.one_mem
  | @insert p s hps ih =>
    intro hmem; obtain ⟨hp, hpx⟩ := hmem p (Finset.mem_insert_self p s)
    set M := ∏ q ∈ (orderOf x).primeFactors \ insert p s, q ^ ((orderOf x).factorization q)
    have hprod_eq : ∏ q ∈ (orderOf x).primeFactors \ s, q ^ ((orderOf x).factorization q) =
        p ^ ((orderOf x).factorization p) * M := by
      have hsdiff : (orderOf x).primeFactors \ s =
          insert p ((orderOf x).primeFactors \ insert p s) := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Nat.mem_primeFactors]
        by_cases h : q = p
        · subst h; simp [hp, hpx, hord, hps]
        · simp [h]
      rw [hsdiff, Finset.prod_insert (by simp)]
    have hpow1 : (x ^ M) ^ (p ^ ((orderOf x).factorization p)) ∈ S := by
      rw [← pow_mul, mul_comm M, ← hprod_eq]
      exact ih fun q hq ↦ hmem q (Finset.mem_insert_of_mem hq)
    have hpow2 : (x ^ M) ^ (ordCompl[p] (orderOf x)) ∈ S := by
      have hfree : (TauCeti.pFreePart p x) ^ (ordCompl[p] (orderOf x)) = 1 := by
        rw [← TauCeti.orderOf_pFreePart p x, pow_orderOf_eq_one]
      have hbase : x ^ (ordCompl[p] (orderOf x)) =
          (TauCeti.pPart p x) ^ (ordCompl[p] (orderOf x)) := by
        calc x ^ (ordCompl[p] (orderOf x))
            = (TauCeti.pFreePart p x * TauCeti.pPart p x) ^ (ordCompl[p] (orderOf x)) := by
                rw [TauCeti.pFreePart_mul_pPart]
          _ = (TauCeti.pFreePart p x) ^ (ordCompl[p] (orderOf x)) *
                (TauCeti.pPart p x) ^ (ordCompl[p] (orderOf x)) :=
                (TauCeti.commute_pFreePart_pPart p x).mul_pow _
          _ = (TauCeti.pPart p x) ^ (ordCompl[p] (orderOf x)) := by rw [hfree, one_mul]
      rw [← pow_mul, mul_comm M, pow_mul, hbase]; exact S.pow_mem (S.pow_mem (hx p hp hpx) _) _
    exact Subgroup.mem_of_pow_mem_of_coprime hpow1 hpow2
      ((Nat.coprime_ordCompl hp hord).pow_left _)

private lemma abelian_coprime_splitting {M : Type*} [Group M] [Finite M] {p : ℕ}
    [hp : Fact p.Prime] {A H : Subgroup M} [hA_norm : A.Normal] [IsMulCommutative A]
    (hA : IsPGroup p A) (hH : IsPiGroup ({p}ᶜ : Set ℕ) H) :
    let I := Subgroup.closure {z : M | ∃ a ∈ A, ∃ h ∈ H, z = a⁻¹ * (h * a * h⁻¹)}
    let C := A ⊓ Subgroup.centralizer (H : Set M)
    I ⊔ C = A ∧ I ⊓ C = ⊥ := by
  classical
  intro I C
  have hI_le : I ≤ A := by
    rw [closure_le]; rintro _ ⟨a, ha, h, _, rfl⟩
    exact A.mul_mem (A.inv_mem ha) (hA_norm.conj_mem a ha h)
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  let _ : Fintype H := Fintype.ofFinite H; let _ : Fintype A := Fintype.ofFinite A
  let conjA : H → A →* A := fun h ↦
    { toFun := fun a ↦ ⟨h.1 * a.1 * h.1⁻¹, hA_norm.conj_mem a.1 a.2 h.1⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  let tr : A →* A :=
    { toFun := fun a ↦ ∏ h : H, conjA h a
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp [Finset.prod_mul_distrib] }
  have htr_mem_C : ∀ a : A, (tr a : M) ∈ C := fun a ↦
    ⟨(tr a).2, Subgroup.mem_centralizer_iff.mpr fun h hh ↦ by
      have hconj : conjA ⟨h, hh⟩ (tr a) = tr a := by
        change conjA ⟨h, hh⟩ (∏ g : H, conjA g a) = ∏ g : H, conjA g a; rw [map_prod]
        have hc : ∀ g : H, conjA ⟨h, hh⟩ (conjA g a) = conjA (⟨h, hh⟩ * g) a :=
          fun _ ↦ Subtype.ext (by simp [conjA, mul_assoc])
        simp_rw [hc]; exact Fintype.prod_equiv (Equiv.mulLeft ⟨h, hh⟩) _ _ fun _ ↦ rfl
      have h1 : h * (tr a : M) * h⁻¹ = (tr a : M) := congrArg Subtype.val hconj
      calc h * (tr a : M) = (h * (tr a : M) * h⁻¹) * h := by group
        _ = (tr a : M) * h := by rw [h1]⟩
  have htr_on_C : ∀ a : A, (a : M) ∈ C → tr a = a ^ Nat.card H := fun a ha ↦ by
    have hcent : ∀ h : H, conjA h a = a := fun h ↦ Subtype.ext <| by
      change h.1 * a.1 * h.1⁻¹ = a.1
      rw [Subgroup.mem_centralizer_iff.mp ha.2 h.1 h.2, mul_inv_cancel_right]
    simp [tr, hcent, Nat.card_eq_fintype_card]
  have hpow_div_tr : ∀ a : A, ((a ^ Nat.card H * (tr a)⁻¹ : A) : M) ∈ I := fun a ↦ by
    have heq : a ^ Nat.card H * (tr a)⁻¹ = ∏ h : H, (a * (conjA h a)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Finset.prod_inv_distrib]; rfl
    rw [heq]
    suffices ∀ s : Finset H, ((∏ h ∈ s, (a * (conjA h a)⁻¹) : A) : M) ∈ I from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert h s hhs ih =>
      rw [Finset.prod_insert hhs, Subgroup.coe_mul]; refine I.mul_mem ?_ ih
      have hval : ((a * (conjA h a)⁻¹ : A) : M) = (h.1 * a.1 * h.1⁻¹)⁻¹ * a.1 := by
        simpa [conjA] using congrArg Subtype.val (Commute.all a (conjA h a)⁻¹)
      rw [hval]; simpa [mul_assoc] using I.inv_mem (subset_closure ⟨a.1, a.2, h.1, h.2, rfl⟩)
  have hcop : (Nat.card H).Coprime (Nat.card A) := Nat.coprime_of_dvd fun q hq hqH hqA ↦ by
    rcases IsPGroup.iff_card.mp hA with ⟨r, hr⟩
    exact isPiGroup_iff_prime_dvd_card.mp hH q hq hqH
      (((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow (hr ▸ hqA))) ▸
        Set.mem_singleton p)
  have hI_ker : ∀ z ∈ I, ∀ hz : z ∈ A, tr ⟨z, hz⟩ = 1 := by
    let I_A : Subgroup A := Subgroup.closure {x : A | ∃ a : A, ∃ h : H, x = a⁻¹ * conjA h a}
    have hI_le_map : I ≤ I_A.map A.subtype := by
      rw [closure_le]; rintro _ ⟨a, ha, h, hh, rfl⟩
      exact ⟨⟨a, ha⟩⁻¹ * conjA ⟨h, hh⟩ ⟨a, ha⟩, subset_closure ⟨⟨a, ha⟩, ⟨h, hh⟩, rfl⟩, rfl⟩
    have hIA_ker : I_A ≤ tr.ker := by
      rw [closure_le]; rintro _ ⟨a, h, rfl⟩; change tr (a⁻¹ * conjA h a) = 1; rw [map_mul, map_inv]
      have htr_ch : tr (conjA h a) = tr a := by
        change ∏ g : H, conjA g (conjA h a) = ∏ g : H, conjA g a
        have hc : ∀ g : H, conjA g (conjA h a) = conjA (g * h) a :=
          fun _ ↦ Subtype.ext (by simp [conjA, mul_assoc])
        simp_rw [hc]; exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl
      rw [htr_ch, inv_mul_cancel]
    intro z hz hza; rcases mem_map.mp (hI_le_map hz) with ⟨y, hy, hyz⟩
    exact (Subtype.ext hyz : y = ⟨z, hza⟩) ▸ hIA_ker hy
  refine ⟨le_antisymm (sup_le hI_le inf_le_left) fun x hxA ↦ ?_,
    le_bot_iff.mp fun x ⟨hxI, hxC⟩ ↦ ?_⟩
  · let a : A := ⟨x, hxA⟩
    have h1 : x ^ Nat.card H ∈ I ⊔ C :=
      (by simp [a, mul_assoc] : x ^ Nat.card H = ((a ^ Nat.card H * (tr a)⁻¹ : A) : M) * tr a) ▸
        Subgroup.mul_mem _ ((le_sup_left : I ≤ I ⊔ C) (hpow_div_tr a))
          ((le_sup_right : C ≤ I ⊔ C) (htr_mem_C a))
    have h2 : x ^ Nat.card A ∈ I ⊔ C := by
      have ha1 : a ^ Nat.card A = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [show x ^ Nat.card A = 1 by change ((a ^ Nat.card A : A) : M) = 1; rw [ha1]; rfl]
      exact (I ⊔ C).one_mem
    exact Subgroup.mem_of_pow_mem_of_coprime h1 h2 hcop
  · let a : A := ⟨x, hxC.1⟩
    have h1 : a ^ Nat.card H = 1 := (htr_on_C a hxC).symm.trans (hI_ker x hxI a.2)
    have h2 : a ^ Nat.card A = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact congrArg Subtype.val <| mem_bot.mp <| Subgroup.mem_of_pow_mem_of_coprime
      (show a ^ Nat.card H ∈ (⊥ : Subgroup A) by rw [mem_bot, h1])
      (show a ^ Nat.card A ∈ (⊥ : Subgroup A) by rw [mem_bot, h2]) hcop

private lemma center_inf_commutator_inf_sylow_le_frattini {L : Type*} [Group L] [Finite L]
    {p : ℕ} [hp : Fact p.Prime] (K : Sylow p L) :
    ((Subgroup.center L ⊓ _root_.commutator L).subgroupOf (K : Subgroup L)) ≤
      frattini ↥(K : Subgroup L) := by
  classical
  rw [frattini, Order.radical, le_iInf₂_iff]; intro M₀ hM₀
  have _ : Group.IsNilpotent ↥(K : Subgroup L) := K.isPGroup.isNilpotent
  obtain ⟨hM₀_norm, hM₀_idx⟩ := K.isPGroup.normal_and_index_eq_prime_of_isCoatom hM₀
  have hcard_Q : Nat.card (↥(K : Subgroup L) ⧸ M₀) = p := by rw [← Subgroup.index_eq_card, hM₀_idx]
  have _ : IsCyclic (↥(K : Subgroup L) ⧸ M₀) := isCyclic_of_prime_card hcard_Q
  let _ : CommGroup (↥(K : Subgroup L) ⧸ M₀) :=
    { (inferInstance : Group _) with mul_comm := IsMulCommutative.is_comm.comm }
  let _ : Fintype (↥(K : Subgroup L) ⧸ M₀) := Fintype.ofFinite _
  let ϕ : ↥(K : Subgroup L) →* (↥(K : Subgroup L) ⧸ M₀) := QuotientGroup.mk' M₀
  let τ : L →* (↥(K : Subgroup L) ⧸ M₀) := MonoidHom.transfer ϕ
  rintro ⟨z, hzK⟩ ⟨hz_cent, hz_comm⟩
  have hτ_one : τ z = 1 := Group.Abelianization.commutator_le_ker τ hz_comm
  have hz_c : z ∈ Subgroup.center L := hz_cent
  have hkey : ∀ (k : ℕ) (g₀ : L), g₀⁻¹ * z ^ k * g₀ ∈ (K : Subgroup L) →
      g₀⁻¹ * z ^ k * g₀ = z ^ k := fun k g₀ _ ↦ by
    rw [Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz_c k) g₀⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  have hϕ_pow : (ϕ ⟨z, hzK⟩) ^ (K : Subgroup L).index = 1 := by
    have hsub : (⟨z ^ (K : Subgroup L).index,
        MonoidHom.transfer_eq_pow_aux z hkey⟩ : ↥(K : Subgroup L)) =
        (⟨z, hzK⟩ : ↥(K : Subgroup L)) ^ (K : Subgroup L).index := Subtype.ext (by simp)
    rw [← map_pow, ← hsub, ← MonoidHom.transfer_eq_pow ϕ z hkey, hτ_one]
  have hϕ_p : (ϕ ⟨z, hzK⟩) ^ p = 1 := by
    have h1 : (ϕ ⟨z, hzK⟩) ^ Nat.card (↥(K : Subgroup L) ⧸ M₀) = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rwa [hcard_Q] at h1
  have hcop : (K : Subgroup L).index.Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr ((isHallPiSubgroup_singleton_iff.mpr ⟨K, rfl⟩).not_dvd_index
      hp.out (Set.mem_singleton p))).symm
  exact (QuotientGroup.eq_one_iff _).mp <| mem_bot.mp <| Subgroup.mem_of_pow_mem_of_coprime
    (show (ϕ ⟨z, hzK⟩) ^ (K : Subgroup L).index ∈ (⊥ : Subgroup _) by rw [mem_bot, hϕ_pow])
    (show (ϕ ⟨z, hzK⟩) ^ p ∈ (⊥ : Subgroup _) by rw [mem_bot, hϕ_p]) hcop

private lemma characteristic_map_subtype_normal {G : Type*} [Group G] {L : Subgroup G}
    [hL : L.Normal] {C : Subgroup ↥L} [hC : C.Characteristic] : (C.map L.subtype).Normal := by
  constructor; rintro _ ⟨y, hy, rfl⟩ g
  let conjL : MulAut ↥L :=
    { toFun := fun z ↦ ⟨g * z.1 * g⁻¹, hL.conj_mem z.1 z.2 g⟩
      invFun := fun z ↦ ⟨g⁻¹ * z.1 * g, by simpa using hL.conj_mem z.1 z.2 g⁻¹⟩
      left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  exact ⟨conjL y, (Subgroup.characteristic_iff_map_eq.mp hC conjL) ▸ mem_map_of_mem _ hy, rfl⟩

private lemma isNilpotent_of_normal_complement {Q : Type*} [Group Q] {A B : Subgroup Q}
    [hA : A.Normal] [hB : B.Normal] [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) : Group.IsNilpotent Q := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a ha b hb ↦
    commutatorElement_eq_one_iff_commute.mp <| mem_bot.mp <| (disjoint_iff.mp hdisj).le
      ⟨by rw [commutatorElement_def]
          simpa [mul_assoc] using A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b),
       by rw [commutatorElement_def]; exact B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)⟩
  let f : (A × B) →* Q :=
    { toFun := fun x ↦ x.1.1 * x.2.1, map_one' := by simp
      map_mul' := fun x y ↦ by
        change (x.1.1 * y.1.1) * (x.2.1 * y.2.1) = (x.1.1 * x.2.1) * (y.1.1 * y.2.1)
        rw [mul_assoc x.1.1, ← mul_assoc y.1.1, (hcomm y.1.1 y.1.2 x.2.1 x.2.2).eq,
          mul_assoc x.2.1, ← mul_assoc x.1.1] }
  exact Group.nilpotent_of_surjective f fun q ↦ by
    have hq : q ∈ A ⊔ B := hsup ▸ mem_top q; rw [Subgroup.mem_sup_of_normal_left] at hq
    rcases hq with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private lemma subcase_central_le_commutator {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {p : ℕ} [hp : Fact p.Prime] {M L N : Subgroup G}
    [L.Normal] [N.Normal] (hL_eq : L = (nilpotentResidual ↥M).map M.subtype)
    (hNL : N ≤ L) (hNp : IsPGroup p N)
    (hA1 : ∀ b ∈ M, ¬ p ∣ orderOf b → b ∈ Subgroup.centralizer (N : Set G)) :
    N ≤ (_root_.commutator ↥L).map L.subtype := by
  classical
  let L' : Subgroup G := (_root_.commutator ↥L).map L.subtype
  have hLM : L ≤ M := hL_eq ▸ map_subtype_le _
  have hL'_norm : L'.Normal := characteristic_map_subtype_normal
  let L'_M : Subgroup ↥M := L'.subgroupOf M; have _ : L'_M.Normal := hL'_norm.subgroupOf M
  let M_bar := ↥M ⧸ L'_M; let π : ↥M →* M_bar := QuotientGroup.mk' L'_M
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective L'_M
  let L_bar : Subgroup M_bar := (L.subgroupOf M).map π
  have hL_bar_eq : L_bar = nilpotentResidual M_bar := by
    have hsub : L.subgroupOf M = nilpotentResidual ↥M :=
      hL_eq ▸ comap_map_eq_self_of_injective M.subtype_injective _
    rw [show L_bar = (L.subgroupOf M).map π from rfl, hsub]
    exact map_nilpotentResidual_of_surjective hπ_surj
  have _ : L_bar.Normal := by rw [hL_bar_eq]; infer_instance
  have _ : IsMulCommutative ↥L_bar := ⟨⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <| by
    rcases mem_map.mp hx with ⟨a, ha, rfl⟩; rcases mem_map.mp hy with ⟨b, hb, rfl⟩
    have h1 : π ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      ⟨⁅(⟨a.1, ha⟩ : ↥L), (⟨b.1, hb⟩ : ↥L)⁆, commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1; exact h1.eq⟩⟩
  let _ : CommGroup ↥L_bar :=
    { (inferInstance : Group ↥L_bar) with mul_comm := IsMulCommutative.is_comm.comm }
  let N_bar : Subgroup M_bar := (N.subgroupOf M).map π
  have hN_bar_le : N_bar ≤ L_bar := map_mono (comap_mono hNL)
  have hN_bar_p : IsPGroup p N_bar :=
    (hNp.of_equiv (subgroupOfEquivOfLe (hNL.trans hLM)).symm).map π
  have hN_bar_cent : ∀ h : M_bar, ¬ p ∣ orderOf h →
      h ∈ Subgroup.centralizer (N_bar : Set M_bar) := fun h hh_cop ↦ by
    obtain ⟨m, rfl⟩ := hπ_surj h; have hm_ord : orderOf m ≠ 0 := (orderOf_pos m).ne'
    have hπ_part_one : π (TauCeti.pPart p m) = 1 := orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
      ((hp.out.coprime_iff_not_dvd.mpr hh_cop).symm.pow_right _).gcd_eq_one ▸ Nat.dvd_gcd
        (by rcases mem_zpowers_iff.mp (TauCeti.pPart_mem_zpowers p m) with ⟨k, hk⟩
            rw [← hk, map_zpow]; exact Group.orderOf_zpow_dvd' (π m) k)
        ((orderOf_map_dvd π _).trans (by rw [TauCeti.orderOf_pPart p m]))
    have hπ_free : π (TauCeti.pFreePart p m) = π m := by
      have hmul := congrArg π (TauCeti.pFreePart_mul_pPart p m)
      rwa [map_mul, hπ_part_one, mul_one] at hmul
    have hfree_cent := hA1 (TauCeti.pFreePart p m).1 (TauCeti.pFreePart p m).2
      (by rw [Subgroup.orderOf_coe]; exact TauCeti.not_dvd_orderOf_pFreePart hp.out hm_ord)
    rw [← hπ_free, Subgroup.mem_centralizer_iff]; rintro _ ⟨x, hxN, rfl⟩; rw [← map_mul, ← map_mul]
    exact congrArg π (Subtype.ext (Subgroup.mem_centralizer_iff.mp hfree_cent x.1 hxN))
  let A : Subgroup M_bar := (Subgroup.piCore ({p} : Set ℕ) ↥L_bar).map L_bar.subtype
  let B : Subgroup M_bar := (Subgroup.piCore ({p}ᶜ : Set ℕ) ↥L_bar).map L_bar.subtype
  have hA_norm : A.Normal := characteristic_map_subtype_normal
  have hB_norm : B.Normal := characteristic_map_subtype_normal
  have hA_le : A ≤ L_bar := map_subtype_le _; have hB_le : B ≤ L_bar := map_subtype_le _
  have hA_p : IsPGroup p A := isPiGroup_singleton_iff_isPGroup.mp
    ((Subgroup.isPiGroup_piCore (π := {p}) (G := ↥L_bar)).map L_bar.subtype)
  have hB_pi : IsPiGroup ({p}ᶜ : Set ℕ) B :=
    (Subgroup.isPiGroup_piCore (π := {p}ᶜ) (G := ↥L_bar)).map L_bar.subtype
  have hAB_disj : A ⊓ B = ⊥ := disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint
    disjoint_compl_right (isPiGroup_singleton_iff_isPGroup.mpr hA_p) hB_pi)
  have hAB_sup : A ⊔ B = L_bar := by
    have hsup := (Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent
      (G := ↥L_bar) (π := {p})).sup_eq_top
    simpa [A, B, map_sup, map_top, range_subtype] using congrArg (Subgroup.map L_bar.subtype) hsup
  have hN_bar_le_A : N_bar ≤ A := fun x hx ↦ ⟨⟨x, hN_bar_le hx⟩,
    Subgroup.le_piCore_of_isPiGroup (π := {p}) (N := N_bar.subgroupOf L_bar)
      (isPiGroup_singleton_iff_isPGroup.mpr
        (hN_bar_p.of_equiv (subgroupOfEquivOfLe hN_bar_le).symm)) hx, rfl⟩
  have _ : IsMulCommutative ↥A := ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <|
    show x * y = y * x from congrArg Subtype.val (mul_comm (⟨x, hA_le hx⟩ : ↥L_bar) ⟨y, hA_le hy⟩)⟩⟩
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := M_bar) ({p}ᶜ : Set ℕ)
  let I : Subgroup M_bar :=
    Subgroup.closure {z : M_bar | ∃ a ∈ A, ∃ h ∈ H, z = a⁻¹ * (h * a * h⁻¹)}
  let C : Subgroup M_bar := A ⊓ Subgroup.centralizer (H : Set M_bar)
  obtain ⟨hIC_sup, hIC_inf⟩ := abelian_coprime_splitting hA_p hH.isPiGroup
  have hN_bar_le_C : N_bar ≤ C := le_inf hN_bar_le_A fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun h hh ↦ (Subgroup.mem_centralizer_iff.mp
      (hN_bar_cent h fun hdvd ↦ hH.isPiGroup.mem_of_prime_dvd_orderOf hp.out
        ((Subgroup.orderOf_coe ⟨h, hh⟩) ▸ hdvd) (Set.mem_singleton p)) x hx).symm
  have hML_nilp : Group.IsNilpotent (M_bar ⧸ L_bar) :=
    (Group.isNilpotent_congr (QuotientGroup.quotientMulEquivOfEq hL_bar_eq)).mpr
      isNilpotent_quotient_nilpotentResidual
  let K_bar : Subgroup M_bar := L_bar ⊔ H
  have hK_bar_norm : K_bar.Normal := by
    rw [show K_bar = L_bar ⊔ H from rfl, ← QuotientGroup.comap_map_mk' L_bar H]
    exact (hH.map_quotient L_bar).normal_of_isNilpotent.comap _
  have hI_eq_comm : I = ⁅A, K_bar⁆ := le_antisymm
    (by
      rw [closure_le]; rintro _ ⟨a, ha, h, hh, rfl⟩
      rw [show a⁻¹ * (h * a * h⁻¹) = ⁅a⁻¹, h⁆ by rw [commutatorElement_def]; group]
      exact commutator_mem_commutator (A.inv_mem ha) ((le_sup_right : H ≤ K_bar) hh))
    (commutator_le.mpr fun a ha k hk ↦ by
      rw [show K_bar = L_bar ⊔ H from rfl, Subgroup.mem_sup_of_normal_left] at hk
      rcases hk with ⟨l, hl, h, hh, rfl⟩
      have hha : h * a⁻¹ * h⁻¹ ∈ A := hA_norm.conj_mem a⁻¹ (A.inv_mem ha) h
      have hcl : l * (h * a⁻¹ * h⁻¹) = (h * a⁻¹ * h⁻¹) * l :=
        congrArg Subtype.val (mul_comm (⟨l, hl⟩ : ↥L_bar) ⟨_, hA_le hha⟩)
      have hcalc : ⁅a, l * h⁆ = (a⁻¹)⁻¹ * (h * a⁻¹ * h⁻¹) := by
        rw [commutatorElement_def, inv_inv]
        calc a * (l * h) * a⁻¹ * (l * h)⁻¹ = a * (l * (h * a⁻¹ * h⁻¹)) * l⁻¹ := by group
          _ = a * ((h * a⁻¹ * h⁻¹) * l) * l⁻¹ := by rw [hcl]
          _ = a * (h * a⁻¹ * h⁻¹) := by group
      exact hcalc ▸ subset_closure ⟨a⁻¹, A.inv_mem ha, h, hh, rfl⟩)
  have hI_norm : I.Normal := hI_eq_comm ▸ Subgroup.commutator_normal A K_bar
  have hI_le_A : I ≤ A := hI_eq_comm ▸ commutator_le_left A K_bar
  let R : Subgroup M_bar := I ⊔ B; have _ : R.Normal := Subgroup.sup_normal I B
  have hR_le : R ≤ L_bar := sup_le (hI_le_A.trans hA_le) hB_le
  let Q := M_bar ⧸ R; let πR : M_bar →* Q := QuotientGroup.mk' R
  have hQ_nilp : Group.IsNilpotent Q := by
    let LQ : Subgroup Q := L_bar.map πR; let HQ : Subgroup Q := H.map πR
    have hLQ_norm : LQ.Normal := ‹L_bar.Normal›.map πR (QuotientGroup.mk'_surjective R)
    have hLQ_eq : LQ = C.map πR := by
      have hL_sup : L_bar = R ⊔ C := by rw [← hAB_sup, ← hIC_sup]; exact sup_right_comm I C B
      have hR_bot : R.map πR = ⊥ := by rw [map_eq_bot_iff, QuotientGroup.ker_mk']
      rw [show LQ = L_bar.map πR from rfl, hL_sup, map_sup, hR_bot, bot_sup_eq]
    have hLQ_p : IsPGroup p LQ := hLQ_eq ▸ (hA_p.to_le inf_le_left).map πR
    have hHQ_hall : HQ.IsHallPiSubgroup ({p}ᶜ : Set ℕ) := hH.map_quotient R
    have hHQ_norm : HQ.Normal := by
      have hKQ_norm : (LQ ⊔ HQ).Normal := by
        simpa [LQ, HQ, K_bar, map_sup] using hK_bar_norm.map πR (QuotientGroup.mk'_surjective R)
      constructor; intro x hx g
      have hgx := hKQ_norm.conj_mem x ((le_sup_right : HQ ≤ LQ ⊔ HQ) hx) g
      rw [Subgroup.mem_sup_of_normal_left] at hgx; rcases hgx with ⟨l, hl, h', hh', hgx_eq⟩
      have hcomm : Commute l h' := by
        rw [hLQ_eq] at hl; rcases mem_map.mp hl with ⟨c, hc, rfl⟩
        rcases mem_map.mp hh' with ⟨h₀, hh₀, rfl⟩
        exact Commute.map (show Commute c h₀ from
          (Subgroup.mem_centralizer_iff.mp hc.2 h₀ hh₀).symm) πR
      rcases (IsPGroup.iff_orderOf.mp hLQ_p) ⟨l, hl⟩ with ⟨r, hr⟩
      rw [← Subgroup.orderOf_coe] at hr
      have hh'_not : ¬ p ∣ orderOf h' := fun hdvd ↦ hHQ_hall.isPiGroup.mem_of_prime_dvd_orderOf
        hp.out ((Subgroup.orderOf_coe ⟨h', hh'⟩) ▸ hdvd) (Set.mem_singleton p)
      have hl_eq : l = TauCeti.pPart p (g * x * g⁻¹) :=
        TauCeti.eq_pPart hp.out hcomm.symm (by rw [← hcomm.eq, hgx_eq]) hh'_not hr
      have hgx_not : ¬ p ∣ orderOf (g * x * g⁻¹) := by
        rw [show g * x * g⁻¹ = MulAut.conj g x from rfl, MulEquiv.orderOf_eq]
        exact fun hdvd ↦ hHQ_hall.isPiGroup.mem_of_prime_dvd_orderOf hp.out
          ((Subgroup.orderOf_coe ⟨x, hx⟩) ▸ hdvd) (Set.mem_singleton p)
      have hpart1 : TauCeti.pPart p (g * x * g⁻¹) = 1 := orderOf_eq_one_iff.mp <| by
        rw [TauCeti.orderOf_pPart p _,
          Nat.factorization_eq_zero_of_not_dvd hgx_not, pow_zero]
      rwa [← hgx_eq, hl_eq, hpart1, one_mul]
    obtain ⟨PQ⟩ := (inferInstance : Nonempty (Sylow p Q))
    have hLQ_le_PQ : LQ ≤ (PQ : Subgroup Q) :=
      (Subgroup.le_pCore_iff_of_normal.mpr hLQ_p).trans
        (Subgroup.pCore_eq_iInf_sylow (p := p) (G := Q) ▸ iInf_le _ PQ)
    have hQLQ_nilp : Group.IsNilpotent (Q ⧸ LQ) := by
      have hker : ((QuotientGroup.mk' LQ).comp πR).ker = L_bar := by
        ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, LQ]
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_map]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
        have hxy : x * y⁻¹ ∈ R := (QuotientGroup.eq_one_iff _).mp
          (by change πR (x * y⁻¹) = 1; rw [map_mul, map_inv, hyx, mul_inv_cancel])
        simpa using L_bar.mul_mem (hR_le hxy) hy
      have hsurj := (QuotientGroup.mk'_surjective LQ).comp (QuotientGroup.mk'_surjective R)
      exact Group.nilpotent_of_surjective
        ((QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toMonoidHom.comp
          (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom)
        ((QuotientGroup.quotientKerEquivOfSurjective _ hsurj).surjective.comp
          (QuotientGroup.quotientMulEquivOfEq hker.symm).surjective)
    have hPQ_norm : (PQ : Subgroup Q).Normal := by
      have hcomap : ((PQ : Subgroup Q).map (QuotientGroup.mk' LQ)).comap (QuotientGroup.mk' LQ) =
          (PQ : Subgroup Q) := by rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hLQ_le_PQ]
      exact hcomap ▸ ((isHallPiSubgroup_singleton_iff.mpr ⟨PQ, rfl⟩).map_quotient
        LQ).normal_of_isNilpotent.comap _
    have hPQ_disj_HQ : Disjoint (PQ : Subgroup Q) HQ :=
      IsPiGroup.disjoint_of_disjoint disjoint_compl_right
        (isPiGroup_singleton_iff_isPGroup.mpr PQ.isPGroup) hHQ_hall.isPiGroup
    have hPQ_sup_HQ : (PQ : Subgroup Q) ⊔ HQ = ⊤ := eq_top_of_card_eq _ <| by
      have hmul := card_sup_mul_card_inf_of_normal (PQ : Subgroup Q) HQ
      rw [disjoint_iff.mp hPQ_disj_HQ, Subgroup.card_bot, mul_one] at hmul
      rw [hmul, (isHallPiSubgroup_singleton_iff.mpr ⟨PQ, rfl⟩).natCard_eq_prod,
        hHQ_hall.natCard_eq_prod]
      simp only [Set.mem_compl_iff]; rw [Finset.prod_filter_mul_prod_filter_not]
      exact Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := Q)).ne'
    have hHQ_nilp : Group.IsNilpotent ↥HQ := by
      let f : ↥HQ →* Q ⧸ LQ := (QuotientGroup.mk' LQ).comp HQ.subtype
      have hf_inj : Function.Injective f := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
        have hdisj := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
          (isPiGroup_singleton_iff_isPGroup.mpr hLQ_p) hHQ_hall.isPiGroup
        exact mem_bot.mpr (Subtype.ext ((disjoint_iff.mp hdisj).le
          ⟨(QuotientGroup.eq_one_iff _).mp hx, x.2⟩))
      exact (Group.isNilpotent_congr (MulEquiv.ofBijective f.rangeRestrict
        ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).mpr
          inferInstance
    have _ : Group.IsNilpotent ↥(PQ : Subgroup Q) := PQ.isPGroup.isNilpotent
    exact isNilpotent_of_normal_complement hPQ_disj_HQ hPQ_sup_HQ
  have hL_bar_le_R : L_bar ≤ R := by rw [hL_bar_eq, nilpotentResidual_le_iff]; exact hQ_nilp
  have hN_bar_bot : N_bar = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hx_R : x ∈ I ⊔ B := hL_bar_le_R (hN_bar_le hx)
    rw [Subgroup.mem_sup_of_normal_left] at hx_R; rcases hx_R with ⟨i, hi, b, hb, rfl⟩
    have hb1 : b = 1 := mem_bot.mp (hAB_disj ▸
      ⟨by simpa using A.mul_mem (A.inv_mem (hI_le_A hi)) (hN_bar_le_A hx), hb⟩)
    rw [hb1, mul_one] at hx ⊢; exact mem_bot.mp (hIC_inf ▸ ⟨hi, hN_bar_le_C hx⟩)
  intro x hxN
  have hmem : π ⟨x, hLM (hNL hxN)⟩ ∈ N_bar := mem_map_of_mem π hxN
  rw [hN_bar_bot, mem_bot] at hmem
  exact (QuotientGroup.eq_one_iff (⟨x, hLM (hNL hxN)⟩ : ↥M)).mp hmem

private lemma deltaStarSubgroup_and_sylow_inf_of_isSolvable.{u} :
    ∀ k : ℕ,
      (∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
        deltaStarSubgroup G k = lowerFittingSeries G k) ∧
      (∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ} [Fact p.Prime]
        (P : Sylow p G),
        (P : Subgroup G) ⊓ deltaStarSubgroup G k =
          Subgroup.closure
            {c : G | c ∈ (P : Subgroup G) ∧ Group.IsDeltaStarCommutator G k c}) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun {_} _ _ _ ↦ by simp, fun {G} _ _ _ {p} _ P ↦ ?_⟩
      rw [deltaStarSubgroup_zero, inf_top_eq]
      exact le_antisymm (fun x hx ↦ subset_closure
          (show x ∈ {c : G | c ∈ (P : Subgroup G) ∧ Group.IsDeltaStarCommutator G 0 c} from
            ⟨hx, Group.isDeltaStarCommutator_zero G x⟩))
        (by rw [closure_le]; exact fun _ hc ↦ hc.1)
    | succ k =>
      have hIH_eq_k : ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
          deltaStarSubgroup G k = lowerFittingSeries G k := (ih k (Nat.lt_succ_self k)).1
      have hIH_syl_k : ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ}
          [Fact p.Prime] (P : Sylow p G), (P : Subgroup G) ⊓ deltaStarSubgroup G k =
            Subgroup.closure
              {c : G | c ∈ (P : Subgroup G) ∧ Group.IsDeltaStarCommutator G k c} :=
        (ih k (Nat.lt_succ_self k)).2
      have h_eq : ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
          deltaStarSubgroup G (k + 1) = lowerFittingSeries G (k + 1) := fun {G} _ _ _ ↦ by
        refine le_antisymm ?_ ?_
        · rw [deltaStarSubgroup_def, closure_le]; intro g hg
          rcases (Group.isDeltaStarCommutator_succ G k g).mp hg with ⟨a, b, ha, hb, hcop, rfl⟩
          let D := lowerFittingSeries G k
          have haD : a ∈ D := by
            rw [show D = deltaStarSubgroup G k from (hIH_eq_k (G := G)).symm]
            exact isDeltaStarPower_mem_deltaStarSubgroup ha
          have hbD : b ∈ D := by
            rw [show D = deltaStarSubgroup G k from (hIH_eq_k (G := G)).symm]
            exact isDeltaStarPower_mem_deltaStarSubgroup hb
          let qD := QuotientGroup.mk' (nilpotentResidual ↥D)
          have _ : Group.IsNilpotent (↥D ⧸ nilpotentResidual ↥D) :=
            isNilpotent_quotient_nilpotentResidual
          have hcopD : (orderOf (⟨a, haD⟩ : ↥D)).Coprime (orderOf (⟨b, hbD⟩ : ↥D)) := by
            rwa [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
          have hcomm := Group.commute_of_coprime_orderOf_of_isNilpotent
            ((hcopD.coprime_dvd_left (orderOf_map_dvd qD _)).coprime_dvd_right
              (orderOf_map_dvd qD _))
          rw [lowerFittingSeries_succ]
          refine ⟨⁅(⟨a, haD⟩ : ↥D), (⟨b, hbD⟩ : ↥D)⁆, ?_, rfl⟩
          change ⁅(⟨a, haD⟩ : ↥D), (⟨b, hbD⟩ : ↥D)⁆ ∈ nilpotentResidual ↥D
          rw [← QuotientGroup.eq_one_iff]; change qD ⁅_, _⁆ = 1
          rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact hcomm
        · let N := deltaStarSubgroup G (k + 1); let Q := G ⧸ N
          have hQ_bot : deltaStarSubgroup Q (k + 1) = ⊥ := by
            rw [← deltaStarSubgroup_quotient_eq, map_eq_bot_iff, QuotientGroup.ker_mk']
          have hQ_lf_bot : lowerFittingSeries Q (k + 1) = ⊥ := by
            let D := lowerFittingSeries Q k
            have hD_nilp : Group.IsNilpotent ↥D := by
              rw [Group.isNilpotent_iff_forall_isPClosed]; intro p hp; have _ : Fact p.Prime := ⟨hp⟩
              rw [Group.isPClosed_iff_forall_sylow_normal hp]; intro PD
              refine normalizer_eq_top_iff.mp (eq_top_of_card_eq _ (Nat.dvd_antisymm
                (Subgroup.card_subgroup_dvd_card _)
                ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mp fun q ↦ ?_)))
              by_cases hq : q.Prime
              · have _ : Fact q.Prime := ⟨hq⟩
                suffices ∃ H : Subgroup ↥D, H ≤ Subgroup.normalizer (PD : Subgroup ↥D) ∧
                    Nat.card H = q ^ (Nat.card ↥D).factorization q by
                  rcases this with ⟨H, hHle, hHcard⟩
                  simpa [hq.factorization_pow] using (Nat.factorization_le_iff_dvd
                    (pow_ne_zero _ hq.ne_zero) Nat.card_pos.ne').mpr
                      (hHcard ▸ Subgroup.card_dvd_of_le hHle) q
                by_cases hqp : q = p
                · subst hqp; exact ⟨PD, le_normalizer, PD.card_eq_multiplicity⟩
                · obtain ⟨QD⟩ := (inferInstance : Nonempty (Sylow q ↥D))
                  refine ⟨QD, ?_, QD.card_eq_multiplicity⟩
                  obtain ⟨P, hP⟩ := (PD.isPGroup.map D.subtype).exists_le_sylow
                  obtain ⟨R, hR⟩ := (QD.isPGroup.map D.subtype).exists_le_sylow
                  have hcomm : ∀ c ∈ (P : Subgroup Q) ⊓ deltaStarSubgroup Q k,
                      ∀ d ∈ (R : Subgroup Q) ⊓ deltaStarSubgroup Q k, Commute c d := by
                    rw [hIH_syl_k P, hIH_syl_k R]; intro c hc d hd
                    refine Subgroup.closure_induction (p := fun d _ ↦ Commute c d)
                      (fun d hd ↦ ?_) (Commute.one_right c)
                      (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun _ _ h ↦ h.inv_right) hd
                    rcases hd with ⟨hdR, hd_c⟩
                    refine Subgroup.closure_induction (p := fun c _ ↦ Commute c d)
                      (fun c hc ↦ ?_) (Commute.one_left d)
                      (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h ↦ h.inv_left) hc
                    rcases hc with ⟨hcP, hc_c⟩
                    rcases (IsPGroup.iff_orderOf.mp P.isPGroup) ⟨c, hcP⟩ with ⟨r, hr⟩
                    rcases (IsPGroup.iff_orderOf.mp R.isPGroup) ⟨d, hdR⟩ with ⟨s, hs⟩
                    rw [← Subgroup.orderOf_coe] at hr hs
                    have hcop : (orderOf c).Coprime (orderOf d) := hr ▸ hs ▸
                      ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).pow r s
                    exact commutatorElement_eq_one_iff_commute.mp <| mem_bot.mp <| hQ_bot ▸
                      isDeltaStarCommutator_mem_deltaStarSubgroup
                        ((Group.isDeltaStarCommutator_succ Q k ⁅c, d⁆).mpr
                          ⟨c, d, hc_c.isDeltaStarPower, hd_c.isDeltaStarPower, hcop, rfl⟩)
                  intro d hd; rw [mem_normalizer_iff]; intro x
                  have hPD_sub : (PD : Subgroup ↥D).map D.subtype ≤
                      (P : Subgroup Q) ⊓ deltaStarSubgroup Q k :=
                    le_inf hP (hIH_eq_k (G := Q) ▸ map_subtype_le _)
                  have hQD_sub : (QD : Subgroup ↥D).map D.subtype ≤
                      (R : Subgroup Q) ⊓ deltaStarSubgroup Q k :=
                    le_inf hR (hIH_eq_k (G := Q) ▸ map_subtype_le _)
                  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
                  · have hc := hcomm x.1 (hPD_sub ⟨x, hx, rfl⟩) d.1 (hQD_sub ⟨d, hd, rfl⟩)
                    have heq : d * x * d⁻¹ = x := Subtype.ext <| by
                      change d.1 * x.1 * d.1⁻¹ = x.1; rw [hc.symm.eq]; group
                    rw [heq]; exact hx
                  · have hc := hcomm (d * x * d⁻¹).1 (hPD_sub ⟨_, hx, rfl⟩) d.1
                      (hQD_sub ⟨d, hd, rfl⟩)
                    have h1 : (d.1 * x.1 * d.1⁻¹) * d.1 = d.1 * (d.1 * x.1 * d.1⁻¹) := hc.eq
                    have heq : x = d * x * d⁻¹ := Subtype.ext <| by
                      change x.1 = d.1 * x.1 * d.1⁻¹
                      calc x.1 = d.1⁻¹ * ((d.1 * x.1 * d.1⁻¹) * d.1) := by group
                        _ = d.1⁻¹ * (d.1 * (d.1 * x.1 * d.1⁻¹)) := by rw [h1]
                        _ = d.1 * x.1 * d.1⁻¹ := by group
                    rw [heq]; exact hx
              · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
            rw [lowerFittingSeries_succ]
            change (nilpotentResidual ↥D).map D.subtype = ⊥
            rw [nilpotentResidual_eq_bot_iff.mpr hD_nilp, map_bot]
          have hmap : (lowerFittingSeries G (k + 1)).map (QuotientGroup.mk' N) = ⊥ := by
            rw [lowerFittingSeries_quotient_eq, hQ_lf_bot]
          rwa [map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
      refine ⟨h_eq, fun {G} _ _ _ {p} hp P ↦ ?_⟩
      induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
      | ind n ihG =>
        let L := deltaStarSubgroup G (k + 1); let M := deltaStarSubgroup G k
        let S := Subgroup.closure
          {c : G | c ∈ (P : Subgroup G) ∧ Group.IsDeltaStarCommutator G (k + 1) c}
        refine le_antisymm ?_ (by rw [closure_le]; rintro c ⟨hcP, hc⟩
                                  exact ⟨hcP, isDeltaStarCommutator_mem_deltaStarSubgroup hc⟩)
        by_cases hsub : Subsingleton G
        · intro x _; rw [Subsingleton.elim x 1]; exact S.one_mem
        have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hOp : pCore p G ≠ ⊥
        · -- Case A: O_p(G) ≠ ⊥
          let OpN : PaperLib.NormalSubgroup G := ⟨pCore p G, instNormalPCore p⟩
          obtain ⟨N₀, hAtom, hN₀_le⟩ := (eq_bot_or_exists_atom_le OpN).resolve_left
            fun h ↦ hOp (congrArg PaperLib.NormalSubgroup.toSubgroup h)
          let N : Subgroup G := N₀.toSubgroup
          have hN_min : PaperLib.Subgroup.IsMinimalNormal N :=
            (PaperLib.NormalSubgroup.isAtom_iff N₀).mp hAtom
          have hN_norm : N.Normal := hN_min.normal
          have hNp : IsPGroup p N := (isPGroup_pCore p G).to_le hN₀_le
          have hN_le_P : N ≤ (P : Subgroup G) := le_trans hN₀_le <| by
            change pCore p G ≤ (P : Subgroup G)
            rw [pCore_eq_iInf_sylow (p := p) (G := G)]; exact iInf_le _ P
          let q := QuotientGroup.mk' N
          have hcard_lt : Nat.card (G ⧸ N) < n := by
            rw [← hn]; have hmul := Subgroup.card_mul_index N; rw [index_eq_card] at hmul
            have hN_gt : 1 < Nat.card N := by
              by_contra hle; exact hN_min.ne_bot ((Subgroup.eq_bot_iff_card N).mpr
                (le_antisymm (not_lt.mp hle) Nat.card_pos))
            have : 0 < Nat.card (G ⧸ N) := Nat.card_pos; nlinarith
          obtain ⟨Pq, hPq⟩ := isHallPiSubgroup_singleton_iff.mp
            ((isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).map_quotient N)
          have hIH_Q :=
            ihG (Nat.card (G ⧸ N)) hcard_lt inferInstance inferInstance inferInstance Pq rfl
          have hPL_le_SN : (P : Subgroup G) ⊓ L ≤ S ⊔ N := by
            have hmap_le : ((P : Subgroup G) ⊓ L).map q ≤ S.map q := calc
              ((P : Subgroup G) ⊓ L).map q ≤ (P : Subgroup G).map q ⊓ L.map q := map_inf_le _ _ _
              _ = (Pq : Subgroup (G ⧸ N)) ⊓ deltaStarSubgroup (G ⧸ N) (k + 1) := by
                  rw [hPq, deltaStarSubgroup_quotient_eq]
              _ = Subgroup.closure {c : G ⧸ N | c ∈ (Pq : Subgroup (G ⧸ N)) ∧
                    Group.IsDeltaStarCommutator (G ⧸ N) (k + 1) c} := hIH_Q
              _ ≤ S.map q := by
                  rw [closure_le]; rintro cb ⟨hcbP, hcb_c⟩
                  obtain ⟨c, hc_c, rfl⟩ := Group.exists_isDeltaStarCommutator_map_eq
                    (QuotientGroup.mk'_surjective N) (k + 1) hcb_c
                  rcases mem_map.mp (hPq ▸ hcbP) with ⟨x, hxP, hqx⟩
                  have hxc : x⁻¹ * c ∈ N := (QuotientGroup.eq_one_iff _).mp
                    (by change q (x⁻¹ * c) = 1; rw [map_mul, map_inv, hqx, inv_mul_cancel])
                  exact mem_map_of_mem q (subset_closure
                    ⟨by simpa using (P : Subgroup G).mul_mem hxP (hN_le_P hxc), hc_c⟩)
            intro x hx; obtain ⟨s, hs, hqs⟩ := mem_map.mp (hmap_le (mem_map_of_mem q hx))
            have hsn : s⁻¹ * x ∈ N := (QuotientGroup.eq_one_iff _).mp
              (by change q (s⁻¹ * x) = 1; rw [map_mul, map_inv, hqs, inv_mul_cancel])
            simpa using (S ⊔ N).mul_mem ((le_sup_left : S ≤ S ⊔ N) hs)
              ((le_sup_right : N ≤ S ⊔ N) hsn)
          by_cases hNL : N ≤ L
          · by_cases hA1 : ∀ b ∈ M, ¬ p ∣ orderOf b → b ∈ Subgroup.centralizer (N : Set G)
            · -- Subcase A1
              have hL_eq_M : L = (nilpotentResidual ↥M).map M.subtype := by
                have h2 : M = lowerFittingSeries G k := hIH_eq_k
                rw [show L = lowerFittingSeries G (k + 1) from h_eq, lowerFittingSeries_succ]
                let eM : ↥(lowerFittingSeries G k) ≃* ↥M := MulEquiv.subgroupCongr h2.symm
                have hcomp : M.subtype.comp (eM : _ →* ↥M) = (lowerFittingSeries G k).subtype :=
                  by ext; rfl
                rw [← hcomp, ← map_map, eM.map_nilpotentResidual]
              have hL_cent : L ≤ Subgroup.centralizer (N : Set G) := by
                let C := Subgroup.centralizer (N : Set G)
                have hC_norm : C.Normal := ⟨fun c hc g ↦
                  Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
                    have h1 := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * n * g)
                      (by simpa [mul_assoc] using hN_norm.conj_mem n hn g⁻¹)
                    calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
                      _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [h1]
                      _ = g * c * g⁻¹ * n := by group⟩
                have _ : (C.subgroupOf M).Normal := hC_norm.subgroupOf M
                have hQ_p : IsPGroup p (↥M ⧸ C.subgroupOf M) := fun qm ↦ by
                  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (C.subgroupOf M) qm
                  have hm_ord : orderOf m ≠ 0 := (orderOf_pos m).ne'
                  have hfree_C : TauCeti.pFreePart p m ∈ C.subgroupOf M :=
                    hA1 _ (TauCeti.pFreePart p m).2 (by
                      rw [orderOf_injective M.subtype M.subtype_injective]
                      exact TauCeti.not_dvd_orderOf_pFreePart hp.out hm_ord)
                  have hmk : QuotientGroup.mk' (C.subgroupOf M) m =
                      QuotientGroup.mk' (C.subgroupOf M) (TauCeti.pPart p m) := by
                    calc QuotientGroup.mk' (C.subgroupOf M) m
                        = QuotientGroup.mk' (C.subgroupOf M)
                            (TauCeti.pFreePart p m * TauCeti.pPart p m) := by
                          rw [TauCeti.pFreePart_mul_pPart]
                      _ = QuotientGroup.mk' (C.subgroupOf M) (TauCeti.pFreePart p m) *
                            QuotientGroup.mk' (C.subgroupOf M) (TauCeti.pPart p m) := map_mul _ _ _
                      _ = QuotientGroup.mk' (C.subgroupOf M) (TauCeti.pPart p m) := by
                          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hfree_C,
                            one_mul]
                  refine ⟨(orderOf m).factorization p, ?_⟩
                  rw [hmk, ← map_pow, ← TauCeti.orderOf_pPart p m,
                    pow_orderOf_eq_one, map_one]
                exact hL_eq_M ▸ map_le_iff_le_comap.mpr
                  (nilpotentResidual_le_of_isNilpotent_quotient hQ_p.isNilpotent)
              have hN_comm := subcase_central_le_commutator hL_eq_M hNL hNp hA1
              obtain ⟨K, hK⟩ := isHallPiSubgroup_singleton_iff.mp (sylow_inf_normal_isHall P L)
              have hN_le_frat : (N.subgroupOf L).subgroupOf (K : Subgroup ↥L) ≤
                  frattini ↥(K : Subgroup ↥L) := le_trans (by
                rintro ⟨⟨x, hxL⟩, hxK⟩ hxN
                refine ⟨Subgroup.mem_center_iff.mpr fun ⟨y, hyL⟩ ↦ Subtype.ext
                    (Subgroup.mem_centralizer_iff.mp (hL_cent hyL) x hxN).symm, ?_⟩
                rcases mem_map.mp (hN_comm hxN) with ⟨z, hz, hzx⟩; exact (Subtype.ext hzx) ▸ hz)
                (center_inf_commutator_inf_sylow_le_frattini K)
              have hS_top : (S.subgroupOf L).subgroupOf (K : Subgroup ↥L) = ⊤ :=
                frattini_nongenerating <| eq_top_iff.mpr fun ⟨⟨x, hxL⟩, hxK⟩ _ ↦ by
                  have hxSN := hPL_le_SN (by rw [hK] at hxK; exact hxK : x ∈ (P : Subgroup G) ⊓ L)
                  rw [sup_comm, Subgroup.mem_sup_of_normal_left] at hxSN
                  rcases hxSN with ⟨m, hm, s, hs, rfl⟩
                  have hsPL : s ∈ (P : Subgroup G) ⊓ L := (by
                    rw [closure_le]; rintro c ⟨hcP, hc⟩
                    exact ⟨hcP, isDeltaStarCommutator_mem_deltaStarSubgroup hc⟩ :
                    S ≤ (P : Subgroup G) ⊓ L) hs
                  have hmK : (⟨m, hNL hm⟩ : ↥L) ∈ (K : Subgroup ↥L) := by
                    rw [hK]; exact ⟨hN_le_P hm, hNL hm⟩
                  have hsK : (⟨s, hsPL.2⟩ : ↥L) ∈ (K : Subgroup ↥L) := by rw [hK]; exact hsPL
                  rw [show (⟨⟨m * s, hxL⟩, hxK⟩ : ↥(K : Subgroup ↥L)) =
                    ⟨⟨m, hNL hm⟩, hmK⟩ * ⟨⟨s, hsPL.2⟩, hsK⟩ from rfl]
                  exact Subgroup.mul_mem _
                    ((le_sup_right : frattini ↥(K : Subgroup ↥L) ≤ _) (hN_le_frat hm))
                    ((le_sup_left : (S.subgroupOf L).subgroupOf (K : Subgroup ↥L) ≤ _) hs)
              intro x ⟨hxP, hxL⟩
              have hxK : (⟨x, hxL⟩ : ↥L) ∈ (K : Subgroup ↥L) := by rw [hK]; exact ⟨hxP, hxL⟩
              exact (by rw [hS_top]; exact mem_top _ :
                (⟨⟨x, hxL⟩, hxK⟩ : ↥(K : Subgroup ↥L)) ∈ (S.subgroupOf L).subgroupOf ↑K)
            · -- Subcase A2
              push Not at hA1; rcases hA1 with ⟨b₀, hb₀M, hb₀_cop, hb₀_nc⟩
              let Kj : ℕ → Subgroup G := fun j ↦
                Subgroup.closure {c : G | c ∈ N ∧ Group.IsDeltaStarCommutator G j c}
              have hK_eq : ∀ j, j ≤ k + 1 → Kj j = N := fun j ↦ by
                induction j with
                | zero =>
                  intro _; refine le_antisymm (by rw [closure_le]; exact fun _ hc ↦ hc.1)
                    fun x hx ↦ subset_closure
                      (show x ∈ {c : G | c ∈ N ∧ Group.IsDeltaStarCommutator G 0 c}
                        from ⟨hx, Group.isDeltaStarCommutator_zero G x⟩)
                | succ j ihj =>
                  intro hj; have hjk : j ≤ k := Nat.le_of_succ_le_succ hj
                  have hKj := ihj (hjk.trans (Nat.le_succ k))
                  have hKj1_le : Kj (j + 1) ≤ N := by rw [closure_le]; exact fun _ hc ↦ hc.1
                  have hKj1_norm : (Kj (j + 1)).Normal := ⟨fun x hx g ↦
                    Subgroup.closure_induction (p := fun x _ ↦ g * x * g⁻¹ ∈ Kj (j + 1))
                      (fun c hc ↦ by
                        rcases hc with ⟨hcN, hc_c⟩
                        exact subset_closure (show g * c * g⁻¹ ∈
                          {c : G | c ∈ N ∧ Group.IsDeltaStarCommutator G (j + 1) c}
                            from ⟨hN_norm.conj_mem c hcN g, hc_c.conj g⟩))
                      (by simp)
                      (fun _ _ _ _ ha hb ↦ by simpa [mul_assoc] using (Kj _).mul_mem ha hb)
                      (fun _ _ ha ↦ by simpa [mul_assoc] using (Kj _).inv_mem ha) hx⟩
                  have hq_ex : ∃ q : ℕ, q.Prime ∧ q ∣ orderOf b₀ ∧
                      TauCeti.pPart q b₀ ∉ Subgroup.centralizer (N : Set G) := by
                    by_contra hall; push Not at hall; exact hb₀_nc (mem_closure_of_prime_parts hall)
                  rcases hq_ex with ⟨q, hq, hqb₀, hpart_nc⟩
                  have hqp : q ≠ p := fun h ↦ hb₀_cop (h ▸ hqb₀); have _ : Fact q.Prime := ⟨hq⟩
                  have hpart_Dj : TauCeti.pPart q b₀ ∈ deltaStarSubgroup G j := by
                    rcases mem_zpowers_iff.mp (TauCeti.pPart_mem_zpowers q b₀) with ⟨m, hm⟩
                    exact hm ▸ (deltaStarSubgroup G j).zpow_mem
                      (deltaStarSubgroup_antitone G hjk hb₀M) m
                  obtain ⟨Q, hQ⟩ := (TauCeti.isPGroup_zpowers_pPart q b₀).exists_le_sylow
                  have hQD_nc : ¬ ((Q : Subgroup G) ⊓ deltaStarSubgroup G j ≤
                      Subgroup.centralizer (N : Set G)) := fun hle ↦
                    hpart_nc (hle ⟨hQ (mem_zpowers _), hpart_Dj⟩)
                  rw [(ih j (Nat.lt_succ_of_le hjk)).2 Q, closure_le] at hQD_nc
                  rcases Set.not_subset.mp hQD_nc with ⟨d, ⟨hdQ, hd_c⟩, hd_nc⟩
                  have hd_nc_Kj : ∃ c ∈ N, Group.IsDeltaStarCommutator G j c ∧ ¬ Commute c d := by
                    by_contra hall; push Not at hall; apply hd_nc
                    have hsub : Kj j ≤ Subgroup.centralizer {d} := by
                      rw [closure_le]; rintro c ⟨hcN, hc_c⟩
                      exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
                        rw [Set.mem_singleton_iff.mp hy]; exact (hall c hcN hc_c).symm.eq
                    rw [hKj] at hsub; exact Subgroup.mem_centralizer_iff.mpr fun x hxN ↦
                      (Subgroup.mem_centralizer_iff.mp (hsub hxN) d rfl).symm
                  rcases hd_nc_Kj with ⟨c, hcN, hc_c, hnc⟩
                  rcases (IsPGroup.iff_orderOf.mp hNp) ⟨c, hcN⟩ with ⟨r, hr⟩
                  rcases (IsPGroup.iff_orderOf.mp Q.isPGroup) ⟨d, hdQ⟩ with ⟨s, hs⟩
                  rw [← Subgroup.orderOf_coe] at hr hs
                  have hcop : (orderOf c).Coprime (orderOf d) := hr ▸ hs ▸
                    ((Nat.coprime_primes hp.out hq).mpr (Ne.symm hqp)).pow r s
                  have hcd_c : Group.IsDeltaStarCommutator G (j + 1) ⁅c, d⁆ :=
                    (Group.isDeltaStarCommutator_succ G j ⁅c, d⁆).mpr
                      ⟨c, d, hc_c.isDeltaStarPower, hd_c.isDeltaStarPower, hcop, rfl⟩
                  have hcd_N : ⁅c, d⁆ ∈ N := by
                    rw [commutatorElement_def]
                    simpa [mul_assoc] using N.mul_mem hcN (hN_norm.conj_mem c⁻¹ (N.inv_mem hcN) d)
                  exact (hN_min.2.2 (Kj (j + 1)) hKj1_norm hKj1_le).resolve_left fun hbot ↦ hnc <|
                    commutatorElement_eq_one_iff_commute.mp <| mem_bot.mp <| hbot ▸ subset_closure
                      (show ⁅c, d⁆ ∈ {c : G | c ∈ N ∧ Group.IsDeltaStarCommutator G (j + 1) c}
                        from ⟨hcd_N, hcd_c⟩)
              exact hPL_le_SN.trans (sup_le le_rfl (by
                rw [← hK_eq (k + 1) le_rfl, closure_le]; rintro c ⟨hcN, hc_c⟩
                exact subset_closure ⟨hN_le_P hcN, hc_c⟩))
          · -- N ⊓ L = ⊥
            have hNL_bot : N ⊓ L = ⊥ := (hN_min.2.2 (N ⊓ L) inferInstance inf_le_left).resolve_right
              fun heq ↦ hNL (heq ▸ inf_le_right)
            intro x hx
            have hxSN := hPL_le_SN hx; rw [sup_comm, Subgroup.mem_sup_of_normal_left] at hxSN
            rcases hxSN with ⟨m, hm, s, hs, rfl⟩
            have hsL : s ∈ L := (by rw [closure_le]; rintro _ ⟨_, hc⟩
                                    exact isDeltaStarCommutator_mem_deltaStarSubgroup hc : S ≤ L) hs
            have hm1 : m = 1 := mem_bot.mp (hNL_bot ▸ ⟨hm, by
              simpa [mul_assoc] using L.mul_mem hx.2 (L.inv_mem hsL)⟩)
            simpa [hm1] using hs
        · -- Case B: O_p(G) = ⊥, so O_{p'}(G) ≠ ⊥
          push Not at hOp; let N := piCore ({p}ᶜ : Set ℕ) G; let q := QuotientGroup.mk' N
          by_cases hsubQ : Subsingleton (G ⧸ N)
          · have hN_top : N = ⊤ := eq_top_iff.mpr fun g _ ↦
              (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim _ _)
            have hG_pi : IsPiGroup ({p}ᶜ : Set ℕ) G :=
              (isPiGroup_piCore (π := ({p}ᶜ : Set ℕ)) (G := G)).of_equiv
                ((MulEquiv.subgroupCongr hN_top).trans topEquiv)
            have hP_bot : (P : Subgroup G) = ⊥ := by
              have hdisj := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
                (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup) (hG_pi.to_subgroup ⊤)
              simpa [disjoint_iff] using hdisj
            intro x hx; have hx1 : x ∈ (⊥ : Subgroup G) := by rw [← hP_bot]; exact hx.1
            rw [mem_bot.mp hx1]; exact S.one_mem
          have _ : Nontrivial (G ⧸ N) := not_subsingleton_iff_nontrivial.mp hsubQ
          have hOpQ_ne : pCore p (G ⧸ N) ≠ ⊥ := fun hbot ↦
            fittingSubgroup_ne_bot_of_isSolvable (G := G ⧸ N) <| by
              rw [fittingSubgroup_eq_iSup_pCore, eq_bot_iff, iSup₂_le_iff]; intro r hr
              by_cases hrp : r = p
              · rw [hrp, hbot]
              · have _ : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
                exact (le_piCore_of_isPiGroup (π := ({p}ᶜ : Set ℕ))
                  ((isPiGroup_singleton_iff_isPGroup.mpr
                    (isPGroup_pCore r (G ⧸ N))).mono (by simp [Ne.symm hrp]))).trans
                      (piCore_quotient_piCore_eq_bot (π := ({p}ᶜ : Set ℕ)) (G := G)).le
          let P₁ : Subgroup G := (pCore p (G ⧸ N)).comap q
          have hP₁_norm : P₁.Normal := (instNormalPCore p).comap q
          let P₀ : Subgroup G := (P : Subgroup G) ⊓ P₁
          have hN_le_P₁ : N ≤ P₁ := fun x hx ↦ by
            change q x ∈ pCore p (G ⧸ N)
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _
          have hP₁_quot : Nat.card P₁ = Nat.card N * Nat.card (pCore p (G ⧸ N)) := by
            let f : ↥P₁ →* pCore p (G ⧸ N) :=
              { toFun := fun x ↦ ⟨q x.1, x.2⟩
                map_one' := Subtype.ext (map_one q)
                map_mul' := fun _ _ ↦ Subtype.ext (map_mul q _ _) }
            have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y; exact ⟨⟨g, hy⟩, rfl⟩
            have hker : f.ker = N.subgroupOf P₁ := by
              ext ⟨x, _⟩; simp [f, q, MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.mk'_apply,
                QuotientGroup.eq_one_iff, mem_subgroupOf]
            have hmul := Subgroup.card_mul_index f.ker; rw [index_eq_card] at hmul
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
              hker, Nat.card_congr (subgroupOfEquivOfLe hN_le_P₁).toEquiv] at hmul
            exact hmul.symm
          have hP₀_card : Nat.card P₀ = Nat.card (pCore p (G ⧸ N)) := by
            rw [sylow_inf_normal_card P P₁, hP₁_quot]
            rcases IsPGroup.iff_card.mp (isPGroup_pCore p (G ⧸ N)) with ⟨r, hr⟩
            have hN_not : ¬ p ∣ Nat.card N := fun hdvd ↦
              isPiGroup_iff_prime_dvd_card.mp (isPiGroup_piCore (π := ({p}ᶜ : Set ℕ)) (G := G))
                p hp.out hdvd (Set.mem_singleton p)
            rw [hr, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hp.out.ne_zero),
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hN_not, zero_add,
              hp.out.factorization_pow, Finsupp.single_eq_same]
          have hP₀_not_norm : ¬ P₀.Normal := fun _ ↦ hOpQ_ne <| (Subgroup.eq_bot_iff_card _).mpr <|
            by have hbot : P₀ = ⊥ := le_bot_iff.mp ((le_pCore_iff_of_normal.mpr
                (P.isPGroup.to_le (inf_le_left : P₀ ≤ (P : Subgroup G)))).trans hOp.le)
               rw [← hP₀_card, hbot, Subgroup.card_bot]
          let H : Subgroup G := Subgroup.normalizer (P₀ : Set G)
          have hH_card_lt : Nat.card H < n := by
            rw [← hn]; by_contra hge
            exact hP₀_not_norm (normalizer_eq_top_iff.mp (eq_top_of_card_eq H (le_antisymm
              (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)) (not_lt.mp hge))))
          have hP_le_H : (P : Subgroup G) ≤ H := fun x hx ↦ mem_normalizer_iff.mpr fun g ↦
            ⟨fun ⟨hgP, hgP₁⟩ ↦ ⟨(P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem hx hgP)
                ((P : Subgroup G).inv_mem hx), hP₁_norm.conj_mem g hgP₁ x⟩,
             fun ⟨hgP, hgP₁⟩ ↦ ⟨by
                have h1 : x⁻¹ * (x * g * x⁻¹) * x ∈ (P : Subgroup G) :=
                  (P : Subgroup G).mul_mem
                    ((P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem hx) hgP) hx
                have h2 : g ∈ (P : Subgroup G) := by simpa [mul_assoc] using h1
                exact h2, by simpa [mul_assoc] using hP₁_norm.conj_mem _ hgP₁ x⁻¹⟩⟩
          have hN_sup_P₀ : N ⊔ P₀ = P₁ := by
            apply eq_of_le_of_card_ge (sup_le hN_le_P₁ inf_le_right)
            have hdisj : Disjoint N P₀ := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
              (isPiGroup_piCore (π := ({p}ᶜ : Set ℕ)) (G := G))
              (isPiGroup_singleton_iff_isPGroup.mpr
                (P.isPGroup.to_le (inf_le_left : P₀ ≤ (P : Subgroup G))))
            have hmul := card_sup_mul_card_inf_of_normal P₀ N
            rw [inf_comm, disjoint_iff.mp hdisj, Subgroup.card_bot, mul_one, sup_comm] at hmul
            rw [hmul, mul_comm, hP₀_card, hP₁_quot]
          obtain ⟨S₀, hS₀⟩ := isHallPiSubgroup_singleton_iff.mp (sylow_inf_normal_isHall P P₁)
          have hN_sup_H : N ⊔ H = ⊤ := by
            have hfrat := Sylow.normalizer_sup_eq_top S₀
            rw [hS₀, map_subgroupOf_eq_of_le inf_le_right] at hfrat
            rw [eq_top_iff, ← hfrat]; refine sup_le le_sup_right ?_
            rw [← hN_sup_P₀]; exact sup_le le_sup_left (le_normalizer.trans le_sup_right)
          let qH : H →* G ⧸ N := q.comp H.subtype
          have hqH_surj : Function.Surjective qH := fun y ↦ by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
            have hg : g ∈ N ⊔ H := hN_sup_H ▸ mem_top g
            rw [Subgroup.mem_sup_of_normal_left] at hg; rcases hg with ⟨m, hmN, h, hhH, rfl⟩
            refine ⟨⟨h, hhH⟩, ?_⟩; change q h = q (m * h)
            simp only [q, map_mul, QuotientGroup.mk'_apply,
              (QuotientGroup.eq_one_iff m).mpr hmN, one_mul]
          let LH : Subgroup H := deltaStarSubgroup H (k + 1)
          let L₁ : Subgroup G := LH.map H.subtype
          have hL₁_map : L₁.map q = L.map q := by
            rw [show L₁.map q = LH.map qH from map_map _ _ _,
              map_deltaStarSubgroup_of_surjective hqH_surj (k + 1), deltaStarSubgroup_quotient_eq]
          obtain ⟨PH, hPH⟩ := isHallPiSubgroup_singleton_iff.mp
            ((isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).subgroupOf hP_le_H)
          have hmap_eq : ((PH : Subgroup H) ⊓ LH).map H.subtype = (P : Subgroup G) ⊓ L₁ := by
            ext x; simp only [mem_map, mem_inf, hPH, mem_subgroupOf, L₁, subtype_apply]
            exact ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ hy ▸ ⟨h1, ⟨y, h2, rfl⟩⟩,
              fun ⟨h1, ⟨y, h2, hy⟩⟩ ↦ ⟨y, ⟨hy ▸ h1, h2⟩, hy⟩⟩
          have hPL₁_le_S : (P : Subgroup G) ⊓ L₁ ≤ S := by
            rw [← hmap_eq, ihG (Nat.card H) hH_card_lt inferInstance inferInstance inferInstance
              PH rfl, MonoidHom.map_closure, closure_le]
            rintro _ ⟨c, ⟨hcP, hc_c⟩, rfl⟩
            have hcP' : H.subtype c ∈ (P : Subgroup G) := by rw [hPH] at hcP; exact hcP
            exact subset_closure ⟨hcP', hc_c.map H.subtype⟩
          have hvp : ∀ K : Subgroup G, (Nat.card K).factorization p =
              (Nat.card (K.map q)).factorization p := fun K ↦ by
            let fK : ↥K →* K.map q :=
              { toFun := fun x ↦ ⟨q x.1, mem_map_of_mem q x.2⟩
                map_one' := Subtype.ext (map_one q)
                map_mul' := fun _ _ ↦ Subtype.ext (map_mul q _ _) }
            have hfK_surj : Function.Surjective fK := fun ⟨y, hy⟩ ↦ by
              rcases mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            have hker : fK.ker = N.subgroupOf K := by
              ext ⟨x, _⟩; simp [fK, q, MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.mk'_apply,
                QuotientGroup.eq_one_iff, mem_subgroupOf]
            have hmul := Subgroup.card_mul_index fK.ker; rw [index_eq_card] at hmul
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fK hfK_surj).toEquiv]
              at hmul
            have hker_not : ¬ p ∣ Nat.card fK.ker := fun hdvd ↦ by
              let emb : ↥(N.subgroupOf K) →* ↥N :=
                { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
              have hpi : IsPiGroup ({p}ᶜ : Set ℕ) fK.ker := hker ▸
                (isPiGroup_piCore (π := ({p}ᶜ : Set ℕ)) (G := G)).of_injective emb
                  (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥N ↦ (z : G)) h)))
              exact isPiGroup_iff_prime_dvd_card.mp hpi p hp.out hdvd (Set.mem_singleton p)
            rw [← hmul, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hker_not, zero_add]
          have hPL_eq : (P : Subgroup G) ⊓ L₁ = (P : Subgroup G) ⊓ L :=
            eq_of_le_of_card_ge
              (inf_le_inf_left _ (map_deltaStarSubgroup_le H.subtype (k + 1))) <| by
              have hcard_L₁ : Nat.card L₁ = Nat.card LH :=
                Nat.card_congr (LH.equivMapOfInjective H.subtype H.subtype_injective).symm.toEquiv
              rw [← hmap_eq, Nat.card_congr (((PH : Subgroup H) ⊓ LH).equivMapOfInjective
                H.subtype H.subtype_injective).symm.toEquiv, sylow_inf_normal_card PH LH,
                sylow_inf_normal_card P L, ← hcard_L₁, hvp L₁, hvp L, hL₁_map]
          exact hPL_eq ▸ hPL₁_le_S

/-! ### 5. Finite solvable equality and Sylow intersection theorems -/

/-- In a finite solvable group $G$, $\delta_k^*(G) = \gamma_\infty^{(k)}(G)$ for all
$k \in \mathbb{N}$. -/
theorem deltaStarSubgroup_eq_lowerFittingSeries_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (k : ℕ) :
    deltaStarSubgroup G k = lowerFittingSeries G k :=
  (deltaStarSubgroup_and_sylow_inf_of_isSolvable k).1

/-- For a Sylow $p$-subgroup $P$ of a finite solvable group $G$, $P \cap \delta_k^*(G)$ is
generated by the $\delta_k^*$-commutators contained in $P$. -/
theorem sylow_inf_deltaStarSubgroup_eq_closure {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (k : ℕ) {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G) ⊓ deltaStarSubgroup G k =
      Subgroup.closure {c : G | c ∈ (P : Subgroup G) ∧ Group.IsDeltaStarCommutator G k c} :=
  (deltaStarSubgroup_and_sylow_inf_of_isSolvable k).2 P

/-- For a finite solvable group $G$, prime $p$, $n \in \mathbb{N}$ with $p \nmid n$, and Sylow
$p$-subgroup $P$, $P \cap \delta_k^*(G)$ is generated by the $n$-th powers of
$\delta_k^*$-commutators contained in $P$. -/
theorem sylow_inf_deltaStarSubgroup_eq_closure_pow {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (k : ℕ) {p n : ℕ} (hp : p.Prime)
    (hcop : ¬ p ∣ n) (P : Sylow p G) :
    (P : Subgroup G) ⊓ deltaStarSubgroup G k =
      Subgroup.closure {y : G | ∃ c ∈ (P : Subgroup G),
        Group.IsDeltaStarCommutator G k c ∧ y = c ^ n} := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ (by
    rw [closure_le]; rintro _ ⟨c, hcP, hc, rfl⟩
    exact ((P : Subgroup G) ⊓ deltaStarSubgroup G k).pow_mem
      ⟨hcP, isDeltaStarCommutator_mem_deltaStarSubgroup hc⟩ n)
  rw [sylow_inf_deltaStarSubgroup_eq_closure k P, closure_le]; rintro c ⟨hcP, hc_c⟩
  rcases (IsPGroup.iff_orderOf.mp P.isPGroup) ⟨c, hcP⟩ with ⟨r, hr⟩
  rw [← Subgroup.orderOf_coe] at hr
  exact Subgroup.mem_of_pow_mem_of_coprime
    (subset_closure (show c ^ n ∈ {y : G | ∃ c ∈ (P : Subgroup G),
      Group.IsDeltaStarCommutator G k c ∧ y = c ^ n} from ⟨c, hcP, hc_c, rfl⟩))
    (by rw [pow_orderOf_eq_one]; exact one_mem _)
    (hr ▸ (hp.coprime_iff_not_dvd.mpr hcop).symm.pow_right r)

/-! ### 6. Concrete witnesses -/

/-- In $\mathrm{Sym}(3)$, $\delta_1^*(\mathrm{Sym}(3)) = A_3$. -/
theorem deltaStarSubgroup_one_perm_fin_three :
    deltaStarSubgroup (Equiv.Perm (Fin 3)) 1 = alternatingGroup (Fin 3) := by
  rw [deltaStarSubgroup_one_eq_nilpotentResidual, nilpotentResidual_perm_fin_three]

/-- For every Sylow $3$-subgroup $P$ of $\mathrm{Sym}(3)$,
$P \cap \delta_1^*(\mathrm{Sym}(3)) = A_3$ and equals the closure of $\delta_1^*$-commutators
in $P$. -/
theorem sylow_three_inf_deltaStarSubgroup_one_perm_fin_three
    (P : Sylow 3 (Equiv.Perm (Fin 3))) :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ deltaStarSubgroup (Equiv.Perm (Fin 3)) 1 =
        alternatingGroup (Fin 3) ∧
      (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ deltaStarSubgroup (Equiv.Perm (Fin 3)) 1 =
        Subgroup.closure {c : Equiv.Perm (Fin 3) |
          c ∈ (P : Subgroup (Equiv.Perm (Fin 3))) ∧
            Group.IsDeltaStarCommutator (Equiv.Perm (Fin 3)) 1 c} := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA_p : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.of_card (n := 1) (by rw [TauCeti.card_alternatingGroup_fin_three, pow_one])
  have hP_card : Nat.card (P : Subgroup (Equiv.Perm (Fin 3))) = 3 := by
    rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have h6 : Nat.factorial 3 = 2 * 3 := by decide
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add, pow_one]
  have hP_eq : (P : Subgroup (Equiv.Perm (Fin 3))) = alternatingGroup (Fin 3) :=
    (eq_of_le_of_card_ge ((le_pCore_iff_of_normal.mpr hA_p).trans
      (pCore_eq_iInf_sylow (p := 3) (G := Equiv.Perm (Fin 3)) ▸ iInf_le _ P))
      (by rw [TauCeti.card_alternatingGroup_fin_three, hP_card])).symm
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_, sylow_inf_deltaStarSubgroup_eq_closure 1 P⟩
  rw [hP_eq, deltaStarSubgroup_one_perm_fin_three, inf_idem]

/-- For every Sylow $2$-subgroup $P$ of $\mathrm{Sym}(3)$,
$P \cap \delta_1^*(\mathrm{Sym}(3)) = \bot$. -/
theorem sylow_two_inf_deltaStarSubgroup_one_perm_fin_three
    (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ deltaStarSubgroup (Equiv.Perm (Fin 3)) 1 = ⊥ ∧
      (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ deltaStarSubgroup (Equiv.Perm (Fin 3)) 1 =
        Subgroup.closure {c : Equiv.Perm (Fin 3) |
          c ∈ (P : Subgroup (Equiv.Perm (Fin 3))) ∧
            Group.IsDeltaStarCommutator (Equiv.Perm (Fin 3)) 1 c} := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA_p : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.of_card (n := 1) (by rw [TauCeti.card_alternatingGroup_fin_three, pow_one])
  have hdisj : (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ alternatingGroup (Fin 3) = ⊥ :=
    disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint (π := {2}) (σ := {3}) (by simp)
      (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup)
      (isPiGroup_singleton_iff_isPGroup.mpr hA_p))
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_, sylow_inf_deltaStarSubgroup_eq_closure 1 P⟩
  rw [deltaStarSubgroup_one_perm_fin_three, hdisj]

/-- In $\mathrm{Sym}(4)$, $\delta_1^*(\mathrm{Sym}(4)) = A_4$. -/
theorem deltaStarSubgroup_one_perm_fin_four :
    deltaStarSubgroup (Equiv.Perm (Fin 4)) 1 = alternatingGroup (Fin 4) := by
  rw [deltaStarSubgroup_one_eq_nilpotentResidual, nilpotentResidual_perm_fin_four]

/-- In $\mathrm{Sym}(4)$, $\delta_2^*(\mathrm{Sym}(4))$ is the Klein four-subgroup $V_4$. -/
theorem deltaStarSubgroup_two_perm_fin_four :
    deltaStarSubgroup (Equiv.Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  rw [deltaStarSubgroup_eq_lowerFittingSeries_of_isSolvable, lowerFittingSeries_two_perm_fin_four]

/-- In $\mathrm{Sym}(4)$, $\delta_3^*(\mathrm{Sym}(4)) = \bot$. -/
theorem deltaStarSubgroup_three_perm_fin_four :
    deltaStarSubgroup (Equiv.Perm (Fin 4)) 3 = ⊥ := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  rw [deltaStarSubgroup_eq_lowerFittingSeries_of_isSolvable,
    lowerFittingSeries_three_perm_fin_four]

/-- In the non-solvable simple group $A_5$, $\delta_1^*(A_5) = \top$. -/
theorem deltaStarSubgroup_one_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      deltaStarSubgroup (alternatingGroup (Fin 5)) 1 = ⊤ := by
  have _ := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  exact ⟨inferInstance, by
    rw [deltaStarSubgroup_one_eq_nilpotentResidual, nilpotentResidual_alternatingGroup_fin_five]⟩

end Subgroup
