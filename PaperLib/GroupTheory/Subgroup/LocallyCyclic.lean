module

public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.ComparabilityPerfection
public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.PowerGraph.Complement
import PaperLib.GroupTheory.Torsion.DivisibleStructure
import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.GroupTheory.Exponent

/-!
# Locally Cyclic Groups and Enhanced Power Graph Cliques

This module develops locally cyclic groups (`PaperLib.Group.IsLocallyCyclic` and
`PaperLib.AddGroup.IsAddLocallyCyclic`), the pairwise-to-triple cyclicity theorem (`⟨x, y⟩`,
`⟨x, z⟩`, `⟨y, z⟩` cyclic implies `⟨x, y, z⟩` cyclic), the bijective characterization of maximal
cliques of `_root_.Group.enhancedPowerGraph` as the underlying carriers of maximal locally cyclic
subgroups, countability of locally cyclic groups and enhanced-power-graph cliques
(`ω(G_e(G)) ≤ ℵ₀`), and the classification of locally cyclic `p`-groups as finite cyclic groups
or Prüfer `p`-groups `Rat.PruferGroup p`, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AddGroup.IsAddLocallyCyclic`, `PaperLib.Group.IsLocallyCyclic`: every finitely
  generated subgroup is cyclic.
* `PaperLib.Group.IsLocallyCyclic.commGroup`: canonical `CommGroup` structure on a locally cyclic
  group.

## Main results

* `PaperLib.AddGroup.isAddLocallyCyclic_iff`, `PaperLib.Group.isLocallyCyclic_iff`,
  `PaperLib.IsCyclic.isLocallyCyclic`, `PaperLib.Group.IsLocallyCyclic.isMulCommutative`,
  `PaperLib.Group.IsLocallyCyclic.subgroup`, `PaperLib.MulEquiv.isLocallyCyclic_iff`,
  `PaperLib.Group.isLocallyCyclic_multiplicative_iff`: fundamental properties and functoriality.
* `PaperLib.Group.isLocallyCyclic_iff_forall_pair_isCyclic`: a group is locally cyclic if and only
  if every `2`-generated subgroup `Subgroup.closure {x, y}` is cyclic.
* `PaperLib.Group.isCyclic_closure_triple`: if `⟨x, y⟩`, `⟨x, z⟩`, and `⟨y, z⟩` are cyclic, then
  `⟨x, y, z⟩` is cyclic.
* `PaperLib.Group.isClique_enhancedPowerGraph_of_isLocallyCyclic`,
  `PaperLib.Group.exists_subgroup_isLocallyCyclic_of_maximal_isClique_enhancedPowerGraph`,
  `PaperLib.Group.maximal_isClique_enhancedPowerGraph_iff`: maximal cliques of
  `_root_.Group.enhancedPowerGraph G` coincide with underlying carriers of maximal locally cyclic
  subgroups of `G`.
* `PaperLib.Group.countable_of_isLocallyCyclic`,
  `PaperLib.Group.countable_of_isClique_enhancedPowerGraph`,
  `PaperLib.Group.cliqueCardinal_enhancedPowerGraph_le_aleph0`: every locally cyclic group is
  countable, and every clique of `_root_.Group.enhancedPowerGraph G` is countable (`ω ≤ ℵ₀`).
* `PaperLib.Group.finite_isCyclic_or_mulEquiv_pruferGroup_of_isLocallyCyclic`,
  `PaperLib.Group.isLocallyCyclic_multiplicative_pruferGroup`: every locally cyclic `p`-group
  (`p` prime) is either finite cyclic or isomorphic to `Multiplicative (Rat.PruferGroup p)`, and
  conversely `Multiplicative (Rat.PruferGroup p)` is locally cyclic.

## References

* L. Fuchs, *Abelian Groups*, Springer Monographs in Mathematics, Springer International Publishing
  (2015), `doi:10.1007/978-3-319-19422-6`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  Vol. 80, Springer New York (1996), `doi:10.1007/978-1-4419-8594-1`.
* S. Zahirović, I. Bošnjak, and R. Madarász, *A study of enhanced power graphs of finite groups*,
  J. Algebra Appl. **19** (2020), no. 4, 2050062, `doi:10.1142/s0219498820500620`.
* X. Ma, A. Kelarev, Y. Lin, and K. Wang, *A survey on enhanced power graphs of finite groups*,
  Electron. J. Graph Theory Appl. **10** (2022), no. 1, 89–106, `doi:10.5614/ejgta.2022.10.1.6`.

## Tags

locally cyclic group, enhanced power graph, clique number, Prüfer p-group, countable group
-/

public section

open Cardinal
open scoped DirectSum

namespace PaperLib

/-! ### 1. Locally Cyclic Groups and Pairwise Characterization -/

namespace AddGroup

variable (A : Type*) [AddGroup A]

/-- An additive group `A` is locally cyclic if every finite subset `s : Finset A` generates a cyclic
additive subgroup `AddSubgroup.closure (s : Set A)`. -/
@[expose] def IsAddLocallyCyclic : Prop :=
  ∀ s : Finset A, IsAddCyclic (AddSubgroup.closure (s : Set A))

/-- Logical characterization of `PaperLib.AddGroup.IsAddLocallyCyclic`. -/
@[grind =]
theorem isAddLocallyCyclic_iff :
    IsAddLocallyCyclic A ↔ ∀ s : Finset A, IsAddCyclic (AddSubgroup.closure (s : Set A)) :=
  Iff.rfl

end AddGroup

namespace Group

section BasicLocallyCyclic

variable (G : Type*) [Group G]

/-- A group `G` is locally cyclic if every finite subset `s : Finset G` generates a cyclic subgroup
`Subgroup.closure (s : Set G)`. -/
@[expose] def IsLocallyCyclic : Prop :=
  ∀ s : Finset G, IsCyclic (Subgroup.closure (s : Set G))

/-- Logical characterization of `PaperLib.Group.IsLocallyCyclic`. -/
@[grind =]
theorem isLocallyCyclic_iff :
    IsLocallyCyclic G ↔ ∀ s : Finset G, IsCyclic (Subgroup.closure (s : Set G)) :=
  Iff.rfl

variable {G}

private lemma closure_eq_zpowers_of_isCyclic {S : Set G} (h : IsCyclic (Subgroup.closure S)) :
    ∃ g : G, Subgroup.closure S = Subgroup.zpowers g := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := h
  refine ⟨g, le_antisymm ?_ (Subgroup.zpowers_le.mpr hg)⟩
  rw [Subgroup.closure_le]
  intro x hx
  obtain ⟨k, hk⟩ := hgen ⟨x, Subgroup.subset_closure hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- Every locally cyclic group is commutative (`IsMulCommutative`). -/
theorem IsLocallyCyclic.isMulCommutative (hG : IsLocallyCyclic G) : IsMulCommutative G := by
  classical
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := closure_eq_zpowers_of_isCyclic (hG {a, b})
  have ha : a ∈ Subgroup.zpowers g := hg ▸ Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.zpowers g := hg ▸ Subgroup.subset_closure (by simp)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact ((Commute.refl g).zpow_zpow m n).eq

/-- Canonical `CommGroup` structure on a locally cyclic group `G`. -/
@[expose, instance_reducible]
def IsLocallyCyclic.commGroup (hG : IsLocallyCyclic G) : CommGroup G :=
  { (inferInstance : Group G) with
    mul_comm := fun a b ↦ @mul_comm' G _ hG.isMulCommutative a b }

/-- Every subgroup `H ≤ G` of a locally cyclic group `G` is locally cyclic. -/
theorem IsLocallyCyclic.subgroup (hG : IsLocallyCyclic G) (H : _root_.Subgroup G) :
    IsLocallyCyclic H := by
  classical
  intro s
  have hmap : (_root_.Subgroup.closure (s : Set H)).map H.subtype =
      _root_.Subgroup.closure ((s.image Subtype.val : Finset G) : Set G) := by
    rw [MonoidHom.map_closure, Finset.coe_image]; rfl
  have hcyc : IsCyclic (_root_.Subgroup.closure ((s.image Subtype.val : Finset G) : Set G)) :=
    hG (s.image Subtype.val)
  exact (((_root_.Subgroup.closure (s : Set H)).equivMapOfInjective
    H.subtype H.subtype_injective).trans (_root_.MulEquiv.subgroupCongr hmap)).isCyclic.mpr hcyc

end BasicLocallyCyclic

end Group

section ExternalTransport

variable {G : Type*} [Group G]

/-- Every cyclic group is locally cyclic. -/
theorem IsCyclic.isLocallyCyclic [IsCyclic G] : Group.IsLocallyCyclic G :=
  fun s ↦ Subgroup.isCyclic (Subgroup.closure (s : Set G))

/-- Group isomorphism preserves `PaperLib.Group.IsLocallyCyclic`. -/
theorem MulEquiv.isLocallyCyclic_iff {H : Type*} [Group H] (e : G ≃* H) :
    Group.IsLocallyCyclic G ↔ Group.IsLocallyCyclic H := by
  classical
  refine ⟨fun hG s ↦ ?_, fun hH s ↦ ?_⟩
  · have hmap : (Subgroup.closure ((s.image e.symm : Finset G) : Set G)).map e.toMonoidHom =
        Subgroup.closure (s : Set H) := by
      rw [MonoidHom.map_closure, Finset.coe_image, ← Set.image_comp]
      simp
    exact (((Subgroup.closure ((s.image e.symm : Finset G) : Set G)).equivMapOfInjective
      e.toMonoidHom e.injective).trans (_root_.MulEquiv.subgroupCongr hmap)).isCyclic.mp
      (hG (s.image e.symm))
  · have hmap : (Subgroup.closure ((s.image e : Finset H) : Set H)).map e.symm.toMonoidHom =
        Subgroup.closure (s : Set G) := by
      rw [MonoidHom.map_closure, Finset.coe_image, ← Set.image_comp]
      simp
    exact (((Subgroup.closure ((s.image e : Finset H) : Set H)).equivMapOfInjective
      e.symm.toMonoidHom e.symm.injective).trans (_root_.MulEquiv.subgroupCongr hmap)).isCyclic.mp
      (hH (s.image e))

end ExternalTransport

namespace Group

section BasicLocallyCyclic2

variable {G : Type*} [Group G]

/-- Equivalence between `PaperLib.Group.IsLocallyCyclic (Multiplicative A)` and
`PaperLib.AddGroup.IsAddLocallyCyclic A`. -/
theorem isLocallyCyclic_multiplicative_iff {A : Type*} [AddGroup A] :
    IsLocallyCyclic (Multiplicative A) ↔ AddGroup.IsAddLocallyCyclic A := by
  classical
  refine ⟨fun hG s ↦ ?_, fun hA s ↦ ?_⟩
  · let t : Finset (Multiplicative A) := s.map Multiplicative.ofAdd.toEmbedding
    have hcyc := hG t
    obtain ⟨g, hg⟩ := closure_eq_zpowers_of_isCyclic hcyc
    refine ⟨⟨Multiplicative.toAdd g, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hmem : g ∈ Subgroup.closure (t : Set (Multiplicative A)) := hg ▸ Subgroup.mem_zpowers g
      refine Subgroup.closure_induction (fun y hy ↦ ?_) (zero_mem _)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ neg_mem ha) hmem
      rcases Finset.mem_coe.mp hy with hy_t
      rcases Finset.mem_map.mp hy_t with ⟨z, hz, rfl⟩
      exact AddSubgroup.subset_closure (Finset.mem_coe.mpr hz)
    · have hmem : Multiplicative.ofAdd x ∈ Subgroup.zpowers g := by
        rw [← hg]
        refine AddSubgroup.closure_induction (fun y hy ↦ ?_) (one_mem _)
          (fun _ _ _ _ ha hb ↦ mul_mem ha hb) (fun _ _ ha ↦ inv_mem ha) hx
        exact Subgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨y, Finset.mem_coe.mp hy, rfl⟩))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      refine ⟨k, Subtype.ext ?_⟩
      simpa using congrArg Multiplicative.toAdd hk
  · let t : Finset A := s.map Multiplicative.toAdd.toEmbedding
    obtain ⟨⟨g, hg⟩, hgen⟩ := hA t
    refine ⟨⟨Multiplicative.ofAdd g, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · refine AddSubgroup.closure_induction (fun y hy ↦ ?_) (one_mem _)
        (fun _ _ _ _ ha hb ↦ mul_mem ha hb) (fun _ _ ha ↦ inv_mem ha) hg
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨z, hz, rfl⟩
      exact Subgroup.subset_closure (Finset.mem_coe.mpr hz)
    · have hmem : Multiplicative.toAdd x ∈ AddSubgroup.closure (t : Set A) := by
        refine Subgroup.closure_induction (fun y hy ↦ ?_) (zero_mem _)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ neg_mem ha) hx
        exact AddSubgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨y, Finset.mem_coe.mp hy, rfl⟩))
      obtain ⟨k, hk⟩ := hgen ⟨Multiplicative.toAdd x, hmem⟩
      refine ⟨k, Subtype.ext ?_⟩
      have hval := congrArg Subtype.val hk
      simpa using congrArg Multiplicative.ofAdd hval

/-- A group `G` is locally cyclic if and only if every `2`-generated subgroup
`Subgroup.closure ({x, y} : Set G)` is cyclic. -/
theorem isLocallyCyclic_iff_forall_pair_isCyclic :
    IsLocallyCyclic G ↔ ∀ x y : G, IsCyclic (Subgroup.closure ({x, y} : Set G)) := by
  classical
  refine ⟨fun hG x y ↦ ?_, fun hpair s ↦ ?_⟩
  · have h := hG {x, y}
    rwa [Finset.coe_insert, Finset.coe_singleton] at h
  · induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Subgroup.closure_empty]
      exact ⟨⟨1, one_mem _⟩, fun ⟨x, hx⟩ ↦ ⟨0, Subtype.ext (by simp [Subgroup.mem_bot.mp hx])⟩⟩
    | insert a s _ ih =>
      obtain ⟨b, hb⟩ := closure_eq_zpowers_of_isCyclic ih
      have heq : Subgroup.closure ((insert a s : Finset G) : Set G) =
          Subgroup.closure ({a, b} : Set G) := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro z hz
          rw [Finset.coe_insert, Set.mem_insert_iff] at hz
          rcases hz with rfl | hzs
          · exact Subgroup.subset_closure (by simp)
          · have hzb : z ∈ Subgroup.zpowers b := hb ▸ Subgroup.subset_closure hzs
            exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) hzb
        · rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzb
          · exact Subgroup.subset_closure (by simp)
          · rw [Set.mem_singleton_iff.mp hzb]
            have hb_mem : b ∈ Subgroup.closure (s : Set G) := hb ▸ Subgroup.mem_zpowers b
            exact Subgroup.closure_mono (by simp) hb_mem
      exact (MulEquiv.subgroupCongr heq).isCyclic.mpr (hpair a b)

end BasicLocallyCyclic2

/-! ### 2. Pairwise-to-Triple Cyclicity (`⟨x, y⟩, ⟨x, z⟩, ⟨y, z⟩` Cyclic ⇒ `⟨x, y, z⟩` Cyclic) -/

section TripleCyclicity

variable {G : Type*} [Group G]

@[instance_reducible]
private def commGroupClosurePair {u z : G} (huz : Commute u z) :
    CommGroup (Subgroup.closure ({u, z} : Set G)) :=
  { (inferInstance : Group (Subgroup.closure ({u, z} : Set G))) with
    mul_comm := fun a b ↦ Subtype.ext <| by
      change (a : G) * (b : G) = (b : G) * (a : G)
      have hcomm_z : ∀ g ∈ Subgroup.closure ({u, z} : Set G), Commute g z := fun g hg ↦
        Subgroup.closure_induction
          (fun w hw ↦ by
            rcases Set.mem_insert_iff.mp hw with hw_eq | hw'
            · rw [hw_eq]; exact huz
            · rw [Set.mem_singleton_iff.mp hw'])
          (Commute.one_left z) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
          (fun _ _ h1 ↦ h1.inv_left) hg
      have hcomm_u : ∀ g ∈ Subgroup.closure ({u, z} : Set G), Commute g u := fun g hg ↦
        Subgroup.closure_induction
          (fun w hw ↦ by
            rcases Set.mem_insert_iff.mp hw with hw_eq | hw'
            · rw [hw_eq]
            · rw [Set.mem_singleton_iff.mp hw']; exact huz.symm)
          (Commute.one_left u) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
          (fun _ _ h1 ↦ h1.inv_left) hg
      exact Subgroup.closure_induction
        (fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with hw_eq | hw'
          · rw [hw_eq]; exact (hcomm_u a.1 a.2).eq
          · rw [Set.mem_singleton_iff.mp hw']; exact (hcomm_z a.1 a.2).eq)
        (Commute.one_right a.1)
        (fun _ _ _ _ h1 h2 ↦ Commute.mul_right h1 h2)
        (fun _ _ h1 ↦ Commute.inv_right h1) b.2 }

private lemma mem_closure_pair_zpow {u z : G} (huz : Commute u z)
    {h : G} (hh : h ∈ Subgroup.closure ({u, z} : Set G)) :
    ∃ α β : ℤ, h = u ^ α * z ^ β := by
  refine Subgroup.closure_induction
    (fun w hw ↦ ?_)
    ⟨0, 0, by simp⟩
    (fun x y _ _ ⟨α₁, β₁, hx⟩ ⟨α₂, β₂, hy⟩ ↦ ?_)
    (fun x _ ⟨α, β, hx⟩ ↦ ?_) hh
  · rcases hw with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · refine ⟨α₁ + α₂, β₁ + β₂, ?_⟩
    rw [hx, hy, zpow_add, zpow_add]
    calc (u ^ α₁ * z ^ β₁) * (u ^ α₂ * z ^ β₂)
        = u ^ α₁ * (z ^ β₁ * u ^ α₂) * z ^ β₂ := by group
      _ = u ^ α₁ * (u ^ α₂ * z ^ β₁) * z ^ β₂ := by rw [(huz.symm.zpow_zpow β₁ α₂).eq]
      _ = u ^ α₁ * u ^ α₂ * (z ^ β₁ * z ^ β₂) := by group
  · refine ⟨-α, -β, ?_⟩
    rw [hx, mul_inv_rev, ← zpow_neg, ← zpow_neg, (huz.symm.zpow_zpow (-β) (-α)).eq]

private lemma isOfFinOrder_of_zpow_mem {v x : G} (hx1 : x ≠ 1) (hfin : IsOfFinOrder x)
    (hmem : x ∈ Subgroup.zpowers v) : IsOfFinOrder v := by
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hr0 : r ≠ 0 := fun h0 ↦ hx1 (by rw [← hr, h0, zpow_zero])
  have hox : 0 < orderOf x := hfin.orderOf_pos
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨r.natAbs * orderOf x,
    Nat.mul_pos (Int.natAbs_pos.mpr hr0) hox, ?_⟩
  have hzpow : v ^ ((r.natAbs : ℤ) * (orderOf x : ℤ)) = 1 := by
    rcases Int.natAbs_eq r with h_eq | h_eq
    · have : (r.natAbs : ℤ) = r := h_eq.symm
      rw [this, zpow_mul, hr, zpow_natCast, pow_orderOf_eq_one]
    · have : (r.natAbs : ℤ) = -r := by omega
      rw [this, neg_mul, zpow_neg, zpow_mul, hr, zpow_natCast, pow_orderOf_eq_one, inv_one]
  exact_mod_cast hzpow

private lemma zpow_eq_one_iff_eq_zero_of_not_isOfFinOrder {v : G} (hv : ¬ IsOfFinOrder v)
    {k : ℤ} : v ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hk0
  refine hv (isOfFinOrder_iff_pow_eq_one.mpr ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_⟩)
  have hzpow : v ^ (k.natAbs : ℤ) = 1 := by
    rcases Int.natAbs_eq k with h_eq | h_eq
    · rw [← h_eq, hk]
    · have : (k.natAbs : ℤ) = -k := by omega
      rw [this, zpow_neg, hk, inv_one]
  exact_mod_cast hzpow

private lemma mem_zpowers_of_pow_orderOf_eq_one {v a t : G} (hv : IsOfFinOrder v)
    (ha_mem : a ∈ Subgroup.zpowers v) (ht_mem : t ∈ Subgroup.zpowers v)
    (ht_pow : t ^ orderOf a = 1) : t ∈ Subgroup.zpowers a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, v ^ k = a := hv.mem_powers_iff_mem_zpowers.mpr ha_mem
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, v ^ j = t := hv.mem_powers_iff_mem_zpowers.mpr ht_mem
  let n := orderOf v
  let m := orderOf (v ^ k)
  let d := Nat.gcd n k
  have hm_pos : 0 < m := hv.pow.orderOf_pos
  have hm_eq : m = n / d := hv.orderOf_pow (n := k)
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hn_eq : n = m * d := by
    rw [hm_eq]
    exact (Nat.div_mul_cancel hd_dvd_n).symm
  have hd_dvd_j : d ∣ j := by
    have hn_jm : n ∣ j * m := by
      rw [← pow_mul] at ht_pow
      exact orderOf_dvd_of_pow_eq_one ht_pow
    rw [hn_eq, mul_comm j m] at hn_jm
    exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hn_jm
  have hvd_mem : v ^ d ∈ Subgroup.zpowers (v ^ k) := by
    have hbez : (d : ℤ) = (n : ℤ) * Nat.gcdA n k + (k : ℤ) * Nat.gcdB n k :=
      Nat.gcd_eq_gcd_ab n k
    have hvz : v ^ (d : ℤ) = (v ^ k) ^ Nat.gcdB n k := by
      rw [hbez, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
        zpow_mul, zpow_natCast]
    exact ⟨Nat.gcdB n k, by simpa using hvz.symm⟩
  obtain ⟨q, rfl⟩ := hd_dvd_j
  rw [pow_mul]
  exact Subgroup.pow_mem _ hvd_mem q

private lemma pow_div_gcd_mem_zpowers_of_finite {x y z u v w : G}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hxy : Subgroup.closure ({x, y} : Set G) = Subgroup.zpowers u)
    (hxz : Subgroup.closure ({x, z} : Set G) = Subgroup.zpowers v)
    (hyz : Subgroup.closure ({y, z} : Set G) = Subgroup.zpowers w)
    (hfin_u : IsOfFinOrder u) :
    IsOfFinOrder z ∧ z ^ (orderOf z / Nat.gcd (orderOf u) (orderOf z)) ∈ Subgroup.zpowers u := by
  classical
  have hx_u : x ∈ Subgroup.zpowers u := hxy ▸ Subgroup.subset_closure (by simp)
  have hy_u : y ∈ Subgroup.zpowers u := hxy ▸ Subgroup.subset_closure (by simp)
  have hx_v : x ∈ Subgroup.zpowers v := hxz ▸ Subgroup.subset_closure (by simp)
  have hz_v : z ∈ Subgroup.zpowers v := hxz ▸ Subgroup.subset_closure (by simp)
  have hy_w : y ∈ Subgroup.zpowers w := hyz ▸ Subgroup.subset_closure (by simp)
  have hz_w : z ∈ Subgroup.zpowers w := hyz ▸ Subgroup.subset_closure (by simp)
  have hfin_x : IsOfFinOrder x := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, u ^ k = x := hfin_u.mem_powers_iff_mem_zpowers.mpr hx_u
    exact hfin_u.pow
  have hfin_y : IsOfFinOrder y := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, u ^ k = y := hfin_u.mem_powers_iff_mem_zpowers.mpr hy_u
    exact hfin_u.pow
  have hfin_v : IsOfFinOrder v := isOfFinOrder_of_zpow_mem hx1 hfin_x hx_v
  have hfin_w : IsOfFinOrder w := isOfFinOrder_of_zpow_mem hy1 hfin_y hy_w
  have hfin_z : IsOfFinOrder z := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, v ^ k = z := hfin_v.mem_powers_iff_mem_zpowers.mpr hz_v
    exact hfin_v.pow
  refine ⟨hfin_z, ?_⟩
  have hou_pos : 0 < orderOf u := hfin_u.orderOf_pos
  have hou_lcm : orderOf u = Nat.lcm (orderOf x) (orderOf y) := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      let L := Nat.lcm (orderOf x) (orderOf y)
      have hu_mem : u ∈ Subgroup.closure ({x, y} : Set G) := hxy ▸ Subgroup.mem_zpowers u
      have hall : ∀ g ∈ Subgroup.closure ({x, y} : Set G), g ^ L = 1 := by
        intro g hg
        refine Subgroup.closure_induction
          (fun t ht ↦ ?_) (one_pow L)
          (fun a b ha hb haL hbL ↦ ?_)
          (fun a _ haL ↦ by rw [inv_pow, haL, inv_one]) hg
        · rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
          · rw [ht_eq]
            obtain ⟨qx, hqx⟩ := Nat.dvd_lcm_left (orderOf x) (orderOf y)
            dsimp [L]; rw [hqx, pow_mul, pow_orderOf_eq_one, one_pow]
          · rw [Set.mem_singleton_iff.mp ht']
            obtain ⟨qy, hqy⟩ := Nat.dvd_lcm_right (orderOf x) (orderOf y)
            dsimp [L]; rw [hqy, pow_mul, pow_orderOf_eq_one, one_pow]
        · obtain ⟨ma, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hxy ▸ ha)
          obtain ⟨mb, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hxy ▸ hb)
          rw [((Commute.refl u).zpow_zpow ma mb).mul_pow, haL, hbL, mul_one]
      exact hall u hu_mem
    · refine Nat.lcm_dvd ?_ ?_
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u ^ k = x := hfin_u.mem_powers_iff_mem_zpowers.mpr hx_u
        exact orderOf_pow_dvd k
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u ^ k = y := hfin_u.mem_powers_iff_mem_zpowers.mpr hy_u
        exact orderOf_pow_dvd k
  let g := Nat.gcd (orderOf u) (orderOf z)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (orderOf z) hou_pos
  let zg := z ^ (orderOf z / g)
  have hzg_pow_g : zg ^ g = 1 := by
    dsimp [zg]
    rw [← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), pow_orderOf_eq_one]
  have hex_m : ∃ m : ℕ, 0 < m ∧ zg ^ m ∈ Subgroup.zpowers u := ⟨g, hg_pos, hzg_pow_g ▸ one_mem _⟩
  let m := Nat.find hex_m
  have hm_spec : 0 < m ∧ zg ^ m ∈ Subgroup.zpowers u := Nat.find_spec hex_m
  have hm_dvd : ∀ k : ℕ, zg ^ k ∈ Subgroup.zpowers u → m ∣ k := by
    intro k hk
    by_contra hndvd
    have hrem_pos : 0 < k % m := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hndvd)
    have hrem_lt : k % m < m := Nat.mod_lt k hm_spec.1
    have hrem_mem : zg ^ (k % m) ∈ Subgroup.zpowers u := by
      have hk_eq : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
      have hmul : zg ^ k = (zg ^ m) ^ (k / m) * zg ^ (k % m) := by
        conv_rhs => rw [← pow_mul, ← pow_add, ← hk_eq]
      have h1 : ((zg ^ m) ^ (k / m))⁻¹ * zg ^ k = zg ^ (k % m) := by
        rw [hmul, inv_mul_cancel_left]
      rw [← h1]
      exact mul_mem (inv_mem (Subgroup.pow_mem _ hm_spec.2 _)) hk
    exact Nat.find_min hex_m hrem_lt ⟨hrem_pos, hrem_mem⟩
  have hm1 : m = 1 := by
    by_contra hm_ne1
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hp_m : p ∣ m := Nat.minFac_dvd m
    let e := g.factorization p
    have hpe_dvd_g : p ^ e ∣ g := Nat.ordProj_dvd g p
    let q := g / p ^ e
    have hp_not_dvd_q : ¬ p ∣ q := Nat.not_dvd_ordCompl hp hg_pos.ne'
    have hzgq_pow : (zg ^ q) ^ (p ^ e) = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hpe_dvd_g, hzg_pow_g]
    have hpe_lcm : p ^ e ∣ Nat.lcm (orderOf x) (orderOf y) := by
      rw [← hou_lcm]
      exact hpe_dvd_g.trans (Nat.gcd_dvd_left _ _)
    have hpe_or : p ^ e ∣ orderOf x ∨ p ^ e ∣ orderOf y := by
      have hox0 : orderOf x ≠ 0 := hfin_x.orderOf_pos.ne'
      have hoy0 : orderOf y ≠ 0 := hfin_y.orderOf_pos.ne'
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hox0 hoy0),
        Nat.factorization_lcm hox0 hoy0, Finsupp.sup_apply, le_sup_iff,
        ← hp.pow_dvd_iff_le_factorization hox0,
        ← hp.pow_dvd_iff_le_factorization hoy0] at hpe_lcm
      exact hpe_lcm
    have hzgq_mem : zg ^ q ∈ Subgroup.zpowers u := by
      rcases hpe_or with hpe_x | hpe_y
      · let x₀ := x ^ (orderOf x / p ^ e)
        have hx₀_ord : orderOf x₀ = p ^ e := by
          dsimp [x₀]
          rw [hfin_x.orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpe_x),
            Nat.div_div_self hpe_x hfin_x.orderOf_pos.ne']
        have hx₀_v : x₀ ∈ Subgroup.zpowers v := Subgroup.pow_mem _ hx_v _
        have hzgq_v : zg ^ q ∈ Subgroup.zpowers v :=
          Subgroup.pow_mem _ (Subgroup.pow_mem _ hz_v _) _
        exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ hx_u _)
          (mem_zpowers_of_pow_orderOf_eq_one hfin_v hx₀_v hzgq_v (hx₀_ord.symm ▸ hzgq_pow))
      · let y₀ := y ^ (orderOf y / p ^ e)
        have hy₀_ord : orderOf y₀ = p ^ e := by
          dsimp [y₀]
          rw [hfin_y.orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpe_y),
            Nat.div_div_self hpe_y hfin_y.orderOf_pos.ne']
        have hy₀_w : y₀ ∈ Subgroup.zpowers w := Subgroup.pow_mem _ hy_w _
        have hzgq_w : zg ^ q ∈ Subgroup.zpowers w :=
          Subgroup.pow_mem _ (Subgroup.pow_mem _ hz_w _) _
        exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ hy_u _)
          (mem_zpowers_of_pow_orderOf_eq_one hfin_w hy₀_w hzgq_w (hy₀_ord.symm ▸ hzgq_pow))
    exact hp_not_dvd_q (hp_m.trans (hm_dvd q hzgq_mem))
  simpa [hm1] using hm_spec.2

private lemma isCyclic_closure_pair_of_finite {x y z u v w : G}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (huz : Commute u z)
    (hxy : Subgroup.closure ({x, y} : Set G) = Subgroup.zpowers u)
    (hxz : Subgroup.closure ({x, z} : Set G) = Subgroup.zpowers v)
    (hyz : Subgroup.closure ({y, z} : Set G) = Subgroup.zpowers w)
    (hfin_u : IsOfFinOrder u) :
    IsCyclic (Subgroup.closure ({u, z} : Set G)) := by
  classical
  obtain ⟨hfin_z, hzg_mem_u⟩ :=
    pow_div_gcd_mem_zpowers_of_finite hx1 hy1 hxy hxz hyz hfin_u
  have hou_pos : 0 < orderOf u := hfin_u.orderOf_pos
  have hoz_pos : 0 < orderOf z := hfin_z.orderOf_pos
  let g := Nat.gcd (orderOf u) (orderOf z)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (orderOf z) hou_pos
  let d := orderOf z / g
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hoz_pos (Nat.gcd_dvd_right _ _)) hg_pos
  let zg := z ^ d
  let H := Subgroup.closure ({u, z} : Set G)
  let _ : CommGroup H := commGroupClosurePair huz
  let φ : Fin (orderOf u) × Fin d → H := fun p ↦
    ⟨u ^ p.1.1 * z ^ p.2.1, mul_mem
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨h, hh⟩
    obtain ⟨α, β, rfl⟩ := mem_closure_pair_zpow huz hh
    obtain ⟨β₀, hβ₀_eq⟩ : ∃ β₀ : ℕ, z ^ β₀ = z ^ β :=
      hfin_z.mem_powers_iff_mem_zpowers.mpr ⟨β, rfl⟩
    let q := β₀ / d
    let r := β₀ % d
    have hr_lt : r < d := Nat.mod_lt β₀ hd_pos
    have hz_split : z ^ β = zg ^ q * z ^ r := by
      rw [← hβ₀_eq, show β₀ = d * q + r from (Nat.div_add_mod β₀ d).symm, pow_add, pow_mul]
    have hu_zg : u ^ α * zg ^ q ∈ Subgroup.zpowers u :=
      mul_mem ⟨α, rfl⟩ (Subgroup.pow_mem _ hzg_mem_u q)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, u ^ k = u ^ α * zg ^ q :=
      hfin_u.mem_powers_iff_mem_zpowers.mpr hu_zg
    let i := k % orderOf u
    have hi_lt : i < orderOf u := Nat.mod_lt k hou_pos
    have hui : u ^ i = u ^ k := pow_mod_orderOf u k
    refine ⟨(⟨i, hi_lt⟩, ⟨r, hr_lt⟩), Subtype.ext ?_⟩
    dsimp [φ]
    rw [hui, hk, hz_split, mul_assoc]
  have _ : Finite H := Finite.of_surjective φ hφ_surj
  let _ : Fintype H := Fintype.ofFinite H
  have hcard_le : Nat.card H ≤ Nat.lcm (orderOf u) (orderOf z) := by
    calc Nat.card H ≤ Nat.card (Fin (orderOf u) × Fin d) :=
          Nat.card_le_card_of_surjective φ hφ_surj
      _ = orderOf u * d := by simp
      _ = Nat.lcm (orderOf u) (orderOf z) := by
        dsimp [d, g]
        rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
          ← Nat.gcd_mul_lcm (orderOf u) (orderOf z), Nat.mul_div_cancel_left _ hg_pos]
  obtain ⟨h₀, hh₀⟩ := Monoid.exists_orderOf_eq_exponent (G := H) Monoid.ExponentExists.of_finite
  have huH_ord : orderOf (⟨u, Subgroup.subset_closure (by simp)⟩ : H) = orderOf u :=
    Subgroup.orderOf_mk u _
  have hzH_ord : orderOf (⟨z, Subgroup.subset_closure (by simp)⟩ : H) = orderOf z :=
    Subgroup.orderOf_mk z _
  have hlcm_dvd : Nat.lcm (orderOf u) (orderOf z) ∣ Monoid.exponent H :=
    Nat.lcm_dvd (huH_ord ▸ Monoid.order_dvd_exponent _) (hzH_ord ▸ Monoid.order_dvd_exponent _)
  have hexp_pos : 0 < Monoid.exponent H :=
    Nat.pos_of_ne_zero Monoid.ExponentExists.of_finite.exponent_ne_zero
  have hlcm_le : Nat.lcm (orderOf u) (orderOf z) ≤ orderOf h₀ := by
    rw [hh₀]
    exact Nat.le_of_dvd hexp_pos hlcm_dvd
  have hord_le : orderOf h₀ ≤ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_le_card_univ
  have hord_eq : orderOf h₀ = Nat.card H := by omega
  exact isCyclic_of_orderOf_eq_card h₀ hord_eq

private lemma isCyclic_closure_pair_of_infinite {x y z u v w : G}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (huz : Commute u z)
    (hxy : Subgroup.closure ({x, y} : Set G) = Subgroup.zpowers u)
    (hxz : Subgroup.closure ({x, z} : Set G) = Subgroup.zpowers v)
    (hyz : Subgroup.closure ({y, z} : Set G) = Subgroup.zpowers w)
    (hinf_u : ¬ IsOfFinOrder u) :
    IsCyclic (Subgroup.closure ({u, z} : Set G)) := by
  have hx_u : x ∈ Subgroup.zpowers u := hxy ▸ Subgroup.subset_closure (by simp)
  have hy_u : y ∈ Subgroup.zpowers u := hxy ▸ Subgroup.subset_closure (by simp)
  have hx_v : x ∈ Subgroup.zpowers v := hxz ▸ Subgroup.subset_closure (by simp)
  have hz_v : z ∈ Subgroup.zpowers v := hxz ▸ Subgroup.subset_closure (by simp)
  have hy_w : y ∈ Subgroup.zpowers w := hyz ▸ Subgroup.subset_closure (by simp)
  have hinf_x : ¬ IsOfFinOrder x := fun hfx ↦ hinf_u (isOfFinOrder_of_zpow_mem hx1 hfx hx_u)
  have hinf_y : ¬ IsOfFinOrder y := fun hfy ↦ hinf_u (isOfFinOrder_of_zpow_mem hy1 hfy hy_u)
  have hinf_v : ¬ IsOfFinOrder v := fun hfv ↦ hinf_x <| by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, v ^ k = x := hfv.mem_powers_iff_mem_zpowers.mpr hx_v
    exact hfv.pow
  have hinf_w : ¬ IsOfFinOrder w := fun hfw ↦ hinf_y <| by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, w ^ k = y := hfw.mem_powers_iff_mem_zpowers.mpr hy_w
    exact hfw.pow
  obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp hx_u
  obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp hy_u
  have hxy_comm : Commute x y := by
    rw [← hk₁, ← hk₂]
    exact (Commute.refl u).zpow_zpow k₁ k₂
  obtain ⟨a, b, hu_ab⟩ := mem_closure_pair_zpow hxy_comm (hxy.symm ▸ Subgroup.mem_zpowers u)
  have hbez_k : k₁ * a + k₂ * b = 1 := by
    have hu1 : u ^ (k₁ * a + k₂ * b - 1) = 1 := by
      rw [zpow_sub, zpow_one, zpow_add, zpow_mul, zpow_mul, hk₁, hk₂, ← hu_ab, mul_inv_cancel]
    have h0 := (zpow_eq_one_iff_eq_zero_of_not_isOfFinOrder hinf_u).mp hu1
    omega
  let H := Subgroup.closure ({u, z} : Set G)
  have htf : ∀ t ∈ H, ∀ n : ℤ, n ≠ 0 → t ^ n = 1 → t = 1 := by
    intro t ht n hn0 htn
    obtain ⟨α, β, rfl⟩ := mem_closure_pair_zpow huz ht
    have htk1_mem : (u ^ α * z ^ β) ^ k₁ ∈ Subgroup.zpowers v := by
      rw [(huz.zpow_zpow α β).mul_zpow, ← zpow_mul, mul_comm α k₁, zpow_mul, hk₁, ← zpow_mul]
      rw [← hxz]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) α)
        (zpow_mem (Subgroup.subset_closure (by simp)) (β * k₁))
    have htk1_pow : ((u ^ α * z ^ β) ^ k₁) ^ n = 1 := by
      rw [← zpow_mul, mul_comm k₁ n, zpow_mul, htn, one_zpow]
    have htk1_one : (u ^ α * z ^ β) ^ k₁ = 1 := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp htk1_mem
      rw [← hm, ← zpow_mul] at htk1_pow
      have hm0 := (zpow_eq_one_iff_eq_zero_of_not_isOfFinOrder hinf_v).mp htk1_pow
      rcases mul_eq_zero.mp hm0 with rfl | hfalse
      · rw [← hm, zpow_zero]
      · exact False.elim (hn0 hfalse)
    have htk2_mem : (u ^ α * z ^ β) ^ k₂ ∈ Subgroup.zpowers w := by
      rw [(huz.zpow_zpow α β).mul_zpow, ← zpow_mul, mul_comm α k₂, zpow_mul, hk₂, ← zpow_mul]
      rw [← hyz]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) α)
        (zpow_mem (Subgroup.subset_closure (by simp)) (β * k₂))
    have htk2_pow : ((u ^ α * z ^ β) ^ k₂) ^ n = 1 := by
      rw [← zpow_mul, mul_comm k₂ n, zpow_mul, htn, one_zpow]
    have htk2_one : (u ^ α * z ^ β) ^ k₂ = 1 := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp htk2_mem
      rw [← hm, ← zpow_mul] at htk2_pow
      have hm0 := (zpow_eq_one_iff_eq_zero_of_not_isOfFinOrder hinf_w).mp htk2_pow
      rcases mul_eq_zero.mp hm0 with rfl | hfalse
      · rw [← hm, zpow_zero]
      · exact False.elim (hn0 hfalse)
    calc u ^ α * z ^ β = (u ^ α * z ^ β) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (u ^ α * z ^ β) ^ (k₁ * a + k₂ * b) := by rw [hbez_k]
      _ = ((u ^ α * z ^ β) ^ k₁) ^ a * ((u ^ α * z ^ β) ^ k₂) ^ b := by
        rw [zpow_add, zpow_mul, zpow_mul]
      _ = 1 := by rw [htk1_one, htk2_one, one_zpow, one_zpow, mul_one]
  obtain ⟨r₁, hr₁⟩ := Subgroup.mem_zpowers_iff.mp hx_v
  obtain ⟨r₂, hr₂⟩ := Subgroup.mem_zpowers_iff.mp hz_v
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ hx1 (by rw [← hr₁, h0, zpow_zero])
  have hrel : z ^ r₁ = u ^ (k₁ * r₂) := by
    rw [← hr₂, ← zpow_mul, mul_comm r₂ r₁, zpow_mul, hr₁, ← hk₁, zpow_mul]
  let m := k₁ * r₂
  let d : ℤ := ↑(Int.gcd r₁ m)
  have hd_pos : 0 < Int.gcd r₁ m := Int.gcd_pos_of_ne_zero_left m hr₁0
  have hd0 : d ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  have hd_r₁ : d ∣ r₁ := Int.gcd_dvd_left r₁ m
  have hd_m : d ∣ m := Int.gcd_dvd_right r₁ m
  let r' := r₁ / d
  let m' := m / d
  have hr₁_eq : r₁ = r' * d := (Int.ediv_mul_cancel hd_r₁).symm
  have hm_eq : m = m' * d := (Int.ediv_mul_cancel hd_m).symm
  have hr'0 : r' ≠ 0 := fun h0 ↦ hr₁0 (by rw [hr₁_eq, h0, zero_mul])
  have hrel' : z ^ r' = u ^ m' := by
    have hdiff_H : z ^ r' * (u ^ m')⁻¹ ∈ H :=
      mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) r')
        (inv_mem (zpow_mem (Subgroup.subset_closure (by simp)) m'))
    have hpow_d : (z ^ r' * (u ^ m')⁻¹) ^ d = 1 := by
      have hcomm_zu : Commute (z ^ r') ((u ^ m')⁻¹) :=
        (huz.symm.zpow_zpow r' m').inv_right
      rw [hcomm_zu.mul_zpow, inv_zpow, ← zpow_mul, ← zpow_mul, ← hr₁_eq, ← hm_eq, hrel,
        mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (htf _ hdiff_H d hd0 hpow_d)
  have hbez_rm : r' * Int.gcdA r₁ m + m' * Int.gcdB r₁ m = 1 := by
    have hg_ab : r₁ * Int.gcdA r₁ m + m * Int.gcdB r₁ m = d := (Int.gcd_eq_gcd_ab r₁ m).symm
    have hmul_d : (r' * Int.gcdA r₁ m + m' * Int.gcdB r₁ m) * d = 1 * d := by
      calc (r' * Int.gcdA r₁ m + m' * Int.gcdB r₁ m) * d
          = (r' * d) * Int.gcdA r₁ m + (m' * d) * Int.gcdB r₁ m := by ring
        _ = r₁ * Int.gcdA r₁ m + m * Int.gcdB r₁ m := by rw [← hr₁_eq, ← hm_eq]
        _ = 1 * d := by rw [hg_ab, one_mul]
    exact mul_right_cancel₀ hd0 hmul_d
  let p := Int.gcdA r₁ m
  let q := Int.gcdB r₁ m
  let g := u ^ p * z ^ q
  have hgH : g ∈ H := mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) p)
    (zpow_mem (Subgroup.subset_closure (by simp)) q)
  have hgr : g ^ r' = u := by
    have hz_qr : (z ^ q) ^ r' = u ^ (m' * q) := by
      rw [← zpow_mul, mul_comm q r', zpow_mul, hrel', ← zpow_mul]
    dsimp [g]
    rw [(huz.zpow_zpow p q).mul_zpow, hz_qr, ← zpow_mul, ← zpow_add]
    have hexp : p * r' + m' * q = 1 := by dsimp [p, q]; linarith
    rw [hexp, zpow_one]
  have hgm : g ^ m' = z := by
    have hdiff_H : g ^ m' * z⁻¹ ∈ H :=
      mul_mem (zpow_mem hgH m') (inv_mem (Subgroup.subset_closure (by simp)))
    have hpow_r : (g ^ m' * z⁻¹) ^ r' = 1 := by
      have hcomm_gz : Commute (g ^ m') z⁻¹ := by
        dsimp [g]
        exact (((huz.zpow_left p).mul_left ((Commute.refl z).zpow_left q)).zpow_left m').inv_right
      rw [hcomm_gz.mul_zpow, inv_zpow, ← zpow_mul, mul_comm m' r', zpow_mul, hgr, hrel',
        mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (htf _ hdiff_H r' hr'0 hpow_r)
  refine ⟨⟨g, hgH⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  obtain ⟨α, β, rfl⟩ := mem_closure_pair_zpow huz ht
  refine ⟨r' * α + m' * β, Subtype.ext ?_⟩
  change g ^ (r' * α + m' * β) = u ^ α * z ^ β
  rw [zpow_add, zpow_mul, zpow_mul, hgr, hgm]

/-- **Pairwise-to-Triple Cyclicity Theorem**: if `⟨x, y⟩`, `⟨x, z⟩`, and `⟨y, z⟩` are cyclic
subgroups of `G`, then `Subgroup.closure ({x, y, z} : Set G)` is cyclic. -/
theorem isCyclic_closure_triple {x y z : G}
    (hxy : IsCyclic (Subgroup.closure ({x, y} : Set G)))
    (hxz : IsCyclic (Subgroup.closure ({x, z} : Set G)))
    (hyz : IsCyclic (Subgroup.closure ({y, z} : Set G))) :
    IsCyclic (Subgroup.closure ({x, y, z} : Set G)) := by
  by_cases hx1 : x = 1
  · subst hx1
    have heq : Subgroup.closure ({(1 : G), y, z} : Set G) = Subgroup.closure ({y, z} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.closure_mono (by intro t ht; simp at ht ⊢; tauto)
    exact (MulEquiv.subgroupCongr heq).isCyclic.mpr hyz
  by_cases hy1 : y = 1
  · subst hy1
    have heq : Subgroup.closure ({x, (1 : G), z} : Set G) = Subgroup.closure ({x, z} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp)
        · exact one_mem _
        · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.closure_mono (by intro t ht; simp at ht ⊢; tauto)
    exact (MulEquiv.subgroupCongr heq).isCyclic.mpr hxz
  by_cases hz1 : z = 1
  · subst hz1
    have heq : Subgroup.closure ({x, y, (1 : G)} : Set G) = Subgroup.closure ({x, y} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
        · exact one_mem _
      · exact Subgroup.closure_mono (by intro t ht; simp at ht ⊢; tauto)
    exact (MulEquiv.subgroupCongr heq).isCyclic.mpr hxy
  obtain ⟨u, hxy_eq⟩ := closure_eq_zpowers_of_isCyclic hxy
  obtain ⟨v, hxz_eq⟩ := closure_eq_zpowers_of_isCyclic hxz
  obtain ⟨w, hyz_eq⟩ := closure_eq_zpowers_of_isCyclic hyz
  have hxz_comm : Commute x z := by
    have hxv : x ∈ Subgroup.zpowers v := hxz_eq ▸ Subgroup.subset_closure (by simp)
    have hzv : z ∈ Subgroup.zpowers v := hxz_eq ▸ Subgroup.subset_closure (by simp)
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxv
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hzv
    exact (Commute.refl v).zpow_zpow a b
  have hyz_comm : Commute y z := by
    have hyw : y ∈ Subgroup.zpowers w := hyz_eq ▸ Subgroup.subset_closure (by simp)
    have hzw : z ∈ Subgroup.zpowers w := hyz_eq ▸ Subgroup.subset_closure (by simp)
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyw
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hzw
    exact (Commute.refl w).zpow_zpow a b
  have huz : Commute u z := by
    have hu_xy : u ∈ Subgroup.closure ({x, y} : Set G) := hxy_eq ▸ Subgroup.mem_zpowers u
    exact Subgroup.closure_induction
      (fun t ht ↦ by
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · exact hxz_comm
        · rw [Set.mem_singleton_iff.mp ht']; exact hyz_comm)
      (Commute.one_left z) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
      (fun _ _ h1 ↦ h1.inv_left) hu_xy
  have heq_uz : Subgroup.closure ({x, y, z} : Set G) = Subgroup.closure ({u, z} : Set G) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht1
      · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
          (hxy_eq ▸ Subgroup.subset_closure (by simp))
      · rcases Set.mem_insert_iff.mp ht1 with rfl | ht2
        · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
            (hxy_eq ▸ Subgroup.subset_closure (by simp))
        · rw [Set.mem_singleton_iff.mp ht2]
          exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      intro t ht
      rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
      · rw [ht_eq]
        have hu_xy : u ∈ Subgroup.closure ({x, y} : Set G) := hxy_eq ▸ Subgroup.mem_zpowers u
        refine Subgroup.closure_mono (fun a ha ↦ ?_) hu_xy
        rcases Set.mem_insert_iff.mp ha with rfl | ha'
        · simp
        · rw [Set.mem_singleton_iff.mp ha']; simp
      · rw [Set.mem_singleton_iff.mp ht']
        exact Subgroup.subset_closure (by simp)
  have hcyc_uz : IsCyclic (Subgroup.closure ({u, z} : Set G)) := by
    by_cases hfin_u : IsOfFinOrder u
    · exact isCyclic_closure_pair_of_finite hx1 hy1 huz hxy_eq hxz_eq hyz_eq hfin_u
    · exact isCyclic_closure_pair_of_infinite hx1 hy1 huz hxy_eq hxz_eq hyz_eq hfin_u
  exact (MulEquiv.subgroupCongr heq_uz).isCyclic.mpr hcyc_uz

end TripleCyclicity

/-! ### 3. Maximal Cliques of `_root_.Group.enhancedPowerGraph` and Countability -/

section EnhancedPowerGraphCliques

variable {G : Type*} [Group G]

/-- Every maximal clique `M : Set G` of `_root_.Group.enhancedPowerGraph G` is the underlying
carrier of a locally cyclic subgroup `H ≤ G`. -/
theorem exists_subgroup_isLocallyCyclic_of_maximal_isClique_enhancedPowerGraph
    {M : Set G}
    (hM : Maximal (fun S : Set G ↦ (_root_.Group.enhancedPowerGraph G).IsClique S) M) :
    ∃ H : Subgroup G, (H : Set G) = M ∧ IsLocallyCyclic H := by
  have hM_cl : (_root_.Group.enhancedPowerGraph G).IsClique M := hM.prop
  have pair_cyc : ∀ x ∈ M, ∀ y ∈ M, IsCyclic (Subgroup.closure ({x, y} : Set G)) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      have heq : Subgroup.closure ({x, x} : Set G) = Subgroup.zpowers x := by
        apply le_antisymm
        · rw [Set.pair_eq_singleton, Subgroup.closure_le, Set.singleton_subset_iff]
          exact Subgroup.mem_zpowers x
        · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      exact (MulEquiv.subgroupCongr heq).isCyclic.mpr inferInstance
    · exact (_root_.Group.enhancedPowerGraph_adj_iff_isCyclic_closure.mp (hM_cl hx hy hxy)).2
  have mem_of_forall_cyc : ∀ g : G,
      (∀ z ∈ M, IsCyclic (Subgroup.closure ({g, z} : Set G))) → g ∈ M := by
    intro g hg
    have hins : (_root_.Group.enhancedPowerGraph G).IsClique (insert g M) := by
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haM <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbM
      · exact False.elim (hab rfl)
      · exact _root_.Group.enhancedPowerGraph_adj_iff_isCyclic_closure.mpr ⟨hab, hg b hbM⟩
      · rw [_root_.SimpleGraph.adj_comm]
        exact _root_.Group.enhancedPowerGraph_adj_iff_isCyclic_closure.mpr ⟨hab.symm, hg a haM⟩
      · exact hM_cl haM hbM hab
    have heq := hM.eq_of_subset hins (Set.subset_insert g M)
    rw [heq]
    exact Set.mem_insert g M
  let H : Subgroup G :=
    { carrier := M
      one_mem' := mem_of_forall_cyc 1 fun z _ ↦ by
        have heq : Subgroup.closure ({(1 : G), z} : Set G) = Subgroup.zpowers z := by
          apply le_antisymm
          · rw [Subgroup.closure_le]
            intro t ht; rcases Set.mem_insert_iff.mp ht with rfl | ht'
            · exact one_mem _
            · rw [Set.mem_singleton_iff.mp ht']; exact Subgroup.mem_zpowers z
          · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
        exact (MulEquiv.subgroupCongr heq).isCyclic.mpr inferInstance
      mul_mem' := fun {x y} hx hy ↦ mem_of_forall_cyc (x * y) fun z hz ↦ by
        have _ := isCyclic_closure_triple (pair_cyc x hx y hy)
          (pair_cyc x hx z hz) (pair_cyc y hy z hz)
        have hle : Subgroup.closure ({x * y, z} : Set G) ≤
            Subgroup.closure ({x, y, z} : Set G) := by
          rw [Subgroup.closure_le]
          intro t ht; rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
          · rw [ht_eq]
            exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
          · rw [Set.mem_singleton_iff.mp ht']; exact Subgroup.subset_closure (by simp)
        exact Subgroup.isCyclic_of_le hle
      inv_mem' := fun {x} hx ↦ mem_of_forall_cyc x⁻¹ fun z hz ↦ by
        have heq : Subgroup.closure ({x⁻¹, z} : Set G) = Subgroup.closure ({x, z} : Set G) := by
          apply le_antisymm
          · rw [Subgroup.closure_le]
            intro t ht; rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
            · rw [ht_eq]; exact inv_mem (Subgroup.subset_closure (by simp))
            · rw [Set.mem_singleton_iff.mp ht']; exact Subgroup.subset_closure (by simp)
          · rw [Subgroup.closure_le]
            intro t ht; rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
            · rw [ht_eq]
              have hx_in : x⁻¹ ∈ Subgroup.closure ({x⁻¹, z} : Set G) :=
                Subgroup.subset_closure (by simp)
              simpa using inv_mem hx_in
            · rw [Set.mem_singleton_iff.mp ht']; exact Subgroup.subset_closure (by simp)
        exact (MulEquiv.subgroupCongr heq).isCyclic.mpr (pair_cyc x hx z hz) }
  refine ⟨H, rfl, isLocallyCyclic_iff_forall_pair_isCyclic.mpr fun u v ↦ ?_⟩
  have hmap : (Subgroup.closure ({u, v} : Set H)).map H.subtype =
      Subgroup.closure ({(u : G), (v : G)} : Set G) := by
    rw [MonoidHom.map_closure]; congr 1; ext g; simp
  exact (((Subgroup.closure ({u, v} : Set H)).equivMapOfInjective
    H.subtype H.subtype_injective).trans (MulEquiv.subgroupCongr hmap)).isCyclic.mpr
    (pair_cyc u.1 u.2 v.1 v.2)

/-- Every locally cyclic group `G` is countable (`Countable G`). -/
theorem countable_of_isLocallyCyclic (hG : IsLocallyCyclic G) : Countable G := by
  classical
  by_cases htor : IsMulTorsion G
  · have hcov : (Set.univ : Set G) = ⋃ n : {n : ℕ // 0 < n}, {x : G | x ^ n.1 = 1} := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨n, hn_pos, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x)
      exact ⟨⟨n, hn_pos⟩, hxn⟩
    have hfin_lvl : ∀ n : {n : ℕ // 0 < n}, ({x : G | x ^ n.1 = 1}).Finite := by
      rintro ⟨n, hn_pos⟩
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      obtain ⟨u, hu_eq⟩ := closure_eq_zpowers_of_isCyclic (hG s)
      have hu_pow : u ^ n = 1 := by
        have hu_mem : u ∈ Subgroup.closure (s : Set G) := hu_eq ▸ Subgroup.mem_zpowers u
        refine Subgroup.closure_induction
          (fun y hy ↦ hs_sub hy) (one_pow n)
          (fun a b _ _ ha hb ↦ ?_)
          (fun a _ ha ↦ by rw [inv_pow, ha, inv_one]) hu_mem
        have hab_comm : Commute a b := @mul_comm' G _ hG.isMulCommutative a b
        rw [hab_comm.mul_pow, ha, hb, mul_one]
      have hfin_u : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hu_pow⟩
      let hou := orderOf u
      have hou_pos : 0 < hou := hfin_u.orderOf_pos
      have hou_le : hou ≤ n := Nat.le_of_dvd hn_pos (orderOf_dvd_of_pow_eq_one hu_pow)
      have hs_u : ∀ x ∈ s, ∃ i : Fin hou, u ^ i.1 = x := by
        intro x hx
        have hxu : x ∈ Subgroup.zpowers u := hu_eq ▸ Subgroup.subset_closure (Finset.mem_coe.mpr hx)
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, u ^ k = x := hfin_u.mem_powers_iff_mem_zpowers.mpr hxu
        exact ⟨⟨k % hou, Nat.mod_lt k hou_pos⟩, pow_mod_orderOf u k⟩
      choose idx hidx using hs_u
      have hinj : Function.Injective (fun x : s ↦ idx x.1 x.2) := fun x y h ↦
        Subtype.ext ((hidx x.1 x.2).symm.trans ((congrArg (fun i : Fin hou ↦ u ^ i.1) h).trans
          (hidx y.1 y.2)))
      have hle_hou : Fintype.card s ≤ Fintype.card (Fin hou) := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, Fintype.card_fin] at hle_hou
      omega
    have hcnt_univ : (Set.univ : Set G).Countable := by
      rw [hcov]
      exact Set.countable_iUnion fun n ↦ (hfin_lvl n).countable
    exact Set.countable_univ_iff.mp hcnt_univ
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, ¬ IsOfFinOrder g₀ := by
      by_contra hall; push Not at hall; exact htor hall
    have hrel : ∀ x : G, ∃ p : {a : ℤ // a ≠ 0} × ℤ, x ^ p.1.1 = g₀ ^ p.2 := by
      intro x
      obtain ⟨u, hu_eq⟩ := closure_eq_zpowers_of_isCyclic (hG {g₀, x})
      have hg₀_u : g₀ ∈ Subgroup.zpowers u := hu_eq ▸ Subgroup.subset_closure (by simp)
      have hx_u : x ∈ Subgroup.zpowers u := hu_eq ▸ Subgroup.subset_closure (by simp)
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hg₀_u
      obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hx_u
      have ha0 : a ≠ 0 := fun h0 ↦ hg₀ (by rw [← ha, h0, zpow_zero]; exact IsOfFinOrder.one)
      refine ⟨(⟨a, ha0⟩, b), ?_⟩
      rw [← hb, ← ha, ← zpow_mul, mul_comm b a, zpow_mul]
    choose φ hφ using hrel
    refine Function.Injective.countable (f := φ) fun x y hxy ↦ ?_
    let a := (φ x).1.1
    have ha0 : a ≠ 0 := (φ x).1.2
    have hxa : x ^ a = g₀ ^ (φ x).2 := hφ x
    have hya : y ^ a = g₀ ^ (φ x).2 := by
      have := hφ y
      rwa [← hxy] at this
    obtain ⟨w, hw_eq⟩ := closure_eq_zpowers_of_isCyclic (hG {g₀, x, y})
    have hg₀_w : g₀ ∈ Subgroup.zpowers w := hw_eq ▸ Subgroup.subset_closure (by simp)
    have hx_w : x ∈ Subgroup.zpowers w := hw_eq ▸ Subgroup.subset_closure (by simp)
    have hy_w : y ∈ Subgroup.zpowers w := hw_eq ▸ Subgroup.subset_closure (by simp)
    have hinf_w : ¬ IsOfFinOrder w := fun hfw ↦ hg₀ <| by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, w ^ k = g₀ := hfw.mem_powers_iff_mem_zpowers.mpr hg₀_w
      exact hfw.pow
    obtain ⟨kx, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_w
    obtain ⟨ky, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy_w
    have hw_eq1 : w ^ ((kx - ky) * a) = 1 := by
      rw [sub_mul, zpow_sub, zpow_mul, zpow_mul, hxa, hya, mul_inv_cancel]
    have hmul0 := (zpow_eq_one_iff_eq_zero_of_not_isOfFinOrder hinf_w).mp hw_eq1
    rcases mul_eq_zero.mp hmul0 with hsub0 | hfalse
    · rw [sub_eq_zero.mp hsub0]
    · exact False.elim (ha0 hfalse)

private lemma exists_maximal_isClique_enhancedPowerGraph_superset {S : Set G}
    (hS : (_root_.Group.enhancedPowerGraph G).IsClique S) :
    ∃ M : Set G, S ⊆ M ∧
      Maximal (fun T : Set G ↦ (_root_.Group.enhancedPowerGraph G).IsClique T) M := by
  have hchain : ∀ c ⊆ {T : Set G | (_root_.Group.enhancedPowerGraph G).IsClique T},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {T : Set G | (_root_.Group.enhancedPowerGraph G).IsClique T},
        ∀ T ∈ c, T ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, fun x ⟨T₁, hT₁, hx⟩ y ⟨T₂, hT₂, hy⟩ hxy ↦ ?_,
      fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
    rcases hch.total hT₁ hT₂ with h12 | h21
    · exact hc hT₂ (h12 hx) hy hxy
    · exact hc hT₁ hx (h21 hy) hxy
  exact zorn_subset_nonempty {T : Set G | (_root_.Group.enhancedPowerGraph G).IsClique T}
    hchain S hS

/-- For every locally cyclic subgroup `H : Subgroup G`, its underlying carrier `(H : Set G)` is a
clique in `_root_.Group.enhancedPowerGraph G`. -/
theorem isClique_enhancedPowerGraph_of_isLocallyCyclic (H : Subgroup G) (hH : IsLocallyCyclic H) :
    (_root_.Group.enhancedPowerGraph G).IsClique (H : Set G) := by
  intro x hx y hy hxy
  rw [_root_.Group.enhancedPowerGraph_adj_iff_isCyclic_closure]
  refine ⟨hxy, ?_⟩
  have hsub : IsCyclic (Subgroup.closure ({(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)} : Set H)) :=
    (isLocallyCyclic_iff_forall_pair_isCyclic.mp hH) ⟨x, hx⟩ ⟨y, hy⟩
  have hmap : (Subgroup.closure ({(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)} : Set H)).map H.subtype =
      Subgroup.closure ({x, y} : Set G) := by
    rw [MonoidHom.map_closure]; congr 1; ext g; simp
  exact (((Subgroup.closure ({(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)} : Set H)).equivMapOfInjective
    H.subtype H.subtype_injective).trans (MulEquiv.subgroupCongr hmap)).isCyclic.mp hsub

/-- A subset `M : Set G` is a maximal clique in `_root_.Group.enhancedPowerGraph G` if and only if
`M` is the underlying set of a maximal locally cyclic subgroup of `G`. -/
theorem maximal_isClique_enhancedPowerGraph_iff {M : Set G} :
    Maximal (fun S : Set G ↦ (_root_.Group.enhancedPowerGraph G).IsClique S) M ↔
      ∃ H : Subgroup G, (H : Set G) = M ∧
        Maximal (fun K : Subgroup G ↦ IsLocallyCyclic K) H := by
  constructor
  · intro hM
    obtain ⟨H, hHM, hH_lc⟩ :=
      exists_subgroup_isLocallyCyclic_of_maximal_isClique_enhancedPowerGraph hM
    refine ⟨H, hHM, ⟨hH_lc, fun K hK_lc hHK ↦ ?_⟩⟩
    have hsub : (K : Set G) ⊆ M :=
      hM.le_of_ge (isClique_enhancedPowerGraph_of_isLocallyCyclic K hK_lc)
        (hHM ▸ SetLike.coe_subset_coe.mpr hHK)
    exact SetLike.coe_subset_coe.mp (hHM.symm ▸ hsub)
  · rintro ⟨H, rfl, hH_max⟩
    refine ⟨isClique_enhancedPowerGraph_of_isLocallyCyclic H hH_max.prop, fun S hS hHS ↦ ?_⟩
    obtain ⟨M', hSM', hM'_max⟩ := exists_maximal_isClique_enhancedPowerGraph_superset hS
    obtain ⟨K, hKM', hK_lc⟩ :=
      exists_subgroup_isLocallyCyclic_of_maximal_isClique_enhancedPowerGraph hM'_max
    have hHK : H ≤ K := SetLike.coe_subset_coe.mp (hKM' ▸ hHS.trans hSM')
    have hKH : K ≤ H := hH_max.le_of_ge hK_lc hHK
    exact hSM'.trans (hKM'.symm ▸ SetLike.coe_subset_coe.mpr hKH)

/-- Every clique `S : Set G` in `_root_.Group.enhancedPowerGraph G` is countable. -/
theorem countable_of_isClique_enhancedPowerGraph {S : Set G}
    (hS : (_root_.Group.enhancedPowerGraph G).IsClique S) : S.Countable := by
  obtain ⟨M, hSM, hM_max⟩ := exists_maximal_isClique_enhancedPowerGraph_superset hS
  obtain ⟨H, hHM, hH_lc⟩ := exists_subgroup_isLocallyCyclic_of_maximal_isClique_enhancedPowerGraph
    hM_max
  have _ : Countable H := countable_of_isLocallyCyclic hH_lc
  have hM_cnt : M.Countable := hHM ▸ Set.countable_coe_iff.mp inferInstance
  exact hM_cnt.mono hSM

variable (G) in
/-- For every group `G`, the clique cardinal of `_root_.Group.enhancedPowerGraph G` is at most
`ℵ₀`. -/
theorem cliqueCardinal_enhancedPowerGraph_le_aleph0 :
    SimpleGraph.cliqueCardinal (_root_.Group.enhancedPowerGraph G) ≤ ℵ₀ :=
  SimpleGraph.cliqueCardinal_le_aleph0_iff.mpr
    fun _ hS ↦ countable_of_isClique_enhancedPowerGraph hS

end EnhancedPowerGraphCliques

/-! ### 4. Classification of Locally Cyclic `p`-Groups -/

section LocallyCyclicPGroup

attribute [local instance] AddCommGroup.instModuleZModPSocle

private lemma addClosure_eq_zmultiples_of_isAddCyclic {A : Type*} [AddGroup A] {S : Set A}
    (h : IsAddCyclic (AddSubgroup.closure S)) :
    ∃ g : A, AddSubgroup.closure S = AddSubgroup.zmultiples g := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := h
  refine ⟨g, le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hg)⟩
  rw [AddSubgroup.closure_le]
  intro x hx
  obtain ⟨k, hk⟩ := hgen ⟨x, AddSubgroup.subset_closure hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

private lemma isPDivisible_additive_of_unbounded {p : ℕ} (hp : p.Prime) {A : Type*}
    [AddCommGroup A] (hA_p : IsAddPGroup p A) (hA_lc : AddGroup.IsAddLocallyCyclic A)
    (hunb : ∀ k : ℕ, ∃ z : A, (p ^ k) • z ≠ 0) :
    ∀ x : A, ∃ y : A, p • y = x := by
  classical
  intro x
  obtain ⟨k, hk⟩ := hA_p x
  obtain ⟨z, hz_ne⟩ := hunb k
  obtain ⟨w, hw_eq⟩ := addClosure_eq_zmultiples_of_isAddCyclic (hA_lc {x, z})
  have hx_w : x ∈ AddSubgroup.zmultiples w := hw_eq ▸ AddSubgroup.subset_closure (by simp)
  have hz_w : z ∈ AddSubgroup.zmultiples w := hw_eq ▸ AddSubgroup.subset_closure (by simp)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, addOrderOf w = p ^ s := by
    obtain ⟨t, ht⟩ := hA_p w
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero ht)
    exact ⟨s, hs⟩
  have hks : k + 1 ≤ s := by
    by_contra hle
    push Not at hle
    have hpw : (p ^ k) • w = 0 := by
      obtain ⟨d, hd⟩ := pow_dvd_pow p (Nat.le_of_lt_succ hle)
      rw [hd, mul_comm, mul_nsmul', ← hs, addOrderOf_nsmul_eq_zero, nsmul_zero]
    obtain ⟨m, hm_z⟩ := AddSubgroup.mem_zmultiples_iff.mp hz_w
    apply hz_ne
    rw [← hm_z, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hpw, zsmul_zero]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_w
  have h0_nw : ((p : ℤ) ^ k * n) • w = 0 := by
    rw [mul_zsmul, hn, ← Nat.cast_pow, natCast_zsmul, hk]
  have hdvd_ord : (addOrderOf w : ℤ) ∣ (p : ℤ) ^ k * n :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0_nw
  rw [hs, Nat.cast_pow] at hdvd_ord
  have hpk1_dvd : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * n :=
    (pow_dvd_pow (p : ℤ) hks).trans hdvd_ord
  rw [pow_succ] at hpk1_dvd
  have hp_dvd_n : (p : ℤ) ∣ n :=
    (mul_dvd_mul_iff_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hpk1_dvd
  obtain ⟨q, rfl⟩ := hp_dvd_n
  exact ⟨q • w, by rw [← hn, mul_zsmul, natCast_zsmul]⟩

private lemma addEquiv_pruferGroup_of_unbounded {p : ℕ} (hp : p.Prime) {A : Type*}
    [AddCommGroup A] (hA_p : IsAddPGroup p A) (hA_lc : AddGroup.IsAddLocallyCyclic A)
    (hunb : ∀ k : ℕ, ∃ z : A, (p ^ k) • z ≠ 0) :
    Nonempty (Rat.PruferGroup p ≃+ A) := by
  classical
  have hdiv := isPDivisible_additive_of_unbounded hp hA_p hA_lc hunb
  obtain ⟨z₀, hz₀_ne⟩ := hunb 0
  rw [pow_zero, one_smul] at hz₀_ne
  have hex_soc : ∃ b₀ : A, b₀ ≠ 0 ∧ p • b₀ = 0 := by
    obtain ⟨r, hr⟩ := hA_p z₀
    suffices ∀ t : ℕ, (p ^ t) • z₀ = 0 → ∃ b₀ : A, b₀ ≠ 0 ∧ p • b₀ = 0 from this r hr
    intro t
    induction t with
    | zero => intro h0; simp [hz₀_ne] at h0
    | succ t ih =>
      intro hsucc
      by_cases hpt : (p ^ t) • z₀ = 0
      · exact ih hpt
      · exact ⟨(p ^ t) • z₀, hpt, by rwa [← mul_nsmul, ← pow_succ]⟩
  obtain ⟨b₀, hb₀_ne, hb₀_p⟩ := hex_soc
  obtain ⟨u, hu_tow, hu1⟩ := AddCommGroup.exists_isPDivisibleTower hdiv hb₀_p
  have : NeZero p := ⟨hp.ne_zero⟩
  let v₀ : AddCommGroup.pSocle A p := ⟨b₀, hb₀_p⟩
  have hlin : LinearIndependent (ZMod p) (fun _ : Unit ↦ v₀) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    cases i
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hf
    have hval : (f ()).val • b₀ = 0 := by
      simpa [AddCommGroup.coe_zmod_smul_pSocle, v₀] using congrArg Subtype.val hf
    have hord : addOrderOf b₀ = p :=
      (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hb₀_p)).resolve_left
        fun h1 ↦ hb₀_ne (by simpa [h1] using addOrderOf_nsmul_eq_zero b₀)
    have hdvd : p ∣ (f ()).val := by
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hval; rwa [hord] at hd
    have h0 : (f ()).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (f ()))
    exact ZMod.val_injective p (by simpa using h0)
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun _ : Unit ↦ v₀) := by
    intro v _
    obtain ⟨w, hw_eq⟩ := addClosure_eq_zmultiples_of_isAddCyclic (hA_lc {b₀, v.1})
    rw [Finset.coe_insert, Finset.coe_singleton] at hw_eq
    have hb₀_w : b₀ ∈ AddSubgroup.zmultiples w := hw_eq ▸ AddSubgroup.subset_closure (by simp)
    have hv_w : v.1 ∈ AddSubgroup.zmultiples w := hw_eq ▸ AddSubgroup.subset_closure (by simp)
    have hw_p : p • w = 0 := by
      have hw_mem : w ∈ AddSubgroup.closure ({b₀, v.1} : Set A) :=
        hw_eq ▸ AddSubgroup.mem_zmultiples w
      exact AddSubgroup.closure_induction
        (fun t ht ↦ by
          rcases Set.mem_insert_iff.mp ht with ht_eq | ht'
          · rw [ht_eq]; exact hb₀_p
          · rw [Set.mem_singleton_iff.mp ht']; exact v.2)
        (nsmul_zero p) (fun _ _ _ _ h1 h2 ↦ by rw [nsmul_add, h1, h2, add_zero])
        (fun _ _ h1 ↦ by rw [smul_neg, h1, neg_zero]) hw_mem
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hb₀_w
    have hm_cop : ¬ (p : ℤ) ∣ m := by
      intro ⟨q, hq⟩
      apply hb₀_ne
      rw [← hm, hq, mul_comm (p : ℤ) q, mul_zsmul, natCast_zsmul, hw_p, zsmul_zero]
    have hbez_mp : m * Int.gcdA m p + (p : ℤ) * Int.gcdB m p = 1 := by
      have hg1 : Int.gcd m p = 1 := by
        rw [Int.gcd, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd; exact hm_cop (Int.natCast_dvd.mpr hdvd)
      simpa [hg1] using (Int.gcd_eq_gcd_ab m p).symm
    have hw_b₀ : w = Int.gcdA m p • b₀ := by
      calc w = (1 : ℤ) • w := (one_zsmul w).symm
        _ = (m * Int.gcdA m p + (p : ℤ) * Int.gcdB m p) • w := by rw [← hbez_mp]
        _ = Int.gcdA m p • (m • w) + Int.gcdB m p • ((p : ℤ) • w) := by
          rw [add_zsmul, mul_comm m, ← mul_zsmul, mul_comm (p : ℤ), ← mul_zsmul]
        _ = Int.gcdA m p • b₀ := by rw [hm, natCast_zsmul, hw_p, smul_zero, add_zero]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hv_w
    let c : ZMod p := ((k * Int.gcdA m p : ℤ) : ZMod p)
    have hvc : v = c • v₀ := by
      apply Subtype.ext
      have hc_val : ((c.val : ℤ) : ZMod p) = ((k * Int.gcdA m p : ℤ) : ZMod p) := by simp [c]
      rw [ZMod.intCast_eq_intCast_iff] at hc_val
      obtain ⟨q, hq⟩ := hc_val.dvd
      have hk_eq : k * Int.gcdA m p = (c.val : ℤ) + (p : ℤ) * q := by linarith
      rw [AddCommGroup.coe_zmod_smul_pSocle]
      change v.1 = c.val • b₀
      rw [← hk, hw_b₀, ← mul_zsmul, hk_eq, add_zsmul, natCast_zsmul, mul_comm (p : ℤ) q,
        mul_zsmul, natCast_zsmul, hb₀_p, zsmul_zero, add_zero]
    rw [hvc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(), rfl⟩)
  let bas : Module.Basis Unit (ZMod p) (AddCommGroup.pSocle A p) := Module.Basis.mk hlin hspan
  have hbij := AddCommGroup.bijective_toAddMonoid_pruferTowerHom hp hA_p bas
    (u := fun _ ↦ u) (fun _ ↦ hu_tow) (fun _ ↦ by rw [Module.Basis.mk_apply]; exact hu1)
  let e_unit : Rat.PruferGroup p ≃+ (⨁ _ : Unit, Rat.PruferGroup p) :=
    { toFun := fun x ↦ DirectSum.of (fun _ : Unit ↦ Rat.PruferGroup p) () x
      invFun := fun f ↦ f ()
      left_inv := fun x ↦ by simp
      right_inv := fun f ↦ by ext i; cases i; simp
      map_add' := fun x y ↦ map_add (DirectSum.of (fun _ : Unit ↦ Rat.PruferGroup p) ()) x y }
  exact ⟨e_unit.trans (AddEquiv.ofBijective _ hbij)⟩

/-- Every locally cyclic `p`-group `P` (`p` prime) is either finite cyclic or isomorphic to the
Prüfer quasicyclic `p`-group `Multiplicative (Rat.PruferGroup p)`. -/
theorem finite_isCyclic_or_mulEquiv_pruferGroup_of_isLocallyCyclic {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] (hP : IsPGroup p P) (hLC : IsLocallyCyclic P) :
    (Finite P ∧ IsCyclic P) ∨ Nonempty (P ≃* Multiplicative (Rat.PruferGroup p)) := by
  classical
  let _ : CommGroup P := hLC.commGroup
  by_cases hbdd : ∃ m : ℕ, ∀ x : P, x ^ (p ^ m) = 1
  · obtain ⟨m, hm⟩ := hbdd
    let E : Set ℕ := {k : ℕ | ∃ x : P, orderOf x = p ^ k}
    have hE_ne : E.Nonempty := ⟨0, 1, orderOf_one.trans (pow_zero p).symm⟩
    have hE_bdd : BddAbove E := ⟨m, fun k ⟨x, hx⟩ ↦ by
      have hdvd : orderOf x ∣ p ^ m := orderOf_dvd_of_pow_eq_one (hm x)
      rw [hx] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd⟩
    obtain ⟨g, hg_ord⟩ := Nat.sSup_mem hE_ne hE_bdd
    let k := sSup E
    have hbound_k : ∀ x : P, x ^ (p ^ k) = 1 := fun x ↦ by
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨j, hj⟩ := hP.exists_orderOf_eq_pow x
      have hj_le : j ≤ k := le_csSup hE_bdd ⟨x, hj⟩
      obtain ⟨d, hd⟩ := pow_dvd_pow p hj_le
      rw [hd, pow_mul, ← hj, pow_orderOf_eq_one, one_pow]
    have htop : Subgroup.zpowers g = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      obtain ⟨w, hw_eq⟩ := closure_eq_zpowers_of_isCyclic (hLC {g, x})
      have hg_w : g ∈ Subgroup.zpowers w := hw_eq ▸ Subgroup.subset_closure (by simp)
      have hx_w : x ∈ Subgroup.zpowers w := hw_eq ▸ Subgroup.subset_closure (by simp)
      have hfin_w : IsOfFinOrder w :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hbound_k w⟩
      have hmem_g : w ∈ Subgroup.zpowers g :=
        mem_zpowers_of_pow_orderOf_eq_one hfin_w hg_w (Subgroup.mem_zpowers w)
          (hg_ord.symm ▸ hbound_k w)
      exact Subgroup.zpowers_le.mpr hmem_g hx_w
    have hfin_g : IsOfFinOrder g :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hbound_k g⟩
    have hsurj : Function.Surjective (fun i : Fin (orderOf g) ↦ g ^ i.1) := by
      intro x
      have hx_g : x ∈ Subgroup.zpowers g := htop.symm ▸ Subgroup.mem_top x
      obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, g ^ m₀ = x := hfin_g.mem_powers_iff_mem_zpowers.mpr hx_g
      exact ⟨⟨m₀ % orderOf g, Nat.mod_lt m₀ hfin_g.orderOf_pos⟩, pow_mod_orderOf g m₀⟩
    exact Or.inl ⟨Finite.of_surjective _ hsurj, ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp
      (htop.symm ▸ Subgroup.mem_top x)⟩⟩
  · push Not at hbdd
    let A := Additive P
    have hA_p : IsAddPGroup p A := fun x ↦ by
      obtain ⟨k, hk⟩ := hP (Additive.toMul x)
      exact ⟨k, by change Additive.ofMul ((Additive.toMul x) ^ (p ^ k)) = 0; rw [hk]; rfl⟩
    have hA_lc : AddGroup.IsAddLocallyCyclic A := by
      let he : P ≃* Multiplicative A :=
        { toFun := fun x ↦ Multiplicative.ofAdd (Additive.ofMul x)
          invFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact isLocallyCyclic_multiplicative_iff.mp
        ((PaperLib.MulEquiv.isLocallyCyclic_iff he).mp hLC)
    have hunb : ∀ k : ℕ, ∃ z : A, (p ^ k) • z ≠ 0 := fun k ↦ by
      obtain ⟨z_mul, hz_mul⟩ := hbdd k
      exact ⟨Additive.ofMul z_mul, fun h0 ↦ hz_mul (congrArg Additive.toMul h0)⟩
    obtain ⟨e_add⟩ := addEquiv_pruferGroup_of_unbounded hp hA_p hA_lc hunb
    let e_mul : Multiplicative (Rat.PruferGroup p) ≃* P :=
      { toFun := fun x ↦ Additive.toMul (e_add (Multiplicative.toAdd x))
        invFun := fun y ↦ Multiplicative.ofAdd (e_add.symm (Additive.ofMul y))
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        map_mul' := fun x y ↦ by change Additive.toMul (e_add (_ + _)) = _; rw [map_add]; rfl }
    exact Or.inr ⟨e_mul.symm⟩

/-- Multiplicative Prüfer quasicyclic `p`-groups `Multiplicative (Rat.PruferGroup p)` are locally
cyclic (`PaperLib.Group.IsLocallyCyclic`). -/
theorem isLocallyCyclic_multiplicative_pruferGroup {p : ℕ} (hp : p.Prime) :
    IsLocallyCyclic (Multiplicative (Rat.PruferGroup p)) := by
  rw [isLocallyCyclic_multiplicative_iff]
  intro s
  choose k hk using fun x : Rat.PruferGroup p ↦
    Rat.PruferGroup.exists_pow_smul_eq_zero hp x
  let K := s.sup k
  have hsub : AddSubgroup.closure (s : Set (Rat.PruferGroup p)) ≤
      AddSubgroup.zmultiples (Rat.pruferStdTower hp K) := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have hxK : (p ^ K) • x = 0 := by
      have hle : k x ≤ K := Finset.le_sup (Finset.mem_coe.mp hx)
      obtain ⟨d, hd⟩ := pow_dvd_pow p hle
      rw [hd, mul_comm, mul_nsmul', hk x, smul_zero]
    obtain ⟨⟨q, hq⟩, rfl⟩ := Rat.pruferQuotientMk_surjective p x
    rw [← map_nsmul, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff] at hxK
    obtain ⟨n, hn⟩ := hxK
    rw [zsmul_one, AddSubmonoidClass.coe_nsmul, Subtype.coe_mk, nsmul_eq_mul] at hn
    have hpK0 : ((p : ℚ) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hqn : q = (n : ℚ) * ((p : ℚ) ^ K)⁻¹ := by
      rw [Nat.cast_pow] at hn
      exact (eq_mul_inv_iff_mul_eq₀ hpK0).mpr (by linarith [hn])
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    refine ⟨n, ?_⟩
    rw [Rat.pruferStdTower_def, ← map_zsmul]
    congr 1; ext
    simp [hqn, zsmul_eq_mul]
  exact AddSubgroup.isAddCyclic_of_le hsub

end LocallyCyclicPGroup

end Group

end PaperLib
