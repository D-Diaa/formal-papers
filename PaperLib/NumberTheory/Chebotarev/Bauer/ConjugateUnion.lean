module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index

import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.Algebra.Group.Subgroup.Conjugates

/-!
# Subgroup Conjugate Unions and Jordan's Counting Inequality

This module develops the pure group-theoretic calculus of conjugate unions
$U_G(H) = \bigcup_{g \in G} g H g^{-1}$ for subgroups $H \le G$: basic functoriality and
conjugacy-class characterizations, normality criteria with positive and negative proper witnesses
in $\mathrm{Perm}(\mathrm{Fin}\;3)$, Jordan's normalizer and index counting inequalities (with
sharpness equality for subgroups of prime order), and finite-group generation from conjugacy-class
representatives.

## Main declarations

- `Subgroup.conjUnion`, `Subgroup.conjUnion_def`, `Subgroup.mem_conjUnion_iff`,
  `Subgroup.one_mem_conjUnion`, `Subgroup.coe_subset_conjUnion`, `Subgroup.conjUnion_bot`,
  `Subgroup.conjUnion_top`, `Subgroup.conjUnion_mono`, `Subgroup.conjUnion_map_conj`,
  `Subgroup.conjUnion_conj_smul`, `Subgroup.mem_conjUnion_iff_exists_mem_carrier`,
  `Subgroup.carrier_subset_conjUnion_iff`,
  `Subgroup.mem_conjUnion_iff_exists_relIndex_zpowers_eq_one`,
  `Subgroup.conjUnion_eq_coe_iff_normal`, `Subgroup.ncard_conjUnion_eq_natCard_iff_normal`,
  `Subgroup.exists_proper_conjUnion_eq_coe_and_ne_coe_perm_fin_three`: conjugate unions $U_G(H)$,
  normality criteria, and proper positive/negative witnesses in $\mathrm{Perm}(\mathrm{Fin}\;3)$.
- `Subgroup.natCard_le_ncard_conjUnion`, `Subgroup.ncard_conjUnion_eq_sum_card_carrier`,
  `Subgroup.ncard_conjUnion_le_one_add_index_normalizer_mul`,
  `Subgroup.ncard_conjUnion_eq_one_add_index_normalizer_mul_of_prime`,
  `Subgroup.ncard_conjUnion_add_index_le`, `Subgroup.ncard_conjUnion_le_card_sub_index_add_one`,
  `Subgroup.conjUnion_eq_univ_iff`, `Subgroup.ncard_conjUnion_eq_card_group_iff`,
  `Subgroup.compl_conjUnion_nonempty_of_ne_top`, `Subgroup.index_sub_one_le_ncard_compl_conjUnion`,
  `Subgroup.closure_eq_top_of_forall_conjClasses_nonempty`,
  `Subgroup.closure_eq_top_of_forall_exists_isConj`: Jordan's counting inequalities, prime-order
  equality, and subgroup generation from conjugacy-class representatives.
-/

public section

open scoped Pointwise

private lemma ncard_biUnion_finset_eq_sum {α ι : Type*} [Finite α] {s : Finset ι}
    {f : ι → Set α} (hd : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha] at hd
    have hd' : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd.2 i hi
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hd' (Set.toFinite _) (Set.toFinite _), ih hd.1]

private lemma ncard_biUnion_finset_le_sum {α ι : Type*} {s : Finset ι} (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### Group-theoretic conjugate unions and Jordan's counting inequality -/

namespace Subgroup

section Group

variable {G : Type*} [Group G]

/-- The **conjugate union** $U_G(H) = \bigcup_{g \in G} g H g^{-1}$ of a subgroup $H \le G$,
realized as `{x : G | ∃ g : G, g * x * g⁻¹ ∈ H}`. -/
def conjUnion (H : Subgroup G) : Set G :=
  {x : G | ∃ g : G, g * x * g⁻¹ ∈ H}

/-- Explicit set-comprehension characterization of `Subgroup.conjUnion`. -/
theorem conjUnion_def (H : Subgroup G) :
    H.conjUnion = {x : G | ∃ g : G, g * x * g⁻¹ ∈ H} := by
  rw [conjUnion]

/-- Membership characterization of the conjugate union `H.conjUnion`. -/
@[simp, grind =]
theorem mem_conjUnion_iff {H : Subgroup G} {x : G} :
    x ∈ H.conjUnion ↔ ∃ g : G, g * x * g⁻¹ ∈ H :=
  Iff.rfl

/-- The identity element belongs to the conjugate union of every subgroup. -/
theorem one_mem_conjUnion (H : Subgroup G) : (1 : G) ∈ H.conjUnion :=
  ⟨1, by simp⟩

/-- Every subgroup is contained in its conjugate union. -/
theorem coe_subset_conjUnion (H : Subgroup G) : (H : Set G) ⊆ H.conjUnion :=
  fun x hx ↦ ⟨1, by simpa using hx⟩

/-- The conjugate union of the trivial subgroup is `{1}`. -/
@[simp]
theorem conjUnion_bot : (⊥ : Subgroup G).conjUnion = {1} := by
  ext x
  simp only [mem_conjUnion_iff, mem_bot, Set.mem_singleton_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hx ↦ ⟨1, by simp [hx]⟩⟩
  calc
    x = g⁻¹ * (g * x * g⁻¹) * g := by group
    _ = g⁻¹ * 1 * g := by rw [hg]
    _ = 1 := by group

/-- The conjugate union of `⊤` is `Set.univ`. -/
@[simp]
theorem conjUnion_top : (⊤ : Subgroup G).conjUnion = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨1, mem_top _⟩

/-- `Subgroup.conjUnion` is monotone with respect to subgroup inclusion. -/
theorem conjUnion_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    H₁.conjUnion ⊆ H₂.conjUnion :=
  fun _ ⟨g, hg⟩ ↦ ⟨g, h hg⟩

/-- Conjugating a subgroup by any group element leaves its conjugate union unchanged. -/
@[simp]
theorem conjUnion_map_conj (H : Subgroup G) (g₀ : G) :
    (H.map (MulAut.conj g₀ : G →* G)).conjUnion = H.conjUnion := by
  ext x
  simp only [mem_conjUnion_iff, mem_map]
  constructor
  · rintro ⟨g, y, hy, hyx⟩
    change MulAut.conj g₀ y = g * x * g⁻¹ at hyx
    rw [MulAut.conj_apply] at hyx
    refine ⟨g₀⁻¹ * g, ?_⟩
    have hy_eq : g₀⁻¹ * g * x * (g₀⁻¹ * g)⁻¹ = y := by
      calc
        g₀⁻¹ * g * x * (g₀⁻¹ * g)⁻¹ = g₀⁻¹ * (g * x * g⁻¹) * g₀ := by group
        _ = g₀⁻¹ * (g₀ * y * g₀⁻¹) * g₀ := by rw [← hyx]
        _ = y := by group
    rwa [hy_eq]
  · rintro ⟨g, hg⟩
    refine ⟨g₀ * g, g * x * g⁻¹, hg, ?_⟩
    change MulAut.conj g₀ (g * x * g⁻¹) = g₀ * g * x * (g₀ * g)⁻¹
    rw [MulAut.conj_apply]
    group

/-- Acting on a subgroup via `ConjAct G` preserves its conjugate union. -/
@[simp]
theorem conjUnion_conj_smul (H : Subgroup G) (g₀ : ConjAct G) :
    (g₀ • H).conjUnion = H.conjUnion :=
  conjUnion_map_conj H (ConjAct.ofConjAct g₀)

/-- An element `x : G` belongs to `H.conjUnion` if and only if its conjugacy class meets `H`. -/
theorem mem_conjUnion_iff_exists_mem_carrier {H : Subgroup G} {x : G} :
    x ∈ H.conjUnion ↔ ∃ h ∈ (ConjClasses.mk x).carrier, h ∈ H := by
  simp only [mem_conjUnion_iff, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g * x * g⁻¹, ⟨g⁻¹, by group⟩, hg⟩
  · rintro ⟨h, ⟨g, rfl⟩, hh⟩
    refine ⟨g⁻¹, ?_⟩
    have heq : g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h := by group
    rwa [heq]

/-- The carrier of a conjugacy class `C` lies inside `H.conjUnion` if and only if `C` meets `H`. -/
theorem carrier_subset_conjUnion_iff {H : Subgroup G} {C : ConjClasses G} :
    C.carrier ⊆ H.conjUnion ↔ ∃ h ∈ C.carrier, h ∈ H := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  refine ⟨fun hsub ↦ mem_conjUnion_iff_exists_mem_carrier.mp (hsub ConjClasses.mem_carrier_mk),
    fun ⟨h, hhC, hhH⟩ y hyC ↦ mem_conjUnion_iff_exists_mem_carrier.mpr ?_⟩
  exact ⟨h, ConjClasses.mem_carrier_iff_mk_eq.mp hyC ▸ hhC, hhH⟩

/-- An element `x : G` belongs to `H.conjUnion` if and only if some representative `σ` of `[x]`
satisfies `[⟨σ⟩ : ⟨σ⟩ ∩ H] = 1`. -/
theorem mem_conjUnion_iff_exists_relIndex_zpowers_eq_one {H : Subgroup G} {x : G} :
    x ∈ H.conjUnion ↔ ∃ σ ∈ (ConjClasses.mk x).carrier, H.relIndex (Subgroup.zpowers σ) = 1 := by
  rw [mem_conjUnion_iff_exists_mem_carrier]
  simp only [relIndex_eq_one, zpowers_le]

/-- The conjugate union `H.conjUnion` coincides with `H` as a set if and only if `H` is normal. -/
theorem conjUnion_eq_coe_iff_normal (H : Subgroup G) :
    H.conjUnion = (H : Set G) ↔ H.Normal := by
  constructor
  · intro heq
    refine ⟨fun h hh g ↦ ?_⟩
    have hx : g * h * g⁻¹ ∈ H.conjUnion := ⟨g⁻¹, by
      have heq' : g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h := by group
      rwa [heq']⟩
    rwa [heq] at hx
  · intro hN
    refine Set.Subset.antisymm ?_ H.coe_subset_conjUnion
    rintro x ⟨g, hg⟩
    have hmem := hN.conj_mem _ hg g⁻¹
    have heq' : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
    rwa [heq'] at hmem

end Group

/-- Non-vacuity and non-tautology witnesses on `Equiv.Perm (Fin 3)`: `alternatingGroup (Fin 3)` is
a proper nontrivial subgroup satisfying `conjUnion = coe`, whereas a transposition subgroup has
`conjUnion ≠ coe`. -/
theorem exists_proper_conjUnion_eq_coe_and_ne_coe_perm_fin_three :
    (∃ H : Subgroup (Equiv.Perm (Fin 3)),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.conjUnion = (H : Set (Equiv.Perm (Fin 3)))) ∧
    ∃ H : Subgroup (Equiv.Perm (Fin 3)), H.conjUnion ≠ (H : Set (Equiv.Perm (Fin 3))) := by
  refine ⟨⟨alternatingGroup (Fin 3), ?_, ?_, (conjUnion_eq_coe_iff_normal _).mpr inferInstance⟩,
    ⟨Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1), ?_⟩⟩
  · intro hbot
    have hmem : finRotate 3 ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    rw [hbot, mem_bot] at hmem
    exact absurd (congrArg (· 0) hmem) (by decide)
  · intro htop
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := htop ▸ mem_top _
    rw [Equiv.Perm.mem_alternatingGroup] at hmem
    exact absurd hmem (by decide)
  · rw [Ne, conjUnion_eq_coe_iff_normal]
    intro hN
    have hconj := hN.conj_mem _ (mem_zpowers (Equiv.swap (0 : Fin 3) 1))
      (Equiv.swap (1 : Fin 3) 2)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hconj
    have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      orderOf_eq_prime (Equiv.swap_mul_self (0 : Fin 3) 1) (by decide)
    rw [← zpow_mod_orderOf, hord] at hk
    obtain r | r : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1 := Int.emod_two_eq_zero_or_one k
    · rw [r, zpow_zero] at hk; exact absurd (congrArg (· 0) hk) (by decide)
    · rw [r, zpow_one] at hk; exact absurd (congrArg (· 0) hk) (by decide)

section FiniteGroup

variable {G : Type*} [Group G] [Finite G]

/-- In a finite group `G`, `H.conjUnion.ncard = Nat.card H` if and only if `H` is normal in `G`. -/
theorem ncard_conjUnion_eq_natCard_iff_normal (H : Subgroup G) :
    H.conjUnion.ncard = Nat.card H ↔ H.Normal := by
  rw [← conjUnion_eq_coe_iff_normal]
  have hcardH : (H : Set G).ncard = Nat.card H := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  rw [← hcardH]
  exact ⟨fun hcard ↦ (Set.eq_of_subset_of_ncard_le H.coe_subset_conjUnion hcard.le).symm,
    fun heq ↦ congrArg Set.ncard heq⟩

/-- Lower cardinality bound `|H| ≤ |U_G(H)|` for any subgroup `H` of a finite group `G`. -/
theorem natCard_le_ncard_conjUnion (H : Subgroup G) :
    Nat.card H ≤ H.conjUnion.ncard := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard H.coe_subset_conjUnion

/-- Partitioning `H.conjUnion` into conjugacy classes expresses its cardinality as the sum of class
sizes over all `C : ConjClasses G` meeting `H`. -/
theorem ncard_conjUnion_eq_sum_card_carrier [Fintype (ConjClasses G)] (H : Subgroup G)
    [DecidablePred fun C : ConjClasses G ↦ ∃ h ∈ C.carrier, h ∈ H] :
    H.conjUnion.ncard = ∑ C ∈ Finset.univ.filter
      (fun C : ConjClasses G ↦ ∃ h ∈ C.carrier, h ∈ H), Nat.card C.carrier := by
  have hpart : H.conjUnion = ⋃ C ∈ Finset.univ.filter
      (fun C : ConjClasses G ↦ ∃ h ∈ C.carrier, h ∈ H), C.carrier := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨ConjClasses.mk x, mem_conjUnion_iff_exists_mem_carrier.mp hx,
        ConjClasses.mem_carrier_mk⟩,
      fun ⟨C, hC, hxC⟩ ↦ (carrier_subset_conjUnion_iff.mpr hC) hxC⟩
  have hdisj : ((Finset.univ.filter
      (fun C : ConjClasses G ↦ ∃ h ∈ C.carrier, h ∈ H) : Finset (ConjClasses G)) :
      Set (ConjClasses G)).PairwiseDisjoint ConjClasses.carrier := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne ((ConjClasses.mem_carrier_iff_mk_eq.mp hx₁).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx₂))
  rw [hpart, ncard_biUnion_finset_eq_sum hdisj]
  exact Finset.sum_congr rfl fun C _ ↦ (Nat.card_coe_set_eq C.carrier).symm

private theorem conjUnion_eq_singleton_union_biUnion (H : Subgroup G) :
    H.conjUnion = {1} ∪ ⋃ J ∈ (MulAction.orbit (ConjAct G) H).toFinite.toFinset,
      ((J : Set G) \ {1}) := by
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.Finite.mem_toFinset,
    TauCeti.mem_orbit_conjAct_iff, Set.mem_sdiff, SetLike.mem_coe, mem_conjUnion_iff]
  constructor
  · intro ⟨g, hg⟩
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · refine Or.inr ⟨H.map (MulAut.conj g⁻¹), ⟨g⁻¹, rfl⟩, mem_map.mpr ⟨g * x * g⁻¹, hg, ?_⟩, hx1⟩
      change MulAut.conj g⁻¹ (g * x * g⁻¹) = x
      rw [MulAut.conj_apply]; group
  · rintro (rfl | ⟨J, ⟨g, rfl⟩, hxJ, -⟩)
    · exact ⟨1, by simp⟩
    · obtain ⟨y, hyH, rfl⟩ := mem_map.mp hxJ
      refine ⟨g⁻¹, ?_⟩
      change g⁻¹ * MulAut.conj g y * g⁻¹⁻¹ ∈ H
      rw [MulAut.conj_apply]
      have heq_y : g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y := by group
      rwa [heq_y]

private theorem sum_orbit_ncard_sdiff_one (H : Subgroup G) :
    ∑ J ∈ (MulAction.orbit (ConjAct G) H).toFinite.toFinset, ((J : Set G) \ {1}).ncard =
      (normalizer (H : Set G)).index * (Nat.card H - 1) := by
  let orb := (MulAction.orbit (ConjAct G) H).toFinite.toFinset
  have hcardJ : ∀ J ∈ orb, ((J : Set G) \ {1}).ncard = Nat.card H - 1 := fun J hJ ↦ by
    obtain ⟨g, rfl⟩ := TauCeti.mem_orbit_conjAct_iff.mp ((Set.Finite.mem_toFinset _).mp hJ)
    rw [Set.ncard_sdiff_singleton_of_mem (one_mem _), ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
      Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv]
  rw [Finset.sum_congr rfl hcardJ, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (MulAction.orbit (ConjAct G) H).toFinite,
    ← index_normalizer_eq_ncard_orbit]

/-- **Jordan's normalizer bound on conjugate unions**: for any subgroup `H` of a finite group `G`,
`|U_G(H)| ≤ 1 + [G : N_G(H)] (|H| - 1)`. -/
theorem ncard_conjUnion_le_one_add_index_normalizer_mul (H : Subgroup G) :
    H.conjUnion.ncard ≤ 1 + (normalizer (H : Set G)).index * (Nat.card H - 1) := by
  calc
    H.conjUnion.ncard =
        ({1} ∪ ⋃ J ∈ (MulAction.orbit (ConjAct G) H).toFinite.toFinset,
          ((J : Set G) \ {1})).ncard := congrArg Set.ncard (conjUnion_eq_singleton_union_biUnion H)
    _ ≤ ({(1 : G)} : Set G).ncard +
          (⋃ J ∈ (MulAction.orbit (ConjAct G) H).toFinite.toFinset,
            ((J : Set G) \ {1})).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + ∑ J ∈ (MulAction.orbit (ConjAct G) H).toFinite.toFinset,
          ((J : Set G) \ {1}).ncard := by
      rw [Set.ncard_singleton]; exact Nat.add_le_add_left (ncard_biUnion_finset_le_sum _) 1
    _ = 1 + (normalizer (H : Set G)).index * (Nat.card H - 1) := by rw [sum_orbit_ncard_sdiff_one]

/-- For a subgroup `H` of prime order in a finite group `G`, distinct conjugates of `H` intersect
trivially, so Jordan's normalizer bound holds with equality:
`|U_G(H)| = 1 + [G : N_G(H)] (|H| - 1)`. -/
theorem ncard_conjUnion_eq_one_add_index_normalizer_mul_of_prime {H : Subgroup G}
    (hp : (Nat.card H).Prime) :
    H.conjUnion.ncard = 1 + (normalizer (H : Set G)).index * (Nat.card H - 1) := by
  let orb := (MulAction.orbit (ConjAct G) H).toFinite.toFinset
  have hcardJ : ∀ J ∈ orb, Nat.card J = Nat.card H := fun J hJ ↦ by
    obtain ⟨g, rfl⟩ := TauCeti.mem_orbit_conjAct_iff.mp ((Set.Finite.mem_toFinset _).mp hJ)
    exact (Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).symm
  have hdisj : (orb : Set (Subgroup G)).PairwiseDisjoint (fun J ↦ ((J : Set G) \ {1})) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hx₁, hx1⟩ ⟨hx₂, -⟩
    apply hne
    have hord_gt : 1 < Nat.card (zpowers x) := by
      rw [Nat.card_zpowers]
      by_contra hle1
      have h0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
      exact hx1 (orderOf_eq_one_iff.mp (by omega))
    have hdvd₁ : Nat.card (zpowers x) ∣ Nat.card H :=
      hcardJ J₁ hJ₁ ▸ card_dvd_of_le (zpowers_le.mpr hx₁)
    have hzx : Nat.card (zpowers x) = Nat.card H :=
      (hp.eq_one_or_self_of_dvd _ hdvd₁).resolve_left (by omega)
    exact (eq_of_le_of_card_ge (zpowers_le.mpr hx₁) (by rw [hcardJ J₁ hJ₁, hzx])).symm.trans
      (eq_of_le_of_card_ge (zpowers_le.mpr hx₂) (by rw [hcardJ J₂ hJ₂, hzx]))
  have hd1 : Disjoint ({(1 : G)} : Set G) (⋃ J ∈ orb, ((J : Set G) \ {1})) := by
    rw [Set.disjoint_singleton_left, Set.mem_iUnion₂]
    rintro ⟨_, -, -, hne1⟩; exact hne1 rfl
  rw [conjUnion_eq_singleton_union_biUnion H,
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
    ncard_biUnion_finset_eq_sum hdisj, sum_orbit_ncard_sdiff_one]

/-- Division-free index inequality `|U_G(H)| + [G : H] ≤ |G| + 1` for a finite group `G`. -/
theorem ncard_conjUnion_add_index_le (H : Subgroup G) :
    H.conjUnion.ncard + H.index ≤ Nat.card G + 1 := by
  have hidx : 0 < H.index := H.index_pos
  have hmul_idx := H.ncard_orbit_mul_relIndex_normalizer
  have hpos : 0 < H.relIndex (normalizer (H : Set G)) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul_idx; omega
  have hnorm : (normalizer (H : Set G)).index ≤ H.index := by
    rw [← hmul_idx, ← H.index_normalizer_eq_ncard_orbit]
    exact Nat.le_mul_of_pos_right _ hpos
  have hmul : H.index * Nat.card H = Nat.card G := by rw [mul_comm, H.card_mul_index]
  have h1 := H.ncard_conjUnion_le_one_add_index_normalizer_mul
  have h2 : (normalizer (H : Set G)).index * (Nat.card H - 1) ≤ H.index * (Nat.card H - 1) :=
    Nat.mul_le_mul_right _ hnorm
  have h3 : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
    have hsub : Nat.card H - 1 + 1 = Nat.card H := Nat.sub_add_cancel Nat.card_pos
    calc
      H.index * (Nat.card H - 1) + H.index = H.index * (Nat.card H - 1 + 1) := by ring
      _ = H.index * Nat.card H := by rw [hsub]
      _ = Nat.card G := hmul
  omega

/-- **Jordan's index bound**: `|U_G(H)| ≤ |G| - [G : H] + 1` for any subgroup `H` of a finite group
`G`. -/
theorem ncard_conjUnion_le_card_sub_index_add_one (H : Subgroup G) :
    H.conjUnion.ncard ≤ Nat.card G - H.index + 1 := by
  have h := H.ncard_conjUnion_add_index_le
  have hle : H.index ≤ Nat.card G := H.card_mul_index ▸ Nat.le_mul_of_pos_left _ Nat.card_pos
  omega

/-- In a finite group `G`, `|U_G(H)| = |G|` if and only if `H = ⊤`. -/
theorem ncard_conjUnion_eq_card_group_iff (H : Subgroup G) :
    H.conjUnion.ncard = Nat.card G ↔ H = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ (conjUnion_top (G := G)).symm ▸ Set.ncard_univ G⟩
  have h := H.ncard_conjUnion_add_index_le
  have hpos : 0 < H.index := H.index_pos
  exact index_eq_one.mp (by omega)

/-- **Jordan's theorem**: in a finite group `G`, `H.conjUnion = Set.univ` iff `H = ⊤`. -/
theorem conjUnion_eq_univ_iff (H : Subgroup G) :
    H.conjUnion = Set.univ ↔ H = ⊤ := by
  rw [← ncard_conjUnion_eq_card_group_iff, ← Set.ncard_univ]
  exact ⟨fun h ↦ congrArg Set.ncard h,
    fun h ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge⟩

/-- For any proper subgroup `H ≠ ⊤` of a finite group `G`, `(H.conjUnion)ᶜ` is nonempty. -/
theorem compl_conjUnion_nonempty_of_ne_top {H : Subgroup G} (hH : H ≠ ⊤) :
    (H.conjUnion)ᶜ.Nonempty :=
  Set.nonempty_compl.mpr (mt H.conjUnion_eq_univ_iff.mp hH)

/-- The complement of `H.conjUnion` in a finite group `G` has size at least `[G : H] - 1`. -/
theorem index_sub_one_le_ncard_compl_conjUnion (H : Subgroup G) :
    H.index - 1 ≤ (H.conjUnion)ᶜ.ncard := by
  have htot := Set.ncard_add_ncard_compl H.conjUnion
  have h := H.ncard_conjUnion_add_index_le
  omega

/-- **Conjugacy-class generation of a finite group**: if `X ⊆ G` meets every `C : ConjClasses G`,
then `Subgroup.closure X = ⊤`. -/
theorem closure_eq_top_of_forall_conjClasses_nonempty {X : Set G}
    (hX : ∀ C : ConjClasses G, ∃ x ∈ X, x ∈ C.carrier) :
    closure X = ⊤ := by
  rw [← conjUnion_eq_univ_iff]
  refine Set.eq_univ_of_forall fun g ↦ mem_conjUnion_iff_exists_mem_carrier.mpr ?_
  obtain ⟨x, hxX, hxC⟩ := hX (ConjClasses.mk g)
  exact ⟨x, hxC, subset_closure hxX⟩

/-- Elementwise form of conjugacy-class generation: if every `g : G` is conjugate to some element
of `X ⊆ G`, then `Subgroup.closure X = ⊤`. -/
theorem closure_eq_top_of_forall_exists_isConj {X : Set G}
    (hX : ∀ g : G, ∃ x ∈ X, IsConj g x) :
    closure X = ⊤ := by
  refine closure_eq_top_of_forall_conjClasses_nonempty fun C ↦ ?_
  obtain ⟨g, rfl⟩ := C.exists_rep
  obtain ⟨x, hxX, hconj⟩ := hX g
  exact ⟨x, hxX, ConjClasses.mem_carrier_iff_mk_eq.mpr
    (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm)⟩

end FiniteGroup

end Subgroup
