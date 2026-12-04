module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Subconjugacy Chains, Generalized Tate Action Sets, and Order Descent

This module develops three reusable Layer 3 group-theoretic foundations built directly on
`OrbitType`, `Subgroup.WeylGroup`, and `Group.IsElementaryAbelianPGroup`:

1. **Finite $p$-group order descent and elementary abelian dichotomy**:
   hereditary closure of `Group.IsElementaryAbelianPGroup` under subgroups and quotients,
   strict Weyl-group order descent `Nat.card K.WeylGroup < Nat.card G` for nontrivial
   $K \le G$, strict proper-subgroup order descent `Nat.card H < Nat.card G` for $H < G$,
   and a strong order-induction principle `IsPGroup.ind_elementaryAbelian` splitting finite
   $p$-groups into elementary abelian versus non-elementary abelian cases.
2. **Subconjugacy strict-chain posets $\mathcal{J}_H(\mathcal{F})$ and zero-chain pruning**:
   nonempty strictly increasing chains `SubconjugacyChain G ℱ H` in `OrbitType G` strictly
   below `OrbitType.mk H` with entries in a subset `ℱ : Set (OrbitType G)` (naturally
   instantiated by any lower-closed subgroup family via `OrbitType.ofSubgroupSet`), finiteness
   when `[Finite G]`, the subchain partial order, upward closure of $\bot$-containing chains,
   and categorical limit invariance (`SubconjugacyChain.isLimitWhiskerEquivOfIsZero`) allowing
   $\bot$-starting zero chains to be omitted from limits of diagrams in any category.
3. **Generalized Tate $W_L$-sets $U_K^L(A)$**:
   the balanced-product induced $G$-set `InducedWeylSet K A` ($G \times_{N_G(K)} A$) for a
   left $W_K$-set $A$, the generalized Tate fixed-point subset
   `TateOrbitSet K L A` ($U_K^L(A) = \{[g, a] \in (G \times_{N_G(K)} A)^L \mid K \le g^{-1} L g\}$)
   equipped with its residual left `MulAction L.WeylGroup`, finiteness when `[Finite G] [Finite A]`,
   and emptiness whenever `¬ Subgroup.IsSubconjugate K L`.

## Main declarations

- `Group.IsElementaryAbelianPGroup.subgroup`, `Group.IsElementaryAbelianPGroup.quotient`,
  `Subgroup.weylCard_lt_card_of_ne_bot`, `Subgroup.card_lt_card_of_lt_top`,
  `IsPGroup.ind_elementaryAbelian`: elementary abelian closure, Weyl/subgroup order descent,
  and strong order induction for finite $p$-groups.
- `OrbitType.ofSubgroupSet`, `OrbitType.mem_ofSubgroupSet_mk_iff`,
  `OrbitType.isLowerSet_ofSubgroupSet`, `OrbitType.properOrbitTypes`,
  `SubconjugacyChain`, `SubconjugacyChain.head`,
  `SubconjugacyChain.startsAtBot`, `SubconjugacyChain.nontrivialStart`,
  `SubconjugacyChain.instPartialOrder`, `SubconjugacyChain.instFinite`,
  `SubconjugacyChain.startsAtBot_of_le`, `SubconjugacyChain.nontrivialStartIncl`,
  `SubconjugacyChain.isLimitWhiskerEquivOfIsZero`, `SubconjugacyChain.limitIsoOfIsZero`:
  orbit-type families, subconjugacy chain poset, finiteness, $\bot$-chain upward closure,
  and zero-chain pruning for limits.
- `InducedWeylSet`, `InducedWeylSet.mk`, `InducedWeylSet.instMulAction`,
  `InducedWeylSet.instFinite`, `TateOrbitSet`, `TateOrbitSet.instMulActionWeylGroup`,
  `TateOrbitSet.instFinite`, `TateOrbitSet.isEmpty_of_not_isSubconjugate`,
  `TateOrbitSet.nonempty_of_isConjugate`: induced Weyl $G$-sets and generalized Tate
  $W_L$-sets $U_K^L(A)$.
- `elementaryAbelian_dichotomy_witness_order_four_and_dihedral`,
  `subconjugacyChain_witness_dihedral_four`,
  `tateOrbitSet_witness_perm_fin_three`: concrete `[Nontrivial]` positive and negative
  witnesses.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Finite $p$-Group Order Descent and Elementary Abelian Dichotomy -/

namespace Group

section ElementaryAbelianClosure

variable {p : ℕ} {G : Type*} [Group G]

/-- Every subgroup of an elementary abelian $p$-group is an elementary abelian $p$-group. -/
theorem IsElementaryAbelianPGroup.subgroup (hG : IsElementaryAbelianPGroup p G)
    (H : Subgroup G) : IsElementaryAbelianPGroup p H := by
  have := hG.1
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : G) (b : G))⟩⟩, fun a ↦ Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, hG.2 (a : G), OneMemClass.coe_one]

/-- Every quotient of an elementary abelian $p$-group by a normal subgroup is an elementary
abelian $p$-group. -/
theorem IsElementaryAbelianPGroup.quotient (hG : IsElementaryAbelianPGroup p G)
    (N : Subgroup G) [N.Normal] : IsElementaryAbelianPGroup p (G ⧸ N) := by
  have := hG.1
  refine ⟨⟨⟨fun x y ↦ ?_⟩⟩, fun x ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm' a b]
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, hG.2 a, QuotientGroup.mk_one]

end ElementaryAbelianClosure

end Group

namespace Subgroup

section OrderDescent

variable {G : Type*} [Group G] [Finite G]

/-- In a finite group $G$, every proper subgroup $H < \top$ has strictly smaller cardinality
$|H| < |G|$. -/
theorem card_lt_card_of_lt_top {H : Subgroup G} (hH : H < ⊤) :
    Nat.card H < Nat.card G := by
  have hle : Nat.card H ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
  refine lt_of_le_of_ne hle fun heq ↦ hH.ne ?_
  have htop : Nat.card (⊤ : Subgroup G) ≤ Nat.card H := by
    rw [heq]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).le
  exact Subgroup.eq_of_le_of_card_ge le_top htop

/-- In a finite group $G$, the Weyl group $W_K = N_G(K) / K$ of any nontrivial subgroup
$K \neq \bot$ has strictly smaller cardinality $|W_K| < |G|$. -/
theorem weylCard_lt_card_of_ne_bot {K : Subgroup G} (hK : K ≠ ⊥) :
    Nat.card K.WeylGroup < Nat.card G := by
  have hKcard : 1 < Nat.card K := by
    have hnt : Nontrivial K := by
      have hex : ∃ x ∈ K, x ≠ (1 : G) := by
        by_contra hall
        push Not at hall
        exact hK (le_bot_iff.mp fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
      obtain ⟨x, hxK, hx1⟩ := hex
      exact ⟨⟨⟨x, hxK⟩, 1, fun h ↦ hx1 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  let N := Subgroup.normalizer (K : Set G)
  have hKsub : Nat.card (K.subgroupOf N) = Nat.card K :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨(x.1 : G), Subgroup.mem_subgroupOf.mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Subgroup.le_normalizer y.2⟩, Subgroup.mem_subgroupOf.mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmul : Nat.card K * Nat.card K.WeylGroup = Nat.card N :=
    hKsub ▸ Subgroup.card_mul_index (K.subgroupOf N)
  have hNle : Nat.card N ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)
  exact lt_of_lt_of_le (hmul ▸ lt_mul_of_one_lt_left Nat.card_pos hKcard) hNle

end OrderDescent

end Subgroup

namespace IsPGroup

section Induction

universe u

/-- Strong order-induction principle for finite $p$-groups splitting into elementary abelian
versus non-elementary abelian cases: to prove a property $P$ for all finite $p$-groups in
universe `u`, it suffices to prove $P$ for every elementary abelian finite $p$-group and for
every non-elementary abelian finite $p$-group assuming $P$ holds for all finite $p$-groups of
strictly smaller cardinality. -/
theorem ind_elementaryAbelian {p : ℕ}
    (P : ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → Prop)
    (helem : ∀ (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G),
      Group.IsElementaryAbelianPGroup p G → P G hG)
    (hstep : ∀ (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G),
      ¬ Group.IsElementaryAbelianPGroup p G →
      (∀ (H : Type u) [Group H] [Finite H] (hH : IsPGroup p H),
        Nat.card H < Nat.card G → P H hH) → P G hG)
    (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G) : P G hG := by
  suffices ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G),
      Nat.card G = n → P G hG from this (Nat.card G) G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG hcard
    by_cases hEA : Group.IsElementaryAbelianPGroup p G
    · exact helem G hG hEA
    · exact hstep G hG hEA fun H _ _ hH hlt ↦ ih (Nat.card H) (hcard ▸ hlt) H hH rfl

end Induction

end IsPGroup

/-! ### 2. Subconjugacy Strict-Chain Posets and Zero-Chain Pruning -/

namespace OrbitType

section FamilyImage

variable {G : Type*} [Group G]

/-- Image of a collection of subgroups $\mathcal{S} \subseteq \mathrm{Subgroup}\,G$ in the
orbit-type poset $\Phi(G)$ under `OrbitType.mk`. -/
def ofSubgroupSet (S : Set (Subgroup G)) : Set (OrbitType G) :=
  OrbitType.mk '' S

/-- Unfolding lemma for `OrbitType.ofSubgroupSet`. -/
lemma ofSubgroupSet_def (S : Set (Subgroup G)) :
    ofSubgroupSet S = OrbitType.mk '' S :=
  rfl

/-- For a conjugation-closed collection of subgroups $S$, an orbit type $(K)$ lies in
`OrbitType.ofSubgroupSet S` if and only if $K \in S$. -/
lemma mem_ofSubgroupSet_mk_iff {S : Set (Subgroup G)}
    (hconj : ∀ (g : G) {H : Subgroup G}, H ∈ S → MulAut.conj g • H ∈ S) (K : Subgroup G) :
    mk K ∈ ofSubgroupSet S ↔ K ∈ S := by
  refine ⟨fun ⟨H, hHS, hHK⟩ ↦ ?_, fun hKS ↦ ⟨K, hKS, rfl⟩⟩
  rcases mk_eq_mk_iff.mp hHK with ⟨g, rfl⟩
  exact hconj g hHS

/-- If a collection of subgroups $S$ is closed under passing to subgroups and conjugation
(i.e. a subgroup family), then `OrbitType.ofSubgroupSet S` is a lower set in `OrbitType G`. -/
theorem isLowerSet_ofSubgroupSet {S : Set (Subgroup G)}
    (hsub : ∀ {H K : Subgroup G}, H ∈ S → K ≤ H → K ∈ S)
    (hconj : ∀ (g : G) {H : Subgroup G}, H ∈ S → MulAut.conj g • H ∈ S) :
    IsLowerSet (ofSubgroupSet S) := by
  intro o₂ o₁ hle ho₂
  induction o₁ using OrbitType.ind with | h K₁ => ?_
  induction o₂ using OrbitType.ind with | h K₂ => ?_
  have hK₂ : K₂ ∈ S := (mem_ofSubgroupSet_mk_iff hconj K₂).mp ho₂
  rcases mk_le_mk_iff.mp hle with ⟨g, hg⟩
  have hconj_mem : MulAut.conj g • K₁ ∈ S := hsub hK₂ hg
  exact ⟨MulAut.conj g • K₁, hconj_mem, mk_conj_smul g K₁⟩

end FamilyImage

section ProperOrbitTypes

variable (G : Type*) [Group G]

/-- The family $\mathcal{P}$ of all proper orbit types $\{o \in \Phi(G) \mid o < \top\}$. -/
def properOrbitTypes : Set (OrbitType G) :=
  {o : OrbitType G | o < ⊤}

/-- Unfolding lemma for `OrbitType.properOrbitTypes`. -/
lemma properOrbitTypes_def :
    properOrbitTypes G = {o : OrbitType G | o < ⊤} :=
  rfl

variable {G} in
/-- Membership in `OrbitType.properOrbitTypes G` holds if and only if `o < ⊤`. -/
@[simp, grind =]
lemma mem_properOrbitTypes_iff {o : OrbitType G} :
    o ∈ properOrbitTypes G ↔ o < ⊤ :=
  Iff.rfl

/-- The family of proper orbit types is a lower set in `OrbitType G`. -/
theorem isLowerSet_properOrbitTypes :
    IsLowerSet (properOrbitTypes G) :=
  fun _ _ hle hlt ↦ lt_of_le_of_lt hle hlt

variable {G} in
/-- For a finite nontrivial group $G$, the bottom orbit type $\bot$ lies in
`OrbitType.properOrbitTypes G`. -/
lemma bot_mem_properOrbitTypes [Finite G] [Nontrivial G] :
    (⊥ : OrbitType G) ∈ properOrbitTypes G :=
  mem_properOrbitTypes_iff.mpr bot_lt_top

end ProperOrbitTypes

end OrbitType

/-- The poset $\mathcal{J}_H(\mathcal{F})$ of nonempty strictly increasing chains
$(K_0) < (K_1) < \cdots < (K_r) < (H)$ in the orbit-type poset $\Phi(G)$ whose entries belong to
the family $\mathcal{F} \subseteq \Phi(G)$, ordered by subchain inclusion (`List.Sublist`). -/
@[ext]
structure SubconjugacyChain (G : Type*) [Group G] [Finite G]
    (ℱ : Set (OrbitType G)) (H : Subgroup G) where
  /-- The underlying list of orbit types in the chain. -/
  toList : List (OrbitType G)
  /-- The chain is nonempty. -/
  nonempty : toList ≠ []
  /-- The orbit types in the chain are strictly increasing under subconjugacy. -/
  strictlyIncreasing : toList.Pairwise (· < ·)
  /-- Every orbit type in the chain belongs to the family $\mathcal{F}$. -/
  mem_family : ∀ o ∈ toList, o ∈ ℱ
  /-- Every orbit type in the chain is strictly subconjugate to $H$. -/
  lt_target : ∀ o ∈ toList, o < OrbitType.mk H

namespace SubconjugacyChain

section BasicPoset

variable {G : Type*} [Group G] [Finite G] {ℱ : Set (OrbitType G)} {H : Subgroup G}

/-- The minimal (starting) orbit type $K_0$ of a subconjugacy chain. -/
def head (c : SubconjugacyChain G ℱ H) : OrbitType G :=
  c.toList.head c.nonempty

/-- Unfolding lemma for `SubconjugacyChain.head`. -/
lemma head_def (c : SubconjugacyChain G ℱ H) :
    c.head = c.toList.head c.nonempty :=
  rfl

/-- The starting orbit type `c.head` belongs to `c.toList`. -/
lemma head_mem (c : SubconjugacyChain G ℱ H) : c.head ∈ c.toList :=
  List.head_mem c.nonempty

/-- Every entry $o$ of a subconjugacy chain satisfies `c.head ≤ o`. -/
lemma head_le_of_mem (c : SubconjugacyChain G ℱ H) {o : OrbitType G} (ho : o ∈ c.toList) :
    c.head ≤ o := by
  cases h : c.toList with
  | nil => exact absurd h c.nonempty
  | cons a t =>
    have hhead : c.head = a := by simp [head_def, h]
    rw [hhead]
    rw [h, List.mem_cons] at ho
    rcases ho with rfl | ht
    · exact le_rfl
    · have hpw := c.strictlyIncreasing
      rw [h, List.pairwise_cons] at hpw
      exact (hpw.1 o ht).le

/-- Predicate asserting that a subconjugacy chain starts at the trivial orbit type
$\bot = (\{1\})$. -/
def startsAtBot (c : SubconjugacyChain G ℱ H) : Prop :=
  c.head = ⊥

/-- Unfolding characterization of `SubconjugacyChain.startsAtBot`. -/
@[simp, grind =]
lemma startsAtBot_iff (c : SubconjugacyChain G ℱ H) :
    c.startsAtBot ↔ c.head = ⊥ :=
  Iff.rfl

/-- Because $\bot$ is the global minimum of `OrbitType G`, a chain starts at $\bot$ if and only if
$\bot$ occurs anywhere in the chain. -/
theorem bot_mem_iff_startsAtBot (c : SubconjugacyChain G ℱ H) :
    (⊥ : OrbitType G) ∈ c.toList ↔ c.startsAtBot := by
  refine ⟨fun hmem ↦ ?_, fun hbot ↦ hbot ▸ c.head_mem⟩
  exact le_bot_iff.mp (c.head_le_of_mem hmem)

/-- A chain does not start at $\bot$ if and only if its head is strictly greater than $\bot$. -/
lemma not_startsAtBot_iff_bot_lt_head (c : SubconjugacyChain G ℱ H) :
    ¬ c.startsAtBot ↔ ⊥ < c.head := by
  rw [startsAtBot_iff, bot_lt_iff_ne_bot]

/-- Every element of a chain that does not start at $\bot$ is strictly greater than $\bot$. -/
lemma bot_lt_of_mem_of_not_startsAtBot {c : SubconjugacyChain G ℱ H}
    (hc : ¬ c.startsAtBot) {o : OrbitType G} (ho : o ∈ c.toList) : ⊥ < o :=
  lt_of_lt_of_le ((not_startsAtBot_iff_bot_lt_head c).mp hc) (c.head_le_of_mem ho)

/-- Subchain inclusion partial order on `SubconjugacyChain G ℱ H`: `c₁ ≤ c₂` if and only if
`List.Sublist c₁.toList c₂.toList`. -/
instance instPartialOrder : PartialOrder (SubconjugacyChain G ℱ H) where
  le c₁ c₂ := List.Sublist c₁.toList c₂.toList
  le_refl c := List.Sublist.refl c.toList
  le_trans _ _ _ h₁₂ h₂₃ := List.Sublist.trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := SubconjugacyChain.ext (List.Sublist.antisymm h₁₂ h₂₁)

/-- Characterization of `≤` on `SubconjugacyChain` via `List.Sublist`. -/
@[simp, grind =]
lemma le_iff_sublist {c₁ c₂ : SubconjugacyChain G ℱ H} :
    c₁ ≤ c₂ ↔ List.Sublist c₁.toList c₂.toList :=
  Iff.rfl

/-- Passage to a larger chain preserves membership of elements. -/
lemma mem_of_le {c₁ c₂ : SubconjugacyChain G ℱ H} (h : c₁ ≤ c₂) {o : OrbitType G}
    (ho : o ∈ c₁.toList) : o ∈ c₂.toList :=
  List.Sublist.subset h ho

/-- Chains starting at $\bot$ are upward-closed under passage to larger chains: if $c_1 \le c_2$
and $c_1$ starts at $\bot$, then $c_2$ also starts at $\bot$. -/
theorem startsAtBot_of_le {c₁ c₂ : SubconjugacyChain G ℱ H}
    (h₁ : c₁.startsAtBot) (hle : c₁ ≤ c₂) : c₂.startsAtBot :=
  (bot_mem_iff_startsAtBot c₂).mp (mem_of_le hle ((bot_mem_iff_startsAtBot c₁).mpr h₁))

/-- Contrapositive form: chains not starting at $\bot$ are downward-closed under subchains. -/
theorem not_startsAtBot_of_le {c₁ c₂ : SubconjugacyChain G ℱ H}
    (h₂ : ¬ c₂.startsAtBot) (hle : c₁ ≤ c₂) : ¬ c₁.startsAtBot :=
  fun h₁ ↦ h₂ (startsAtBot_of_le h₁ hle)

/-- Strictly increasing lists in a partial order are uniquely determined by their underlying
finite set of elements. -/
private lemma toList_eq_of_toFinset_eq {α : Type*} [PartialOrder α] [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (heq : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  have hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂ := fun x ↦ by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq x
  have hnodup₁ : l₁.Nodup := h₁.imp fun h ↦ h.ne
  have hnodup₂ : l₂.Nodup := h₂.imp fun h ↦ h.ne
  have hperm : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁₂ h₂₁ ↦ absurd h₂₁ h₁₂.asymm) h₁ h₂

/-- For any finite group $G$, the subconjugacy chain poset $\mathcal{J}_H(\mathcal{F})$ is
finite. -/
instance instFinite : Finite (SubconjugacyChain G ℱ H) := by
  classical
  refine Finite.of_injective (fun c : SubconjugacyChain G ℱ H ↦ c.toList.toFinset) ?_
  intro c₁ c₂ h
  exact SubconjugacyChain.ext
    (toList_eq_of_toFinset_eq c₁.strictlyIncreasing c₂.strictlyIncreasing h)

/-- Canonical `Fintype` instance on `SubconjugacyChain G ℱ H`. -/
noncomputable instance instFintype : Fintype (SubconjugacyChain G ℱ H) :=
  Fintype.ofFinite _

/-- The singleton chain `[o]` for any orbit type $o \in \mathcal{F}$ with $o < (H)$. -/
def singleton (o : OrbitType G) (ho : o ∈ ℱ) (hlt : o < OrbitType.mk H) :
    SubconjugacyChain G ℱ H where
  toList := [o]
  nonempty := List.cons_ne_nil o []
  strictlyIncreasing := List.pairwise_singleton (· < ·) o
  mem_family := fun _ hx ↦ by rwa [List.mem_singleton.mp hx]
  lt_target := fun _ hx ↦ by rwa [List.mem_singleton.mp hx]

/-- Unfolding lemma for `SubconjugacyChain.singleton`. -/
lemma singleton_def (o : OrbitType G) (ho : o ∈ ℱ) (hlt : o < OrbitType.mk H) :
    singleton (ℱ := ℱ) (H := H) o ho hlt =
      ⟨[o], List.cons_ne_nil o [], List.pairwise_singleton (· < ·) o,
        fun _ hx ↦ by rwa [List.mem_singleton.mp hx],
        fun _ hx ↦ by rwa [List.mem_singleton.mp hx]⟩ :=
  rfl

/-- The underlying list of `SubconjugacyChain.singleton o` is `[o]`. -/
@[simp, grind =]
lemma toList_singleton (o : OrbitType G) (ho : o ∈ ℱ) (hlt : o < OrbitType.mk H) :
    (singleton (ℱ := ℱ) (H := H) o ho hlt).toList = [o] :=
  rfl

/-- The head of `SubconjugacyChain.singleton o` is `o`. -/
@[simp, grind =]
lemma head_singleton (o : OrbitType G) (ho : o ∈ ℱ) (hlt : o < OrbitType.mk H) :
    (singleton (ℱ := ℱ) (H := H) o ho hlt).head = o :=
  rfl

end BasicPoset

section ZeroChainPruning

open CategoryTheory CategoryTheory.Limits

/-- The subposet of chains in $\mathcal{J}_H(\mathcal{F})$ not starting at the trivial subgroup
$\bot = (\{1\})$. -/
abbrev nontrivialStart (G : Type*) [Group G] [Finite G]
    (ℱ : Set (OrbitType G)) (H : Subgroup G) : Type _ :=
  {c : SubconjugacyChain G ℱ H // ¬ c.startsAtBot}

/-- The monotone inclusion of the nontrivial-start subposet into `SubconjugacyChain G ℱ H`,
viewed as a functor between poset categories. -/
def nontrivialStartIncl (G : Type*) [Group G] [Finite G]
    (ℱ : Set (OrbitType G)) (H : Subgroup G) :
    nontrivialStart G ℱ H ⥤ SubconjugacyChain G ℱ H :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

variable {G : Type*} [Group G] [Finite G] {ℱ : Set (OrbitType G)} {H : Subgroup G}

/-- Unfolding lemma for `SubconjugacyChain.nontrivialStartIncl`. -/
lemma nontrivialStartIncl_def :
    nontrivialStartIncl G ℱ H =
      Monotone.functor (f := (Subtype.val : nontrivialStart G ℱ H → SubconjugacyChain G ℱ H))
        (fun _ _ h ↦ h) :=
  rfl

/-- On objects, `nontrivialStartIncl` forgets the `¬ c.startsAtBot` witness. -/
@[simp, grind =]
lemma nontrivialStartIncl_obj (c : nontrivialStart G ℱ H) :
    (nontrivialStartIncl G ℱ H).obj c = c.1 :=
  rfl

/-- **Zero-chain pruning for limits over $\mathcal{J}_H(\mathcal{F})$**: let
$D : \mathcal{J}_H(\mathcal{F}) \to \mathcal{C}$ be a diagram in any category $\mathcal{C}$ such
that $D(c)$ is a zero object whenever $c$ starts at $\bot$. Because $\bot$-starting chains are
upward-closed in $\mathcal{J}_H(\mathcal{F})$, any cone over the restricted diagram
$D|_{\mathcal{J}_H^+(\mathcal{F})}$ on nontrivial-start chains extends uniquely to a cone over
$D$, inducing an equivalence between limit-cone witnesses over $D$ and over
$D|_{\mathcal{J}_H^+(\mathcal{F})}$. -/
noncomputable def isLimitWhiskerEquivOfIsZero {C : Type*} [Category* C]
    (D : SubconjugacyChain G ℱ H ⥤ C)
    (hzero : ∀ c : SubconjugacyChain G ℱ H, c.startsAtBot → IsZero (D.obj c))
    (t : Cone D) :
    IsLimit t ≃ IsLimit (t.whisker (nontrivialStartIncl G ℱ H)) := by
  classical
  let ι := nontrivialStartIncl G ℱ H
  let extendCone : Cone (ι ⋙ D) → Cone D := fun s ↦
    { pt := s.pt
      π :=
        { app := fun c ↦
            if hc : c.startsAtBot then (hzero c hc).from_ s.pt
            else s.π.app ⟨c, hc⟩
          naturality := fun {c₁ c₂} f ↦ by
            by_cases hc₂ : c₂.startsAtBot
            · exact (hzero c₂ hc₂).eq_of_tgt _ _
            · have hc₁ : ¬ c₁.startsAtBot := not_startsAtBot_of_le hc₂ (leOfHom f)
              change 𝟙 s.pt ≫ (if hc : c₂.startsAtBot then (hzero c₂ hc).from_ s.pt
                else s.π.app ⟨c₂, hc⟩) =
                (if hc : c₁.startsAtBot then (hzero c₁ hc).from_ s.pt
                else s.π.app ⟨c₁, hc⟩) ≫ D.map f
              rw [Category.id_comp]
              simp only [hc₂, hc₁, ↓reduceDIte]
              have hle : (⟨c₁, hc₁⟩ : nontrivialStart G ℱ H) ≤ ⟨c₂, hc₂⟩ := leOfHom f
              have hf : ι.map (homOfLE hle) = f := Subsingleton.elim _ _
              rw [← hf]
              exact (s.w (homOfLE hle)).symm } }
  refine
    { toFun := fun ht ↦
        { lift := fun s ↦ ht.lift (extendCone s)
          fac := fun s c ↦ by
            have hfac : ht.lift (extendCone s) ≫ t.π.app c.1 =
                (if hc : c.1.startsAtBot then (hzero c.1 hc).from_ s.pt
                  else s.π.app ⟨c.1, hc⟩) :=
              ht.fac (extendCone s) c.1
            simp only [c.2, ↓reduceDIte] at hfac
            exact hfac
          uniq := fun s m hm ↦ ht.uniq (extendCone s) m fun c ↦ by
            by_cases hc : c.startsAtBot
            · exact (hzero c hc).eq_of_tgt _ _
            · change m ≫ t.π.app c =
                if hc' : c.startsAtBot then (hzero c hc').from_ s.pt else s.π.app ⟨c, hc'⟩
              simp only [hc, ↓reduceDIte]
              exact hm ⟨c, hc⟩ }
      invFun := fun ht' ↦
        { lift := fun s ↦ ht'.lift (s.whisker ι)
          fac := fun s c ↦ by
            by_cases hc : c.startsAtBot
            · exact (hzero c hc).eq_of_tgt _ _
            · exact ht'.fac (s.whisker ι) ⟨c, hc⟩
          uniq := fun s m hm ↦ ht'.uniq (s.whisker ι) m fun c ↦ hm c.1 }
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- **Limit isomorphism under zero-chain pruning**: if
$D : \mathcal{J}_H(\mathcal{F}) \to \mathcal{C}$ sends every $\bot$-starting chain to a zero
object and both limits exist, then the restriction morphism
$\lim_{\mathcal{J}_H(\mathcal{F})} D \to \lim_{\mathcal{J}_H^+(\mathcal{F})} D$ is an
isomorphism. -/
noncomputable def limitIsoOfIsZero {C : Type*} [Category* C]
    (D : SubconjugacyChain G ℱ H ⥤ C)
    (hzero : ∀ c : SubconjugacyChain G ℱ H, c.startsAtBot → IsZero (D.obj c))
    [HasLimit D] [HasLimit (nontrivialStartIncl G ℱ H ⋙ D)] :
    limit D ≅ limit (nontrivialStartIncl G ℱ H ⋙ D) :=
  IsLimit.conePointUniqueUpToIso
    (isLimitWhiskerEquivOfIsZero D hzero (limit.cone D) (limit.isLimit D))
    (limit.isLimit (nontrivialStartIncl G ℱ H ⋙ D))

end ZeroChainPruning

end SubconjugacyChain

/-! ### 3. Induced Weyl $G$-Sets and Generalized Tate $W_L$-Sets $U_K^L(A)$ -/

namespace InducedWeylSet

section DefinitionAndAction

variable {G : Type*} [Group G] (K : Subgroup G) (A : Type*) [MulAction K.WeylGroup A]

/-- The equivalence relation on $G \times A$ defining the balanced product
$G \times_{N_G(K)} A$: $(g_1, a_1) \sim (g_2, a_2)$ iff there exists $n \in N_G(K)$ with
$g_1 n = g_2$ and $[n] \cdot a_2 = a_1$ (so $[g n, a] = [g, [n] \cdot a]$). -/
def setoid : Setoid (G × A) where
  r p₁ p₂ :=
    ∃ n : Subgroup.normalizer (K : Set G),
      p₁.1 * (n : G) = p₂.1 ∧ Subgroup.WeylGroup.mk n • p₂.2 = p₁.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨n, hg, ha⟩ ↦
        ⟨n⁻¹, by rw [← hg, Subgroup.coe_inv, mul_inv_cancel_right],
          by rw [← ha, map_inv, inv_smul_smul]⟩
      trans := fun ⟨n₁, hg₁, ha₁⟩ ⟨n₂, hg₂, ha₂⟩ ↦
        ⟨n₁ * n₂, by rw [Subgroup.coe_mul, ← mul_assoc, hg₁, hg₂],
          by rw [map_mul, mul_smul, ha₂, ha₁]⟩ }

/-- Unfolding lemma for `InducedWeylSet.setoid`. -/
lemma setoid_r_iff {p₁ p₂ : G × A} :
    (setoid K A).r p₁ p₂ ↔
      ∃ n : Subgroup.normalizer (K : Set G),
        p₁.1 * (n : G) = p₂.1 ∧ Subgroup.WeylGroup.mk n • p₂.2 = p₁.2 :=
  Iff.rfl

end DefinitionAndAction

end InducedWeylSet

/-- The induced $G$-set $G \times_{N_G(K)} A$ associated to a left $W_K$-set $A$ (with $N_G(K)$
acting on $A$ through the canonical projection $N_G(K) \twoheadrightarrow W_K = N_G(K)/K$). -/
def InducedWeylSet {G : Type*} [Group G] (K : Subgroup G) (A : Type*)
    [MulAction K.WeylGroup A] : Type _ :=
  Quotient (InducedWeylSet.setoid K A)

namespace InducedWeylSet

section API

variable {G : Type*} [Group G] (K : Subgroup G) {A : Type*} [MulAction K.WeylGroup A]

/-- Quotient constructor sending $(g, a) \in G \times A$ to $[g, a] \in G \times_{N_G(K)} A$. -/
def mk (g : G) (a : A) : InducedWeylSet K A :=
  Quotient.mk (setoid K A) (g, a)

/-- Unfolding lemma for `InducedWeylSet.mk`. -/
lemma mk_def (g : G) (a : A) :
    mk K g a = Quotient.mk (setoid K A) (g, a) :=
  rfl

variable {K}

/-- Quotient induction principle for `InducedWeylSet K A`. -/
@[elab_as_elim]
lemma ind {motive : InducedWeylSet K A → Prop} (h : ∀ (g : G) (a : A), motive (mk K g a))
    (x : InducedWeylSet K A) : motive x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

/-- Characterization of equality `[g₁, a₁] = [g₂, a₂]` in `InducedWeylSet K A`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {g₁ g₂ : G} {a₁ a₂ : A} :
    mk K g₁ a₁ = mk K g₂ a₂ ↔
      ∃ n : Subgroup.normalizer (K : Set G),
        g₁ * (n : G) = g₂ ∧ Subgroup.WeylGroup.mk n • a₂ = a₁ :=
  Quotient.eq (r := setoid K A)

/-- Balancing law `[g * n, a] = [g, [n] • a]` for $n \in N_G(K)$. -/
@[simp, grind =]
lemma mk_mul_normalizer (g : G) (n : Subgroup.normalizer (K : Set G)) (a : A) :
    mk K (g * (n : G)) a = mk K g (Subgroup.WeylGroup.mk n • a) :=
  mk_eq_mk_iff.mpr ⟨n⁻¹, by simp, by simp⟩

/-- Left $G$-action on `InducedWeylSet K A` given by $h \cdot [g, a] = [h g, a]$. -/
instance instMulAction : MulAction G (InducedWeylSet K A) where
  smul h := Quotient.map' (fun p : G × A ↦ (h * p.1, p.2)) fun p₁ p₂ ⟨n, hg, ha⟩ ↦
    ⟨n, by rw [mul_assoc, hg], ha⟩
  one_smul x := ind (fun g a ↦ congrArg (fun g' ↦ mk K g' a) (one_mul g)) x
  mul_smul h₁ h₂ x := ind (fun g a ↦ congrArg (fun g' ↦ mk K g' a) (mul_assoc h₁ h₂ g)) x

/-- Evaluation of the left $G$-action on a representative `[g, a]`. -/
@[simp, grind =]
lemma smul_mk (h g : G) (a : A) : h • mk K g a = mk K (h * g) a :=
  rfl

/-- If both $G$ and $A$ are finite, then `InducedWeylSet K A` is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (InducedWeylSet K A) :=
  Finite.of_surjective (fun p : G × A ↦ mk K p.1 p.2) fun x ↦
    ind (fun g a ↦ ⟨(g, a), rfl⟩) x

end API

end InducedWeylSet

namespace TateOrbitSet

section Predicates

variable {G : Type*} [Group G] (K L : Subgroup G) (A : Type*) [MulAction K.WeylGroup A]

/-- Well-defined subconjugacy condition $K \le g^{-1} L g$ (equivalently $g K g^{-1} \le L$)
on classes $[g, a] \in G \times_{N_G(K)} A$. -/
def subconjPred (x : InducedWeylSet K A) : Prop :=
  Quotient.lift (s := InducedWeylSet.setoid K A)
    (fun p : G × A ↦ MulAut.conj p.1 • K ≤ L)
    (fun p₁ p₂ ⟨n, hg, _⟩ ↦ propext <| by
      rw [← hg, map_mul, mul_smul]
      have hn : MulAut.conj (n : G) • K = K :=
        (Subgroup.conjAct_pointwise_smul_iff (H := K) (g := (n : G))).mpr n.2
      rw [hn]) x

/-- Unfolding lemma for `TateOrbitSet.subconjPred`. -/
lemma subconjPred_def (x : InducedWeylSet K A) :
    subconjPred K L A x =
      Quotient.lift (s := InducedWeylSet.setoid K A) (fun p : G × A ↦ MulAut.conj p.1 • K ≤ L)
        (fun _ _ ⟨n, hg, _⟩ ↦ propext <| by
          have hn : MulAut.conj (n : G) • K = K :=
            (Subgroup.conjAct_pointwise_smul_iff (H := K) (g := (n : G))).mpr n.2
          rw [← hg, map_mul, mul_smul, hn]) x :=
  rfl

variable {K L A}

/-- On a representative $[g, a]$, `subconjPred` asserts $g K g^{-1} \le L$. -/
@[simp, grind =]
lemma subconjPred_mk_iff (g : G) (a : A) :
    subconjPred K L A (InducedWeylSet.mk K g a) ↔ MulAut.conj g • K ≤ L :=
  Iff.rfl

/-- Equivalent form of `subconjPred` on $[g, a]$: $K \le g^{-1} L g$. -/
lemma subconjPred_mk_iff_le_conj_inv (g : G) (a : A) :
    subconjPred K L A (InducedWeylSet.mk K g a) ↔ K ≤ MulAut.conj g⁻¹ • L := by
  rw [subconjPred_mk_iff]
  constructor <;> intro h
  · have h' := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹).mpr h
    simpa [← mul_smul, ← map_mul] using h'
  · have h' := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr h
    simpa [← mul_smul, ← map_mul] using h'

/-- Left multiplication by any $n \in N_G(L)$ preserves `subconjPred K L A`. -/
lemma subconjPred_smul_of_mem_normalizer {n : G} (hn : n ∈ Subgroup.normalizer (L : Set G))
    {x : InducedWeylSet K A} (hx : subconjPred K L A x) :
    subconjPred K L A (n • x) := by
  induction x using InducedWeylSet.ind with | h g a => ?_
  rw [InducedWeylSet.smul_mk, subconjPred_mk_iff, map_mul, mul_smul]
  have hL : MulAut.conj n • L = L :=
    (Subgroup.conjAct_pointwise_smul_iff (H := L) (g := n)).mpr hn
  rw [← hL]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr ((subconjPred_mk_iff g a).mp hx)

end Predicates

end TateOrbitSet

/-- The generalized Tate orbit set
$U_K^L(A) = \{ [g, a] \in (G \times_{N_G(K)} A)^L \mid K \le g^{-1} L g \}$,
carrying the residual left action of the Weyl group $W_L = N_G(L) / L$. -/
@[ext]
structure TateOrbitSet {G : Type*} [Group G] (K L : Subgroup G) (A : Type*)
    [MulAction K.WeylGroup A] where
  /-- The underlying element of the induced $G$-set $G \times_{N_G(K)} A$. -/
  val : InducedWeylSet K A
  /-- The element is fixed by $L$. -/
  fixed : val ∈ MulAction.fixedPoints L (InducedWeylSet K A)
  /-- The representative satisfies the subconjugacy condition $g K g^{-1} \le L$
  (equivalently $K \le g^{-1} L g$). -/
  subconj : TateOrbitSet.subconjPred K L A val

namespace TateOrbitSet

section ActionAndProperties

variable {G : Type*} [Group G] {K L : Subgroup G} {A : Type*} [MulAction K.WeylGroup A]

/-- Left multiplication by any $n \in N_G(L)$ preserves the $L$-fixed-point set of
`InducedWeylSet K A`. -/
lemma smul_mem_fixedPoints_of_mem_normalizer {n : G}
    (hn : n ∈ Subgroup.normalizer (L : Set G)) {x : InducedWeylSet K A}
    (hx : x ∈ MulAction.fixedPoints L (InducedWeylSet K A)) :
    n • x ∈ MulAction.fixedPoints L (InducedWeylSet K A) := by
  intro ⟨l, hl⟩
  have hconj : n⁻¹ * l * n ∈ L := by
    have hn' := Subgroup.mem_normalizer_iff''.mp hn l
    exact hn'.mp hl
  change l • (n • x) = n • x
  rw [← mul_smul]
  have hrew : l * n = n * (n⁻¹ * l * n) := by group
  rw [hrew, mul_smul]
  exact congrArg (n • ·) (hx ⟨n⁻¹ * l * n, hconj⟩)

/-- Residual left action of the Weyl group $W_L = N_G(L) / L$ on `TateOrbitSet K L A` induced by
left multiplication $n \cdot [g, a] = [n g, a]$ for $n \in N_G(L)$. -/
instance instMulActionWeylGroup : MulAction L.WeylGroup (TateOrbitSet K L A) where
  smul w x :=
    Quotient.liftOn' w
      (fun n : Subgroup.normalizer (L : Set G) ↦
        ⟨(n : G) • x.val, smul_mem_fixedPoints_of_mem_normalizer n.2 x.fixed,
          subconjPred_smul_of_mem_normalizer n.2 x.subconj⟩)
      (fun a b hab ↦ TateOrbitSet.ext <| by
        have hmem : (a : G)⁻¹ * (b : G) ∈ L :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
        have hfix : ((a : G)⁻¹ * (b : G)) • x.val = x.val :=
          x.fixed ⟨(a : G)⁻¹ * (b : G), hmem⟩
        calc
          (a : G) • x.val = (a : G) • (((a : G)⁻¹ * (b : G)) • x.val) := by rw [hfix]
          _ = ((a : G) * ((a : G)⁻¹ * (b : G))) • x.val := by rw [← mul_smul]
          _ = (b : G) • x.val := by rw [mul_inv_cancel_left])
  one_smul x := TateOrbitSet.ext (one_smul G x.val)
  mul_smul w₁ w₂ x := by
    induction w₁ using Quotient.inductionOn' with | h n₁ => ?_
    induction w₂ using Quotient.inductionOn' with | h n₂ => ?_
    exact TateOrbitSet.ext (mul_smul (n₁ : G) (n₂ : G) x.val)

/-- On a Weyl group representative `n : N_G(L)`, the residual action multiplies the underlying
element of `InducedWeylSet K A` on the left by `n`. -/
@[grind =]
lemma val_weyl_mk_smul (n : Subgroup.normalizer (L : Set G)) (x : TateOrbitSet K L A) :
    (Subgroup.WeylGroup.mk n • x).val = (n : G) • x.val :=
  rfl

/-- If both $G$ and $A$ are finite, then the generalized Tate $W_L$-set $U_K^L(A)$ is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (TateOrbitSet K L A) :=
  Finite.of_injective TateOrbitSet.val fun _ _ h ↦ TateOrbitSet.ext h

/-- Canonical `Fintype` instance on `TateOrbitSet K L A` when $G$ and $A$ are finite. -/
noncomputable instance instFintype [Finite G] [Finite A] : Fintype (TateOrbitSet K L A) :=
  Fintype.ofFinite _

/-- If $K$ is not subconjugate to $L$, then the generalized Tate orbit set $U_K^L(A)$ is empty. -/
theorem isEmpty_of_not_isSubconjugate (hnot : ¬ Subgroup.IsSubconjugate K L) :
    IsEmpty (TateOrbitSet K L A) := by
  refine ⟨fun x ↦ ?_⟩
  have hsub := x.subconj
  induction hval : x.val using InducedWeylSet.ind with | h g a => ?_
  rw [hval, subconjPred_mk_iff] at hsub
  exact hnot ⟨g, hsub⟩

/-- Whenever $K$ and $L$ are conjugate in $G$ and $A$ is nonempty, the generalized Tate orbit set
$U_K^L(A)$ is nonempty. -/
theorem nonempty_of_isConjugate (hconj : Subgroup.IsConjugate K L) [Nonempty A] :
    Nonempty (TateOrbitSet K L A) := by
  rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, hg⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨⟨InducedWeylSet.mk K g a, fun ⟨l, hl⟩ ↦ ?_, by rw [subconjPred_mk_iff, hg]⟩⟩
  change InducedWeylSet.mk K (l * g) a = InducedWeylSet.mk K g a
  have hk : g⁻¹ * l * g ∈ K := by
    have hmem := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hg.symm ▸ hl)
    simpa [MulAut.conj_apply, mul_assoc] using hmem
  let n : Subgroup.normalizer (K : Set G) := ⟨g⁻¹ * l * g, Subgroup.le_normalizer hk⟩
  refine InducedWeylSet.mk_eq_mk_iff.mpr ⟨n⁻¹, by simp only [n, Subgroup.coe_inv]; group, ?_⟩
  rw [map_inv, (K.normalizerQuotientMk_eq_one_iff n).mpr hk, inv_one, one_smul]

end ActionAndProperties

end TateOrbitSet

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma zpowers_r2_ne_bot_dihedralFour :
    Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) ≠ ⊥ := fun hbot ↦ by
  have h1 : DihedralGroup.r (2 : ZMod 4) = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _)
  revert h1; decide

private lemma zpowers_r2_lt_top_dihedralFour :
    Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) :=
      htop.symm ▸ Subgroup.mem_top _
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hsq : DihedralGroup.r (2 : ZMod 4) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : DihedralGroup.sr (0 : ZMod 4) = 1 := by
        rw [← hk, ← two_mul, zpow_mul, hsq, one_zpow]
      revert h1; decide
    · have h2 : DihedralGroup.sr (0 : ZMod 4) = DihedralGroup.r (2 : ZMod 4) := by
        rw [← hk, zpow_add, zpow_mul, zpow_one, hsq, one_zpow, one_mul]
      revert h2; decide

/-- Concrete `[Nontrivial]` witness for the elementary abelian dichotomy and Weyl/subgroup order
descent: `Multiplicative (ZMod 2 × ZMod 2)` is an elementary abelian $2$-group, whereas
`Multiplicative (ZMod 4)` and `DihedralGroup 4` are non-elementary abelian $2$-groups, and the
nontrivial subgroup $\langle r^2 \rangle < D_8$ satisfies strict order descent both for its own
order and for its Weyl group cardinality. -/
theorem elementaryAbelian_dichotomy_witness_order_four_and_dihedral :
    Group.IsElementaryAbelianPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ Group.IsElementaryAbelianPGroup 2 (Multiplicative (ZMod 4)) ∧
      ¬ Group.IsElementaryAbelianPGroup 2 (DihedralGroup 4) ∧
      Nat.card (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))).WeylGroup <
        Nat.card (DihedralGroup 4) ∧
      Nat.card (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) <
        Nat.card (DihedralGroup 4) := by
  refine ⟨⟨inferInstance, by decide⟩, ?_, ?_,
    Subgroup.weylCard_lt_card_of_ne_bot zpowers_r2_ne_bot_dihedralFour,
    Subgroup.card_lt_card_of_lt_top zpowers_r2_lt_top_dihedralFour⟩
  · rintro ⟨_, hpow⟩
    have h1 := hpow (Multiplicative.ofAdd (1 : ZMod 4))
    revert h1; decide
  · rintro ⟨hcomm, _⟩
    have hc := hcomm.is_comm.comm (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr (0 : ZMod 4))
    revert hc; decide

/-- Concrete `[Nontrivial]` witness for `SubconjugacyChain` on `DihedralGroup 4` with the family
of proper orbit types: there exist chains $c_0 < c_1$ and $c_{\mathrm{pos}}$ such that $c_0$ and
$c_1$ start at $\bot$ (illustrating upward closure `startsAtBot_of_le`), while $c_{\mathrm{pos}}$
does not start at $\bot$. -/
theorem subconjugacyChain_witness_dihedral_four :
    ∃ (c₀ c₁ cpos : SubconjugacyChain (DihedralGroup 4)
      (OrbitType.properOrbitTypes (DihedralGroup 4)) ⊤),
      c₀ < c₁ ∧ c₀.startsAtBot ∧ c₁.startsAtBot ∧ ¬ cpos.startsAtBot := by
  let Z : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))
  have hbot_lt_Z : (⊥ : OrbitType (DihedralGroup 4)) < OrbitType.mk Z := by
    refine lt_of_le_of_ne bot_le fun heq ↦ zpowers_r2_ne_bot_dihedralFour ?_
    rcases OrbitType.mk_eq_mk_iff.mp heq with ⟨g, hg⟩
    rw [Subgroup.smul_bot] at hg
    exact hg.symm
  have hZ_lt_top : OrbitType.mk Z < OrbitType.mk (⊤ : Subgroup (DihedralGroup 4)) := by
    refine lt_of_le_of_ne le_top fun heq ↦ zpowers_r2_lt_top_dihedralFour.ne ?_
    rcases OrbitType.mk_eq_mk_iff.mp heq with ⟨g, hg⟩
    have hcard : Nat.card Z = Nat.card (DihedralGroup 4) := by
      rw [Subgroup.IsConjugate.card_eq ⟨g, hg⟩]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    exact Subgroup.eq_of_le_of_card_ge le_top
      (by rw [hcard]; exact (Nat.card_congr Subgroup.topEquiv.toEquiv).le)
  have hbot_lt_top :
      (⊥ : OrbitType (DihedralGroup 4)) < OrbitType.mk (⊤ : Subgroup (DihedralGroup 4)) :=
    lt_trans hbot_lt_Z hZ_lt_top
  let c₀ : SubconjugacyChain (DihedralGroup 4) (OrbitType.properOrbitTypes (DihedralGroup 4)) ⊤ :=
    SubconjugacyChain.singleton ⊥ OrbitType.bot_mem_properOrbitTypes hbot_lt_top
  let cpos : SubconjugacyChain (DihedralGroup 4) (OrbitType.properOrbitTypes (DihedralGroup 4)) ⊤ :=
    SubconjugacyChain.singleton (OrbitType.mk Z)
      (OrbitType.mem_properOrbitTypes_iff.mpr hZ_lt_top) hZ_lt_top
  let c₁ : SubconjugacyChain (DihedralGroup 4) (OrbitType.properOrbitTypes (DihedralGroup 4)) ⊤ :=
    { toList := [⊥, OrbitType.mk Z]
      nonempty := List.cons_ne_nil _ _
      strictlyIncreasing := by simp [hbot_lt_Z]
      mem_family := fun o ho ↦ by
        rcases List.mem_cons.mp ho with rfl | hZ
        · exact OrbitType.bot_mem_properOrbitTypes
        · rw [List.mem_singleton.mp hZ]; exact OrbitType.mem_properOrbitTypes_iff.mpr hZ_lt_top
      lt_target := fun o ho ↦ by
        rcases List.mem_cons.mp ho with rfl | hZ
        · exact hbot_lt_top
        · rw [List.mem_singleton.mp hZ]; exact hZ_lt_top }
  refine ⟨c₀, c₁, cpos, ?_, rfl, rfl, fun h ↦ hbot_lt_Z.ne' <| by
    simpa [cpos, SubconjugacyChain.startsAtBot_iff] using h⟩
  refine lt_of_le_of_ne (by simp [SubconjugacyChain.le_iff_sublist, c₀, c₁]) fun h ↦ ?_
  have hlen := congrArg (fun c ↦ c.toList.length) h
  simp [c₀, c₁] at hlen

/-- Concrete `[Nontrivial]` witness for `TateOrbitSet` on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$:
for the order-$2$ subgroup $K = \langle (0\,1) \rangle$ and the order-$3$ subgroup
$L = \langle (0\,1\,2) \rangle$, $K$ is not subconjugate to $L$ so $U_K^L(\mathrm{Fin}\,2)$ is
empty, whereas $U_K^K(\mathrm{Fin}\,2)$ is nonempty (with trivial $W_K$-action on
$\mathrm{Fin}\,2$). -/
theorem tateOrbitSet_witness_perm_fin_three :
    let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let L : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (finRotate 3)
    let _ : MulAction K.WeylGroup (Fin 2) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    IsEmpty (TateOrbitSet K L (Fin 2)) ∧ Nonempty (TateOrbitSet K K (Fin 2)) := by
  let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let L : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (finRotate 3)
  let _ : MulAction K.WeylGroup (Fin 2) :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨TateOrbitSet.isEmpty_of_not_isSubconjugate ?_,
    TateOrbitSet.nonempty_of_isConjugate (Subgroup.isConjugate_refl K)⟩
  rintro ⟨g, hg⟩
  let Kg : Subgroup (Equiv.Perm (Fin 3)) := MulAut.conj g • K
  have hdvd : Nat.card Kg ∣ Nat.card L := Subgroup.card_dvd_of_le hg
  have hKcard : Nat.card Kg = 2 := by
    rw [(Subgroup.IsConjugate.card_eq (H₁ := K) (H₂ := Kg) ⟨g, rfl⟩).symm, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hLcard : Nat.card L = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  rw [hKcard, hLcard] at hdvd
  exact absurd hdvd (by decide)

end Witnesses
