module

public import PaperLib.GroupTheory.Pushout.RootSplitting
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Generalized Root Splittings, Root Towers, and Setwise Coprimality

This module introduces two canonical pushout constructions built on top of `Group.RootSplitting`,
together with setwise coprimality of natural numbers:

1. **Generalized root splittings** (`Group.GeneralizedRootSplitting G`): a finite star amalgam
   of a central group $A$ with finitely many abelian leaf groups $B_0, \dots, B_{m-1}$ along
   amalgamated subgroups $C_i \hookrightarrow A$ and $C_i \hookrightarrow B_i$, where each
   $i_{B,i}(C_i)$ is a proper finite-index subgroup of $B_i$.
2. **Root towers** (`Group.RootTower`): a finite sequence of groups $G_0, G_1, \dots, G_m$ where
   each $G_{i+1}$ admits a root splitting over $G_i$, together with its *floor* $G_0$, *roof*
   $G_m$, finite set of *orders* $P = \{p_1, \dots, p_m\}$, canonical floor-to-roof embedding,
   and single-step extension `Group.RootTower.snoc`.
3. **Setwise coprimality** (`Nat.CoprimeToSet n P`): $n \in \mathbb{N}$ is coprime to every
   $p \in P \subseteq \mathbb{N}$.

## Main declarations

- `Nat.IsCoprimeToSet`, `Nat.isCoprimeToSet_def`, `Nat.isCoprimeToSet_iff`: setwise coprimality
  predicate and API.
- `Group.GeneralizedRootSplitting`, `Group.GeneralizedRootSplitting.order`,
  `Group.GeneralizedRootSplitting.orders`, `Group.GeneralizedRootSplitting.one_lt_order`,
  `Group.RootSplitting.toGeneralizedRootSplitting`: star-amalgam generalized root splittings.
- `Group.RootTower`, `Group.RootTower.floor`, `Group.RootTower.roof`,
  `Group.RootTower.stepOrder`, `Group.RootTower.orders`, `Group.RootTower.stepInclusion`,
  `Group.RootTower.floorToLevel`, `Group.RootTower.floorToRoof`,
  `Group.RootTower.trivial`, `Group.RootTower.ofRootSplitting`, `Group.RootTower.snoc`:
  finite root towers, floor/roof embeddings, order sets, and tower constructors.
- Concrete 0-axiom positive and negative witnesses
  (`Group.exists_generalizedRootSplitting_order_two`,
  `Group.exists_rootTower_height_one_order_two`,
  `Group.not_exists_pos_height_rootTower_of_isMulCommutative`,
  `Group.not_exists_pos_height_rootTower_multiplicative_int`).

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u

namespace Nat

/-- A natural number $n$ is *coprime to a set* $P \subseteq \mathbb{N}$ if $\gcd(n, p) = 1$ for
every $p \in P$. -/
def IsCoprimeToSet (n : ℕ) (P : Set ℕ) : Prop :=
  ∀ p ∈ P, Nat.Coprime n p

/-- Definitional unfolding of `Nat.IsCoprimeToSet`. -/
theorem isCoprimeToSet_def (n : ℕ) (P : Set ℕ) :
    IsCoprimeToSet n P = (∀ p ∈ P, Nat.Coprime n p) := by rfl

/-- Characterization of `Nat.IsCoprimeToSet`. -/
@[simp]
theorem isCoprimeToSet_iff {n : ℕ} {P : Set ℕ} :
    IsCoprimeToSet n P ↔ ∀ p ∈ P, Nat.Coprime n p := Iff.rfl

/-- Every natural number is coprime to the empty set. -/
theorem isCoprimeToSet_empty (n : ℕ) : IsCoprimeToSet n ∅ :=
  fun _ h ↦ h.elim

/-- $1$ is coprime to every subset of $\mathbb{N}$. -/
theorem isCoprimeToSet_one (P : Set ℕ) : IsCoprimeToSet 1 P :=
  fun p _ ↦ Nat.coprime_one_left p

/-- Coprimality to a singleton set reduces to `Nat.Coprime`. -/
theorem isCoprimeToSet_singleton {n p : ℕ} :
    IsCoprimeToSet n {p} ↔ Nat.Coprime n p := by
  simp [isCoprimeToSet_iff]

/-- Coprimality to `insert p P` splits into coprimality to `p` and to `P`. -/
theorem isCoprimeToSet_insert {n p : ℕ} {P : Set ℕ} :
    IsCoprimeToSet n (insert p P) ↔ Nat.Coprime n p ∧ IsCoprimeToSet n P := by
  simp only [isCoprimeToSet_iff, Set.mem_insert_iff]
  exact ⟨fun h ↦ ⟨h p (Or.inl rfl), fun q hq ↦ h q (Or.inr hq)⟩,
    fun ⟨hp, hP⟩ q hq ↦ hq.elim (fun h ↦ h ▸ hp) (hP q)⟩

/-- Coprimality to a union is the conjunction of coprimalities. -/
theorem isCoprimeToSet_union {n : ℕ} {P Q : Set ℕ} :
    IsCoprimeToSet n (P ∪ Q) ↔ IsCoprimeToSet n P ∧ IsCoprimeToSet n Q := by
  simp only [isCoprimeToSet_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun q hq ↦ h q (Or.inr hq)⟩,
    fun ⟨hP, hQ⟩ p hp ↦ hp.elim (hP p) (hQ p)⟩

/-- Setwise coprimality is antitone in the set $P$. -/
theorem IsCoprimeToSet.mono {n : ℕ} {P Q : Set ℕ} (h : IsCoprimeToSet n Q) (hPQ : P ⊆ Q) :
    IsCoprimeToSet n P :=
  fun p hp ↦ h p (hPQ hp)

/-- Products of numbers coprime to $P$ remain coprime to $P$. -/
theorem IsCoprimeToSet.mul {m n : ℕ} {P : Set ℕ} (hm : IsCoprimeToSet m P)
    (hn : IsCoprimeToSet n P) :
    IsCoprimeToSet (m * n) P :=
  fun p hp ↦ (hm p hp).mul_left (hn p hp)

/-- Positive witness: $3$ is coprime to $\{2\}$. -/
theorem isCoprimeToSet_three_singleton_two : IsCoprimeToSet 3 {2} := by
  rw [isCoprimeToSet_singleton]
  decide

/-- Negative witness: $4$ is not coprime to $\{2\}$. -/
theorem not_isCoprimeToSet_four_singleton_two : ¬ IsCoprimeToSet 4 {2} := by
  rw [isCoprimeToSet_singleton]
  decide

end Nat

namespace Group

/-! ### 1. Generalized Root Splittings -/

section GeneralizedRootSplitting

/-- A *generalized root splitting* of a group $G$ is a finite star amalgam of a central group $A$
with $m$ abelian leaf groups $B_0, \dots, B_{m-1}$ amalgamated over subgroups
$C_i \hookrightarrow A$ and $C_i \hookrightarrow B_i$, such that each $i_{B,i}(C_i)$ is a proper
finite-index subgroup of $B_i$. -/
structure GeneralizedRootSplitting (G : Type u) [Group G] where
  /-- Number $m$ of attached root branches. -/
  numBranches : ℕ
  /-- Central vertex group $A$. -/
  A : Type u
  /-- Abelian leaf vertex groups $B_i$ ($i \in \mathrm{Fin}\, m$). -/
  B : Fin numBranches → Type u
  /-- Edge groups $C_i$ ($i \in \mathrm{Fin}\, m$). -/
  C : Fin numBranches → Type u
  /-- Group instance on $A$. -/
  [groupA : Group A]
  /-- Group instances on $B_i$. -/
  [groupB : ∀ i, Group (B i)]
  /-- Group instances on $C_i$. -/
  [groupC : ∀ i, Group (C i)]
  /-- Edge monomorphisms $C_i \hookrightarrow A$. -/
  iA : ∀ i, C i →* A
  /-- Edge monomorphisms $C_i \hookrightarrow B_i$. -/
  iB : ∀ i, C i →* B i
  /-- Structural homomorphism $A \to^* G$. -/
  jA : A →* G
  /-- Structural homomorphisms $B_i \to^* G$. -/
  jB : ∀ i, B i →* G
  /-- Amalgamation commutation $j_A \circ i_{A,i} = j_{B,i} \circ i_{B,i}$ on each branch. -/
  comm : ∀ i, jA.comp (iA i) = (jB i).comp (iB i)
  /-- Universal property of the star amalgam: compatible maps from $A$ and $(B_i)$ uniquely factor
  through $G$. -/
  universal : ∀ {K : Type u} [Group K] (fA : A →* K) (fB : ∀ i, B i →* K),
    (∀ i, fA.comp (iA i) = (fB i).comp (iB i)) →
    ∃! Ψ : G →* K, Ψ.comp jA = fA ∧ ∀ i, Ψ.comp (jB i) = fB i
  /-- Each edge map into $A$ is injective. -/
  iA_injective : ∀ i, Function.Injective (iA i)
  /-- Each edge map into $B_i$ is injective. -/
  iB_injective : ∀ i, Function.Injective (iB i)
  /-- Each leaf group $B_i$ is abelian. -/
  commB : ∀ i, IsMulCommutative (B i)
  /-- Each $i_{B,i}(C_i)$ is a proper subgroup of $B_i$. -/
  iB_range_ne_top : ∀ i, (iB i).range ≠ ⊤
  /-- Each $i_{B,i}(C_i)$ has finite index in $B_i$. -/
  finiteIndex : ∀ i, (iB i).range.FiniteIndex

namespace GeneralizedRootSplitting

attribute [instance] groupA groupB groupC commB finiteIndex

variable {G : Type u} [Group G] (S : GeneralizedRootSplitting.{u} G)

/-- Extensionality of homomorphisms out of the apex of a generalized root splitting: two
homomorphisms out of $G$ agree if they agree on $A$ and on every branch $B_i$. -/
theorem hom_ext {K : Type u} [Group K] {φ ψ : G →* K}
    (hA : φ.comp S.jA = ψ.comp S.jA) (hB : ∀ i, φ.comp (S.jB i) = ψ.comp (S.jB i)) :
    φ = ψ := by
  have hcomm : ∀ i, (ψ.comp S.jA).comp (S.iA i) = (ψ.comp (S.jB i)).comp (S.iB i) := by
    intro i
    rw [MonoidHom.comp_assoc, S.comm i, ← MonoidHom.comp_assoc]
  obtain ⟨_, _, huniq⟩ := S.universal (ψ.comp S.jA) (fun i ↦ ψ.comp (S.jB i)) hcomm
  exact (huniq φ ⟨hA, hB⟩).trans (huniq ψ ⟨rfl, fun _ ↦ rfl⟩).symm

/-- Universal induced homomorphism out of a generalized root splitting. -/
noncomputable def desc {K : Type u} [Group K] (fA : S.A →* K) (fB : ∀ i, S.B i →* K)
    (hcomm : ∀ i, fA.comp (S.iA i) = (fB i).comp (S.iB i)) : G →* K :=
  (S.universal fA fB hcomm).choose

/-- Composition of `desc` with `jA` recovers `fA`. -/
@[simp]
theorem desc_comp_jA {K : Type u} [Group K] (fA : S.A →* K) (fB : ∀ i, S.B i →* K)
    (hcomm : ∀ i, fA.comp (S.iA i) = (fB i).comp (S.iB i)) :
    (S.desc fA fB hcomm).comp S.jA = fA :=
  (S.universal fA fB hcomm).choose_spec.1.1

/-- Composition of `desc` with `jB i` recovers `fB i`. -/
@[simp]
theorem desc_comp_jB {K : Type u} [Group K] (fA : S.A →* K) (fB : ∀ i, S.B i →* K)
    (hcomm : ∀ i, fA.comp (S.iA i) = (fB i).comp (S.iB i)) (i : Fin S.numBranches) :
    (S.desc fA fB hcomm).comp (S.jB i) = fB i :=
  (S.universal fA fB hcomm).choose_spec.1.2 i

/-- The order $[B_i : i_{B,i}(C_i)]$ of the $i$-th root branch of a generalized root splitting. -/
noncomputable def order (i : Fin S.numBranches) : ℕ :=
  (S.iB i).range.index

/-- Definitional unfolding of `Group.GeneralizedRootSplitting.order`. -/
theorem order_def (i : Fin S.numBranches) :
    S.order i = (S.iB i).range.index := by rfl

/-- Every branch of a generalized root splitting has order strictly greater than $1$. -/
theorem one_lt_order (i : Fin S.numBranches) : 1 < S.order i := by
  rw [order_def]
  have hne0 : (S.iB i).range.index ≠ 0 := (S.finiteIndex i).index_ne_zero
  have hne1 : (S.iB i).range.index ≠ 1 := fun h1 ↦
    S.iB_range_ne_top i (Subgroup.index_eq_one.mp h1)
  omega

/-- The finite set of branch orders $\{[B_i : i_{B,i}(C_i)] \mid i \in \mathrm{Fin}\, m\}$ of a
generalized root splitting. -/
noncomputable def orders : Set ℕ :=
  Set.range S.order

/-- Definitional unfolding of `Group.GeneralizedRootSplitting.orders`. -/
theorem orders_def : S.orders = Set.range S.order := by rfl

/-- Membership in `Group.GeneralizedRootSplitting.orders`. -/
@[simp]
theorem mem_orders_iff {p : ℕ} : p ∈ S.orders ↔ ∃ i : Fin S.numBranches, S.order i = p := Iff.rfl

/-- The set of branch orders of a generalized root splitting is finite. -/
theorem finite_orders : S.orders.Finite :=
  Set.finite_range S.order

/-- Every order in `S.orders` is strictly greater than $1$. -/
theorem one_lt_of_mem_orders {p : ℕ} (hp : p ∈ S.orders) : 1 < p := by
  obtain ⟨i, rfl⟩ := hp
  exact S.one_lt_order i

variable (G) in
/-- The trivial $0$-branch generalized root splitting of any group $G$ with center $A = G$. -/
@[expose]
def trivial : GeneralizedRootSplitting.{u} G where
  numBranches := 0
  A := G
  B := Fin.elim0
  C := Fin.elim0
  groupB i := i.elim0
  groupC i := i.elim0
  iA i := i.elim0
  iB i := i.elim0
  jA := MonoidHom.id G
  jB i := i.elim0
  comm i := i.elim0
  universal fA _ _ := ⟨fA, ⟨MonoidHom.comp_id fA, fun i ↦ i.elim0⟩,
    fun Ψ ⟨hΨ, _⟩ ↦ (MonoidHom.comp_id Ψ).symm.trans hΨ⟩
  iA_injective i := i.elim0
  iB_injective i := i.elim0
  commB i := i.elim0
  iB_range_ne_top i := i.elim0
  finiteIndex i := i.elim0

variable (G) in
/-- The number of branches of `Group.GeneralizedRootSplitting.trivial G` is $0$. -/
@[simp]
theorem numBranches_trivial : (trivial G).numBranches = 0 := by rfl

variable (G) in
/-- The central group of `Group.GeneralizedRootSplitting.trivial G` is $G$. -/
@[simp]
theorem trivial_A : (trivial G).A = G := by rfl

variable (G) in
/-- The central inclusion of `Group.GeneralizedRootSplitting.trivial G` is the identity on $G$. -/
@[simp]
theorem trivial_jA : (trivial G).jA = MonoidHom.id G := by rfl

variable (G) in
/-- The $0$-branch trivial generalized root splitting has empty order set. -/
@[simp]
theorem orders_trivial : (trivial G).orders = ∅ := by
  ext p
  simp only [mem_orders_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i
  exact (numBranches_trivial G ▸ i).elim0

end GeneralizedRootSplitting

/-- Every ordinary `Group.RootSplitting G` canonically yields a $1$-branch
`Group.GeneralizedRootSplitting G` with the same order. -/
@[expose]
def RootSplitting.toGeneralizedRootSplitting {G : Type u} [Group G] (S : RootSplitting.{u} G) :
    GeneralizedRootSplitting.{u} G where
  numBranches := 1
  A := S.A
  B _ := S.B
  C _ := S.C
  iA _ := S.iA
  iB _ := S.iB
  jA := S.jA
  jB _ := S.jB
  comm _ := (isAmalgamatedSplitting_iff.mp S.isAmalgamated).1.isCommutingSquare.w
  universal {K} _ fA fB hcomm := by
    have hpo := (isAmalgamatedSplitting_iff.mp S.isAmalgamated).1
    have hsq : S.iA.IsCommutingSquare S.iB fA (fB 0) :=
      (MonoidHom.isCommutingSquare_iff _ _ _ _).mpr (hcomm 0)
    refine ⟨hpo.desc fA (fB 0) hsq, ⟨hpo.desc_comp_left fA (fB 0) hsq, fun i ↦ ?_⟩,
      fun Φ ⟨hΦA, hΦB⟩ ↦ hpo.hom_ext
        (hΦA.trans (hpo.desc_comp_left fA (fB 0) hsq).symm)
        ((hΦB 0).trans (hpo.desc_comp_right fA (fB 0) hsq).symm)⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact hpo.desc_comp_right fA (fB 0) hsq
  iA_injective _ := (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.1
  iB_injective _ := (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.2.1
  commB _ := S.commB
  iB_range_ne_top _ := (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.2.2.2
  finiteIndex _ := S.finiteIndex

/-- The number of branches of `S.toGeneralizedRootSplitting` is $1$. -/
@[simp]
theorem RootSplitting.numBranches_toGeneralizedRootSplitting {G : Type u} [Group G]
    (S : RootSplitting.{u} G) :
    S.toGeneralizedRootSplitting.numBranches = 1 := by rfl

/-- The central group of `S.toGeneralizedRootSplitting` is `S.A`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_A {G : Type u} [Group G]
    (S : RootSplitting.{u} G) :
    S.toGeneralizedRootSplitting.A = S.A := by rfl

/-- Each leaf group of `S.toGeneralizedRootSplitting` is `S.B`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_B {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.B i = S.B := by rfl

/-- Each edge group of `S.toGeneralizedRootSplitting` is `S.C`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_C {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.C i = S.C := by rfl

/-- Each left edge map of `S.toGeneralizedRootSplitting` is `S.iA`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_iA {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.iA i = S.iA := by rfl

/-- Each right edge map of `S.toGeneralizedRootSplitting` is `S.iB`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_iB {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.iB i = S.iB := by rfl

/-- The central inclusion of `S.toGeneralizedRootSplitting` is `S.jA`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_jA {G : Type u} [Group G]
    (S : RootSplitting.{u} G) :
    S.toGeneralizedRootSplitting.jA = S.jA := by rfl

/-- Each leaf inclusion of `S.toGeneralizedRootSplitting` is `S.jB`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_jB {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.jB i = S.jB := by rfl

/-- The unique branch order of `S.toGeneralizedRootSplitting` equals `S.order`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_order {G : Type u} [Group G]
    (S : RootSplitting.{u} G) (i : Fin S.toGeneralizedRootSplitting.numBranches) :
    S.toGeneralizedRootSplitting.order i = S.order := by
  rw [GeneralizedRootSplitting.order_def, RootSplitting.order_def]
  rfl

/-- The order set of `S.toGeneralizedRootSplitting` is the singleton `{S.order}`. -/
@[simp]
theorem RootSplitting.toGeneralizedRootSplitting_orders {G : Type u} [Group G]
    (S : RootSplitting.{u} G) :
    S.toGeneralizedRootSplitting.orders = {S.order} := by
  ext p
  simp only [GeneralizedRootSplitting.mem_orders_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact S.toGeneralizedRootSplitting_order i
  · rintro rfl
    refine ⟨⟨0, by rw [RootSplitting.numBranches_toGeneralizedRootSplitting]; omega⟩, ?_⟩
    exact S.toGeneralizedRootSplitting_order _

end GeneralizedRootSplitting

/-! ### 2. Root Towers -/

section RootTower

/-- A *root tower* is a finite chain of groups $G_0, G_1, \dots, G_m$ where each $G_{i+1}$ carries
a root splitting whose left factor is identified with $G_i$. -/
structure RootTower where
  /-- Height $m$ of the tower $G_0, G_1, \dots, G_m$. -/
  height : ℕ
  /-- The sequence of groups $G_0, G_1, \dots, G_m$ along the tower. -/
  level : Fin (height + 1) → Type u
  /-- Group instance on each level $G_k$. -/
  [instGroup : ∀ k, Group (level k)]
  /-- Root splitting of $G_{i+1}$ over $G_i$ at each step $i \in \mathrm{Fin}\, m$. -/
  step : ∀ i : Fin height, RootSplitting.{u} (level i.succ)
  /-- Canonical isomorphism identifying $G_i$ with the left factor of `step i`. -/
  leftEquiv : ∀ i : Fin height, level i.castSucc ≃* (step i).A

namespace RootTower

attribute [instance] instGroup

/-- The *floor* $G_0$ of a root tower $G_0, \dots, G_m$. -/
abbrev floor (T : RootTower.{u}) : Type u :=
  T.level 0

/-- The *roof* $G_m$ of a root tower $G_0, \dots, G_m$. -/
abbrev roof (T : RootTower.{u}) : Type u :=
  T.level (Fin.last T.height)

/-- The order of the $i$-th root-splitting step in a root tower. -/
noncomputable def stepOrder (T : RootTower.{u}) (i : Fin T.height) : ℕ :=
  (T.step i).order

/-- Definitional unfolding of `Group.RootTower.stepOrder`. -/
theorem stepOrder_def (T : RootTower.{u}) (i : Fin T.height) :
    T.stepOrder i = (T.step i).order := by rfl

/-- Every step order in a root tower is strictly greater than $1$. -/
theorem one_lt_stepOrder (T : RootTower.{u}) (i : Fin T.height) :
    1 < T.stepOrder i :=
  (T.step i).one_lt_order

/-- The set of orders $P = \{p_1, \dots, p_m\} \subseteq \mathbb{N}$ of a root tower. -/
noncomputable def orders (T : RootTower.{u}) : Set ℕ :=
  Set.range T.stepOrder

/-- Definitional unfolding of `Group.RootTower.orders`. -/
theorem orders_def (T : RootTower.{u}) : T.orders = Set.range T.stepOrder := by rfl

/-- Membership in `Group.RootTower.orders`. -/
@[simp]
theorem mem_orders_iff {T : RootTower.{u}} {p : ℕ} :
    p ∈ T.orders ↔ ∃ i : Fin T.height, T.stepOrder i = p := Iff.rfl

/-- The order set of every root tower is finite. -/
theorem finite_orders (T : RootTower.{u}) : T.orders.Finite :=
  Set.finite_range T.stepOrder

/-- Every order in a root tower is strictly greater than $1$. -/
theorem one_lt_of_mem_orders {T : RootTower.{u}} {p : ℕ} (hp : p ∈ T.orders) : 1 < p := by
  obtain ⟨i, rfl⟩ := hp
  exact T.one_lt_stepOrder i

/-- The canonical step inclusion $G_i \hookrightarrow G_{i+1}$ induced by `leftEquiv i` and
`(step i).jA`. -/
def stepInclusion (T : RootTower.{u}) (i : Fin T.height) :
    T.level i.castSucc →* T.level i.succ :=
  (T.step i).jA.comp (T.leftEquiv i).toMonoidHom

/-- Definitional unfolding of `Group.RootTower.stepInclusion`. -/
theorem stepInclusion_def (T : RootTower.{u}) (i : Fin T.height) :
    T.stepInclusion i = (T.step i).jA.comp (T.leftEquiv i).toMonoidHom := by rfl

/-- Evaluation of `Group.RootTower.stepInclusion`. -/
@[simp]
theorem stepInclusion_apply (T : RootTower.{u}) (i : Fin T.height) (x : T.level i.castSucc) :
    T.stepInclusion i x = (T.step i).jA (T.leftEquiv i x) := by rfl

/-- Each step inclusion $G_i \hookrightarrow G_{i+1}$ in a root tower is injective. -/
theorem injective_stepInclusion (T : RootTower.{u}) (i : Fin T.height) :
    Function.Injective (T.stepInclusion i) := by
  have ham := isAmalgamatedSplitting_iff.mp (T.step i).isAmalgamated
  exact (ham.1.injective_left ham.2.1 ham.2.2.1).comp (T.leftEquiv i).injective

private def floorToLevelAux (T : RootTower.{u}) :
    ∀ (k : ℕ) (hk : k < T.height + 1), T.floor →* T.level ⟨k, hk⟩
  | 0, _ => MonoidHom.id T.floor
  | k + 1, hk =>
      (T.stepInclusion ⟨k, Nat.lt_of_succ_lt_succ hk⟩).comp
        (floorToLevelAux T k (Nat.lt_of_succ_lt hk))

/-- The canonical composite inclusion $G_0 \hookrightarrow G_k$ from the floor to level $k$. -/
def floorToLevel (T : RootTower.{u}) (k : Fin (T.height + 1)) : T.floor →* T.level k :=
  floorToLevelAux T k.1 k.2

/-- The floor-to-level inclusion at level $0$ is the identity homomorphism. -/
@[simp]
theorem floorToLevel_zero (T : RootTower.{u}) :
    T.floorToLevel 0 = MonoidHom.id T.floor := by rfl

/-- Inductive step for `floorToLevel`: level $i + 1$ factors through `stepInclusion i`. -/
@[simp]
theorem floorToLevel_succ (T : RootTower.{u}) (i : Fin T.height) :
    T.floorToLevel i.succ = (T.stepInclusion i).comp (T.floorToLevel i.castSucc) := by rfl

/-- Every floor-to-level homomorphism $G_0 \to^* G_k$ is injective. -/
theorem injective_floorToLevel (T : RootTower.{u}) (k : Fin (T.height + 1)) :
    Function.Injective (T.floorToLevel k) := by
  induction k using Fin.induction with
  | zero =>
      rw [floorToLevel_zero]
      exact Function.injective_id
  | succ i ih =>
      rw [floorToLevel_succ]
      exact (T.injective_stepInclusion i).comp ih

/-- The canonical inclusion $G_0 \hookrightarrow G_m$ from the floor to the roof of a root tower. -/
def floorToRoof (T : RootTower.{u}) : T.floor →* T.roof :=
  T.floorToLevel (Fin.last T.height)

/-- Definitional unfolding of `Group.RootTower.floorToRoof`. -/
theorem floorToRoof_def (T : RootTower.{u}) :
    T.floorToRoof = T.floorToLevel (Fin.last T.height) := by rfl

/-- The floor-to-roof homomorphism $G_0 \hookrightarrow G_m$ is injective. -/
theorem injective_floorToRoof (T : RootTower.{u}) :
    Function.Injective T.floorToRoof :=
  T.injective_floorToLevel (Fin.last T.height)

/-- The trivial height-$0$ root tower on a single group $G$, with floor $G$, roof $G$, and empty
order set. -/
@[expose]
def trivial (G : Type u) [Group G] : RootTower.{u} where
  height := 0
  level _ := G
  step i := i.elim0
  leftEquiv i := i.elim0

/-- The height of `Group.RootTower.trivial G` is $0$. -/
@[simp]
theorem height_trivial (G : Type u) [Group G] : (trivial G).height = 0 := by rfl

/-- Every level of `Group.RootTower.trivial G` is $G$. -/
@[simp]
theorem trivial_level (G : Type u) [Group G] (k : Fin ((trivial G).height + 1)) :
    (trivial G).level k = G := by rfl

/-- The floor of `Group.RootTower.trivial G` is $G$. -/
theorem trivial_floor (G : Type u) [Group G] : (trivial G).floor = G := by rfl

/-- The roof of `Group.RootTower.trivial G` is $G$. -/
theorem trivial_roof (G : Type u) [Group G] : (trivial G).roof = G := by rfl

/-- The floor-to-roof homomorphism of `Group.RootTower.trivial G` is the identity on $G$. -/
@[simp]
theorem trivial_floorToRoof (G : Type u) [Group G] :
    (trivial G).floorToRoof = MonoidHom.id G := by rfl

/-- The order set of `Group.RootTower.trivial G` is empty. -/
@[simp]
theorem orders_trivial (G : Type u) [Group G] : (trivial G).orders = ∅ := by
  ext p
  simp only [mem_orders_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i
  exact (height_trivial G ▸ i).elim0

private def pairLevel (A G : Type u) (k : Fin 2) : Type u :=
  match k.1 with
  | 0 => A
  | _ + 1 => G

@[instance_reducible]
private def pairGroup {A G : Type u} [Group A] [Group G] (k : Fin 2) : Group (pairLevel A G k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (Group A)
  | ⟨_ + 1, _⟩ => inferInstanceAs (Group G)

/-- A height-$1$ root tower constructed from a single root splitting $S$ of $G$, with floor $S.A$,
roof $G$, and order set $\{S.\mathrm{order}\}$. -/
def ofRootSplitting {G : Type u} [Group G] (S : RootSplitting.{u} G) : RootTower.{u} where
  height := 1
  level := pairLevel S.A G
  instGroup := pairGroup
  step _ := S
  leftEquiv i := match i with | ⟨0, _⟩ => MulEquiv.refl S.A

/-- The height of `Group.RootTower.ofRootSplitting S` is $1$. -/
@[simp]
theorem height_ofRootSplitting {G : Type u} [Group G] (S : RootSplitting.{u} G) :
    (ofRootSplitting S).height = 1 := by rfl

/-- The order set of `Group.RootTower.ofRootSplitting S` is `{S.order}`. -/
@[simp]
theorem orders_ofRootSplitting {G : Type u} [Group G] (S : RootSplitting.{u} G) :
    (ofRootSplitting S).orders = {S.order} := by
  ext p
  simp only [mem_orders_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨0, by rw [height_ofRootSplitting]; omega⟩, rfl⟩

/-- Canonical isomorphism identifying the floor of `ofRootSplitting S` with `S.A`. -/
noncomputable def ofRootSplittingFloorEquiv {G : Type u} [Group G] (S : RootSplitting.{u} G) :
    (ofRootSplitting S).floor ≃* S.A :=
  MulEquiv.refl S.A

/-- Canonical isomorphism identifying the roof of `ofRootSplitting S` with `G`. -/
noncomputable def ofRootSplittingRoofEquiv {G : Type u} [Group G] (S : RootSplitting.{u} G) :
    (ofRootSplitting S).roof ≃* G :=
  MulEquiv.refl G

/-- Under the floor and roof identifications, the floor-to-roof homomorphism of
`ofRootSplitting S` corresponds to `S.jA`. -/
@[simp]
theorem ofRootSplitting_floorToRoof_apply {G : Type u} [Group G] (S : RootSplitting.{u} G)
    (x : (ofRootSplitting S).floor) :
    ofRootSplittingRoofEquiv S ((ofRootSplitting S).floorToRoof x) =
      S.jA (ofRootSplittingFloorEquiv S x) := by rfl

private def snocGrp (T : RootTower.{u}) (G' : Type u) [Group G']
    (k : Fin (T.height + 1 + 1)) : Σ A : Type u, Group A :=
  if hk : k.1 < T.height + 1 then ⟨T.level ⟨k.1, hk⟩, T.instGroup ⟨k.1, hk⟩⟩
  else ⟨G', inferInstance⟩

private instance instGroupSnocGrp (T : RootTower.{u}) (G' : Type u) [Group G']
    (k : Fin (T.height + 1 + 1)) : Group (snocGrp T G' k).1 :=
  (snocGrp T G' k).2

private def sigmaMulEquiv {p q : Σ A : Type u, Group A} (h : p = q) :
    @MulEquiv p.1 q.1 p.2.toMul q.2.toMul := by
  subst h
  exact @MulEquiv.refl p.1 p.2.toMul

private def snocEquivLt (T : RootTower.{u}) {G' : Type u} [Group G']
    (k : Fin (T.height + 1 + 1)) (hk : k.1 < T.height + 1) :
    T.level ⟨k.1, hk⟩ ≃* (snocGrp T G' k).1 := by
  have h : snocGrp T G' k = ⟨T.level ⟨k.1, hk⟩, T.instGroup ⟨k.1, hk⟩⟩ := by
    unfold snocGrp
    simp only [hk, ↓reduceDIte]
  exact sigmaMulEquiv h.symm

private def snocEquivLast (T : RootTower.{u}) {G' : Type u} [Group G']
    (k : Fin (T.height + 1 + 1)) (hk : ¬ k.1 < T.height + 1) :
    G' ≃* (snocGrp T G' k).1 := by
  have h : snocGrp T G' k = ⟨G', inferInstance⟩ := by
    unfold snocGrp
    simp only [hk, ↓reduceDIte]
  exact sigmaMulEquiv h.symm

private def transportRootSplitting {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting.{u} G) : RootSplitting.{u} H where
  A := S.A
  B := S.B
  C := S.C
  groupA := S.groupA
  groupB := S.groupB
  groupC := S.groupC
  iA := S.iA
  iB := S.iB
  jA := e.toMonoidHom.comp S.jA
  jB := e.toMonoidHom.comp S.jB
  isAmalgamated := by
    have ham := isAmalgamatedSplitting_iff.mp S.isAmalgamated
    rw [isAmalgamatedSplitting_iff]
    exact ⟨ham.1.of_mulEquiv (e₀ := MulEquiv.refl S.C) (e₁ := MulEquiv.refl S.A)
        (e₂ := MulEquiv.refl S.B) (e := e) rfl rfl rfl rfl,
      ham.2.1, ham.2.2.1, ham.2.2.2.1, ham.2.2.2.2⟩
  commB := S.commB
  finiteIndex := S.finiteIndex

private theorem order_transportRootSplitting {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting.{u} G) :
    (transportRootSplitting e S).order = S.order := by
  rw [RootSplitting.order_def, RootSplitting.order_def]
  rfl

private def snocStep (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (i : Fin (T.height + 1)) :
    RootSplitting.{u} (snocGrp T G' i.succ).1 :=
  if hi : i.1 < T.height then
    transportRootSplitting (snocEquivLt T i.succ (Nat.succ_lt_succ hi)) (T.step ⟨i.1, hi⟩)
  else
    have hns : ¬ i.succ.1 < T.height + 1 := by
      change ¬ i.1 + 1 < T.height + 1
      omega
    transportRootSplitting (snocEquivLast T i.succ hns) S

private def snocStepLeftEquivLt (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (i : Fin (T.height + 1)) (hi : i.1 < T.height) :
    (T.step ⟨i.1, hi⟩).A ≃* (snocStep T S i).A := by
  have hS : snocStep T S i =
      transportRootSplitting (snocEquivLt T i.succ (Nat.succ_lt_succ hi)) (T.step ⟨i.1, hi⟩) := by
    unfold snocStep
    simp only [hi, ↓reduceDIte]
  have h : (⟨(snocStep T S i).A, (snocStep T S i).groupA⟩ : Σ A : Type u, Group A) =
      ⟨(T.step ⟨i.1, hi⟩).A, (T.step ⟨i.1, hi⟩).groupA⟩ := by
    rw [hS]
    rfl
  exact (sigmaMulEquiv h).symm

private def snocStepLeftEquivLast (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (i : Fin (T.height + 1)) (hi : ¬ i.1 < T.height) :
    S.A ≃* (snocStep T S i).A := by
  have hns : ¬ i.succ.1 < T.height + 1 := by
    change ¬ i.1 + 1 < T.height + 1
    omega
  have hS : snocStep T S i = transportRootSplitting (snocEquivLast T i.succ hns) S := by
    unfold snocStep
    simp only [hi, ↓reduceDIte]
  have h : (⟨(snocStep T S i).A, (snocStep T S i).groupA⟩ : Σ A : Type u, Group A) =
      ⟨S.A, S.groupA⟩ := by
    rw [hS]
    rfl
  exact (sigmaMulEquiv h).symm

/-- Extend a root tower $T$ of height $m$ by adjoining a root splitting $S$ of $G'$ whose left
factor is identified with `T.roof` via $e : T.\mathrm{roof} \simeq^* S.A$. -/
def snoc (T : RootTower.{u}) {G' : Type u} [Group G'] (S : RootSplitting.{u} G')
    (e : T.roof ≃* S.A) : RootTower.{u} where
  height := T.height + 1
  level k := (snocGrp T G' k).1
  instGroup k := (snocGrp T G' k).2
  step := snocStep T S
  leftEquiv i :=
    if hi : i.1 < T.height then
      let e1 : (snocGrp T G' i.castSucc).1 ≃* T.level ⟨i.1, Nat.lt_succ_of_lt hi⟩ :=
        (snocEquivLt T i.castSucc (Nat.lt_succ_of_lt hi)).symm
      let e2 : T.level ⟨i.1, Nat.lt_succ_of_lt hi⟩ ≃* (T.step ⟨i.1, hi⟩).A :=
        T.leftEquiv ⟨i.1, hi⟩
      let e3 : (T.step ⟨i.1, hi⟩).A ≃* (snocStep T S i).A :=
        snocStepLeftEquivLt T S i hi
      (e1.trans e2).trans e3
    else
      have hlast : (⟨i.castSucc.1, i.2⟩ : Fin (T.height + 1)) = Fin.last T.height := by
        ext; change i.1 = T.height; have := i.2; omega
      let e1 : (snocGrp T G' i.castSucc).1 ≃* T.roof :=
        (snocEquivLt T i.castSucc i.2).symm.trans (MulEquiv.cast (M := T.level) hlast)
      let e3 : S.A ≃* (snocStep T S i).A :=
        snocStepLeftEquivLast T S i hi
      (e1.trans e).trans e3

/-- The height of `T.snoc S e` is `T.height + 1`. -/
@[simp]
theorem height_snoc (T : RootTower.{u}) {G' : Type u} [Group G'] (S : RootSplitting.{u} G')
    (e : T.roof ≃* S.A) :
    (T.snoc S e).height = T.height + 1 := by rfl

private theorem stepOrder_snoc_lt (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A) (i : Fin (T.snoc S e).height)
    (hi : i.1 < T.height) :
    (T.snoc S e).stepOrder i = T.stepOrder ⟨i.1, hi⟩ := by
  let i' : Fin (T.height + 1) := ⟨i.1, Nat.lt_of_lt_of_eq i.2 (height_snoc T S e)⟩
  have hS : snocStep T S i' =
      transportRootSplitting (snocEquivLt T i'.succ (Nat.succ_lt_succ hi)) (T.step ⟨i.1, hi⟩) := by
    unfold snocStep
    simp only [i', hi, ↓reduceDIte]
  change (snocStep T S i').order = (T.step ⟨i.1, hi⟩).order
  rw [hS]
  exact order_transportRootSplitting _ _

private theorem stepOrder_snoc_last (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A) (i : Fin (T.snoc S e).height)
    (hi : ¬ i.1 < T.height) :
    (T.snoc S e).stepOrder i = S.order := by
  let i' : Fin (T.height + 1) := ⟨i.1, Nat.lt_of_lt_of_eq i.2 (height_snoc T S e)⟩
  have hns : ¬ i'.succ.1 < T.height + 1 := by
    change ¬ i.1 + 1 < T.height + 1
    omega
  have hS : snocStep T S i' = transportRootSplitting (snocEquivLast T i'.succ hns) S := by
    unfold snocStep
    simp only [i', hi, ↓reduceDIte]
  change (snocStep T S i').order = S.order
  rw [hS]
  exact order_transportRootSplitting _ _

/-- Extending a root tower by a root splitting $S$ inserts `S.order` into the order set. -/
@[simp]
theorem orders_snoc (T : RootTower.{u}) {G' : Type u} [Group G'] (S : RootSplitting.{u} G')
    (e : T.roof ≃* S.A) :
    (T.snoc S e).orders = insert S.order T.orders := by
  ext p
  simp only [mem_orders_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < T.height
    · right
      exact ⟨⟨i.1, hi⟩, (stepOrder_snoc_lt T S e i hi).symm⟩
    · left
      exact stepOrder_snoc_last T S e i hi
  · rintro (rfl | ⟨j, rfl⟩)
    · let ilast : Fin (T.snoc S e).height := ⟨T.height, by rw [height_snoc]; omega⟩
      exact ⟨ilast, stepOrder_snoc_last T S e ilast (Nat.lt_irrefl _)⟩
    · let j' : Fin (T.snoc S e).height := ⟨j.1, by rw [height_snoc]; omega⟩
      exact ⟨j', stepOrder_snoc_lt T S e j' j.2⟩

/-- Canonical isomorphism identifying the floor of `T.snoc S e` with `T.floor`. -/
noncomputable def snocFloorEquiv (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A) :
    (T.snoc S e).floor ≃* T.floor :=
  (snocEquivLt T (G' := G') 0 (Nat.zero_lt_succ T.height)).symm

/-- Canonical isomorphism identifying the roof of `T.snoc S e` with `G'`. -/
noncomputable def snocRoofEquiv (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A) :
    (T.snoc S e).roof ≃* G' :=
  (snocEquivLast T (G' := G') (Fin.last (T.height + 1)) (Nat.lt_irrefl _)).symm

private theorem rootSplitting_jA_sigmaMulEquiv_symm {H : Type u} [Group H]
    (R₁ R₂ : RootSplitting.{u} H) (hR : R₁ = R₂)
    (hA : (⟨R₁.A, R₁.groupA⟩ : Σ A : Type u, Group A) = ⟨R₂.A, R₂.groupA⟩) (a : R₂.A) :
    R₁.jA ((sigmaMulEquiv hA).symm a) = R₂.jA a := by
  subst hR
  rfl

private theorem snocStep_jA_lt (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (i : Fin (T.height + 1)) (hi : i.1 < T.height)
    (a : (T.step ⟨i.1, hi⟩).A) :
    (snocStep T S i).jA (snocStepLeftEquivLt T S i hi a) =
      snocEquivLt T i.succ (Nat.succ_lt_succ hi) ((T.step ⟨i.1, hi⟩).jA a) := by
  have hS : snocStep T S i =
      transportRootSplitting (snocEquivLt T i.succ (Nat.succ_lt_succ hi)) (T.step ⟨i.1, hi⟩) := by
    unfold snocStep
    simp only [hi, ↓reduceDIte]
  unfold snocStepLeftEquivLt
  exact rootSplitting_jA_sigmaMulEquiv_symm (snocStep T S i) _ hS _ a

private theorem snocStep_jA_last (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (i : Fin (T.height + 1)) (hi : ¬ i.1 < T.height)
    (hns : ¬ i.succ.1 < T.height + 1) (a : S.A) :
    (snocStep T S i).jA (snocStepLeftEquivLast T S i hi a) =
      snocEquivLast T i.succ hns (S.jA a) := by
  have hS : snocStep T S i = transportRootSplitting (snocEquivLast T i.succ hns) S := by
    unfold snocStep
    simp only [hi, ↓reduceDIte]
  unfold snocStepLeftEquivLast
  exact rootSplitting_jA_sigmaMulEquiv_symm (snocStep T S i) _ hS _ a

private theorem snoc_floorToLevel_lt (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A)
    (k : Fin (T.height + 1)) (x : (T.snoc S e).floor) :
    (snocEquivLt T (G' := G') k.castSucc k.2).symm ((T.snoc S e).floorToLevel k.castSucc x) =
      T.floorToLevel k (snocFloorEquiv T S e x) := by
  induction k using Fin.induction with
  | zero =>
    rw [floorToLevel_zero]
    change (snocEquivLt T (G' := G') 0 (Nat.zero_lt_succ T.height)).symm
      ((T.snoc S e).floorToLevel 0 x) = _
    rw [floorToLevel_zero]
    rfl
  | succ i ih =>
    have hle : (T.snoc S e).leftEquiv i.castSucc =
        ((snocEquivLt T (G' := G') i.castSucc.castSucc (Nat.lt_succ_of_lt i.2)).symm.trans
          (T.leftEquiv i)).trans (snocStepLeftEquivLt T S i.castSucc i.2) := by
      change (if hi : i.1 < T.height then _ else _) = _
      simp only [i.2, ↓reduceDIte]
      rfl
    change (snocEquivLt T (G' := G') i.castSucc.succ (Nat.succ_lt_succ i.2)).symm
        ((snocStep T S i.castSucc).jA
          ((T.snoc S e).leftEquiv i.castSucc
            ((T.snoc S e).floorToLevel i.castSucc.castSucc x))) =
      (T.step i).jA (T.leftEquiv i (T.floorToLevel i.castSucc (snocFloorEquiv T S e x)))
    rw [hle]
    change (snocEquivLt T (G' := G') i.castSucc.succ (Nat.succ_lt_succ i.2)).symm
        ((snocStep T S i.castSucc).jA
          (snocStepLeftEquivLt T S i.castSucc i.2
            (T.leftEquiv i
              ((snocEquivLt T (G' := G') i.castSucc.castSucc (Nat.lt_succ_of_lt i.2)).symm
                ((T.snoc S e).floorToLevel i.castSucc.castSucc x))))) =
      (T.step i).jA (T.leftEquiv i (T.floorToLevel i.castSucc (snocFloorEquiv T S e x)))
    rw [snocStep_jA_lt, MulEquiv.symm_apply_apply, ih]
    rfl

/-- Under the floor and roof identifications, the floor-to-roof homomorphism of `T.snoc S e`
factors as `S.jA ∘ e ∘ T.floorToRoof`. -/
@[simp]
theorem snoc_floorToRoof_apply (T : RootTower.{u}) {G' : Type u} [Group G']
    (S : RootSplitting.{u} G') (e : T.roof ≃* S.A) (x : (T.snoc S e).floor) :
    snocRoofEquiv T S e ((T.snoc S e).floorToRoof x) =
      S.jA (e (T.floorToRoof (snocFloorEquiv T S e x))) := by
  let i : Fin (T.height + 1) := Fin.last T.height
  have hi : ¬ i.1 < T.height := Nat.lt_irrefl T.height
  have hns : ¬ i.succ.1 < T.height + 1 := Nat.lt_irrefl (T.height + 1)
  have hlast_eq : (⟨i.castSucc.1, i.2⟩ : Fin (T.height + 1)) = Fin.last T.height := by
    ext; rfl
  have hle : (T.snoc S e).leftEquiv i =
      (((snocEquivLt T (G' := G') i.castSucc i.2).symm.trans
        (MulEquiv.cast (M := T.level) hlast_eq)).trans e).trans
        (snocStepLeftEquivLast T S i hi) := by
    change (if h : i.1 < T.height then _ else _) = _
    simp only [hi, ↓reduceDIte]
    rfl
  change (snocEquivLast T (G' := G') i.succ hns).symm
      ((snocStep T S i).jA
        ((T.snoc S e).leftEquiv i
          ((T.snoc S e).floorToLevel i.castSucc x))) =
    S.jA (e (T.floorToLevel (Fin.last T.height) (snocFloorEquiv T S e x)))
  rw [hle]
  change (snocEquivLast T (G' := G') i.succ hns).symm
      ((snocStep T S i).jA
        (snocStepLeftEquivLast T S i hi
          (e ((snocEquivLt T (G' := G') i.castSucc i.2).symm
            ((T.snoc S e).floorToLevel i.castSucc x))))) =
    S.jA (e (T.floorToLevel (Fin.last T.height) (snocFloorEquiv T S e x)))
  rw [snocStep_jA_last T S i hi hns, MulEquiv.symm_apply_apply,
    snoc_floorToLevel_lt T S e (Fin.last T.height) x]

/-- Every positive-height root tower has a roof admitting a root splitting. -/
theorem admitsRootSplitting_roof_of_pos_height (T : RootTower.{u}) (h : 0 < T.height) :
    AdmitsRootSplitting T.roof := by
  rw [admitsRootSplitting_iff]
  let i : Fin T.height := ⟨T.height - 1, Nat.sub_lt h Nat.zero_lt_one⟩
  have hi : i.succ = Fin.last T.height := by
    ext
    change (T.height - 1) + 1 = T.height
    omega
  exact ⟨(T.step i).mapMulEquiv (MulEquiv.cast (M := T.level) hi)⟩

end RootTower

end RootTower

/-! ### 3. Concrete 0-Axiom Witnesses -/

section Witnesses

/-- Positive witness: there exists a group admitting a $1$-branch generalized root splitting of
order $2$. -/
theorem exists_generalizedRootSplitting_order_two :
    ∃ (G : Type) (_ : Group G) (S : GeneralizedRootSplitting.{0} G),
      S.numBranches = 1 ∧ S.orders = {2} := by
  obtain ⟨G, _, S, _, hord⟩ := exists_admitsEssentialRootSplitting_order_two
  exact ⟨G, inferInstance, S.toGeneralizedRootSplitting, rfl, by
    rw [RootSplitting.toGeneralizedRootSplitting_orders, hord]⟩

/-- Positive witness: there exists a height-$1$ root tower with order set $\{2\}$. -/
theorem exists_rootTower_height_one_order_two :
    ∃ T : RootTower.{0}, T.height = 1 ∧ T.orders = {2} := by
  obtain ⟨G, _, S, _, hord⟩ := exists_admitsEssentialRootSplitting_order_two
  exact ⟨RootTower.ofRootSplitting S, rfl, by rw [RootTower.orders_ofRootSplitting, hord]⟩

/-- Negative witness (general): no abelian group is the roof of a positive-height root tower. -/
theorem not_exists_pos_height_rootTower_of_isMulCommutative (G : Type u) [Group G]
    [IsMulCommutative G] :
    ¬ ∃ T : RootTower.{u}, 0 < T.height ∧ Nonempty (T.roof ≃* G) := by
  rintro ⟨T, hpos, ⟨e⟩⟩
  obtain ⟨S⟩ := admitsRootSplitting_iff.mp (T.admitsRootSplitting_roof_of_pos_height hpos)
  exact not_admitsRootSplitting_of_isMulCommutative G
    (admitsRootSplitting_iff.mpr ⟨S.mapMulEquiv e⟩)

/-- Negative witness: `Multiplicative ℤ` is not the roof of any positive-height root tower. -/
theorem not_exists_pos_height_rootTower_multiplicative_int :
    ¬ ∃ T : RootTower.{0}, 0 < T.height ∧ Nonempty (T.roof ≃* Multiplicative ℤ) :=
  not_exists_pos_height_rootTower_of_isMulCommutative (Multiplicative ℤ)

end Witnesses

end Group
