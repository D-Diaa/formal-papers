module

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Voltage Assignments, Derived Cover Graphs, and Cyclic Voltage Connectivity

Reusable theory of group-valued voltage assignments on simple graphs, derived covering
graphs (Gross--Tucker voltage graphs), walk voltage gains, spanning-tree cycle-gain connectivity,
and the prime-order cyclic voltage union bound for simultaneous cover connectivity.

## Main declarations

* **Voltage assignments & derived covers**:
  `SimpleGraph.IsVoltageAssignment`, `SimpleGraph.isVoltageAssignment_def`,
  `SimpleGraph.isVoltageAssignment_iff`, `SimpleGraph.IsVoltageAssignment.mono`,
  `SimpleGraph.IsVoltageAssignment.mul_symm`, `SimpleGraph.IsVoltageAssignment.symm`,
  `SimpleGraph.derivedCover`, `SimpleGraph.derivedCover_adj_iff`, `SimpleGraph.derivedCover_mono`,
  `SimpleGraph.derivedCoverProj`, `SimpleGraph.isStrongCovering_derivedCoverProj`.
* **Preservation of bipartiteness & regularity**:
  `SimpleGraph.derivedCoverNeighborEquiv`, `SimpleGraph.degree_derivedCover`,
  `SimpleGraph.IsBipartite.derivedCover`, `SimpleGraph.IsRegularOfDegree.derivedCover`.
* **Walk voltage gains & fundamental-cycle connectivity**:
  `SimpleGraph.Walk.voltageGain`, `SimpleGraph.Walk.voltageGain_append`,
  `SimpleGraph.Walk.voltageGain_reverse`, `SimpleGraph.Walk.voltageGain_mapLe`,
  `SimpleGraph.Walk.liftDerivedCover`, `SimpleGraph.Walk.reachable_derivedCover`,
  `SimpleGraph.derivedCover_connected_of_spanningTree_cycleGain`,
  `SimpleGraph.not_connected_derivedCover_of_isTree`.
* **Prime-order cyclic voltage union bound**:
  `SimpleGraph.exists_good_cyclic_voltage_family`.
* **Nontrivial positive & negative witnesses**:
  `SimpleGraph.witness_connected_derivedCover_completeGraph_three`,
  `SimpleGraph.witness_not_connected_derivedCover_pathGraph_three`,
  `SimpleGraph.witness_not_isVoltageAssignment_completeGraph_two`,
  `SimpleGraph.witness_not_isBipartite_trivial_derivedCover_completeGraph_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Voltage Assignments and Derived Covers -/

section VoltageCover

variable {V Γ : Type*} [Group Γ]

/-- A function `φ : V → V → Γ` is a **voltage assignment** on a simple graph `B` if reversing any
edge of `B` inverts the assigned group element: `φ v u = (φ u v)⁻¹` whenever `B.Adj u v`. -/
def IsVoltageAssignment (B : SimpleGraph V) (φ : V → V → Γ) : Prop :=
  ∀ ⦃u v : V⦄, B.Adj u v → φ v u = (φ u v)⁻¹

/-- Definitional expansion of `SimpleGraph.IsVoltageAssignment`. -/
lemma isVoltageAssignment_def (B : SimpleGraph V) (φ : V → V → Γ) :
    B.IsVoltageAssignment φ = (∀ ⦃u v : V⦄, B.Adj u v → φ v u = (φ u v)⁻¹) := rfl

/-- Logical characterization of `SimpleGraph.IsVoltageAssignment`. -/
@[simp, grind =]
lemma isVoltageAssignment_iff {B : SimpleGraph V} {φ : V → V → Γ} :
    B.IsVoltageAssignment φ ↔ ∀ ⦃u v : V⦄, B.Adj u v → φ v u = (φ u v)⁻¹ := Iff.rfl

/-- Voltage assignments restrict monotonically to spanning subgraphs. -/
theorem IsVoltageAssignment.mono {S B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) (hS : S ≤ B) : S.IsVoltageAssignment φ :=
  fun _ _ hadj ↦ hφ (hS hadj)

/-- On an edge `B.Adj u v`, a voltage assignment satisfies `φ u v * φ v u = 1`. -/
lemma IsVoltageAssignment.mul_symm {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) {u v : V} (h : B.Adj u v) : φ u v * φ v u = 1 := by
  rw [hφ h, mul_inv_cancel]

/-- Symmetry form of `SimpleGraph.IsVoltageAssignment`: `B.Adj u v` implies `φ u v = (φ v u)⁻¹`. -/
lemma IsVoltageAssignment.symm {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) {u v : V} (h : B.Adj u v) : φ u v = (φ v u)⁻¹ :=
  hφ h.symm

/-- The **derived cover** (Gross--Tucker voltage graph) of `B` associated to a voltage assignment
`φ : V → V → Γ`, with vertex set `V × Γ` and `(u, g)` adjacent to `(v, h)` iff `B.Adj u v` and
`h = g * φ u v`. -/
def derivedCover (B : SimpleGraph V) (φ : V → V → Γ) (hφ : B.IsVoltageAssignment φ) :
    SimpleGraph (V × Γ) where
  Adj x y := B.Adj x.1 y.1 ∧ y.2 = x.2 * φ x.1 y.1
  symm := ⟨by
    rintro ⟨u, g⟩ ⟨v, h⟩ ⟨huv, heq⟩
    dsimp at huv heq
    rw [heq]
    refine ⟨huv.symm, ?_⟩
    dsimp
    rw [hφ huv, mul_assoc, mul_inv_cancel, mul_one]⟩
  loopless := ⟨by rintro ⟨u, g⟩ ⟨huu, _⟩; exact B.loopless.irrefl u huu⟩

/-- Adjacency characterization for `SimpleGraph.derivedCover`. -/
@[simp, grind =]
lemma derivedCover_adj_iff {B : SimpleGraph V} {φ : V → V → Γ} (hφ : B.IsVoltageAssignment φ)
    {u v : V} {g h : Γ} :
    (B.derivedCover φ hφ).Adj (u, g) (v, h) ↔ B.Adj u v ∧ h = g * φ u v := Iff.rfl

instance instDecidableRelDerivedCoverAdj {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) [DecidableRel B.Adj] [DecidableEq Γ] :
    DecidableRel (B.derivedCover φ hφ).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (B.Adj x.1 y.1 ∧ y.2 = x.2 * φ x.1 y.1))

/-- Derived covers are monotone with respect to spanning subgraphs. -/
theorem derivedCover_mono {S B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) (hS : S ≤ B) :
    S.derivedCover φ (hφ.mono hS) ≤ B.derivedCover φ hφ :=
  fun _ _ hadj ↦ ⟨hS hadj.1, hadj.2⟩

/-- The canonical projection homomorphism `Prod.fst : V × Γ → V` from `B.derivedCover φ hφ` to
the base graph `B`. -/
def derivedCoverProj (B : SimpleGraph V) (φ : V → V → Γ) (hφ : B.IsVoltageAssignment φ) :
    (B.derivedCover φ hφ) →g B where
  toFun := Prod.fst
  map_rel' h := h.1

@[simp]
lemma derivedCoverProj_apply (B : SimpleGraph V) (φ : V → V → Γ)
    (hφ : B.IsVoltageAssignment φ) (x : V × Γ) :
    B.derivedCoverProj φ hφ x = x.1 := rfl

/-- The canonical projection `Prod.fst : V × Γ → V` from `B.derivedCover φ hφ` to `B` is a strong
covering map. -/
theorem isStrongCovering_derivedCoverProj (B : SimpleGraph V) (φ : V → V → Γ)
    (hφ : B.IsVoltageAssignment φ) :
    PaperLib.SimpleGraph.IsStrongCovering (B.derivedCover φ hφ) B Prod.fst := by
  refine ⟨fun _ _ h ↦ h.1, fun ⟨u, g⟩ v huv ↦ ?_⟩
  refine ⟨(v, g * φ u v), ⟨⟨huv, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨w, h⟩ ⟨⟨_, hw2⟩, hwfst⟩
  dsimp at hwfst
  subst hwfst
  exact Prod.ext rfl hw2

/-- Every derived cover of a bipartite graph is bipartite. -/
theorem IsBipartite.derivedCover {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) (hB : B.IsBipartite) :
    (B.derivedCover φ hφ).IsBipartite := by
  obtain ⟨c⟩ := hB
  exact ⟨c.comp (B.derivedCoverProj φ hφ)⟩

/-- Canonical bijection between the neighbor set of `(u, g)` in `B.derivedCover φ hφ` and the
neighbor set of `u` in `B`. -/
def derivedCoverNeighborEquiv (B : SimpleGraph V) (φ : V → V → Γ)
    (hφ : B.IsVoltageAssignment φ) (u : V) (g : Γ) :
    (B.derivedCover φ hφ).neighborSet (u, g) ≃ B.neighborSet u where
  toFun x := ⟨x.1.1, x.2.1⟩
  invFun v := ⟨(v.1, g * φ u v.1), ⟨v.2, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨v, h⟩, hadj⟩
    have h2 : h = g * φ u v := hadj.2
    subst h2
    rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩
    rfl

/-- Every vertex `(u, g)` in `B.derivedCover φ hφ` has the same degree as `u` in `B`. -/
theorem degree_derivedCover [Fintype V] [Fintype Γ] [DecidableEq Γ]
    {B : SimpleGraph V} [DecidableRel B.Adj] {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) (u : V) (g : Γ) :
    (B.derivedCover φ hφ).degree (u, g) = B.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (B.derivedCoverNeighborEquiv φ hφ u g)

/-- Regularity of degree `d` is preserved by derived covers. -/
theorem IsRegularOfDegree.derivedCover [Fintype V] [Fintype Γ] [DecidableEq Γ]
    {B : SimpleGraph V} [DecidableRel B.Adj] {φ : V → V → Γ} (hφ : B.IsVoltageAssignment φ)
    {d : ℕ} (hreg : B.IsRegularOfDegree d) :
    (B.derivedCover φ hφ).IsRegularOfDegree d := fun ⟨u, g⟩ ↦ by
  rw [degree_derivedCover hφ u g, hreg.degree_eq u]

end VoltageCover

/-! ### 2. Walk Voltage Gains and Fundamental-Cycle Connectivity -/

section WalkVoltageGain

variable {V Γ : Type*} [Group Γ]

/-- The **voltage gain** of a walk `p : B.Walk u v` along `φ : V → V → Γ`, obtained by
multiplying the edge voltages from left to right along `p`. -/
def Walk.voltageGain {B : SimpleGraph V} (φ : V → V → Γ) :
    ∀ {u v : V}, B.Walk u v → Γ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ q => φ u v * q.voltageGain φ

@[simp]
lemma Walk.voltageGain_nil {B : SimpleGraph V} (φ : V → V → Γ) (u : V) :
    (.nil : B.Walk u u).voltageGain φ = 1 := rfl

@[simp]
lemma Walk.voltageGain_cons {B : SimpleGraph V} (φ : V → V → Γ) {u v w : V}
    (h : B.Adj u v) (q : B.Walk v w) :
    (Walk.cons h q).voltageGain φ = φ u v * q.voltageGain φ := rfl

/-- Voltage gains are multiplicative under walk concatenation. -/
theorem Walk.voltageGain_append {B : SimpleGraph V} (φ : V → V → Γ) {u v w : V}
    (p : B.Walk u v) (q : B.Walk v w) :
    (p.append q).voltageGain φ = p.voltageGain φ * q.voltageGain φ := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

/-- Reversing a walk inverts its voltage gain whenever `φ` is a voltage assignment on `B`. -/
theorem Walk.voltageGain_reverse {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) {u v : V} (p : B.Walk u v) :
    p.reverse.voltageGain φ = (p.voltageGain φ)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, Walk.voltageGain_append, ih]
    simp [hφ h, mul_inv_rev]

/-- Mapping a walk along a subgraph inclusion preserves its voltage gain. -/
@[simp]
theorem Walk.voltageGain_mapLe {S B : SimpleGraph V} (hS : S ≤ B) (φ : V → V → Γ)
    {u v : V} (p : S.Walk u v) :
    (p.mapLe hS).voltageGain φ = p.voltageGain φ := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- Explicit walk lift in `B.derivedCover φ hφ` starting at `(u, g)` and ending at
`(v, g * p.voltageGain φ)`. -/
def Walk.liftDerivedCover {B : SimpleGraph V} {φ : V → V → Γ} (hφ : B.IsVoltageAssignment φ) :
    ∀ {u v : V} (p : B.Walk u v) (g : Γ),
      (B.derivedCover φ hφ).Walk (u, g) (v, g * p.voltageGain φ)
  | u, _, .nil, g => Walk.nil.copy rfl (by simp)
  | u, _, .cons (v := w) h q, g =>
    (Walk.cons ((B.derivedCover_adj_iff hφ).mpr ⟨h, rfl⟩)
      (q.liftDerivedCover hφ (g * φ u w))).copy rfl (by simp [mul_assoc])

/-- Every walk `p : B.Walk u v` lifts to reachability from `(u, g)` to `(v, g * p.voltageGain φ)`
in `B.derivedCover φ hφ`. -/
theorem Walk.reachable_derivedCover {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) {u v : V} (p : B.Walk u v) (g : Γ) :
    (B.derivedCover φ hφ).Reachable (u, g) (v, g * p.voltageGain φ) :=
  ⟨p.liftDerivedCover hφ g⟩

private lemma reachable_derivedCover_zpow {B : SimpleGraph V} {φ : V → V → Γ}
    (hφ : B.IsVoltageAssignment φ) {u₀ : V} (w : B.Walk u₀ u₀) :
    ∀ m : ℤ, (B.derivedCover φ hφ).Reachable (u₀, 1) (u₀, (w.voltageGain φ) ^ m) := by
  let c := w.voltageGain φ
  have hpos : ∀ n : ℕ, (B.derivedCover φ hφ).Reachable (u₀, 1) (u₀, c ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact ih.trans (w.reachable_derivedCover hφ (c ^ n))
  have hneg : ∀ n : ℕ, (B.derivedCover φ hφ).Reachable (u₀, 1) (u₀, (c⁻¹) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hstep := w.reverse.reachable_derivedCover hφ ((c⁻¹) ^ n)
      rw [w.voltageGain_reverse hφ] at hstep
      exact ih.trans hstep
  intro m
  cases m with
  | ofNat n => simpa using hpos n
  | negSucc n => simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

/-- **Fundamental-cycle connectivity criterion**: if `T ≤ B` is a spanning tree, `B.Adj u₀ v₀`
is an edge, and `p : T.Walk v₀ u₀` is a tree walk such that the closed-walk voltage gain
`c := φ u₀ v₀ * p.voltageGain φ` generates `Γ`, then `B.derivedCover φ hφ` is connected. -/
theorem derivedCover_connected_of_spanningTree_cycleGain
    {B T : SimpleGraph V} {φ : V → V → Γ} (hφ : B.IsVoltageAssignment φ)
    (hTle : T ≤ B) (hT : T.IsTree) {u₀ v₀ : V} (hadj : B.Adj u₀ v₀) (p : T.Walk v₀ u₀)
    (hgen : Subgroup.zpowers (φ u₀ v₀ * p.voltageGain φ) = ⊤) :
    (B.derivedCover φ hφ).Connected := by
  have hne : Nonempty (V × Γ) := ⟨(u₀, 1)⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hbase : ∀ z : V × Γ, (B.derivedCover φ hφ).Reachable (u₀, 1) z from
    (hbase x).symm.trans (hbase y)
  rintro ⟨v, h⟩
  obtain ⟨q⟩ := hT.connected u₀ v
  let qB : B.Walk u₀ v := q.mapLe hTle
  let k : Γ := h * (qB.voltageGain φ)⁻¹
  have hk : k ∈ Subgroup.zpowers (φ u₀ v₀ * p.voltageGain φ) := by
    rw [hgen]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hk
  let w : B.Walk u₀ u₀ := Walk.cons hadj (p.mapLe hTle)
  have hw : w.voltageGain φ = φ u₀ v₀ * p.voltageGain φ := by simp [w]
  have hstep1 : (B.derivedCover φ hφ).Reachable (u₀, 1) (u₀, k) := by
    rw [← hm, ← hw]
    exact reachable_derivedCover_zpow hφ w m
  have hstep2 : (B.derivedCover φ hφ).Reachable (u₀, k) (v, h) := by
    simpa [k, mul_assoc] using qB.reachable_derivedCover hφ k
  exact hstep1.trans hstep2

/-- Every derived cover of a tree by a nontrivial group is disconnected: fixing a root `r`, the
unique-path potential separates the fibres. -/
theorem not_connected_derivedCover_of_isTree [Nontrivial Γ] {T : SimpleGraph V}
    {φ : V → V → Γ} (hφ : T.IsVoltageAssignment φ) (hT : T.IsTree) :
    ¬ (T.derivedCover φ hφ).Connected := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : Γ)
  let pot : V → Γ := fun v ↦ (hT.existsUnique_path r v).choose.voltageGain φ
  have hpot : ∀ ⦃u v : V⦄, T.Adj u v → pot v = pot u * φ u v := by
    intro u v huv
    let pu := (hT.existsUnique_path r u).choose
    let pv := (hT.existsUnique_path r v).choose
    have hpu : pu.IsPath := (hT.existsUnique_path r u).choose_spec.1
    have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
    by_cases hu : u ∈ pv.support
    · have hpveq : pv = pu.concat huv := hT.isAcyclic.path_concat hpu hpv huv hu
      change pv.voltageGain φ = pu.voltageGain φ * φ u v
      rw [hpveq, Walk.concat_eq_append, Walk.voltageGain_append]
      simp
    · have hpueq : pu = pv.concat huv.symm := hT.isAcyclic.path_concat hpv hpu huv.symm
        (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpu hpv huv hu)
      change pv.voltageGain φ = pu.voltageGain φ * φ u v
      rw [hpueq, Walk.concat_eq_append, Walk.voltageGain_append]
      simp [mul_assoc, hφ huv.symm]
  have hinv : ∀ ⦃x y : V × Γ⦄, (T.derivedCover φ hφ).Reachable x y →
      x.2 * (pot x.1)⁻¹ = y.2 * (pot y.1)⁻¹ := by
    intro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rcases a with ⟨u, g⟩
      rcases b with ⟨v, h⟩
      rcases hab with ⟨huv, hveq⟩
      dsimp at huv hveq
      subst hveq
      have heq : g * (pot u)⁻¹ = (g * φ u v) * (pot v)⁻¹ := by
        rw [hpot huv, mul_inv_rev, ← mul_assoc, mul_assoc g (φ u v), mul_inv_cancel, mul_one]
      exact heq.trans ih
  intro hconn
  have hreach := hinv (hconn (r, 1) (r, g₀))
  simp only [one_mul] at hreach
  have h1g : (1 : Γ) * (pot r)⁻¹ = g₀ * (pot r)⁻¹ := by
    simpa only [one_mul] using hreach
  exact hg₀ (mul_right_cancel h1g).symm

end WalkVoltageGain

/-! ### 3. Prime-Order Cyclic Voltage Union Bound -/

section UnionBound

private lemma voltageGain_eq_of_avoid_edge {V Γ : Type*} [Group Γ]
    {T : SimpleGraph V} {φ₁ φ₂ : V → V → Γ}
    (hagree : ∀ ⦃a b : V⦄, T.Adj a b → φ₁ a b = φ₂ a b)
    {u v : V} (p : T.Walk u v) :
    p.voltageGain φ₁ = p.voltageGain φ₂ := by
  induction p with
  | nil => simp
  | cons hadj q ih => simp [hagree hadj, ih]

/-- **Prime-order cyclic voltage union bound**: given a finite base graph `B` on a finite vertex
type `V`, a family `S : ι → SimpleGraph V` of connected, non-acyclic spanning subgraphs with
`S i ≤ B`, and a prime `p > Fintype.card ι`, there exists a `Multiplicative (ZMod p)`-valued
voltage assignment `φ` on `B` making every derived cover `(S i).derivedCover φ _` connected
simultaneously. -/
theorem exists_good_cyclic_voltage_family
    {V ι : Type*} [Finite V] [Fintype ι]
    (B : SimpleGraph V) (S : ι → SimpleGraph V)
    (hle : ∀ i, S i ≤ B) (hconn : ∀ i, (S i).Connected)
    (hnotacyc : ∀ i, ¬ (S i).IsAcyclic)
    (p : ℕ) [hp : Fact p.Prime] (hcard : Fintype.card ι < p) :
    ∃ (φ : V → V → Multiplicative (ZMod p)) (hφ : B.IsVoltageAssignment φ),
      ∀ i, ((S i).derivedCover φ (hφ.mono (hle i))).Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Γ := Multiplicative (ZMod p)
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcardΓ : Fintype.card Γ = p := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hnatCardΓ : Nat.card Γ = p := by
    rw [Nat.card_eq_fintype_card, hcardΓ]
  let rk : V → ℕ := fun v ↦ (Fintype.equivFin V v).val
  have hrk_inj : Function.Injective rk := fun a b hab ↦
    (Fintype.equivFin V).injective (Fin.ext hab)
  let voltageOf (ψ : B.edgeFinset → Γ) (u v : V) : Γ :=
    if h : s(u, v) ∈ B.edgeFinset then
      if rk u < rk v then ψ ⟨s(u, v), h⟩ else (ψ ⟨s(u, v), h⟩)⁻¹
    else 1
  have hvoltageOf : ∀ ψ, B.IsVoltageAssignment (voltageOf ψ) := by
    intro ψ u v huv
    have hmem1 : s(u, v) ∈ B.edgeFinset := mem_edgeFinset.mpr huv
    have hmem2 : s(v, u) ∈ B.edgeFinset := mem_edgeFinset.mpr huv.symm
    have hne : rk u ≠ rk v := fun h ↦ huv.ne (hrk_inj h)
    have heq : (⟨s(v, u), hmem2⟩ : B.edgeFinset) = ⟨s(u, v), hmem1⟩ :=
      Subtype.ext Sym2.eq_swap
    dsimp [voltageOf]
    rw [dite_eq_left hmem1, dite_eq_left hmem2, heq]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)]
    · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt, inv_inv]
  have htree_edge : ∀ i : ι, ∃ (T : SimpleGraph V) (u₀ v₀ : V),
      T ≤ S i ∧ T.IsTree ∧ (S i).Adj u₀ v₀ ∧ ¬ T.Adj u₀ v₀ := by
    intro i
    obtain ⟨T, hTS, hT⟩ := (hconn i).exists_isTree_le
    have hnot : ¬ S i ≤ T := fun hST ↦ hnotacyc i (hT.isAcyclic.anti hST)
    rw [le_iff_adj] at hnot
    push Not at hnot
    obtain ⟨u₀, v₀, hadj, hnadj⟩ := hnot
    exact ⟨T, u₀, v₀, hTS, hT, hadj, hnadj⟩
  choose T u₀ v₀ hTS hT hu₀v₀ hnotT using htree_edge
  let e₀ : ι → B.edgeFinset := fun i ↦ ⟨s(u₀ i, v₀ i), mem_edgeFinset.mpr (hle i (hu₀v₀ i))⟩
  let walk₀ : ∀ i : ι, (T i).Walk (v₀ i) (u₀ i) := fun i ↦
    ((hT i).connected (v₀ i) (u₀ i)).some
  let bad (i : ι) : Finset (B.edgeFinset → Γ) :=
    Finset.univ.filter fun ψ ↦
      voltageOf ψ (u₀ i) (v₀ i) * (walk₀ i).voltageGain (voltageOf ψ) = 1
  have hbad_le : ∀ i : ι, p * (bad i).card ≤ Fintype.card (B.edgeFinset → Γ) := by
    intro i
    let E' : Finset B.edgeFinset := Finset.univ.erase (e₀ i)
    let rest (ψ : bad i) (e : E') : Γ := ψ.1 e.1
    have hrest_inj : Function.Injective rest := by
      rintro ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩ hreq
      have hψ₁' : voltageOf ψ₁ (u₀ i) (v₀ i) * (walk₀ i).voltageGain (voltageOf ψ₁) = 1 :=
        (Finset.mem_filter.mp hψ₁).2
      have hψ₂' : voltageOf ψ₂ (u₀ i) (v₀ i) * (walk₀ i).voltageGain (voltageOf ψ₂) = 1 :=
        (Finset.mem_filter.mp hψ₂).2
      have hagree_off : ∀ e : B.edgeFinset, e ≠ e₀ i → ψ₁ e = ψ₂ e := fun e he ↦
        congrFun hreq ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩⟩
      have hagree_T : ∀ ⦃a b : V⦄, (T i).Adj a b → voltageOf ψ₁ a b = voltageOf ψ₂ a b := by
        intro a b hab
        have hmemB : s(a, b) ∈ B.edgeFinset := mem_edgeFinset.mpr (hle i (hTS i hab))
        have hne_e₀ : (⟨s(a, b), hmemB⟩ : B.edgeFinset) ≠ e₀ i := by
          intro h
          have hs : s(a, b) = s(u₀ i, v₀ i) := congrArg Subtype.val h
          have : (T i).Adj (u₀ i) (v₀ i) := by
            rw [← mem_edgeSet, ← hs, mem_edgeSet]
            exact hab
          exact hnotT i this
        dsimp [voltageOf]
        rw [dite_eq_left hmemB, dite_eq_left hmemB, hagree_off _ hne_e₀]
      have hgain_eq : (walk₀ i).voltageGain (voltageOf ψ₁) =
          (walk₀ i).voltageGain (voltageOf ψ₂) :=
        voltageGain_eq_of_avoid_edge hagree_T (walk₀ i)
      have hv_eq : voltageOf ψ₁ (u₀ i) (v₀ i) = voltageOf ψ₂ (u₀ i) (v₀ i) := by
        apply mul_right_cancel (b := (walk₀ i).voltageGain (voltageOf ψ₁))
        rw [hψ₁', hgain_eq, hψ₂']
      have he₀_eq : ψ₁ (e₀ i) = ψ₂ (e₀ i) := by
        have hmem0 : s(u₀ i, v₀ i) ∈ B.edgeFinset := (e₀ i).2
        dsimp [voltageOf] at hv_eq
        rw [dite_eq_left hmem0, dite_eq_left hmem0] at hv_eq
        by_cases hlt : rk (u₀ i) < rk (v₀ i)
        · rw [ite_eq_left hlt, ite_eq_left hlt] at hv_eq
          exact hv_eq
        · rw [ite_eq_right hlt, ite_eq_right hlt, inv_inj] at hv_eq
          exact hv_eq
      ext e
      by_cases he : e = e₀ i
      · subst he; exact he₀_eq
      · exact hagree_off e he
    have hcard_bad : (bad i).card ≤ Fintype.card (E' → Γ) := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective rest hrest_inj
    have hcard_fun1 : Fintype.card (E' → Γ) = p ^ Fintype.card E' := by
      rw [Fintype.card_fun, hcardΓ]
    have hcard_sub : Fintype.card E' + 1 = Fintype.card B.edgeFinset := by
      rw [Fintype.card_coe]
      exact Finset.card_erase_add_one (Finset.mem_univ (e₀ i))
    have hcard_fun2 : Fintype.card (B.edgeFinset → Γ) = p ^ Fintype.card B.edgeFinset := by
      rw [Fintype.card_fun, hcardΓ]
    calc p * (bad i).card
        ≤ p * p ^ Fintype.card E' := by
          rw [← hcard_fun1]; exact Nat.mul_le_mul_left p hcard_bad
      _ = p ^ (Fintype.card E' + 1) := by rw [pow_succ']
      _ = Fintype.card (B.edgeFinset → Γ) := by rw [hcard_sub, hcard_fun2]
  have hp_pos : 0 < p := hp.out.pos
  have hdom_pos : 0 < Fintype.card (B.edgeFinset → Γ) := by
    rw [Fintype.card_fun, hcardΓ]
    exact pow_pos hp_pos _
  have hunion_lt : (Finset.univ.biUnion bad).card < Fintype.card (B.edgeFinset → Γ) := by
    have hmul : p * (Finset.univ.biUnion bad).card < p * Fintype.card (B.edgeFinset → Γ) := by
      calc p * (Finset.univ.biUnion bad).card
          ≤ p * ∑ i : ι, (bad i).card :=
            Nat.mul_le_mul_left p (Finset.card_biUnion_le)
        _ = ∑ i : ι, p * (bad i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _i : ι, Fintype.card (B.edgeFinset → Γ) := Finset.sum_le_sum fun i _ ↦ hbad_le i
        _ = Fintype.card ι * Fintype.card (B.edgeFinset → Γ) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ < p * Fintype.card (B.edgeFinset → Γ) :=
            Nat.mul_lt_mul_of_pos_right hcard hdom_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff : (Finset.univ \ Finset.univ.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : Finset.univ ⊆ Finset.univ.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp heq
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨ψ, hψ⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hψ
  refine ⟨voltageOf ψ, hvoltageOf ψ, fun i ↦ ?_⟩
  have hnot_bad : ψ ∉ bad i := fun hmem ↦ hψ.2 ⟨i, Finset.mem_univ i, hmem⟩
  have hc_ne : voltageOf ψ (u₀ i) (v₀ i) * (walk₀ i).voltageGain (voltageOf ψ) ≠ 1 := by
    simpa [bad] using hnot_bad
  have hgen : Subgroup.zpowers
      (voltageOf ψ (u₀ i) (v₀ i) * (walk₀ i).voltageGain (voltageOf ψ)) = ⊤ :=
    zpowers_eq_top_of_prime_card hnatCardΓ hc_ne
  exact derivedCover_connected_of_spanningTree_cycleGain
    ((hvoltageOf ψ).mono (hle i)) (hTS i) (hT i) (hu₀v₀ i) (walk₀ i) hgen

end UnionBound

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def constZMod2Voltage : Fin 3 → Fin 3 → Multiplicative (ZMod 2) :=
  fun u v ↦ if u = v then 1 else Multiplicative.ofAdd (1 : ZMod 2)

private lemma isVoltageAssignment_constZMod2Voltage :
    (completeGraph (Fin 3)).IsVoltageAssignment constZMod2Voltage := by
  intro u v huv
  have hne : u ≠ v := huv
  dsimp [constZMod2Voltage]
  rw [ite_eq_right hne.symm, ite_eq_right hne]
  decide

/-- Positive nontrivial witness: the derived cover of `K₃` by the nontrivial `ZMod 2` voltage
assignment `1` on every edge is connected and 2-regular. -/
theorem witness_connected_derivedCover_completeGraph_three :
    ∃ (φ : Fin 3 → Fin 3 → Multiplicative (ZMod 2))
      (hφ : (completeGraph (Fin 3)).IsVoltageAssignment φ),
      ((completeGraph (Fin 3)).derivedCover φ hφ).Connected ∧
      ((completeGraph (Fin 3)).derivedCover φ hφ).IsRegularOfDegree 2 := by
  refine ⟨constZMod2Voltage, isVoltageAssignment_constZMod2Voltage, ?_, ?_⟩
  · have hTle : pathGraph 3 ≤ completeGraph (Fin 3) := fun u v h ↦ h.ne
    have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
    have hadj : (completeGraph (Fin 3)).Adj 0 2 := by decide
    have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    have hadj12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    let p : (pathGraph 3).Walk 2 0 := Walk.cons hadj12.symm (Walk.cons hadj01.symm .nil)
    have hgen : Subgroup.zpowers (constZMod2Voltage 0 2 * p.voltageGain constZMod2Voltage) = ⊤ := by
      have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hc : constZMod2Voltage 0 2 * p.voltageGain constZMod2Voltage ≠ 1 := by
        simp only [p, Walk.voltageGain_cons, Walk.voltageGain_nil, mul_one, constZMod2Voltage]
        decide
      exact zpowers_eq_top_of_prime_card hcard hc
    exact derivedCover_connected_of_spanningTree_cycleGain
      isVoltageAssignment_constZMod2Voltage hTle hT hadj p hgen
  · have hreg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := by
      simpa using IsRegularOfDegree.top (V := Fin 3)
    exact hreg.derivedCover isVoltageAssignment_constZMod2Voltage

/-- Negative nontrivial witness: every derived cover of the path `P₃` over `Multiplicative (ZMod 2)`
is disconnected (since `P₃` is a tree). -/
theorem witness_not_connected_derivedCover_pathGraph_three :
    ∀ (φ : Fin 3 → Fin 3 → Multiplicative (ZMod 2))
      (hφ : (pathGraph 3).IsVoltageAssignment φ),
      ¬ ((pathGraph 3).derivedCover φ hφ).Connected := fun φ hφ ↦
  not_connected_derivedCover_of_isTree hφ (isTree_pathGraph.mpr (by decide))

/-- Negative nontrivial witness for `IsVoltageAssignment`: an asymmetric map on `Fin 2` into
`Multiplicative (ZMod 3)` fails the voltage skew-symmetry condition on `K₂`. -/
theorem witness_not_isVoltageAssignment_completeGraph_two :
    ∃ φ : Fin 2 → Fin 2 → Multiplicative (ZMod 3),
      ¬ (completeGraph (Fin 2)).IsVoltageAssignment φ := by
  refine ⟨fun u _ ↦ Multiplicative.ofAdd (u.val : ZMod 3), fun h ↦ ?_⟩
  have h10 := h (by decide : (completeGraph (Fin 2)).Adj 0 1)
  revert h10
  decide

/-- Negative nontrivial witness for `IsBipartite`: the trivial derived cover of `K₃` over
`Multiplicative (ZMod 2)` is not bipartite (since `K₃` embeds into it). -/
theorem witness_not_isBipartite_trivial_derivedCover_completeGraph_three :
    ∃ (φ : Fin 3 → Fin 3 → Multiplicative (ZMod 2))
      (hφ : (completeGraph (Fin 3)).IsVoltageAssignment φ),
      ¬ ((completeGraph (Fin 3)).derivedCover φ hφ).IsBipartite := by
  have htriv : (completeGraph (Fin 3)).IsVoltageAssignment
      (fun _ _ ↦ (1 : Multiplicative (ZMod 2))) := fun _ _ _ ↦ by simp
  refine ⟨fun _ _ ↦ 1, htriv, fun ⟨c⟩ ↦ ?_⟩
  have h01 := c.valid (((completeGraph (Fin 3)).derivedCover_adj_iff htriv).mpr ⟨by decide, rfl⟩ :
    ((completeGraph (Fin 3)).derivedCover (fun _ _ ↦ 1) htriv).Adj (0, 1) (1, 1))
  have h12 := c.valid (((completeGraph (Fin 3)).derivedCover_adj_iff htriv).mpr ⟨by decide, rfl⟩ :
    ((completeGraph (Fin 3)).derivedCover (fun _ _ ↦ 1) htriv).Adj (1, 1) (2, 1))
  have h02 := c.valid (((completeGraph (Fin 3)).derivedCover_adj_iff htriv).mpr ⟨by decide, rfl⟩ :
    ((completeGraph (Fin 3)).derivedCover (fun _ _ ↦ 1) htriv).Adj (0, 1) (2, 1))
  have h0 := (c (0, 1)).isLt
  have h1 := (c (1, 1)).isLt
  have h2 := (c (2, 1)).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h02
  omega

end Witnesses

end SimpleGraph
