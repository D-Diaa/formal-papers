module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Height

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.DeriveFintype

/-!
# Finite Poset Depth, Stack-Depth, Boolean Sums, and Combs

Finite poset depth invariants (`Order.IsUpperChain`, `Order.HasBoundedAntichainWidth`,
`Order.posetPointDepth`, `Order.posetDepth`) bridged to `Set.chainHeight`
(`Order.posetPointDepth_cast_eq_chainHeight`, `Order.posetDepth_cast_eq_chainHeight`), antichain
depth layers (`Order.depthLayer`, `Order.layerCard`), $k$-stacks and stack-depth (`Order.HasKStack`,
`Order.stackDepth`), Boolean sums (`Order.IsBooleanSum`), and standard/broken combs
(`Order.CombPoset`, `Order.IsBrokenComb`, `Order.IsBrokenCombRelation`, `Order.BrokenCombPoset`,
`Order.CombPoset.orderIsoBrokenCombPoset`), with nontrivial separation witnesses.

## Main declarations

- `Order.IsUpperChain`, `Order.HasBoundedAntichainWidth`, `StrictMono.card_le_fintype_card`,
  `Order.posetPointDepth`, `Order.posetDepth`, `Order.posetPointDepth_cast_eq_chainHeight`,
  `Order.posetDepth_cast_eq_chainHeight`: upper chains, width bounds, finite poset depths, and
  canonical bridges to `Set.chainHeight`.
- `Order.depthLayer`, `Order.layerCard`, `Order.HasKStack`, `Order.stackDepth`,
  `Order.sum_layerCard_eq_card`, `Order.card_le_of_bounded_width_and_stack`,
  `Order.stack_or_comb_quantitative_dichotomy`: depth layers, stack-depth, and stack bounds.
- `Order.IsBooleanSum`: Boolean sum decompositions of preorders along a linear order.
- `Order.CombPoset`, `Order.IsBrokenComb`, `Order.IsBrokenCombRelation`, `Order.BrokenCombPoset`,
  `Order.isBrokenCombRelation_eq`, `Order.instFactIsBrokenCombRelationEq`,
  `Order.CombPoset.orderIsoBrokenCombPoset`: standard combs, embedded broken combs, abstract broken
  comb partial orders, and the canonical order isomorphism
  `CombPoset n ≃o BrokenCombPoset n (· = ·)`.
-/

@[expose] public section

/-- A strictly monotone map `f : Fin m → P` into a finite partial order has domain length at most
`Fintype.card P`. -/
lemma _root_.StrictMono.card_le_fintype_card {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {f : Fin m → P} (hf : StrictMono f) : m ≤ Fintype.card P := by
  simpa using Fintype.card_le_of_injective f hf.injective

namespace Order

section UpperChainAndWidthPreorder

variable {P : Type*} [Preorder P]

/-- A finite sequence `f : Fin m → P` is an upper chain above `x` if every entry lies above `x` and
`f` is strictly monotone. -/
def IsUpperChain (x : P) {m : ℕ} (f : Fin m → P) : Prop := (∀ i : Fin m, x ≤ f i) ∧ StrictMono f

/-- Definitional characterization of `Order.IsUpperChain`. -/
theorem isUpperChain_def (x : P) {m : ℕ} (f : Fin m → P) :
    IsUpperChain x f ↔ (∀ i : Fin m, x ≤ f i) ∧ StrictMono f := Iff.rfl

/-- Characterization of `Order.IsUpperChain x f` via lower bound `x` and strict monotonicity. -/
@[simp, grind =] lemma isUpperChain_iff (x : P) {m : ℕ} (f : Fin m → P) :
    IsUpperChain x f ↔ (∀ i : Fin m, x ≤ f i) ∧ StrictMono f := Iff.rfl

variable (P) in
/-- A preorder `P` has antichain width at most `w` if every finite antichain `A : Finset P` has
cardinality at most `w`. -/
def HasBoundedAntichainWidth (w : ℕ) : Prop :=
  ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w

variable (P) in
/-- Definitional characterization of `Order.HasBoundedAntichainWidth`. -/
theorem hasBoundedAntichainWidth_def (w : ℕ) :
    HasBoundedAntichainWidth P w ↔ ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w :=
  Iff.rfl

variable (P) in
/-- Characterization of `Order.HasBoundedAntichainWidth P w` via finite antichain cardinality. -/
@[simp, grind =] lemma hasBoundedAntichainWidth_iff (w : ℕ) :
    HasBoundedAntichainWidth P w ↔ ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w :=
  Iff.rfl

end UpperChainAndWidthPreorder

section PosetDepthFinite

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The point depth $d(x)$ of $x$ in a finite partial order $P$ is the supremum of lengths
$m \le |P|$ of upper chains above $x$. -/
noncomputable def posetPointDepth (x : P) : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, IsUpperChain x f}

/-- Definitional characterization of `Order.posetPointDepth`. -/
theorem posetPointDepth_def (x : P) :
    posetPointDepth x = sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, IsUpperChain x f} :=
  rfl

variable (P) in
/-- The depth $d(P)$ of a finite partial order $P$ is the supremum of lengths $m \le |P|$ of
strictly monotone chains in $P$. -/
noncomputable def posetDepth : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f}

variable (P) in
/-- Definitional characterization of `Order.posetDepth`. -/
theorem posetDepth_def :
    posetDepth P = sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f} := rfl

/-- The set of upper-chain lengths defining `Order.posetPointDepth` is nonempty (containing `0`). -/
lemma posetPointDepth_set_nonempty (x : P) :
    {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, IsUpperChain x f}.Nonempty :=
  ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- The set of upper-chain lengths defining `Order.posetPointDepth` is bounded above by `|P|`. -/
lemma posetPointDepth_set_bddAbove (x : P) :
    BddAbove {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, IsUpperChain x f} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

variable (P) in
/-- The set of chain lengths defining `Order.posetDepth` is nonempty (containing `0`). -/
lemma posetDepth_set_nonempty :
    {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f}.Nonempty :=
  ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0⟩

variable (P) in
/-- The set of chain lengths defining `Order.posetDepth` is bounded above by `Fintype.card P`. -/
lemma posetDepth_set_bddAbove :
    BddAbove {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

/-- Every upper chain above `x` of length `m` witnesses `m ≤ posetPointDepth x`. -/
theorem le_posetPointDepth_of_isUpperChain {x : P} {m : ℕ} {f : Fin m → P}
    (hf : IsUpperChain x f) : m ≤ posetPointDepth x :=
  le_csSup (posetPointDepth_set_bddAbove x) ⟨hf.2.card_le_fintype_card, f, hf⟩

/-- The point depth of every element in a finite partial order is at least `1`. -/
theorem one_le_posetPointDepth (x : P) : 1 ≤ posetPointDepth x :=
  le_posetPointDepth_of_isUpperChain ⟨fun _ ↦ le_rfl, Subsingleton.strictMono (fun _ ↦ x)⟩

/-- The point depth of any element is at most the global depth `Order.posetDepth` of `P`. -/
theorem posetPointDepth_le_posetDepth (x : P) : posetPointDepth x ≤ posetDepth P :=
  csSup_le (posetPointDepth_set_nonempty x) fun _ ⟨hm, f, hf⟩ ↦
    le_csSup (posetDepth_set_bddAbove P) ⟨hm, f, hf.2⟩

variable (P) in
/-- The depth of a finite partial order is bounded above by `Fintype.card P`. -/
theorem posetDepth_le_card : posetDepth P ≤ Fintype.card P :=
  csSup_le (posetDepth_set_nonempty P) fun _ hm ↦ hm.1

/-- The point depth of any element in a finite partial order is bounded above by `|P|`. -/
theorem posetPointDepth_le_card (x : P) : posetPointDepth x ≤ Fintype.card P :=
  (posetPointDepth_le_posetDepth x).trans (posetDepth_le_card P)

/-- Point depth is antitone: `x ≤ y` implies `posetPointDepth y ≤ posetPointDepth x`. -/
theorem posetPointDepth_antitone {x y : P} (hxy : x ≤ y) :
    posetPointDepth y ≤ posetPointDepth x :=
  csSup_le (posetPointDepth_set_nonempty y) fun _ ⟨_, _, hf⟩ ↦
    le_posetPointDepth_of_isUpperChain ⟨fun i ↦ hxy.trans (hf.1 i), hf.2⟩

/-- Strict comparability strictly decreases point depth: `x < y` implies
`posetPointDepth y + 1 ≤ posetPointDepth x`. -/
theorem posetPointDepth_strict_anti {x y : P} (hxy : x < y) :
    posetPointDepth y + 1 ≤ posetPointDepth x := by
  rcases Nat.sSup_mem (posetPointDepth_set_nonempty y) (posetPointDepth_set_bddAbove y) with
    ⟨_, f, hf_le, hf_mono⟩
  let g : Fin (posetPointDepth y + 1) → P := Fin.cons x f
  have hg_le : ∀ i, x ≤ g i := Fin.cases le_rfl (fun i ↦ hxy.le.trans (hf_le i))
  refine le_posetPointDepth_of_isUpperChain (f := g) ⟨hg_le, fun i j hij ↦ ?_⟩
  refine Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim)
    (fun j _ ↦ lt_of_lt_of_le hxy (hf_le j)) j) (fun i ↦ Fin.cases
    (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun j h ↦ hf_mono (Fin.succ_lt_succ_iff.mp h)) j) i hij

private lemma exists_strictMono_of_finset_isChain {Q : Type*} [PartialOrder Q] :
    ∀ {k : ℕ} {A : Finset Q}, A.card = k → IsChain (· ≤ ·) (A : Set Q) →
      ∃ f : Fin k → Q, (∀ i, f i ∈ A) ∧ StrictMono f
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, A, hcard, hchain => by
      classical
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have wf : WellFoundedLT {a : Q // a ∈ A} := Finite.to_wellFoundedLT
      obtain ⟨x, hxA, hmin⟩ : ∃ x ∈ A, ∀ y ∈ A, x ≤ y := by
        obtain ⟨⟨x, hxA⟩, hmin⟩ :=
          exists_minimal_of_wellFoundedLT (fun _ : {a : Q // a ∈ A} ↦ True)
            ⟨⟨hne.choose, hne.choose_spec⟩, trivial⟩
        refine ⟨x, hxA, fun y hyA ↦ ?_⟩
        rcases eq_or_ne x y with rfl | hne_xy
        · exact le_rfl
        · exact (hchain hxA hyA hne_xy).elim id
            (fun hyx ↦ hmin.le_of_le (y := ⟨y, hyA⟩) trivial hyx)
      have hcard' : (A.erase x).card = k := by
        have h := Finset.card_erase_of_mem hxA
        omega
      have hchain' : IsChain (· ≤ ·) ((A.erase x : Finset Q) : Set Q) :=
        hchain.mono (fun _ hz ↦ Finset.mem_of_mem_erase hz)
      obtain ⟨g, hgA, hg_mono⟩ := exists_strictMono_of_finset_isChain hcard' hchain'
      refine ⟨Fin.cons x g, Fin.cases hxA (fun i ↦ Finset.mem_of_mem_erase (hgA i)),
        fun i j hij ↦ ?_⟩
      refine Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) j)
        (fun i ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
          (fun j h ↦ hg_mono (Fin.succ_lt_succ_iff.mp h)) j) i hij
      have hgj := Finset.mem_erase.mp (hgA j)
      exact lt_of_le_of_ne (hmin (g j) hgj.2) hgj.1.symm

private lemma chainSup_cast_eq_chainHeight (s : Set P) :
    ((sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i ∈ s) ∧ StrictMono f} : ℕ) :
      ℕ∞) = s.chainHeight (· ≤ ·) := by
  let S : Set ℕ := {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i ∈ s) ∧ StrictMono f}
  have hne : S.Nonempty := ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hbdd : BddAbove S := ⟨Fintype.card P, fun _ hm ↦ hm.1⟩
  refine le_antisymm ?_ ?_
  · rcases Nat.sSup_mem hne hbdd with ⟨_, f, hfs, hf_mono⟩
    have henc : (Set.range f).encard = ((sSup S : ℕ) : ℕ∞) := by
      rw [hf_mono.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [← henc]
    exact Set.encard_le_chainHeight_of_isChain s (Set.range f)
      (Set.range_subset_iff.mpr hfs) hf_mono.monotone.isChain_range
  · obtain ⟨t, hts, ht_enc, ht_chain⟩ := Set.exists_eq_chainHeight_of_finite s (· ≤ ·) s.toFinite
    have ht_fin : t.Finite := s.toFinite.subset hts
    let A : Finset P := ht_fin.toFinset
    have hA_coe : (A : Set P) = t := ht_fin.coe_toFinset
    obtain ⟨f, hfs, hf_mono⟩ :=
      exists_strictMono_of_finset_isChain (A := A) rfl (hA_coe.symm ▸ ht_chain)
    have hm_le : A.card ≤ sSup S :=
      le_csSup hbdd ⟨hf_mono.card_le_fintype_card, f,
        fun i ↦ hts (ht_fin.mem_toFinset.mp (hfs i)), hf_mono⟩
    rw [← ht_enc, ht_fin.encard_eq_coe_toFinset_card]
    exact Nat.cast_le.mpr hm_le

/-- The point depth `Order.posetPointDepth x` cast to `ℕ∞` equals `Set.chainHeight (· ≤ ·)` of the
principal upper set `Set.Ici x`. -/
theorem posetPointDepth_cast_eq_chainHeight (x : P) :
    (posetPointDepth x : ℕ∞) = (Set.Ici x).chainHeight (· ≤ ·) := by
  simpa only [posetPointDepth_def, IsUpperChain, Set.mem_Ici] using
    chainSup_cast_eq_chainHeight (Set.Ici x)

variable (P) in
/-- The global poset depth `Order.posetDepth P` cast to `ℕ∞` equals `Set.chainHeight (· ≤ ·)` of
`Set.univ`. -/
theorem posetDepth_cast_eq_chainHeight :
    (posetDepth P : ℕ∞) = (Set.univ : Set P).chainHeight (· ≤ ·) := by
  have heq : {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f} =
      {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i ∈ (Set.univ : Set P)) ∧
        StrictMono f} := by
    ext m; simp
  rw [posetDepth_def, heq]
  exact chainSup_cast_eq_chainHeight (Set.univ : Set P)

end PosetDepthFinite

section DepthLayersAndStacks

variable {P : Type*} [PartialOrder P] [Fintype P]

variable (P) in
/-- The `d`-th depth layer `{x : P | posetPointDepth x = d}` of a finite partial order `P`. -/
def depthLayer (d : ℕ) : Set P := {x : P | posetPointDepth x = d}

variable (P) in
/-- Definitional characterization of `Order.depthLayer`. -/
theorem depthLayer_def (d : ℕ) : depthLayer P d = {x : P | posetPointDepth x = d} := rfl

/-- An element `x` lies in `Order.depthLayer P d` if and only if `posetPointDepth x = d`. -/
@[simp, grind =] lemma mem_depthLayer_iff {d : ℕ} {x : P} :
    x ∈ depthLayer P d ↔ posetPointDepth x = d := Iff.rfl

variable (P) in
/-- Every depth layer of a finite partial order is an antichain. -/
theorem isAntichain_depthLayer (d : ℕ) : IsAntichain (· ≤ ·) (depthLayer P d) := by
  intro x hx y hy hne hle
  have hstep := posetPointDepth_strict_anti (lt_of_le_of_ne hle hne)
  rw [mem_depthLayer_iff.mp hx, mem_depthLayer_iff.mp hy] at hstep; omega

variable (P) in
/-- The cardinality of the `d`-th depth layer of a finite partial order `P`. -/
noncomputable def layerCard (d : ℕ) : ℕ := Nat.card (depthLayer P d)

variable (P) in
/-- Definitional characterization of `Order.layerCard`. -/
theorem layerCard_def (d : ℕ) : layerCard P d = Nat.card (depthLayer P d) := rfl

variable (P) in
private lemma layerCard_eq_card_filter (d : ℕ) :
    layerCard P d = (Finset.univ.filter (fun x : P ↦ posetPointDepth x = d)).card := by
  let A : Finset P := Finset.univ.filter (fun x : P ↦ posetPointDepth x = d)
  have hA : (A : Set P) = depthLayer P d := by ext x; simp [A, depthLayer]
  have hcard : Nat.card (depthLayer P d) = A.card := by rw [← hA]; exact Nat.card_eq_finsetCard A
  exact (layerCard_def P d).trans hcard

/-- If `P` has antichain width at most `w`, every depth layer has cardinality at most `w`. -/
theorem layerCard_le_of_hasBoundedAntichainWidth {w : ℕ}
    (hw : HasBoundedAntichainWidth P w) (d : ℕ) : layerCard P d ≤ w := by
  classical
  let A : Finset P := Finset.univ.filter (fun x : P ↦ posetPointDepth x = d)
  have hA : (A : Set P) = depthLayer P d := by ext x; simp [A, depthLayer]
  rw [layerCard_eq_card_filter P d]
  exact hw A (hA.symm ▸ isAntichain_depthLayer P d)

variable (P) in
/-- Fiberwise decomposition of `Fintype.card P` as the sum of depth-layer cardinalities over
`0 ≤ d ≤ Fintype.card P`. -/
theorem sum_layerCard_eq_card :
    ∑ d ∈ Finset.range (Fintype.card P + 1), layerCard P d = Fintype.card P := by
  classical
  have hmaps : ∀ x ∈ (Finset.univ : Finset P),
      posetPointDepth x ∈ Finset.range (Fintype.card P + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (posetPointDepth_le_card x))
  calc
    ∑ d ∈ Finset.range (Fintype.card P + 1), layerCard P d
      = ∑ d ∈ Finset.range (Fintype.card P + 1),
          ∑ x ∈ Finset.univ with posetPointDepth x = d, 1 :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [layerCard_eq_card_filter P d, Finset.card_eq_sum_ones]
    _ = ∑ _x ∈ (Finset.univ : Finset P), 1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)
    _ = Fintype.card P := by simp

variable (P) in
/-- A finite partial order `P` has a `k`-stack if there exist `k` distinct depth indices whose
layers each contain at least `2` elements. -/
def HasKStack (k : ℕ) : Prop := ∃ L : Finset ℕ, L.card = k ∧ ∀ d ∈ L, 2 ≤ layerCard P d

variable (P) in
/-- Definitional characterization of `Order.HasKStack`. -/
theorem hasKStack_def (k : ℕ) :
    HasKStack P k ↔ ∃ L : Finset ℕ, L.card = k ∧ ∀ d ∈ L, 2 ≤ layerCard P d := Iff.rfl

/-- Characterization of `Order.HasKStack P k` via existence of `k` depth layers of size `≥ 2`. -/
@[simp, grind =] lemma hasKStack_iff {k : ℕ} :
    HasKStack P k ↔ ∃ L : Finset ℕ, L.card = k ∧ ∀ d ∈ L, 2 ≤ layerCard P d := Iff.rfl

variable (P) in
/-- The stack-depth of a finite partial order `P`: the number of depth layers `d ≤ Fintype.card P`
with `2 ≤ layerCard P d`. -/
noncomputable def stackDepth : ℕ :=
  ((Finset.range (Fintype.card P + 1)).filter (fun d ↦ 2 ≤ layerCard P d)).card

variable (P) in
/-- Definitional characterization of `Order.stackDepth`. -/
theorem stackDepth_def :
    stackDepth P = ((Finset.range (Fintype.card P + 1)).filter (fun d ↦ 2 ≤ layerCard P d)).card :=
  rfl

variable (P) in
/-- Every finite partial order `P` has a `stackDepth P`-stack. -/
theorem hasKStack_stackDepth : HasKStack P (stackDepth P) :=
  ⟨(Finset.range (Fintype.card P + 1)).filter (fun d ↦ 2 ≤ layerCard P d), rfl,
    fun _ hd ↦ (Finset.mem_filter.mp hd).2⟩

end DepthLayersAndStacks

section QuantitativeStackBounds

/-- Quantitative layer-sum upper bound: if `layer d ≤ w` for all `d ≤ D` and at most `s` indices in
`0 ≤ d ≤ D` satisfy `2 ≤ layer d`, then `∑ d ∈ range (D + 1), layer d ≤ (D + 1) + s * w`. -/
theorem card_le_of_bounded_width_and_stack {w s D : ℕ} {layer : ℕ → ℕ}
    (hD : ∀ d, d ≤ D → layer d ≤ w)
    (hs : ((Finset.range (D + 1)).filter (fun d ↦ 2 ≤ layer d)).card ≤ s) :
    ∑ d ∈ Finset.range (D + 1), layer d ≤ (D + 1) + s * w := by
  let R := Finset.range (D + 1); let S := R.filter (fun d ↦ 2 ≤ layer d)
  let U := R.filter (fun d ↦ ¬ (2 ≤ layer d))
  have hpart : ∑ d ∈ Finset.range (D + 1), layer d = ∑ d ∈ S, layer d + ∑ d ∈ U, layer d :=
    (Finset.sum_filter_add_sum_filter_not R (fun d ↦ 2 ≤ layer d) layer).symm
  have hS : ∑ d ∈ S, layer d ≤ s * w := calc
    ∑ d ∈ S, layer d ≤ ∑ _d ∈ S, w := Finset.sum_le_sum fun d hd ↦
      hD d (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1))
    _ = S.card * w := by simp
    _ ≤ s * w := Nat.mul_le_mul_right w hs
  have hU : ∑ d ∈ U, layer d ≤ D + 1 := calc
    ∑ d ∈ U, layer d ≤ ∑ _d ∈ U, 1 := Finset.sum_le_sum fun d hd ↦ by
      have hnot : ¬ (2 ≤ layer d) := (Finset.mem_filter.mp hd).2; omega
    _ = U.card := by simp
    _ ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = D + 1 := Finset.card_range (D + 1)
  omega

/-- Quantitative stack-or-comb dichotomy bound: if `layer d ≤ w` for all `d ≤ D` and the total sum
over `0 ≤ d ≤ D` exceeds `(D + 1) + (k - 1) * w`, then at least `k` indices in `0 ≤ d ≤ D` satisfy
`2 ≤ layer d`. -/
theorem stack_or_comb_quantitative_dichotomy {w k D : ℕ} {layer : ℕ → ℕ}
    (hD : ∀ d, d ≤ D → layer d ≤ w)
    (hcard : (D + 1) + (k - 1) * w < ∑ d ∈ Finset.range (D + 1), layer d) :
    k ≤ ((Finset.range (D + 1)).filter (fun d ↦ 2 ≤ layer d)).card := by
  by_contra hlt
  have hs : ((Finset.range (D + 1)).filter (fun d ↦ 2 ≤ layer d)).card ≤ k - 1 := by omega
  have hle := card_le_of_bounded_width_and_stack hD hs; omega

end QuantitativeStackBounds

section BooleanSum

variable {P : Type*} [Preorder P] {ι : Type*} [LinearOrder ι]

variable (P) in
/-- A preorder `P` is a Boolean sum of blocks `S : ι → Set P` along a linear order `ι` if the
blocks cover `P`, are pairwise disjoint, and satisfy `x < y` whenever `i < j`, `x ∈ S i`, and
`y ∈ S j`. -/
def IsBooleanSum (S : ι → Set P) : Prop :=
  (∀ x : P, ∃ i : ι, x ∈ S i) ∧ Pairwise (Function.onFun Disjoint S) ∧
    ∀ ⦃i j : ι⦄, i < j → ∀ ⦃x y : P⦄, x ∈ S i → y ∈ S j → x < y

variable (P) in
/-- Definitional characterization of `Order.IsBooleanSum`. -/
theorem isBooleanSum_def (S : ι → Set P) :
    IsBooleanSum P S ↔ (∀ x : P, ∃ i : ι, x ∈ S i) ∧ Pairwise (Function.onFun Disjoint S) ∧
      ∀ ⦃i j : ι⦄, i < j → ∀ ⦃x y : P⦄, x ∈ S i → y ∈ S j → x < y := Iff.rfl

variable (P) in
/-- Characterization of `Order.IsBooleanSum P S` via covering, pairwise disjointness, and strict
block ordering. -/
@[simp, grind =] lemma isBooleanSum_iff (S : ι → Set P) :
    IsBooleanSum P S ↔ (∀ x : P, ∃ i : ι, x ∈ S i) ∧ Pairwise (Function.onFun Disjoint S) ∧
      ∀ ⦃i j : ι⦄, i < j → ∀ ⦃x y : P⦄, x ∈ S i → y ∈ S j → x < y := Iff.rfl

/-- Every element of a Boolean sum belongs to some block `S i`. -/
lemma IsBooleanSum.covers {S : ι → Set P} (hB : IsBooleanSum P S) (x : P) : ∃ i : ι, x ∈ S i :=
  hB.1 x

/-- Distinct blocks of a Boolean sum are disjoint. -/
lemma IsBooleanSum.disjoint {S : ι → Set P} (hB : IsBooleanSum P S) :
    Pairwise (Function.onFun Disjoint S) := hB.2.1

/-- Elements in strictly higher-indexed blocks of a Boolean sum lie strictly above elements in
lower-indexed blocks. -/
lemma IsBooleanSum.lt_of_index_lt {S : ι → Set P} (hB : IsBooleanSum P S) {i j : ι} (hij : i < j)
    {x y : P} (hx : x ∈ S i) (hy : y ∈ S j) : x < y := hB.2.2 hij hx hy

/-- Each element of a Boolean sum belongs to a unique block index. -/
theorem IsBooleanSum.index_eq_of_mem {S : ι → Set P} (hB : IsBooleanSum P S) {i j : ι} {x : P}
    (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) hi hj

/-- Comparability `x ≤ y` between elements of blocks `S i` and `S j` in a Boolean sum forces
`i ≤ j`. -/
theorem IsBooleanSum.index_le_of_le {S : ι → Set P} (hB : IsBooleanSum P S) {i j : ι} {x y : P}
    (hx : x ∈ S i) (hy : y ∈ S j) (hxy : x ≤ y) : i ≤ j := by
  by_contra hlt; exact not_lt_of_ge hxy (hB.lt_of_index_lt (lt_of_not_ge hlt) hy hx)

end BooleanSum

section StandardAndBrokenCombs

/-- The standard comb poset `Order.CombPoset n` of size `n`, consisting of `n` spine elements
(`Sum.inl i`) and `n` pairwise incomparable teeth (`Sum.inr i`). -/
@[ext] structure CombPoset (n : ℕ) where
  /-- Underlying sum element (`Sum.inl` for spine, `Sum.inr` for tooth). -/
  val : Fin n ⊕ Fin n
  deriving DecidableEq, Fintype

namespace CombPoset

/-- The `i`-th spine element of `Order.CombPoset n`. -/
def spine {n : ℕ} (i : Fin n) : CombPoset n := ⟨Sum.inl i⟩

/-- The `i`-th tooth element of `Order.CombPoset n`. -/
def tooth {n : ℕ} (i : Fin n) : CombPoset n := ⟨Sum.inr i⟩

@[simp] lemma spine_inj {n : ℕ} {i j : Fin n} : (spine i : CombPoset n) = spine j ↔ i = j :=
  ⟨fun h ↦ by cases h; rfl, congrArg spine⟩

@[simp] lemma tooth_inj {n : ℕ} {i j : Fin n} : (tooth i : CombPoset n) = tooth j ↔ i = j :=
  ⟨fun h ↦ by cases h; rfl, congrArg tooth⟩

@[simp] lemma spine_ne_tooth {n : ℕ} (i j : Fin n) : (spine i : CombPoset n) ≠ tooth j :=
  fun h ↦ by cases h

/-- Partial-order relation on `Order.CombPoset n`: `spine i ≤ spine j ↔ i ≤ j`,
`spine i ≤ tooth j ↔ i ≤ j`, no tooth lies below a spine element, and distinct teeth are
incomparable. -/
def le {n : ℕ} (x y : CombPoset n) : Prop :=
  match x.val, y.val with
  | Sum.inl i, Sum.inl j => i ≤ j
  | Sum.inl i, Sum.inr j => i ≤ j
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr i, Sum.inr j => i = j

/-- Canonical `PartialOrder` structure on `Order.CombPoset n`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (CombPoset n) where
  le := le
  le_refl x := by rcases x with ⟨i | i⟩ <;> [exact le_rfl; rfl]
  le_trans := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ hxy hyz ↦ match x, y, z with
    | .inl _, .inl _, .inl _ | .inl _, .inl _, .inr _ => le_trans hxy hyz
    | .inl _, .inr _, .inr _ => hyz ▸ hxy
    | .inr _, .inr _, .inr _ => hxy.trans hyz
    | .inr _, .inl _, _ => hxy.elim
    | _, .inr _, .inl _ => hyz.elim
  le_antisymm := fun ⟨x⟩ ⟨y⟩ hxy hyx ↦ match x, y with
    | .inl _, .inl _ => CombPoset.ext (congrArg Sum.inl (le_antisymm hxy hyx))
    | .inr _, .inr _ => CombPoset.ext (congrArg Sum.inr hxy)
    | .inl _, .inr _ => hyx.elim
    | .inr _, .inl _ => hxy.elim

@[simp] lemma spine_le_spine_iff {n : ℕ} (i j : Fin n) : spine i ≤ spine j ↔ i ≤ j := Iff.rfl

@[simp] lemma spine_le_tooth_iff {n : ℕ} (i j : Fin n) : spine i ≤ tooth j ↔ i ≤ j := Iff.rfl

@[simp] lemma not_tooth_le_spine {n : ℕ} (i j : Fin n) : ¬ (tooth i ≤ spine j) := id

@[simp] lemma tooth_le_tooth_iff {n : ℕ} (i j : Fin n) : tooth i ≤ tooth j ↔ i = j := Iff.rfl

/-- The teeth of `Order.CombPoset n` form an antichain. -/
theorem isAntichain_teeth (n : ℕ) :
    IsAntichain (· ≤ ·) (Set.range (tooth : Fin n → CombPoset n)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
  exact hne (congrArg tooth ((tooth_le_tooth_iff i j).mp hle))

end CombPoset

/-- Pairs of maps `a b : Fin m → P` form a broken comb of size `m` in a partial order `P` if the
spine `a` is strictly monotone, `a i < b i` for every `i`, and for `i < j` the tooth `b i` and
higher spine element `a j` are incomparable (`¬ b i ≤ a j` and `¬ a j ≤ b i`). -/
def IsBrokenComb (P : Type*) [PartialOrder P] (m : ℕ) (a b : Fin m → P) : Prop :=
  StrictMono a ∧ (∀ i : Fin m, a i < b i) ∧
    (∀ ⦃i j : Fin m⦄, i < j → ¬ b i ≤ a j) ∧ ∀ ⦃i j : Fin m⦄, i < j → ¬ a j ≤ b i

/-- Definitional characterization of `Order.IsBrokenComb`. -/
theorem isBrokenComb_def (P : Type*) [PartialOrder P] (m : ℕ) (a b : Fin m → P) :
    IsBrokenComb P m a b ↔ StrictMono a ∧ (∀ i : Fin m, a i < b i) ∧
      (∀ ⦃i j : Fin m⦄, i < j → ¬ b i ≤ a j) ∧ ∀ ⦃i j : Fin m⦄, i < j → ¬ a j ≤ b i := Iff.rfl

/-- Characterization of `Order.IsBrokenComb P m a b` via spine strict monotonicity, spine-tooth
order, and spine-tooth incomparability. -/
@[simp, grind =] lemma isBrokenComb_iff (P : Type*) [PartialOrder P] (m : ℕ) (a b : Fin m → P) :
    IsBrokenComb P m a b ↔ StrictMono a ∧ (∀ i : Fin m, a i < b i) ∧
      (∀ ⦃i j : Fin m⦄, i < j → ¬ b i ≤ a j) ∧ ∀ ⦃i j : Fin m⦄, i < j → ¬ a j ≤ b i := Iff.rfl

section IsBrokenCombProjections

variable {P : Type*} [PartialOrder P] {m : ℕ} {a b : Fin m → P}

/-- The spine map `a` of a broken comb is strictly monotone. -/
lemma IsBrokenComb.spine_strictMono (h : IsBrokenComb P m a b) : StrictMono a := h.1

/-- Each tooth `b i` of a broken comb lies strictly above its spine point `a i`. -/
lemma IsBrokenComb.spine_lt_tooth (h : IsBrokenComb P m a b) (i : Fin m) : a i < b i := h.2.1 i

/-- No tooth `b i` of a broken comb lies below a strictly higher spine element `a j` (`i < j`). -/
lemma IsBrokenComb.not_tooth_le_higher_spine (h : IsBrokenComb P m a b) {i j : Fin m}
    (hij : i < j) : ¬ b i ≤ a j := h.2.2.1 hij

/-- No strictly higher spine element `a j` (`i < j`) lies below an earlier tooth `b i`. -/
lemma IsBrokenComb.not_higher_spine_le_tooth (h : IsBrokenComb P m a b) {i j : Fin m}
    (hij : i < j) : ¬ a j ≤ b i := h.2.2.2 hij

/-- The spine map of a broken comb is injective. -/
theorem IsBrokenComb.spine_injective (h : IsBrokenComb P m a b) : Function.Injective a :=
  h.spine_strictMono.injective

/-- In any broken comb, tooth comparability `b i ≤ b j` forces `i ≤ j` along the spine. -/
theorem IsBrokenComb.index_le_of_tooth_le (h : IsBrokenComb P m a b) {i j : Fin m}
    (hbij : b i ≤ b j) : i ≤ j := by
  by_contra hlt
  exact h.not_higher_spine_le_tooth (lt_of_not_ge hlt) ((h.spine_lt_tooth i).le.trans hbij)

/-- The tooth map of a broken comb is injective. -/
theorem IsBrokenComb.teeth_injective (h : IsBrokenComb P m a b) : Function.Injective b :=
  fun _ _ hij ↦ le_antisymm (h.index_le_of_tooth_le hij.le) (h.index_le_of_tooth_le hij.ge)

end IsBrokenCombProjections

/-- In `Order.CombPoset m`, `CombPoset.spine` and `CombPoset.tooth` form a broken comb of size
`m`. -/
theorem CombPoset.isBrokenComb_canonical (m : ℕ) :
    IsBrokenComb (CombPoset m) m CombPoset.spine CombPoset.tooth :=
  ⟨fun _ _ hij ↦ lt_of_le_of_ne ((CombPoset.spine_le_spine_iff _ _).mpr hij.le)
      (fun h ↦ hij.ne (CombPoset.spine_inj.mp h)),
    fun i ↦ lt_of_le_of_ne ((CombPoset.spine_le_tooth_iff i i).mpr le_rfl)
      (CombPoset.spine_ne_tooth i i),
    fun _ _ _ hle ↦ CombPoset.not_tooth_le_spine _ _ hle,
    fun _ _ hij hle ↦ not_le_of_gt hij ((CombPoset.spine_le_tooth_iff _ _).mp hle)⟩

/-- A binary relation `R` on `Fin n` is a valid broken-comb tooth comparability relation if it is
reflexive, transitive, and compatible with the forward spine order (`R i j → i ≤ j`). -/
def IsBrokenCombRelation {n : ℕ} (R : Fin n → Fin n → Prop) : Prop :=
  (∀ i, R i i) ∧ (∀ ⦃i j k⦄, R i j → R j k → R i k) ∧ ∀ ⦃i j⦄, R i j → i ≤ j

/-- Definitional characterization of `Order.IsBrokenCombRelation`. -/
theorem isBrokenCombRelation_def {n : ℕ} (R : Fin n → Fin n → Prop) :
    IsBrokenCombRelation R ↔
      (∀ i, R i i) ∧ (∀ ⦃i j k⦄, R i j → R j k → R i k) ∧ ∀ ⦃i j⦄, R i j → i ≤ j := Iff.rfl

/-- Characterization of `Order.IsBrokenCombRelation R` via reflexivity, transitivity, and
compatibility with the forward spine order. -/
@[simp, grind =] lemma isBrokenCombRelation_iff {n : ℕ} (R : Fin n → Fin n → Prop) :
    IsBrokenCombRelation R ↔
      (∀ i, R i i) ∧ (∀ ⦃i j k⦄, R i j → R j k → R i k) ∧ ∀ ⦃i j⦄, R i j → i ≤ j := Iff.rfl

/-- Every embedded broken comb `(a, b)` induces a valid `Order.IsBrokenCombRelation` via tooth
comparability `fun i j ↦ b i ≤ b j`. -/
theorem IsBrokenComb.isBrokenCombRelation_tooth_le {P : Type*} [PartialOrder P] {m : ℕ}
    {a b : Fin m → P} (h : IsBrokenComb P m a b) :
    IsBrokenCombRelation (fun i j : Fin m ↦ b i ≤ b j) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ hij hjk ↦ hij.trans hjk, fun _ _ hij ↦ h.index_le_of_tooth_le hij⟩

/-- The abstract broken comb carrier `Order.BrokenCombPoset n R` of size `n` equipped with tooth
comparability relation `R`. -/
@[ext] structure BrokenCombPoset (n : ℕ) (_ : Fin n → Fin n → Prop) where
  /-- Underlying sum element (`Sum.inl` for spine, `Sum.inr` for tooth). -/
  val : Fin n ⊕ Fin n
  deriving DecidableEq

/-- `Fintype` instance on `Order.BrokenCombPoset n R` via bijection with `Fin n ⊕ Fin n`. -/
instance BrokenCombPoset.instFintype {n : ℕ} {R : Fin n → Fin n → Prop} :
    Fintype (BrokenCombPoset n R) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n)
    { toFun := BrokenCombPoset.mk
      invFun := BrokenCombPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

namespace BrokenCombPoset

/-- The `i`-th spine element of `Order.BrokenCombPoset n R`. -/
def spine {n : ℕ} {R : Fin n → Fin n → Prop} (i : Fin n) : BrokenCombPoset n R := ⟨Sum.inl i⟩

/-- The `i`-th tooth element of `Order.BrokenCombPoset n R`. -/
def tooth {n : ℕ} {R : Fin n → Fin n → Prop} (i : Fin n) : BrokenCombPoset n R := ⟨Sum.inr i⟩

@[simp] lemma spine_inj {n : ℕ} {R : Fin n → Fin n → Prop} {i j : Fin n} :
    (spine i : BrokenCombPoset n R) = spine j ↔ i = j := ⟨fun h ↦ by cases h; rfl, congrArg spine⟩

@[simp] lemma tooth_inj {n : ℕ} {R : Fin n → Fin n → Prop} {i j : Fin n} :
    (tooth i : BrokenCombPoset n R) = tooth j ↔ i = j := ⟨fun h ↦ by cases h; rfl, congrArg tooth⟩

@[simp] lemma spine_ne_tooth {n : ℕ} {R : Fin n → Fin n → Prop} (i j : Fin n) :
    (spine i : BrokenCombPoset n R) ≠ tooth j := fun h ↦ by cases h

/-- Order relation on `Order.BrokenCombPoset n R`: `spine i ≤ spine j ↔ i ≤ j`,
`spine i ≤ tooth j ↔ i ≤ j`, no tooth lies below a spine element, and `tooth i ≤ tooth j ↔ R i j`.
-/
def le {n : ℕ} {R : Fin n → Fin n → Prop} (x y : BrokenCombPoset n R) : Prop :=
  match x.val, y.val with
  | Sum.inl i, Sum.inl j => i ≤ j
  | Sum.inl i, Sum.inr j => i ≤ j
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr i, Sum.inr j => R i j

/-- Canonical `PartialOrder` structure on `Order.BrokenCombPoset n R` when
`[Fact (IsBrokenCombRelation R)]`. -/
instance instPartialOrder {n : ℕ} {R : Fin n → Fin n → Prop} [hR : Fact (IsBrokenCombRelation R)] :
    PartialOrder (BrokenCombPoset n R) where
  le := le
  le_refl x := by rcases x with ⟨i | i⟩ <;> [exact le_rfl; exact hR.out.1 i]
  le_trans := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ hxy hyz ↦ match x, y, z with
    | .inl _, .inl _, .inl _ | .inl _, .inl _, .inr _ => le_trans hxy hyz
    | .inl _, .inr _, .inr _ => le_trans hxy (hR.out.2.2 hyz)
    | .inr _, .inr _, .inr _ => hR.out.2.1 hxy hyz
    | .inr _, .inl _, _ => hxy.elim
    | _, .inr _, .inl _ => hyz.elim
  le_antisymm := fun ⟨x⟩ ⟨y⟩ hxy hyx ↦ match x, y with
    | .inl _, .inl _ => BrokenCombPoset.ext (congrArg Sum.inl (le_antisymm hxy hyx))
    | .inr _, .inr _ => BrokenCombPoset.ext <| congrArg Sum.inr <|
        le_antisymm (hR.out.2.2 hxy) (hR.out.2.2 hyx)
    | .inl _, .inr _ => hyx.elim
    | .inr _, .inl _ => hxy.elim

section ComparisonLemmas

variable {n : ℕ} {R : Fin n → Fin n → Prop} [Fact (IsBrokenCombRelation R)]

@[simp] lemma spine_le_spine_iff (i j : Fin n) :
    (spine i : BrokenCombPoset n R) ≤ spine j ↔ i ≤ j := Iff.rfl

@[simp] lemma spine_le_tooth_iff (i j : Fin n) :
    (spine i : BrokenCombPoset n R) ≤ tooth j ↔ i ≤ j := Iff.rfl

@[simp] lemma not_tooth_le_spine (i j : Fin n) :
    ¬ ((tooth i : BrokenCombPoset n R) ≤ spine j) := id

@[simp] lemma tooth_le_tooth_iff (i j : Fin n) :
    (tooth i : BrokenCombPoset n R) ≤ tooth j ↔ R i j := Iff.rfl

/-- In `Order.BrokenCombPoset n R`, `BrokenCombPoset.spine` and `BrokenCombPoset.tooth` form a
broken comb of size `n`. -/
theorem isBrokenComb_canonical : IsBrokenComb (BrokenCombPoset n R) n spine tooth :=
  ⟨fun _ _ hij ↦ lt_of_le_of_ne ((spine_le_spine_iff _ _).mpr hij.le)
      (fun h ↦ hij.ne (spine_inj.mp h)),
    fun i ↦ lt_of_le_of_ne ((spine_le_tooth_iff i i).mpr le_rfl) (spine_ne_tooth i i),
    fun _ _ _ hle ↦ not_tooth_le_spine _ _ hle,
    fun _ _ hij hle ↦ not_le_of_gt hij ((spine_le_tooth_iff _ _).mp hle)⟩

end ComparisonLemmas

end BrokenCombPoset

/-- Equality `· = ·` on `Fin n` is a valid broken-comb tooth comparability relation. -/
theorem isBrokenCombRelation_eq (n : ℕ) : IsBrokenCombRelation (· = · : Fin n → Fin n → Prop) :=
  ⟨fun _ ↦ rfl, fun _ _ _ hij hjk ↦ hij.trans hjk, fun _ _ hij ↦ hij.le⟩

/-- Canonical `Fact` instance witnessing `Order.IsBrokenCombRelation` for equality `· = ·` on
`Fin n`. -/
instance instFactIsBrokenCombRelationEq (n : ℕ) :
    Fact (IsBrokenCombRelation (· = · : Fin n → Fin n → Prop)) :=
  ⟨isBrokenCombRelation_eq n⟩

namespace CombPoset

/-- Canonical order isomorphism identifying the standard comb `Order.CombPoset n` with the abstract
broken comb `Order.BrokenCombPoset n (· = ·)` whose teeth are pairwise incomparable. -/
def orderIsoBrokenCombPoset (n : ℕ) : CombPoset n ≃o BrokenCombPoset n (· = ·) where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun ⟨_⟩ ↦ rfl
  map_rel_iff' := fun {x y} ↦ by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl

/-- Definitional characterization of `Order.CombPoset.orderIsoBrokenCombPoset`. -/
lemma orderIsoBrokenCombPoset_def (n : ℕ) (x : CombPoset n) :
    orderIsoBrokenCombPoset n x = ⟨x.val⟩ := rfl

/-- `Order.CombPoset.orderIsoBrokenCombPoset` sends `CombPoset.spine i` to
`BrokenCombPoset.spine i`. -/
@[simp, grind =] lemma orderIsoBrokenCombPoset_spine (n : ℕ) (i : Fin n) :
    orderIsoBrokenCombPoset n (spine i) = BrokenCombPoset.spine i := rfl

/-- `Order.CombPoset.orderIsoBrokenCombPoset` sends `CombPoset.tooth i` to
`BrokenCombPoset.tooth i`. -/
@[simp, grind =] lemma orderIsoBrokenCombPoset_tooth (n : ℕ) (i : Fin n) :
    orderIsoBrokenCombPoset n (tooth i) = BrokenCombPoset.tooth i := rfl

/-- The inverse of `Order.CombPoset.orderIsoBrokenCombPoset` sends `BrokenCombPoset.spine i` to
`CombPoset.spine i`. -/
@[simp, grind =] lemma orderIsoBrokenCombPoset_symm_spine (n : ℕ) (i : Fin n) :
    (orderIsoBrokenCombPoset n).symm (BrokenCombPoset.spine i) = spine i := rfl

/-- The inverse of `Order.CombPoset.orderIsoBrokenCombPoset` sends `BrokenCombPoset.tooth i` to
`CombPoset.tooth i`. -/
@[simp, grind =] lemma orderIsoBrokenCombPoset_symm_tooth (n : ℕ) (i : Fin n) :
    (orderIsoBrokenCombPoset n).symm (BrokenCombPoset.tooth i) = tooth i := rfl

end CombPoset

end StandardAndBrokenCombs

section NonVacuityWitnesses

/-- Positive witness for `Order.HasBoundedAntichainWidth`: the nontrivial 3-element chain `Fin 3`
has antichain width at most `1`. -/
theorem hasBoundedAntichainWidth_fin_three_one : HasBoundedAntichainWidth (Fin 3) 1 := by
  refine fun A hA ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hne
  exact (le_total x y).elim (hA hx hy hne) (hA hy hx (Ne.symm hne))

/-- Negative witness for `Order.HasBoundedAntichainWidth`: the nontrivial product lattice
`Bool × Bool` does not have antichain width at most `1`. -/
theorem not_hasBoundedAntichainWidth_bool_prod_one :
    ¬ HasBoundedAntichainWidth (Bool × Bool) 1 := by
  intro hw
  let A : Finset (Bool × Bool) := {(true, false), (false, true)}
  have hanti : IsAntichain (· ≤ ·) (A : Set (Bool × Bool)) := fun x hx y hy hne hle ↦ by
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact absurd hle.1 (by decide)
    · exact absurd hle.2 (by decide)
    · exact hne rfl
  have hle := hw A hanti; have hcard : A.card = 2 := by decide
  omega

/-- Positive witness for `Order.HasKStack`: the nontrivial comb poset `CombPoset 2` has a `1`-stack
at depth `1` (witnessed by its two incomparable maximal teeth). -/
theorem hasKStack_combPoset_two_one : HasKStack (CombPoset 2) 1 := by
  have htooth : ∀ j : Fin 2, posetPointDepth (CombPoset.tooth j) = 1 := fun j ↦ by
    refine le_antisymm (csSup_le (posetPointDepth_set_nonempty _) ?_) (one_le_posetPointDepth _)
    rintro m ⟨_, f, hf_le, hf_mono⟩
    by_contra hgt
    have heq : ∀ z : CombPoset 2, CombPoset.tooth j ≤ z → z = CombPoset.tooth j := by
      rintro ⟨k | k⟩ hk
      · exact (CombPoset.not_tooth_le_spine j k hk).elim
      · exact congrArg CombPoset.tooth ((CombPoset.tooth_le_tooth_iff j k).mp hk).symm
    have hlt : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ :=
      hf_mono (show (⟨0, _⟩ : Fin m) < ⟨1, _⟩ by simp)
    rw [heq _ (hf_le _), heq _ (hf_le _)] at hlt; exact lt_irrefl _ hlt
  refine ⟨{1}, Finset.card_singleton 1, fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton.mp hd, layerCard_eq_card_filter (CombPoset 2) 1]
  have hsub : ({CombPoset.tooth 0, CombPoset.tooth 1} : Finset (CombPoset 2)) ⊆
      Finset.univ.filter (fun x : CombPoset 2 ↦ posetPointDepth x = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl <;> exact htooth _
  exact (by decide : ({CombPoset.tooth 0, CombPoset.tooth 1} : Finset (CombPoset 2)).card = 2) ▸
    Finset.card_le_card hsub

/-- Negative witness for `Order.HasKStack`: the nontrivial linear chain `Fin 3` does not have a
`1`-stack. -/
theorem not_hasKStack_fin_three_one : ¬ HasKStack (Fin 3) 1 := by
  rintro ⟨L, hcard, hL⟩; obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have hge := hL d hd
  have hle := layerCard_le_of_hasBoundedAntichainWidth hasBoundedAntichainWidth_fin_three_one d
  omega

/-- Positive witness for `Order.IsBooleanSum`: the singleton partition `fun i ↦ {i}` on the
nontrivial chain `Fin 3` is a Boolean sum. -/
theorem isBooleanSum_fin_three_singleton :
    IsBooleanSum (Fin 3) (fun i : Fin 3 ↦ ({i} : Set (Fin 3))) :=
  ⟨fun x ↦ ⟨x, rfl⟩, fun _ _ hne ↦ Set.disjoint_singleton.mpr hne,
    fun _ _ hij _ _ hx hy ↦ by rwa [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]⟩

/-- Negative witness for `Order.IsBooleanSum`: reversing the singleton blocks on `Fin 3` fails to be
a Boolean sum. -/
theorem not_isBooleanSum_fin_three_reverse :
    ¬ IsBooleanSum (Fin 3) (fun i : Fin 3 ↦ ({i.rev} : Set (Fin 3))) :=
  fun hB ↦ absurd (hB.lt_of_index_lt (show (0 : Fin 3) < 1 by decide)
    (Set.mem_singleton _) (Set.mem_singleton _)) (by decide)

/-- Negative witness for `Order.IsBrokenComb` (complementing `CombPoset.isBrokenComb_canonical 2` on
the nontrivial carrier `CombPoset 2`): no broken comb of size `2` exists in the linear order
`Fin 3`. -/
theorem not_isBrokenComb_fin_three_two (a b : Fin 2 → Fin 3) : ¬ IsBrokenComb (Fin 3) 2 a b :=
  fun h ↦ (le_total (b 0) (a 1)).elim
    (h.not_tooth_le_higher_spine (show (0 : Fin 2) < 1 by decide))
    (h.not_higher_spine_le_tooth (show (0 : Fin 2) < 1 by decide))

end NonVacuityWitnesses

end Order
