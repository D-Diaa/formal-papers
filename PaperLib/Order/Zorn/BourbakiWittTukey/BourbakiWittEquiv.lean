module

public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.TeichmullerTukey

import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.CompleteLattice.Chain
import Mathlib.Order.FixedPoints
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Logic.Relation

/-!
# Bourbaki–Witt, Pataraia, Hausdorff, Kuratowski, and Teichmüller–Tukey

This module develops the order-theoretic fixed-point and maximality hierarchy on chain-complete
and directed-complete partial orders, uniting four core themes under standard Lean axioms:

1. **Bourbaki–Witt Fixed-Point Theorem via Extremal Towers**: For any progressive self-map
   `f : P → P` (`∀ x, x ≤ f x`) on a `ChainCompletePartialOrder P` with basepoint `a : P`,
   we prove admissibility of Mathlib's minimal admissible tower `ChainCompletePartialOrder.bot a f`
   completely axiom-free. Parameterizing by propositional excluded middle
   (`hEM : ∀ p : Prop, p ∨ ¬ p`) yields zero-axiom (`[]`) proofs that
   `ChainCompletePartialOrder.bot a f` is a well-founded chain (`extremalTower_isChain_of_em`,
   `wellFounded_extremalTower_of_em`), giving the Bourbaki–Witt fixed-point theorem
   (`bourbakiWitt_progressive_fixedPoint_of_em`) and its monotone least-fixed-point refinement
   (`bourbakiWitt_monotone_leastFixedPoint_of_em`) without the Axiom of Choice (`Classical.choice`),
   alongside their `Classical.em`-instantiated counterparts under standard Lean axioms.
2. **Pataraia's Constructive Fixed-Point Theorem on DCPOs**: On any `[CompletePartialOrder P]`,
   both the common monotone inflationary fixed-point theorem (`pataraia_dcpo_common_fixedPoint`)
   and the least fixed-point theorem (`pataraia_dcpo_leastFixedPoint`) are proved purely
   intuitionistically (`[propext]` only, zero `Classical.choice` and zero `Quot.sound`), alongside
   their abstract directed-complete poset formulations (`pataraia_isDirectedComplete_*`, which
   choose suprema from existential LUB hypotheses via `Classical.choice`).
3. **Mutual Equivalence Web (Zorn, Hausdorff, Kuratowski, Teichmüller–Tukey)**: At a fixed
   universe `u`, we formalize `ZornPrinciple.{u}`, `HausdorffMaximalPrinciple.{u}`,
   `KuratowskiChainPrinciple.{u}`, and `TeichmullerTukeyPrinciple.{u}` and prove the direct
   cyclic implications without bypassing the antecedent, together with the derivation
   `bourbakiWitt_to_hausdorffMaximal` from Bourbaki–Witt plus choice, unconditional maximality
   theorems, and `zorn_hausdorff_kuratowski_tukey_equiv`.
4. **Non-Vacuity and Sharpness Witnesses**: Concrete witnesses on `Set ℕ` and `ℕ` exhibiting
   Bourbaki–Witt and Pataraia fixed points (both on `CompletePartialOrder` and via existential
   directed-completeness), failure of Bourbaki–Witt on non-chain-complete `ℕ`, finite character of
   `IsChain`, and failure of finite character for `{s : Set ℕ | s.Infinite}`.
-/

public section

namespace Order.HigmanBourbakiDilworth

open Function Set

/-! ### Section 1: Progressive Maps and Bourbaki–Witt Extremal Towers -/

private theorem ici_isAdmissible {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ChainCompletePartialOrder.IsAdmissible a f (Set.Ici a) :=
  ⟨⟨le_rfl, fun _ h ↦ h⟩,
   fun _ ⟨y, hy, hyf⟩ ↦ hyf ▸ le_trans hy (hf y),
    fun c hc ↦
      let ⟨y, hy⟩ := c.Nonempty'
      le_trans (hc hy) (ChainCompletePartialOrder.le_cSup c y hy)⟩

/-- The extremal tower `ChainCompletePartialOrder.bot a f` is itself admissible
(proved axiom-free). -/
theorem extremalTower_isAdmissible {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ChainCompletePartialOrder.IsAdmissible a f (ChainCompletePartialOrder.bot a f) :=
  ⟨⟨fun _ hs ↦ hs.base_isLeast.1, fun _ hx ↦ hx (Set.Ici a) (ici_isAdmissible a hf)⟩,
   fun _ ⟨y, hy, hyf⟩ s hs ↦ hyf ▸ hs.image_self_subset_self ⟨y, hy s hs, rfl⟩,
   fun c hc s hs ↦ hs.cSup_mem c (fun _ hy ↦ hc hy s hs)⟩

/-- Minimality of the extremal tower: every admissible tower contains
`ChainCompletePartialOrder.bot a f`. -/
theorem extremalTower_subset_of_admissible {P : Type*} [ChainCompletePartialOrder P]
    {a : P} {f : P → P} {s : Set P} (hs : ChainCompletePartialOrder.IsAdmissible a f s) :
    ChainCompletePartialOrder.bot a f ⊆ s :=
  fun _ hx ↦ hx s hs

/-- Choice-free (explicit-LEM) splitting lemma for extreme points of
`ChainCompletePartialOrder.bot a f`: if `y ∈ ChainCompletePartialOrder.bot a f` satisfies
`∀ z ∈ ChainCompletePartialOrder.bot a f, z < y → f z ≤ y`, then every element
`z ∈ ChainCompletePartialOrder.bot a f` satisfies `z ≤ y ∨ f y ≤ z`. -/
private theorem mem_extremalTower_le_or_map_le_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x)
    {y : P} (hy : y ∈ ChainCompletePartialOrder.bot a f)
    (hyE : ∀ z ∈ ChainCompletePartialOrder.bot a f, z < y → f z ≤ y) :
    ∀ z ∈ ChainCompletePartialOrder.bot a f, z ≤ y ∨ f y ≤ z := by
  have hAdmB := extremalTower_isAdmissible a hf
  let S : Set P := {z : P | z ∈ ChainCompletePartialOrder.bot a f ∧ (z ≤ y ∨ f y ≤ z)}
  have hS : ChainCompletePartialOrder.IsAdmissible a f S := by
    refine ⟨⟨⟨hAdmB.base_isLeast.1, Or.inl (hAdmB.base_isLeast.2 hy)⟩,
      fun _ hz ↦ hAdmB.base_isLeast.2 hz.1⟩, ?_, ?_⟩
    · rintro _ ⟨z, ⟨hzB, hzy | hfyz⟩, rfl⟩
      · refine ⟨hAdmB.image_self_subset_self ⟨z, hzB, rfl⟩, ?_⟩
        rcases hEM (y ≤ z) with hyz | hnyz
        · exact Or.inr (le_antisymm hzy hyz ▸ le_rfl)
        · exact Or.inl (hyE z hzB (lt_iff_le_not_ge.mpr ⟨hzy, hnyz⟩))
      · refine ⟨hAdmB.image_self_subset_self ⟨z, hzB, rfl⟩, Or.inr (le_trans hfyz (hf z))⟩
    · intro c hc
      refine ⟨hAdmB.cSup_mem c (fun _ hz ↦ (hc hz).1), ?_⟩
      rcases hEM (∃ z ∈ c, ¬ z ≤ y) with ⟨z, hz, hnzy⟩ | hnot
      · exact Or.inr (le_trans ((hc hz).2.resolve_left hnzy)
          (ChainCompletePartialOrder.le_cSup c z hz))
      · refine Or.inl (ChainCompletePartialOrder.cSup_le c y fun z hz ↦ ?_)
        rcases hEM (z ≤ y) with hzy | hnzy
        · exact hzy
        · exact False.elim (hnot ⟨z, hz, hnzy⟩)
  exact fun z hz ↦ (extremalTower_subset_of_admissible hS hz).2

/-- Every element of `ChainCompletePartialOrder.bot a f` is an extreme point (proved without
`Classical.choice`, using only explicit propositional excluded middle `hEM`). -/
private theorem isExtremePt_of_mem_extremalTower_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∀ y ∈ ChainCompletePartialOrder.bot a f,
      ∀ z ∈ ChainCompletePartialOrder.bot a f, z < y → f z ≤ y := by
  have hAdmB := extremalTower_isAdmissible a hf
  let E : Set P :=
    {y : P | y ∈ ChainCompletePartialOrder.bot a f ∧
      ∀ z ∈ ChainCompletePartialOrder.bot a f, z < y → f z ≤ y}
  have hE : ChainCompletePartialOrder.IsAdmissible a f E := by
    refine ⟨⟨⟨hAdmB.base_isLeast.1, fun z hz hza ↦
      False.elim (not_le_of_gt hza (hAdmB.base_isLeast.2 hz))⟩,
      fun _ hy ↦ hAdmB.base_isLeast.2 hy.1⟩, ?_, ?_⟩
    · rintro _ ⟨y, ⟨hyB, hyE⟩, rfl⟩
      refine ⟨hAdmB.image_self_subset_self ⟨y, hyB, rfl⟩, fun z hzB hzfy ↦ ?_⟩
      rcases mem_extremalTower_le_or_map_le_of_em hEM a hf hyB hyE z hzB with hzy | hfzy
      · rcases hEM (y ≤ z) with hyz | hnyz
        · exact le_antisymm hzy hyz ▸ le_rfl
        · exact le_trans (hyE z hzB (lt_iff_le_not_ge.mpr ⟨hzy, hnyz⟩)) (hf y)
      · exact False.elim (not_le_of_gt hzfy hfzy)
    · intro c hc
      have hcB : (c : Set P) ⊆ ChainCompletePartialOrder.bot a f := fun _ hz ↦ (hc hz).1
      have hsupB : ChainCompletePartialOrder.cSup c ∈ ChainCompletePartialOrder.bot a f :=
        hAdmB.cSup_mem c hcB
      refine ⟨hsupB, fun z hzB hzsup ↦ ?_⟩
      rcases hEM (∃ w ∈ c, ¬ f w ≤ z) with ⟨w, hw, hfwz⟩ | hnot
      · have hzw : z ≤ w :=
          (mem_extremalTower_le_or_map_le_of_em hEM a hf (hc hw).1 (hc hw).2 z hzB).resolve_right
            hfwz
        rcases hEM (w ≤ z) with hwz | hnwz
        · have heq : z = w := le_antisymm hzw hwz
          subst heq
          rcases mem_extremalTower_le_or_map_le_of_em hEM a hf (hc hw).1 (hc hw).2
              (ChainCompletePartialOrder.cSup c) hsupB with hle | hge
          · exact False.elim (not_le_of_gt hzsup hle)
          · exact hge
        · exact le_trans ((hc hw).2 z hzB (lt_iff_le_not_ge.mpr ⟨hzw, hnwz⟩))
            (ChainCompletePartialOrder.le_cSup c w hw)
      · exfalso
        apply not_le_of_gt hzsup
        refine ChainCompletePartialOrder.cSup_le c z fun w hw ↦ ?_
        rcases hEM (f w ≤ z) with hfwz | hnfwz
        · exact le_trans (hf w) hfwz
        · exact False.elim (hnot ⟨w, hw, hnfwz⟩)
  exact fun y hy ↦ (extremalTower_subset_of_admissible hE hy).2

/-- The extremal tower `ChainCompletePartialOrder.bot a f` is a chain, proved without
`Classical.choice` from explicit propositional excluded middle `hEM`. -/
theorem extremalTower_isChain_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    IsChain (· ≤ ·) (ChainCompletePartialOrder.bot a f) := by
  intro y hy z hz _
  rcases mem_extremalTower_le_or_map_le_of_em hEM a hf hy
      (isExtremePt_of_mem_extremalTower_of_em hEM a hf y hy) z hz with hzy | hfyz
  · exact Or.inr hzy
  · exact Or.inl (le_trans (hf y) hfyz)

/-- The extremal tower `ChainCompletePartialOrder.bot a f` is a chain under standard Lean axioms. -/
theorem extremalTower_isChain {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    IsChain (· ≤ ·) (ChainCompletePartialOrder.bot a f) :=
  extremalTower_isChain_of_em Classical.em a hf

/-- The strict order on `ChainCompletePartialOrder.bot a f` is well-founded, proved without
`Classical.choice` from explicit propositional excluded middle `hEM`. -/
theorem wellFounded_extremalTower_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    WellFounded (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) := by
  have hAdmB := extremalTower_isAdmissible a hf
  let R : ChainCompletePartialOrder.bot a f → ChainCompletePartialOrder.bot a f → Prop :=
    fun u v ↦ (u : P) < v
  let S : Set P := {x : P | ∃ hx : x ∈ ChainCompletePartialOrder.bot a f, Acc R ⟨x, hx⟩}
  have hS : ChainCompletePartialOrder.IsAdmissible a f S := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine ⟨hAdmB.base_isLeast.1, Acc.intro _ fun v hv ↦ ?_⟩
      exact False.elim (not_le_of_gt hv (hAdmB.base_isLeast.2 v.2))
    · rintro y ⟨hy, _⟩
      exact hAdmB.base_isLeast.2 hy
    · rintro _ ⟨y, ⟨hy, hacc⟩, rfl⟩
      refine ⟨hAdmB.image_self_subset_self ⟨y, hy, rfl⟩, Acc.intro _ fun v hv ↦ ?_⟩
      have hyE := isExtremePt_of_mem_extremalTower_of_em hEM a hf y hy
      rcases mem_extremalTower_le_or_map_le_of_em hEM a hf hy hyE v.1 v.2 with hvy | hfyv
      · rcases hEM (y ≤ v.1) with hyv | hnyv
        · have heq : v = ⟨y, hy⟩ := Subtype.ext (le_antisymm hvy hyv)
          exact heq ▸ hacc
        · exact hacc.inv (lt_iff_le_not_ge.mpr ⟨hvy, hnyv⟩)
      · exact False.elim (not_le_of_gt hv hfyv)
    · intro c hc
      have hcB : (c : Set P) ⊆ ChainCompletePartialOrder.bot a f := fun _ hz ↦ (hc hz).1
      refine ⟨hAdmB.cSup_mem c hcB, Acc.intro _ fun v hv ↦ ?_⟩
      rcases hEM (∃ z ∈ c, v.1 ≤ z) with ⟨z, hz, hvz⟩ | hnot
      · rcases hEM (z ≤ v.1) with hzv | hnzv
        · have heq : v = ⟨z, (hc hz).1⟩ := Subtype.ext (le_antisymm hvz hzv)
          exact heq ▸ (hc hz).2
        · exact (hc hz).2.inv (lt_iff_le_not_ge.mpr ⟨hvz, hnzv⟩)
      · exfalso
        apply not_le_of_gt hv
        refine ChainCompletePartialOrder.cSup_le c v.1 fun z hz ↦ ?_
        rcases hEM (z = v.1) with hzv | hne
        · exact hzv ▸ le_rfl
        · rcases extremalTower_isChain_of_em hEM a hf (hcB hz) v.2 hne with hle | hge
          · exact hle
          · exact False.elim (hnot ⟨z, hz, hge⟩)
  exact ⟨fun u ↦ (extremalTower_subset_of_admissible hS u.2).2⟩

/-- The strict order on `ChainCompletePartialOrder.bot a f` is well-founded. -/
theorem wellFounded_extremalTower {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    WellFounded (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) :=
  wellFounded_extremalTower_of_em Classical.em a hf

/-- **Bourbaki–Witt Fixed-Point Theorem (Zero `Classical.choice`)**: Given explicit
propositional excluded middle `hEM`, every progressive self-map `f : P → P` on a
`ChainCompletePartialOrder P` admits a fixed point `x ≥ a` above any basepoint `a : P`. -/
theorem bourbakiWitt_progressive_fixedPoint_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P}
    (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, a ≤ x ∧ f x = x := by
  have hAdmB := extremalTower_isAdmissible a hf
  let c : NonemptyChain P :=
    ⟨ChainCompletePartialOrder.bot a f, ⟨a, hAdmB.base_isLeast.1⟩,
      extremalTower_isChain_of_em hEM a hf⟩
  let x : P := ChainCompletePartialOrder.cSup c
  have hx_mem : x ∈ ChainCompletePartialOrder.bot a f := hAdmB.cSup_mem c (fun _ hz ↦ hz)
  have hfx_mem : f x ∈ ChainCompletePartialOrder.bot a f :=
    hAdmB.image_self_subset_self ⟨x, hx_mem, rfl⟩
  exact ⟨x, ChainCompletePartialOrder.le_cSup c a hAdmB.base_isLeast.1,
    le_antisymm (ChainCompletePartialOrder.le_cSup c (f x) hfx_mem) (hf x)⟩

/-- **Bourbaki–Witt Fixed-Point Theorem**: Every progressive self-map `f : P → P` on a
`ChainCompletePartialOrder P` admits a fixed point `x ≥ a` above any basepoint `a : P`. -/
theorem bourbakiWitt_progressive_fixedPoint {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, a ≤ x ∧ f x = x :=
  bourbakiWitt_progressive_fixedPoint_of_em Classical.em a hf

/-- Inhabited Bourbaki–Witt Fixed-Point Theorem (zero `Classical.choice` given `hEM`). -/
theorem bourbakiWitt_progressive_fixedPoint_inhabited_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] [Inhabited P] {f : P → P}
    (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, f x = x :=
  let ⟨x, _, hfix⟩ := bourbakiWitt_progressive_fixedPoint_of_em hEM default hf
  ⟨x, hfix⟩

/-- Inhabited Bourbaki–Witt Fixed-Point Theorem. -/
theorem bourbakiWitt_progressive_fixedPoint_inhabited {P : Type*}
    [ChainCompletePartialOrder P] [Inhabited P] {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, f x = x :=
  bourbakiWitt_progressive_fixedPoint_inhabited_of_em Classical.em hf

/-- **Monotone Bourbaki–Witt Least Fixed-Point Theorem (Zero `Classical.choice`)**:
When `f` is both progressive and monotone on a `ChainCompletePartialOrder P`, the Bourbaki–Witt
fixed point above `a` is simultaneously the least pre-fixed point and least fixed point in
`Set.Ici a`. -/
theorem bourbakiWitt_monotone_leastFixedPoint_of_em
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P}
    (hf_prog : ∀ x : P, x ≤ f x) (hf_mono : Monotone f) :
    ∃ x : P, a ≤ x ∧ f x = x ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : P | a ≤ y ∧ f y = y} x := by
  have hAdmB := extremalTower_isAdmissible a hf_prog
  let c : NonemptyChain P :=
    ⟨ChainCompletePartialOrder.bot a f, ⟨a, hAdmB.base_isLeast.1⟩,
      extremalTower_isChain_of_em hEM a hf_prog⟩
  let x : P := ChainCompletePartialOrder.cSup c
  have ha_le : a ≤ x := ChainCompletePartialOrder.le_cSup c a hAdmB.base_isLeast.1
  have hx_mem : x ∈ ChainCompletePartialOrder.bot a f := hAdmB.cSup_mem c (fun _ hz ↦ hz)
  have hx_fix : f x = x :=
    le_antisymm
      (ChainCompletePartialOrder.le_cSup c (f x) (hAdmB.image_self_subset_self ⟨x, hx_mem, rfl⟩))
      (hf_prog x)
  have hx_le : ∀ y : P, a ≤ y → f y ≤ y → x ≤ y := by
    intro y hay hfy
    have hIcc : ChainCompletePartialOrder.IsAdmissible a f (Set.Icc a y) := by
      refine ⟨⟨⟨le_rfl, hay⟩, fun _ hz ↦ hz.1⟩, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨le_trans hz.1 (hf_prog z), le_trans (hf_mono hz.2) hfy⟩
      · intro d hd
        obtain ⟨z, hz⟩ := d.Nonempty'
        exact ⟨le_trans (hd hz).1 (ChainCompletePartialOrder.le_cSup d z hz),
          ChainCompletePartialOrder.cSup_le d y fun _ hw ↦ (hd hw).2⟩
    exact (extremalTower_subset_of_admissible hIcc hx_mem).2
  exact ⟨x, ha_le, hx_fix, ⟨⟨ha_le, le_of_eq hx_fix⟩, fun y hy ↦ hx_le y hy.1 hy.2⟩,
    ⟨⟨ha_le, hx_fix⟩, fun y hy ↦ hx_le y hy.1 (le_of_eq hy.2)⟩⟩

/-- **Monotone Bourbaki–Witt Least Fixed-Point Theorem**: When `f` is both progressive and
monotone on a `ChainCompletePartialOrder P`, the Bourbaki–Witt fixed point above `a` is
simultaneously the least pre-fixed point and least fixed point in `Set.Ici a`. -/
theorem bourbakiWitt_monotone_leastFixedPoint {P : Type*} [ChainCompletePartialOrder P]
    (a : P) {f : P → P} (hf_prog : ∀ x : P, x ≤ f x) (hf_mono : Monotone f) :
    ∃ x : P, a ≤ x ∧ f x = x ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : P | a ≤ y ∧ f y = y} x :=
  bourbakiWitt_monotone_leastFixedPoint_of_em Classical.em a hf_prog hf_mono

/-! ### Section 2: Pataraia's Constructive Fixed-Point Theorems on DCPOs -/

section PataraiaConstructive

private def monotoneProgressiveSet (P : Type*) [Preorder P] : Set (P →o P) :=
  {g : P →o P | ∀ x : P, x ≤ g x}

private theorem monotoneProgressiveSet_directedOn (P : Type*) [Preorder P] :
    DirectedOn (· ≤ ·) (monotoneProgressiveSet P) := by
  intro g₁ hg₁ g₂ hg₂
  exact ⟨g₁.comp g₂, fun x ↦ le_trans (hg₂ x) (hg₁ (g₂ x)),
    fun x ↦ g₁.monotone (hg₂ x), fun x ↦ hg₁ (g₂ x)⟩

private theorem directedOn_eval_hom {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P →o Q)} (hdir : DirectedOn (· ≤ ·) D) (x : P) :
    DirectedOn (· ≤ ·) ((fun g : P →o Q ↦ g x) '' D) := by
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  obtain ⟨h, hh, hg₁h, hg₂h⟩ := hdir g₁ hg₁ g₂ hg₂
  exact ⟨h x, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩

/-- Choice-free Pataraia greatest monotone progressive endomap on a `CompletePartialOrder`. -/
def pataraiaGreatestMap (P : Type*) [CompletePartialOrder P] : P →o P where
  toFun x := sSup ((fun g : P →o P ↦ g x) '' monotoneProgressiveSet P)
  monotone' x y hxy := by
    have hdx := directedOn_eval_hom (monotoneProgressiveSet_directedOn P) x
    have hdy := directedOn_eval_hom (monotoneProgressiveSet_directedOn P) y
    refine hdx.sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    exact le_trans (g.monotone hxy) (hdy.le_sSup ⟨g, hg, rfl⟩)

/-- Pointwise definitional equation for `pataraiaGreatestMap`. -/
theorem pataraiaGreatestMap_apply (P : Type*) [CompletePartialOrder P] (x : P) :
    pataraiaGreatestMap P x =
      sSup ((fun g : P →o P ↦ g x) '' {g : P →o P | ∀ y : P, y ≤ g y}) := by
  rfl

/-- `pataraiaGreatestMap P` is progressive on `P`. -/
theorem le_pataraiaGreatestMap (P : Type*) [CompletePartialOrder P] (x : P) :
    x ≤ pataraiaGreatestMap P x :=
  (directedOn_eval_hom (monotoneProgressiveSet_directedOn P) x).le_sSup
    ⟨OrderHom.id, fun _ ↦ le_rfl, rfl⟩

/-- `pataraiaGreatestMap P` dominates every monotone progressive endomap on `P`. -/
theorem le_pataraiaGreatestMap_of_progressive {P : Type*} [CompletePartialOrder P]
    {k : P →o P} (hk : ∀ x : P, x ≤ k x) : k ≤ pataraiaGreatestMap P :=
  fun x ↦ (directedOn_eval_hom (monotoneProgressiveSet_directedOn P) x).le_sSup ⟨k, hk, rfl⟩

/-- **Pataraia's Constructive Common Fixed-Point Theorem (CPO)**: On any `CompletePartialOrder P`,
there exists a progressive monotone endomap `h : P →o P` (explicitly `pataraiaGreatestMap P`)
such that every value `h x` is a common fixed point of all monotone progressive endomaps
`g : P →o P` (proved intuitionistically without `Classical.choice` or `Quot.sound`). -/
theorem pataraia_dcpo_common_fixedPoint (P : Type*) [CompletePartialOrder P] :
    ∃ h : P →o P, (∀ x : P, x ≤ h x) ∧
      ∀ (g : P →o P), (∀ x : P, x ≤ g x) → ∀ x : P, g (h x) = h x := by
  let h : P →o P := pataraiaGreatestMap P
  have hh_prog : ∀ x : P, x ≤ h x := le_pataraiaGreatestMap P
  refine ⟨h, hh_prog, fun g hg x ↦ ?_⟩
  have hcomp : ∀ y : P, y ≤ (g.comp h) y := fun y ↦
    le_trans (hh_prog y) (hg (h y))
  exact le_antisymm (le_pataraiaGreatestMap_of_progressive hcomp x) (hg (h x))

/-- **Pataraia's Constructive Least Fixed-Point Theorem (CPO)**: Every monotone self-map
`f : P →o P` on a `CompletePartialOrder P` admits a least pre-fixed point and least fixed point,
proved intuitionistically without `Classical.choice` or `Quot.sound`. -/
theorem pataraia_dcpo_leastFixedPoint {P : Type*} [CompletePartialOrder P] (f : P →o P) :
    ∃ μ : P, f μ = μ ∧
      IsLeast {y : P | f y ≤ y} μ ∧
      IsLeast (Function.fixedPoints f) μ := by
  let Q₀ : Set P := {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z}
  let I₀ : Set (Q₀ →o Q₀) := monotoneProgressiveSet Q₀
  have hI₀_dir : DirectedOn (· ≤ ·) I₀ := monotoneProgressiveSet_directedOn Q₀
  have hD_dir : ∀ x : Q₀, DirectedOn (· ≤ ·) ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀) := by
    intro x
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    obtain ⟨h, hh, hg₁h, hg₂h⟩ := hI₀_dir g₁ hg₁ g₂ hg₂
    exact ⟨(h x).1, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩
  have hsup_mem : ∀ x : Q₀, sSup ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀) ∈ Q₀ := by
    intro x
    refine ⟨(hD_dir x).sSup_le ?_, fun z hz ↦ (hD_dir x).sSup_le ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact le_trans (g x).2.1 (f.monotone ((hD_dir x).le_sSup ⟨g, hg, rfl⟩))
    · rintro _ ⟨g, _, rfl⟩
      exact (g x).2.2 z hz
  let hMax : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨sSup ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀), hsup_mem x⟩
      monotone' := fun x y hxy ↦ (hD_dir x).sSup_le <| by
        rintro _ ⟨g, hg, rfl⟩
        exact le_trans (g.monotone hxy) ((hD_dir y).le_sSup ⟨g, hg, rfl⟩) }
  have hMax_prog : ∀ x : Q₀, x ≤ hMax x := fun x ↦
    (hD_dir x).le_sSup ⟨OrderHom.id, fun _ ↦ le_rfl, rfl⟩
  let fSub : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1, fun z hz ↦ le_trans (f.monotone (x.2.2 z hz)) hz⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let botQ : Q₀ := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
  let μ : Q₀ := hMax botQ
  have hcomp_mem : fSub.comp hMax ∈ I₀ := fun x ↦ le_trans (hMax_prog x) (hMax x).2.1
  have hμ_fix : f μ.1 = μ.1 :=
    le_antisymm ((hD_dir botQ).le_sSup ⟨fSub.comp hMax, hcomp_mem, rfl⟩) μ.2.1
  exact ⟨μ.1, hμ_fix, ⟨le_of_eq hμ_fix, μ.2.2⟩, ⟨hμ_fix, fun y hy ↦ μ.2.2 y (le_of_eq hy)⟩⟩

end PataraiaConstructive

section PataraiaDirectedPredicate

/-- **Pataraia's Common Fixed-Point Theorem on Abstract DCPOs**: If every nonempty directed
subset of a partial order `P` admits a least upper bound, then there exists a progressive monotone
endomap `h : P →o P` whose values are common fixed points of all monotone progressive endomaps
`g : P →o P` (using `Classical.choice` to select directed suprema). -/
theorem pataraia_isDirectedComplete_common_fixedPoint (P : Type*) [PartialOrder P]
    (hDCPO : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u) :
    ∃ h : P →o P, (∀ x : P, x ≤ h x) ∧
      ∀ (g : P →o P), (∀ x : P, x ≤ g x) → ∀ x : P, g (h x) = h x := by
  let I : Set (P →o P) := monotoneProgressiveSet P
  have hIne : I.Nonempty := ⟨OrderHom.id, fun _ ↦ le_rfl⟩
  have hIdir : DirectedOn (· ≤ ·) I := monotoneProgressiveSet_directedOn P
  have hSup : ∀ x : P, ∃ u : P, IsLUB ((fun g : P →o P ↦ g x) '' I) u := fun x ↦
    hDCPO (hIne.image _) (directedOn_eval_hom hIdir x)
  choose supFn hsupFn using hSup
  let h : P →o P :=
    { toFun := supFn
      monotone' := fun x y hxy ↦ (hsupFn x).2 <| by
        rintro _ ⟨g, hg, rfl⟩
        exact le_trans (g.monotone hxy) ((hsupFn y).1 ⟨g, hg, rfl⟩) }
  have hh_prog : ∀ x : P, x ≤ h x := fun x ↦
    (hsupFn x).1 ⟨OrderHom.id, fun _ ↦ le_rfl, rfl⟩
  have hle : ∀ (k : P →o P), (∀ x : P, x ≤ k x) → k ≤ h := fun k hk x ↦
    (hsupFn x).1 ⟨k, hk, rfl⟩
  refine ⟨h, hh_prog, fun g hg x ↦ ?_⟩
  have hcomp : ∀ y : P, y ≤ (g.comp h) y := fun y ↦
    le_trans (hh_prog y) (hg (h y))
  exact le_antisymm (hle (g.comp h) hcomp x) (hg (h x))

/-- **Pataraia's Least Fixed-Point Theorem on Pointed Abstract DCPOs** (using `Classical.choice`
to select directed suprema from existential least upper bounds). -/
theorem pataraia_isDirectedComplete_leastFixedPoint {P : Type*} [PartialOrder P] [OrderBot P]
    (hDCPO : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u)
    (f : P →o P) :
    ∃ μ : P, f μ = μ ∧
      IsLeast {y : P | f y ≤ y} μ ∧
      IsLeast (Function.fixedPoints f) μ := by
  let Q₀ : Set P := {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z}
  have hQ₀_dcpo : ∀ ⦃D : Set Q₀⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : Q₀, IsLUB D u := by
    intro D hDne hDdir
    have hval_dir : DirectedOn (· ≤ ·) (Subtype.val '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    obtain ⟨u, hu_lub⟩ := hDCPO (hDne.image _) hval_dir
    have hu_mem : u ∈ Q₀ := by
      refine ⟨hu_lub.2 ?_, fun z hz ↦ hu_lub.2 ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact le_trans a.2.1 (f.monotone (hu_lub.1 ⟨a, ha, rfl⟩))
      · rintro _ ⟨a, _, rfl⟩
        exact a.2.2 z hz
    exact ⟨⟨u, hu_mem⟩, fun a ha ↦ hu_lub.1 ⟨a, ha, rfl⟩,
      fun b hb ↦ hu_lub.2 (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩
  obtain ⟨hMax, hMax_prog, hMax_fix⟩ := pataraia_isDirectedComplete_common_fixedPoint Q₀ hQ₀_dcpo
  let fSub : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1, fun z hz ↦ le_trans (f.monotone (x.2.2 z hz)) hz⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  have hfSub_prog : ∀ x : Q₀, x ≤ fSub x := fun x ↦ x.2.1
  let botQ : Q₀ := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
  let μ : Q₀ := hMax botQ
  have hμ_fix : f μ.1 = μ.1 := congrArg Subtype.val (hMax_fix fSub hfSub_prog botQ)
  exact ⟨μ.1, hμ_fix, ⟨le_of_eq hμ_fix, μ.2.2⟩, ⟨hμ_fix, fun y hy ↦ μ.2.2 y (le_of_eq hy)⟩⟩

end PataraiaDirectedPredicate

/-! ### Section 3: Mutual Equivalence Web of Zorn, Hausdorff, Kuratowski, and Teichmüller–Tukey -/

section EquivalenceWeb

universe u

/-- **Zorn's Lemma** at universe `u`: every partially ordered set in `Type u` in which every chain
has an upper bound contains a maximal element. -/
@[expose] def ZornPrinciple : Prop :=
  ∀ {α : Type u} [PartialOrder α],
    (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m

theorem zornPrinciple_def :
    ZornPrinciple.{u} =
      (∀ {α : Type u} [PartialOrder α],
        (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m) :=
  rfl

@[simp, grind =]
theorem zornPrinciple_iff :
    ZornPrinciple.{u} ↔
      ∀ {α : Type u} [PartialOrder α],
        (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m :=
  Iff.rfl

/-- **Hausdorff's Maximal Principle** at universe `u`: every chain in a partially ordered set in
`Type u` is contained in a maximal chain. -/
@[expose] def HausdorffMaximalPrinciple : Prop :=
  ∀ {α : Type u} [PartialOrder α] (c : Set α),
    IsChain (· ≤ ·) c → ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M

theorem hausdorffMaximalPrinciple_def :
    HausdorffMaximalPrinciple.{u} =
      (∀ {α : Type u} [PartialOrder α] (c : Set α),
        IsChain (· ≤ ·) c → ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M) :=
  rfl

@[simp, grind =]
theorem hausdorffMaximalPrinciple_iff :
    HausdorffMaximalPrinciple.{u} ↔
      ∀ {α : Type u} [PartialOrder α] (c : Set α),
        IsChain (· ≤ ·) c → ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M :=
  Iff.rfl

/-- **Kuratowski's Chain-Union Principle** at universe `u`: every inhabited family `ℱ : Set (Set α)`
that is closed under unions of nonempty `⊆`-chains has a `⊆`-maximal member. -/
@[expose] def KuratowskiChainPrinciple : Prop :=
  ∀ {α : Type u} (ℱ : Set (Set α)),
    ℱ.Nonempty → (∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) →
      ∃ M, Maximal (· ∈ ℱ) M

theorem kuratowskiChainPrinciple_def :
    KuratowskiChainPrinciple.{u} =
      (∀ {α : Type u} (ℱ : Set (Set α)),
        ℱ.Nonempty → (∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) →
          ∃ M, Maximal (· ∈ ℱ) M) :=
  rfl

@[simp, grind =]
theorem kuratowskiChainPrinciple_iff :
    KuratowskiChainPrinciple.{u} ↔
      ∀ {α : Type u} (ℱ : Set (Set α)),
        ℱ.Nonempty → (∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) →
          ∃ M, Maximal (· ∈ ℱ) M :=
  Iff.rfl

/-- **Teichmüller–Tukey Lemma** at universe `u`: every family `F : Set (Set α)` of finite character
contains a `⊆`-maximal member above any given `x ∈ F`. -/
@[expose] def TeichmullerTukeyPrinciple : Prop :=
  ∀ {α : Type u} (F : Set (Set α)),
    Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m

theorem teichmullerTukeyPrinciple_def :
    TeichmullerTukeyPrinciple.{u} =
      (∀ {α : Type u} (F : Set (Set α)),
        Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m) :=
  rfl

@[simp, grind =]
theorem teichmullerTukeyPrinciple_iff :
    TeichmullerTukeyPrinciple.{u} ↔
      ∀ {α : Type u} (F : Set (Set α)),
        Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m :=
  Iff.rfl

/-- The family `{c : Set α | IsChain r c}` of chains for any relation `r : α → α → Prop` has
finite character. -/
theorem isOfFiniteCharacter_isChain {α : Type*} (r : α → α → Prop) :
    Order.IsOfFiniteCharacter {c : Set α | IsChain r c} := by
  intro c
  refine ⟨fun hc y hy _ ↦ hc.mono hy, fun hfin x hx y hy hxy ↦ ?_⟩
  let p : Set α := {z : α | z = x ∨ z = y}
  have hp_sub : p ⊆ c := fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hp_fin : p.Finite := (Set.finite_singleton x).union (Set.finite_singleton y)
  exact hfin p hp_sub hp_fin (Or.inl rfl) (Or.inr rfl) hxy

private theorem union_nonempty_chain_isChain {α : Type*} {r : α → α → Prop}
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    {d : Set (Set α)} (hd_chain : IsChain (· ⊆ ·) d)
    (hd_elem : ∀ s ∈ d, IsChain r s) :
    IsChain r (⋃₀ d) := by
  intro x hx y hy hxy
  rcases hx with ⟨s₁, hs₁, hxs₁⟩
  rcases hy with ⟨s₂, hs₂, hys₂⟩
  rcases hEM (s₁ = s₂) with rfl | hne
  · exact hd_elem s₁ hs₁ hxs₁ hys₂ hxy
  · rcases hd_chain hs₁ hs₂ hne with h12 | h21
    · exact hd_elem s₂ hs₂ (h12 hxs₁) hys₂ hxy
    · exact hd_elem s₁ hs₁ hxs₁ (h21 hys₂) hxy

/-- **Hausdorff's Maximal Principle ⇒ Zorn's Lemma**: Given Hausdorff's maximal chain principle,
apply it to the empty chain `∅` to obtain a maximal chain `M`; an upper bound `ub` of `M` is
maximal since any strictly larger element `a` could be inserted into `M`. -/
theorem zorn_of_hausdorffMaximal :
    HausdorffMaximalPrinciple.{u} → ZornPrinciple.{u} := by
  intro hHaus α _ hchain
  obtain ⟨M, _, hM⟩ := hHaus (∅ : Set α) IsChain.empty
  obtain ⟨ub, hub⟩ := hchain M hM.isChain
  refine ⟨ub, fun a hua ↦ ?_⟩
  have hM' : IsChain (· ≤ ·) (insert a M) := by
    refine hM.isChain.insert fun b hb _ ↦ Or.inr (le_trans (hub hb) hua)
  have heq : M = insert a M := hM.2 hM' (Set.subset_insert a M)
  have haM : a ∈ M := heq ▸ Set.mem_insert a M
  exact hub haM

/-- **Kuratowski's Chain-Union Principle ⇒ Hausdorff's Maximal Principle**: Apply Kuratowski's
principle to the inhabited chain-union-closed family `{s : Set α | c ⊆ s ∧ IsChain (· ≤ ·) s}`
(choice-free modulo explicit LEM `hEM`). -/
theorem hausdorffMaximal_of_kuratowski_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) :
    KuratowskiChainPrinciple.{u} → HausdorffMaximalPrinciple.{u} := by
  intro hKur α _ c hc
  let ℱ : Set (Set α) := {s : Set α | c ⊆ s ∧ IsChain (· ≤ ·) s}
  have hℱ_ne : ℱ.Nonempty := ⟨c, Subset.rfl, hc⟩
  have hℱ_closed : ∀ d ⊆ ℱ, d.Nonempty → IsChain (· ⊆ ·) d → ⋃₀ d ∈ ℱ := by
    intro d hd_sub ⟨s₀, hs₀⟩ hd_chain
    refine ⟨fun x hx ↦ ⟨s₀, hs₀, (hd_sub hs₀).1 hx⟩,
      union_nonempty_chain_isChain hEM hd_chain fun s hs ↦ (hd_sub hs).2⟩
  obtain ⟨M, hM_mem, hM_max⟩ := hKur ℱ hℱ_ne hℱ_closed
  refine ⟨M, hM_mem.1, hM_mem.2, fun t ht hMt ↦ ?_⟩
  exact Set.Subset.antisymm hMt (hM_max ⟨Subset.trans hM_mem.1 hMt, ht⟩ hMt)

/-- **Kuratowski's Chain-Union Principle ⇒ Hausdorff's Maximal Principle**. -/
theorem hausdorffMaximal_of_kuratowski :
    KuratowskiChainPrinciple.{u} → HausdorffMaximalPrinciple.{u} :=
  hausdorffMaximal_of_kuratowski_of_em Classical.em

/-- **Teichmüller–Tukey Lemma ⇒ Hausdorff's Maximal Principle**: Since `{s : Set α | IsChain r s}`
has finite character,
  applying Teichmüller–Tukey directly extends any chain `c` to a maximal chain. -/
theorem hausdorffMaximal_of_tukeyTeichmuller :
    TeichmullerTukeyPrinciple.{u} → HausdorffMaximalPrinciple.{u} := by
  intro hTukey α _ c hc
  obtain ⟨M, hcM, hM_mem, hM_max⟩ :=
    hTukey {s : Set α | IsChain (· ≤ ·) s} (isOfFiniteCharacter_isChain (· ≤ ·)) c hc
  exact ⟨M, hcM, hM_mem, fun t ht hMt ↦ Set.Subset.antisymm hMt (hM_max ht hMt)⟩

/-- **Hausdorff's Maximal Principle ⇒ Kuratowski's Chain-Union Principle**: Given an inhabited
family `ℱ` closed under unions of nonempty `⊆`-chains, a maximal chain `𝒞` in `(ℱ, ⊆)` containing
a base element `s₀ ∈ ℱ` has union `M = ⋃₀ 𝒞 ∈ ℱ`, which is `⊆`-maximal in `ℱ`. -/
theorem kuratowski_of_hausdorffMaximal :
    HausdorffMaximalPrinciple.{u} → KuratowskiChainPrinciple.{u} := by
  intro hHaus α ℱ ⟨s₀, hs₀⟩ hclosed
  let 𝒞₀ : Set {s : Set α // s ∈ ℱ} := {⟨s₀, hs₀⟩}
  obtain ⟨ℳ, h𝒞₀_sub, hℳ⟩ := hHaus 𝒞₀ IsChain.singleton
  let 𝒞 : Set (Set α) := Subtype.val '' ℳ
  have h𝒞_sub : 𝒞 ⊆ ℱ := by
    rintro s ⟨⟨t, ht⟩, _, rfl⟩
    exact ht
  have hs₀ℳ : (⟨s₀, hs₀⟩ : {s : Set α // s ∈ ℱ}) ∈ ℳ := h𝒞₀_sub rfl
  have h𝒞_ne : 𝒞.Nonempty := ⟨s₀, ⟨⟨s₀, hs₀⟩, hs₀ℳ, rfl⟩⟩
  have h𝒞_chain : IsChain (· ⊆ ·) 𝒞 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hℳ.isChain ha hb fun h ↦ hab (congrArg Subtype.val h)
  let M : Set α := ⋃₀ 𝒞
  have hM_mem : M ∈ ℱ := hclosed 𝒞 h𝒞_sub h𝒞_ne h𝒞_chain
  refine ⟨M, hM_mem, fun N hN hMN ↦ ?_⟩
  let ℳ' : Set {s : Set α // s ∈ ℱ} := insert ⟨N, hN⟩ ℳ
  have hℳ'_chain : IsChain (· ≤ ·) ℳ' := by
    refine hℳ.isChain.insert fun a ha _ ↦ Or.inr ?_
    change a.1 ⊆ N
    intro _ hx
    exact hMN ⟨a.1, ⟨a, ha, rfl⟩, hx⟩
  have heq : ℳ = ℳ' := hℳ.2 hℳ'_chain (Set.subset_insert _ ℳ)
  have hN_mem : (⟨N, hN⟩ : {s : Set α // s ∈ ℱ}) ∈ ℳ := by
    rw [heq]
    exact Set.mem_insert _ ℳ
  exact fun _ hx ↦ ⟨N, ⟨⟨N, hN⟩, hN_mem, rfl⟩, hx⟩

/-- **Teichmüller–Tukey Lemma ⇒ Kuratowski's Chain-Union Principle**: Derive Kuratowski's
chain-union principle from Teichmüller–Tukey via finite character of `IsChain`
(`hausdorffMaximal_of_tukeyTeichmuller` composed with `kuratowski_of_hausdorffMaximal`). -/
theorem kuratowski_of_tukeyTeichmuller :
    TeichmullerTukeyPrinciple.{u} → KuratowskiChainPrinciple.{u} :=
  fun hTukey ↦ kuratowski_of_hausdorffMaximal (hausdorffMaximal_of_tukeyTeichmuller hTukey)

/-- **Zorn's Lemma ⇒ Teichmüller–Tukey Lemma**: Apply Zorn's lemma to
`{y : Set α // x ⊆ y ∧ y ∈ F}` ordered by `⊆`. Every chain `𝒞` has union `⋃₀ 𝒞`, whose finite
subsets each lie in some member of `𝒞` and hence in `F`, so `⋃₀ 𝒞 ∈ F` by finite character. -/
theorem tukeyTeichmuller_of_zorn :
    ZornPrinciple.{u} → TeichmullerTukeyPrinciple.{u} := by
  intro hZorn α F hF x hxF
  let PSub : Type u := {y : Set α // x ⊆ y ∧ y ∈ F}
  have hbound : ∀ 𝒞 : Set PSub, IsChain (· ≤ ·) 𝒞 → BddAbove 𝒞 := by
    intro 𝒞 h𝒞_chain
    rcases Classical.em (∃ a, a ∈ 𝒞) with ⟨a₀, ha₀⟩ | h𝒞_empty
    · let U : Set α := x ∪ ⋃₀ (Subtype.val '' 𝒞)
      have hU_sub : x ⊆ U := Set.subset_union_left
      have h𝒞_img_ne : (Subtype.val '' 𝒞).Nonempty := ⟨a₀.1, a₀, ha₀, rfl⟩
      have h𝒞_img_dir : DirectedOn (· ⊆ ·) (Subtype.val '' 𝒞) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rcases Classical.em (a = b) with rfl | hab
        · exact ⟨a.1, ⟨a, ha, rfl⟩, Subset.rfl, Subset.rfl⟩
        · rcases h𝒞_chain ha hb hab with h1 | h2
          · exact ⟨b.1, ⟨b, hb, rfl⟩, h1, Subset.rfl⟩
          · exact ⟨a.1, ⟨a, ha, rfl⟩, Subset.rfl, h2⟩
      have hU_eq : U = ⋃₀ (Subtype.val '' 𝒞) := by
        refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ Or.inr hz)
        rcases hz with hzx | hzu
        · exact ⟨a₀.1, ⟨a₀, ha₀, rfl⟩, a₀.2.1 hzx⟩
        · exact hzu
      have hU_mem : U ∈ F := by
        rw [hF U]
        intro s hsU hs_fin
        have hs_sub : s ⊆ ⋃₀ (Subtype.val '' 𝒞) := hU_eq ▸ hsU
        obtain ⟨t, ht𝒞, hst⟩ :=
          DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
            h𝒞_img_ne h𝒞_img_dir hs_fin hs_sub
        rcases ht𝒞 with ⟨b, _, rfl⟩
        exact (hF b.1).mp b.2.2 s hst hs_fin
      refine ⟨⟨U, hU_sub, hU_mem⟩, fun a ha ↦ ?_⟩
      change a.1 ⊆ U
      exact fun _ hz ↦ Or.inr ⟨a.1, ⟨a, ha, rfl⟩, hz⟩
    · refine ⟨⟨x, Subset.rfl, hxF⟩, fun a ha ↦ False.elim (h𝒞_empty ⟨a, ha⟩)⟩
  obtain ⟨m, hm_max⟩ := hZorn hbound
  refine ⟨m.1, m.2.1, m.2.2, fun y hyF hmy ↦ ?_⟩
  exact hm_max (b := ⟨y, Subset.trans m.2.1 hmy, hyF⟩) hmy

/-- **Bourbaki–Witt + Choice ⇒ Hausdorff's Maximal Principle**: Given any chain `c` in `(α, ≤)`,
the set of chains containing `c` forms a `ChainCompletePartialOrder` under `⊆` (with union of
nonempty subchains). Applying `bourbakiWitt_progressive_fixedPoint` to a choice-selected
single-step extension map produces a maximal chain containing `c`. -/
theorem bourbakiWitt_to_hausdorffMaximal :
    HausdorffMaximalPrinciple.{u} := by
  classical
  intro α _ c hc
  let PSub : Type u := {s : Set α // c ⊆ s ∧ IsChain (· ≤ ·) s}
  let instCCPO : ChainCompletePartialOrder PSub :=
    { cSup := fun d ↦
        ⟨⋃₀ (Subtype.val '' d.carrier),
          let ⟨a₀, ha₀⟩ := d.Nonempty'
          fun _ hx ↦ ⟨a₀.1, ⟨a₀, ha₀, rfl⟩, a₀.2.1 hx⟩,
          union_nonempty_chain_isChain Classical.em
            (by
              rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
              exact d.isChain' ha hb fun h ↦ hab (congrArg Subtype.val h))
            (by
              rintro _ ⟨a, _, rfl⟩
              exact a.2.2)⟩
      le_cSup := fun _ a ha _ hx ↦ ⟨a.1, ⟨a, ha, rfl⟩, hx⟩
      cSup_le := fun _ b hb ↦ by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, hxa⟩
        exact hb a ha hxa }
  let ext (s : PSub) : Prop := ∃ x : α, x ∉ s.1 ∧ IsChain (· ≤ ·) (insert x s.1)
  let f : PSub → PSub := fun s ↦
    if h : ext s then
      ⟨insert h.choose s.1, Subset.trans s.2.1 (Set.subset_insert _ _), h.choose_spec.2⟩
    else s
  have hf : ∀ s : PSub, instCCPO.le s (f s) := fun s ↦ by
    dsimp only [f]
    split_ifs
    · exact Set.subset_insert _ _
    · exact Subset.rfl
  obtain ⟨M, _, hM_fix⟩ :=
    @bourbakiWitt_progressive_fixedPoint PSub instCCPO ⟨c, Subset.rfl, hc⟩ f hf
  refine ⟨M.1, M.2.1, M.2.2, fun t ht hMt ↦ ?_⟩
  by_contra hne
  have hnot : ∃ x ∈ t, x ∉ M.1 := by
    by_contra hall
    push Not at hall
    exact hne (Subset.antisymm hMt hall)
  obtain ⟨x, hxt, hxM⟩ := hnot
  have hchain_ins : IsChain (· ≤ ·) (insert x M.1) :=
    ht.mono (Set.insert_subset hxt hMt)
  have hex : ext M := ⟨x, hxM, hchain_ins⟩
  have hfx_eq : f M = ⟨insert hex.choose M.1,
      Subset.trans M.2.1 (Set.subset_insert _ _), hex.choose_spec.2⟩ := by
    dsimp only [f]
    exact dite_eq_left_of_eq_true (eq_true hex)
  have hmem_M : hex.choose ∈ M.1 := by
    have h1 : hex.choose ∈ (f M).1 := by
      rw [hfx_eq]
      exact Set.mem_insert hex.choose M.1
    have hval : (f M).1 = M.1 := congrArg Subtype.val hM_fix
    exact (congrArg (hex.choose ∈ ·) hval).mp h1
  exact hex.choose_spec.1 hmem_M

/-- **Unconditional Hausdorff Maximal Principle**: Every chain `c` in a partially ordered type is
contained in a maximal chain. -/
theorem hausdorffMaximal_chain_subset {α : Type*} [PartialOrder α] {c : Set α}
    (hc : IsChain (· ≤ ·) c) :
    ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M :=
  let ⟨M, hM, hcM⟩ := hc.exists_maxChain
  ⟨M, hcM, hM⟩

/-- **Unconditional Kuratowski Chain-Union Theorem**: Every inhabited family `ℱ : Set (Set α)`
closed under unions of nonempty chains has a `⊆`-maximal element. -/
theorem kuratowski_maximal_chain {α : Type*} (ℱ : Set (Set α)) (hℱne : ℱ.Nonempty)
    (hclosed : ∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) :
    ∃ M, Maximal (· ∈ ℱ) M :=
  kuratowski_of_hausdorffMaximal bourbakiWitt_to_hausdorffMaximal ℱ hℱne hclosed

/-- **Unconditional Teichmüller–Tukey Maximal Theorem**: Every family of finite character
contains a maximal element above any member. -/
theorem tukeyTeichmuller_finiteCharacter_maximal {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) {x : Set α} (hx : x ∈ F) :
    ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m :=
  hF.exists_maximal hx

/-- **Classical Mutual Equivalence Web**: Zorn's Lemma, Hausdorff's Maximal Principle,
Kuratowski's Chain-Union Principle, and the Teichmüller–Tukey Lemma are mutually equivalent at
every universe level `u`, proved by an explicit 4-cycle of direct mathematical reductions. -/
theorem zorn_hausdorff_kuratowski_tukey_equiv :
    List.TFAE
      [ZornPrinciple.{u},
       HausdorffMaximalPrinciple.{u},
       KuratowskiChainPrinciple.{u},
       TeichmullerTukeyPrinciple.{u}] := by
  tfae_have 1 → 4 := tukeyTeichmuller_of_zorn
  tfae_have 4 → 3 := kuratowski_of_tukeyTeichmuller
  tfae_have 3 → 2 := hausdorffMaximal_of_kuratowski
  tfae_have 2 → 1 := zorn_of_hausdorffMaximal
  tfae_finish

/-- Equivalence between `ZornPrinciple.{u}` and `HausdorffMaximalPrinciple.{u}`. -/
theorem zorn_iff_hausdorffMaximal :
    ZornPrinciple.{u} ↔ HausdorffMaximalPrinciple.{u} :=
  zorn_hausdorff_kuratowski_tukey_equiv.out 1 2

/-- Equivalence between `HausdorffMaximalPrinciple.{u}` and `KuratowskiChainPrinciple.{u}`. -/
theorem hausdorffMaximal_iff_kuratowski :
    HausdorffMaximalPrinciple.{u} ↔ KuratowskiChainPrinciple.{u} :=
  zorn_hausdorff_kuratowski_tukey_equiv.out 2 3

/-- Equivalence between `KuratowskiChainPrinciple.{u}` and `TeichmullerTukeyPrinciple.{u}`. -/
theorem kuratowski_iff_tukeyTeichmuller :
    KuratowskiChainPrinciple.{u} ↔ TeichmullerTukeyPrinciple.{u} :=
  zorn_hausdorff_kuratowski_tukey_equiv.out 3 4

/-- Equivalence between `TeichmullerTukeyPrinciple.{u}` and `ZornPrinciple.{u}`. -/
theorem tukeyTeichmuller_iff_zorn :
    TeichmullerTukeyPrinciple.{u} ↔ ZornPrinciple.{u} :=
  zorn_hausdorff_kuratowski_tukey_equiv.out 4 1

end EquivalenceWeb

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Bourbaki–Witt Non-Vacuity Witness (`Set ℕ`)**: On `(Set ℕ, ⊆)` (a `CompleteLattice` and
hence `ChainCompletePartialOrder`), the progressive monotone map `S ↦ S ∪ Nat.succ '' S`
admits fixed point `Set.Ici 3` above `{3}`, strictly larger than `{3}` and properly contained in
`Set.univ`. -/
theorem setNat_bourbakiWitt_witness :
    IsLeast {S : Set ℕ | {3} ⊆ S ∧ S ∪ Nat.succ '' S = S} (Set.Ici 3) ∧
      ({3} : Set ℕ) ⊂ Set.Ici 3 ∧ (Set.Ici 3 : Set ℕ) ⊂ Set.univ := by
  have hfix : (Set.Ici 3 : Set ℕ) ∪ Nat.succ '' Set.Ici 3 = Set.Ici 3 := by
    refine Subset.antisymm ?_ Set.subset_union_left
    rintro n (hn | ⟨m, hm, rfl⟩)
    · exact hn
    · exact le_trans hm (Nat.le_succ m)
  have hleast :
      IsLeast {S : Set ℕ | {3} ⊆ S ∧ S ∪ Nat.succ '' S = S} (Set.Ici 3) := by
    refine ⟨⟨fun _ hx ↦ by subst hx; exact (le_rfl : (3 : ℕ) ≤ 3), hfix⟩, ?_⟩
    rintro S ⟨h3S, hSfix⟩ n hn
    have hmem : ∀ k : ℕ, 3 + k ∈ S := by
      intro k
      induction k with
      | zero => exact h3S rfl
      | succ k ih =>
        have hstep : 3 + k + 1 ∈ S ∪ Nat.succ '' S := Or.inr ⟨3 + k, ih, rfl⟩
        exact hSfix ▸ hstep
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    simpa [← hk] using hmem k
  refine ⟨hleast, ⟨fun _ hx ↦ by subst hx; exact (le_rfl : (3 : ℕ) ≤ 3), fun hsub ↦ ?_⟩,
    Set.subset_univ _, fun hsub ↦ ?_⟩
  · have h4 : (4 : ℕ) ∈ ({3} : Set ℕ) := hsub (by decide : (3 : ℕ) ≤ 4)
    cases h4
  · have h0 : (0 : ℕ) ∈ Set.Ici 3 := hsub (Set.mem_univ 0)
    exact absurd h0 (by decide)

/-- **Chain-Completeness Sharpness Witness (`ℕ`)**: The natural numbers `ℕ` admit a progressive
map (`Nat.succ`) with no fixed point, proving that `ℕ` cannot carry a
`ChainCompletePartialOrder` structure extending its standard order. -/
theorem nat_not_chainComplete_witness :
    (∀ n : ℕ, n ≤ Nat.succ n) ∧ (∀ n : ℕ, Nat.succ n ≠ n) ∧
      ¬ ∃ inst : ChainCompletePartialOrder ℕ,
        inst.toPartialOrder = (inferInstance : PartialOrder ℕ) := by
  refine ⟨Nat.le_succ, Nat.succ_ne_self, ?_⟩
  rintro ⟨inst, hpo⟩
  have hprog : ∀ n : ℕ, inst.le n (Nat.succ n) := by
    intro n
    change (inst.toPartialOrder).le n (n + 1)
    rw [hpo]
    exact Nat.le_succ n
  obtain ⟨x, _, hx⟩ := @bourbakiWitt_progressive_fixedPoint ℕ inst 0 Nat.succ hprog
  exact Nat.succ_ne_self x hx

/-- **Finite Character Non-Vacuity Witness**: The set of chains in `(ℕ, ≤)` has finite
character, and `Set.univ : Set ℕ` is its unique maximal chain. -/
theorem isOfFiniteCharacter_isChain_nat_witness :
    Order.IsOfFiniteCharacter {c : Set ℕ | IsChain (· ≤ ·) c} ∧
      IsMaxChain (· ≤ ·) (Set.univ : Set ℕ) := by
  refine ⟨isOfFiniteCharacter_isChain (· ≤ ·), ?_⟩
  refine ⟨fun a _ b _ _ ↦ le_total a b, fun t _ ht ↦ Subset.antisymm ht (Set.subset_univ t)⟩

/-- **Finite Character Sharpness Witness**: The family `{s : Set ℕ | s.Infinite}` of infinite
subsets of `ℕ` fails finite character (every finite subset of an infinite set fails membership),
showing why finite character is essential in the Teichmüller–Tukey lemma. -/
theorem not_isOfFiniteCharacter_infinite_nat :
    ¬ Order.IsOfFiniteCharacter {s : Set ℕ | s.Infinite} := by
  intro hF
  have huniv : (Set.univ : Set ℕ) ∈ {s : Set ℕ | s.Infinite} := Set.infinite_univ
  have hfin : (∅ : Set ℕ) ∈ {s : Set ℕ | s.Infinite} :=
    (hF Set.univ).mp huniv ∅ (Set.empty_subset _) Set.finite_empty
  exact hfin Set.finite_empty

/-- **Pataraia DCPO Witness (`Set ℕ`)**: Applying `pataraia_dcpo_leastFixedPoint` to the
monotone operator `S ↦ S ∪ {0} ∪ Nat.succ '' S` on `Set ℕ` yields `Set.univ` as its least fixed
point (demonstrating non-vacuity of the choice-free Pataraia theorem). -/
theorem pataraia_dcpo_witness_setNat :
    let F : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ S ∪ {0} ∪ Nat.succ '' S,
       fun _ _ h ↦ Set.union_subset_union
         (Set.union_subset_union_left _ h) (Set.image_mono h)⟩
    ∃ μ : Set ℕ, F μ = μ ∧
      IsLeast {S : Set ℕ | F S ≤ S} μ ∧
      IsLeast (Function.fixedPoints F) μ ∧
      μ = Set.univ := by
  let F : Set ℕ →o Set ℕ :=
    ⟨fun S ↦ S ∪ {0} ∪ Nat.succ '' S,
     fun _ _ h ↦ Set.union_subset_union
       (Set.union_subset_union_left _ h) (Set.image_mono h)⟩
  obtain ⟨μ, hμ_fix, hμ_pre, hμ_fp⟩ := pataraia_dcpo_leastFixedPoint F
  have hμ_univ : μ = Set.univ := by
    refine Subset.antisymm (Set.subset_univ _) fun n _ ↦ ?_
    have hall : ∀ k : ℕ, k ∈ μ := by
      intro k
      induction k with
      | zero =>
        have h0 : (0 : ℕ) ∈ F μ := Or.inl (Or.inr rfl)
        exact hμ_fix ▸ h0
      | succ k ih =>
        have hs : k + 1 ∈ F μ := Or.inr ⟨k, ih, rfl⟩
        exact hμ_fix ▸ hs
    exact hall n
  exact ⟨μ, hμ_fix, hμ_pre, hμ_fp, hμ_univ⟩

/-- **Abstract DCPO Pataraia Witness (`Set ℕ`)**: Calling
`pataraia_isDirectedComplete_leastFixedPoint` directly on `(Set ℕ, ⊆)` with existential directed
suprema `D ↦ ⟨⋃₀ D, isLUB_sUnion⟩` produces `Set.univ` as the least fixed point of
`S ↦ S ∪ {0} ∪ Nat.succ '' S`. -/
theorem pataraia_isDirectedComplete_witness_setNat :
    let F : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ S ∪ {0} ∪ Nat.succ '' S,
       fun _ _ h ↦ Set.union_subset_union
         (Set.union_subset_union_left _ h) (Set.image_mono h)⟩
    ∃ μ : Set ℕ, F μ = μ ∧
      IsLeast {S : Set ℕ | F S ≤ S} μ ∧
      IsLeast (Function.fixedPoints F) μ ∧
      μ = Set.univ := by
  let F : Set ℕ →o Set ℕ :=
    ⟨fun S ↦ S ∪ {0} ∪ Nat.succ '' S,
     fun _ _ h ↦ Set.union_subset_union
       (Set.union_subset_union_left _ h) (Set.image_mono h)⟩
  have hDCPO : ∀ ⦃D : Set (Set ℕ)⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : Set ℕ, IsLUB D u :=
    fun D _ _ ↦ ⟨⋃₀ D, fun _ h ↦ Set.subset_sUnion_of_mem h, fun _ h ↦ Set.sUnion_subset h⟩
  obtain ⟨μ, hμ_fix, hμ_pre, hμ_fp⟩ := pataraia_isDirectedComplete_leastFixedPoint hDCPO F
  have hμ_univ : μ = Set.univ := by
    refine Subset.antisymm (Set.subset_univ _) fun n _ ↦ ?_
    have hall : ∀ k : ℕ, k ∈ μ := by
      intro k
      induction k with
      | zero =>
        have h0 : (0 : ℕ) ∈ F μ := Or.inl (Or.inr rfl)
        exact hμ_fix ▸ h0
      | succ k ih =>
        have hs : k + 1 ∈ F μ := Or.inr ⟨k, ih, rfl⟩
        exact hμ_fix ▸ hs
    exact hall n
  exact ⟨μ, hμ_fix, hμ_pre, hμ_fp, hμ_univ⟩

end Witnesses

end Order.HigmanBourbakiDilworth
