module

public import PaperLib.SetTheory.InnerModel.Constructible
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.PiLex
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.FinCases

/-!
# Gödel's Definable Power Operation, Fundamental Operations, and Constructible Hierarchy

This module develops Gödel's definable powerset operation `firstOrderDefinableSubsets`, the
constructible stage hierarchy `godelConstructibleStage`, Gödel's eight fundamental (rudimentary)
operations `godelOp1` through `godelOp8` with explicit finite-stage bounds and closure on limit
stages `L_α` and on the constructible universe `L`, the canonical global well-ordering
`constructibleLT` (`<_L`) constructed by transfinite recursion along `(stage, formula, parameter
tuple)` via an explicit injective Gödel coding of formulas in the language of set theory, and the
verification of the ZF axioms on `L` together with reflection to transitive, Gödel-closed limit
stages.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SetTheory.BaumgartnerMillikenDef.firstOrderDefinableSubsets`: first-order definable powerset
  $\mathcal{D}(x)$, extending `ZFSet.definablePowerset`.
* `SetTheory.BaumgartnerMillikenDef.godelConstructibleStage`: constructible hierarchy stages
  $L_\alpha$, extending `ZFSet.constructible`.
* `SetTheory.BaumgartnerMillikenDef.godelOp1` .. `godelOp8`: Gödel's eight fundamental operations
  $\mathcal{F}_1, \dots, \mathcal{F}_8$ on `ZFSet`.
* `SetTheory.BaumgartnerMillikenDef.ClosedUnderGodelOps`: closure of a class under all eight
  Gödel operations.
* `SetTheory.BaumgartnerMillikenDef.setFormulaCode`: explicit injective Gödel numbering of
  bounded formulas in `FirstOrder.Language.set`.
* `SetTheory.BaumgartnerMillikenDef.stageOrder`: coherent strict well-ordering of $L_\alpha$
  built by transfinite recursion along `(formula, parameter tuple)`.
* `SetTheory.BaumgartnerMillikenDef.constructibleStageOf` and
  `SetTheory.BaumgartnerMillikenDef.constructibleLT`: minimal constructible stage and global
  canonical well-ordering $<_L$ on `ZFSet.constructibleClass`.
-/

open FirstOrder FirstOrder.Language
open scoped Cardinal ZFSet

universe u

public section

namespace SetTheory.BaumgartnerMillikenDef

/-! ### First-order definable powerset -/

/-- The first-order definable powerset $\mathcal{D}(x)$ of a set `x : ZFSet.{u}`, consisting of
all subsets of `x` definable over $(x, \in)$ by a first-order formula with parameters from `x`. -/
noncomputable def firstOrderDefinableSubsets (x : ZFSet.{u}) : ZFSet.{u} :=
  x.definablePowerset

/-- Definitional unfolding of `firstOrderDefinableSubsets`. -/
theorem firstOrderDefinableSubsets_def (x : ZFSet.{u}) :
    firstOrderDefinableSubsets x = x.definablePowerset := by delta firstOrderDefinableSubsets; rfl

/-- Membership characterization of `firstOrderDefinableSubsets x`. -/
theorem mem_firstOrderDefinableSubsets_iff {x y : ZFSet.{u}} :
    y ∈ firstOrderDefinableSubsets x ↔
      y ⊆ x ∧ ∃ φ : Language.set.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
        ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize (Sum.elim id ![z]) :=
  ZFSet.mem_definablePowerset_iff

/-- Bounded-formula characterization of membership in `firstOrderDefinableSubsets x`. -/
theorem mem_firstOrderDefinableSubsets_iff_boundedFormula {x y : ZFSet.{u}} :
    y ∈ firstOrderDefinableSubsets x ↔
      y ⊆ x ∧ ∃ φ : Language.set.BoundedFormula (x : ZFClass.{u}) 1,
        ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize id ![z] :=
  ZFSet.mem_definablePowerset_iff_boundedFormula

/-- Every first-order definable subset of `x` belongs to `x.powerset`. -/
theorem firstOrderDefinableSubsets_subset_powerset (x : ZFSet.{u}) :
    firstOrderDefinableSubsets x ⊆ x.powerset :=
  ZFSet.definablePowerset_subset_powerset x

/-- For every infinite set `x`, `firstOrderDefinableSubsets x` is a strict subset of
`x.powerset`. -/
theorem firstOrderDefinableSubsets_ssubset_powerset_of_infinite {x : ZFSet.{u}}
    (hx : ℵ₀ ≤ x.card) :
    firstOrderDefinableSubsets x ⊂ x.powerset :=
  ZFSet.definablePowerset_ssubset_powerset_of_aleph0_le_card hx

/-- For every finite set `x`, `firstOrderDefinableSubsets x` coincides with `x.powerset`. -/
theorem firstOrderDefinableSubsets_eq_powerset_of_finite {x : ZFSet.{u}}
    (hx : (x : Set ZFSet.{u}).Finite) :
    firstOrderDefinableSubsets x = x.powerset :=
  ZFSet.definablePowerset_eq_powerset_of_finite hx

/-- Cardinality upper bound for `firstOrderDefinableSubsets x`. -/
theorem card_firstOrderDefinableSubsets_le (x : ZFSet.{u}) :
    (firstOrderDefinableSubsets x).card ≤ max ℵ₀ x.card :=
  ZFSet.card_definablePowerset_le x

/-- Transitivity preservation: if `x` is transitive, then so is `firstOrderDefinableSubsets x`. -/
theorem isTransitive_firstOrderDefinableSubsets {x : ZFSet.{u}} (hx : x.IsTransitive) :
    (firstOrderDefinableSubsets x).IsTransitive :=
  hx.definablePowerset

/-- Every transitive set `x` is contained in `firstOrderDefinableSubsets x`. -/
theorem subset_firstOrderDefinableSubsets_of_isTransitive {x : ZFSet.{u}} (hx : x.IsTransitive) :
    x ⊆ firstOrderDefinableSubsets x :=
  hx.subset_definablePowerset

/-- The definable powerset of the empty set is `{∅}`. -/
@[simp]
theorem firstOrderDefinableSubsets_empty :
    firstOrderDefinableSubsets (∅ : ZFSet.{u}) = ({∅} : ZFSet.{u}) := by
  have hfin : ((∅ : ZFSet.{u}) : Set ZFSet.{u}).Finite :=
    (by ext z; simp : ((∅ : ZFSet.{u}) : Set ZFSet.{u}) = ∅) ▸ Set.finite_empty
  rw [firstOrderDefinableSubsets_eq_powerset_of_finite hfin]
  ext z; rw [ZFSet.mem_powerset, ZFSet.mem_singleton]
  exact ⟨fun h ↦ ZFSet.ext fun w ↦ ⟨fun hw ↦ (ZFSet.notMem_empty w (h hw)).elim,
    fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩, fun h _ hw ↦ h ▸ hw⟩

private lemma omega_card_eq_aleph0 : (ZFSet.omega.{u}).card = ℵ₀ := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]

/-- There exists a nonempty transitive finite set `x` whose definable powerset equals its full
powerset. -/
theorem exists_finite_nonempty_firstOrderDefinableSubsets_eq_powerset :
    ∃ x : ZFSet.{u}, x.IsTransitive ∧ x ≠ ∅ ∧ firstOrderDefinableSubsets x = x.powerset := by
  refine ⟨({∅} : ZFSet.{u}), fun y hy z hz ↦ ?_, fun h ↦ ?_,
    firstOrderDefinableSubsets_eq_powerset_of_finite ?_⟩
  · rw [ZFSet.mem_singleton] at hy; subst hy; exact (ZFSet.notMem_empty z hz).elim
  · have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [h] at hmem; exact ZFSet.notMem_empty ∅ hmem
  · exact (by ext z; simp : (({∅} : ZFSet.{u}) : Set ZFSet.{u}) = {∅}) ▸ Set.finite_singleton ∅

/-- `ZFSet.omega` is an infinite transitive set whose definable powerset is a strict subset of its
full powerset. -/
theorem exists_infinite_strict_firstOrderDefinableSubsets :
    ∃ x : ZFSet.{u}, x.IsTransitive ∧ ℵ₀ ≤ x.card ∧
      firstOrderDefinableSubsets x ⊂ x.powerset :=
  ⟨ZFSet.omega.{u}, ZFSet.isTransitive_omega, omega_card_eq_aleph0.ge,
    firstOrderDefinableSubsets_ssubset_powerset_of_infinite omega_card_eq_aleph0.ge⟩

/-- There exists a subset of `ZFSet.omega` that is not first-order definable over
`(ZFSet.omega, ∈)`. -/
theorem exists_non_definable_subset_omega :
    ∃ y : ZFSet.{u}, y ⊆ ZFSet.omega.{u} ∧ y ∉ firstOrderDefinableSubsets ZFSet.omega.{u} := by
  obtain ⟨_, hnot⟩ := ssubset_iff_subset_not_subset.mp
    (firstOrderDefinableSubsets_ssubset_powerset_of_infinite omega_card_eq_aleph0.ge)
  by_contra! h
  exact hnot fun y hy ↦ h y (ZFSet.mem_powerset.mp hy)

/-! ### Constructible hierarchy stages and ordinal spine -/

/-- Stage `L_α` of Gödel's constructible hierarchy, extending `ZFSet.constructible`. -/
noncomputable def godelConstructibleStage (α : Ordinal.{u}) : ZFSet.{u} := ZFSet.constructible α

/-- Definitional unfolding of `godelConstructibleStage`. -/
theorem godelConstructibleStage_def (α : Ordinal.{u}) :
    godelConstructibleStage α = ZFSet.constructible α := by rfl

/-- Base stage: $L_0 = \emptyset$. -/
@[simp]
theorem godelConstructibleStage_zero : godelConstructibleStage (0 : Ordinal.{u}) = ∅ :=
  ZFSet.constructible_zero

/-- Successor stage: $L_{\alpha + 1} = \mathcal{D}(L_\alpha)$. -/
@[simp]
theorem godelConstructibleStage_succ (α : Ordinal.{u}) :
    godelConstructibleStage (α + 1) = firstOrderDefinableSubsets (godelConstructibleStage α) :=
  ZFSet.constructible_add_one α

/-- Limit stage: $L_\lambda = \bigcup_{\beta < \lambda} L_\beta$ for every limit ordinal
$\lambda$. -/
theorem godelConstructibleStage_of_isSuccLimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    godelConstructibleStage α = ⋃ b : Set.Iio α, godelConstructibleStage b.1 :=
  ZFSet.constructible_of_isSuccLimit hα

/-- Monotonicity of the constructible hierarchy: $\alpha \le \beta \implies L_\alpha \subseteq
L_\beta$. -/
theorem godelConstructibleStage_mono : Monotone godelConstructibleStage.{u} :=
  fun _ _ h ↦ ZFSet.constructible_subset_of_le h

/-- Strict monotonicity of the constructible hierarchy: $\alpha < \beta \implies L_\alpha \subset
L_\beta$. -/
theorem godelConstructibleStage_strictMono : StrictMono godelConstructibleStage.{u} :=
  ZFSet.constructible_strictMono

/-- Coincidence with the von Neumann cumulative hierarchy at every finite stage: $L_n = V_n$. -/
theorem godelConstructibleStage_natCast (n : ℕ) :
    godelConstructibleStage (n : Ordinal.{u}) = ZFSet.vonNeumann (n : Ordinal.{u}) :=
  ZFSet.constructible_natCast n

/-- Coincidence with the von Neumann cumulative hierarchy at $\omega$: $L_\omega = V_\omega$. -/
theorem godelConstructibleStage_omega0 :
    godelConstructibleStage (Ordinal.omega0 : Ordinal.{u}) =
      ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := ZFSet.constructible_omega0

/-- Strict separation from the von Neumann hierarchy at $\omega + 1$: $L_{\omega+1} \subset
V_{\omega+1}$. -/
theorem godelConstructibleStage_omega0_add_one_ssubset_vonNeumann :
    godelConstructibleStage ((Ordinal.omega0 : Ordinal.{u}) + 1) ⊂
      ZFSet.vonNeumann ((Ordinal.omega0 : Ordinal.{u}) + 1) :=
  ZFSet.constructible_omega0_add_one_ssubset_vonNeumann

/-- Cardinality of infinite constructible stages: $|L_\alpha| = |\alpha|$ for all
$\alpha \ge \omega$. -/
theorem card_godelConstructibleStage_of_omega0_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    (godelConstructibleStage α).card = α.card := ZFSet.card_constructible_of_omega0_le hα

/-- Structural summary of every constructible stage `L_α`: transitivity, stage membership
`L_α ∈ L_{α+1}`, containment in `V_{α+1}`, and exact ordinal spine `L_α ∩ On = α`. -/
theorem constructibleStage_transitive_ordinalSpine (α : Ordinal.{u}) :
    (godelConstructibleStage α).IsTransitive ∧
      godelConstructibleStage α ∈ godelConstructibleStage (α + 1) ∧
      godelConstructibleStage (α + 1) ⊆ ZFSet.vonNeumann (α + 1) ∧
      (godelConstructibleStage α).sep ZFSet.IsOrdinal = α.toZFSet :=
  ⟨ZFSet.isTransitive_constructible α, ZFSet.constructible_mem_of_lt (Order.lt_succ α),
    ZFSet.constructible_subset_vonNeumann (α + 1), ZFSet.sep_isOrdinal_constructible α⟩

/-! ### Gödel's eight fundamental (rudimentary) operations -/

/-- Gödel's operation $\mathcal{F}_1(x, y) = \{x, y\}$ (unordered pair). -/
noncomputable def godelOp1 (x y : ZFSet.{u}) : ZFSet.{u} := ({x, y} : ZFSet.{u})

/-- Gödel's operation $\mathcal{F}_2(x) = \{(a, b) \in x \times x \mid a \in b\}$
(membership relation on $x$). -/
noncomputable def godelOp2 (x : ZFSet.{u}) : ZFSet.{u} :=
  (x.prod x).sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ a ∈ b

/-- Gödel's operation $\mathcal{F}_3(x, y) = x \setminus y$ (set difference). -/
noncomputable def godelOp3 (x y : ZFSet.{u}) : ZFSet.{u} := x \ y

/-- Gödel's operation $\mathcal{F}_4(x, y) = \{(a, b) \in x \mid a \in y\}$
(domain restriction of $x$ to $y$). -/
noncomputable def godelOp4 (x y : ZFSet.{u}) : ZFSet.{u} :=
  x.sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ a ∈ y

/-- Gödel's operation $\mathcal{F}_5(x) = \{a \mid \exists b,\, (a, b) \in x\}$ (domain of $x$). -/
noncomputable def godelOp5 (x : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.sUnion (ZFSet.sUnion x)).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ x

/-- Gödel's operation $\mathcal{F}_6(x) = \{(a, b) \mid (b, a) \in x\}$ (converse of $x$). -/
noncomputable def godelOp6 (x : ZFSet.{u}) : ZFSet.{u} :=
  let u2 := ZFSet.sUnion (ZFSet.sUnion x)
  (u2.prod u2).sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ ZFSet.pair b a ∈ x

/-- Gödel's operation $\mathcal{F}_7(x) = \{(b, (c, a)) \mid (a, (b, c)) \in x\}$
(cyclic permutation of triples). -/
noncomputable def godelOp7 (x : ZFSet.{u}) : ZFSet.{u} :=
  let u2 := ZFSet.sUnion (ZFSet.sUnion x)
  let u4 := ZFSet.sUnion (ZFSet.sUnion u2)
  (u4.prod (u4.prod u2)).sep fun p ↦
    ∃ a b c, p = ZFSet.pair b (ZFSet.pair c a) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x

/-- Gödel's operation $\mathcal{F}_8(x) = \{(a, (c, b)) \mid (a, (b, c)) \in x\}$
(transposition of the last two coordinates of triples). -/
noncomputable def godelOp8 (x : ZFSet.{u}) : ZFSet.{u} :=
  let u2 := ZFSet.sUnion (ZFSet.sUnion x)
  let u4 := ZFSet.sUnion (ZFSet.sUnion u2)
  (u2.prod (u4.prod u4)).sep fun p ↦
    ∃ a b c, p = ZFSet.pair a (ZFSet.pair c b) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x

/-- Definitional unfolding of `godelOp1`. -/
theorem godelOp1_def (x y : ZFSet.{u}) : godelOp1 x y = ({x, y} : ZFSet.{u}) := by rfl

/-- Definitional unfolding of `godelOp2`. -/
theorem godelOp2_def (x : ZFSet.{u}) :
    godelOp2 x = (x.prod x).sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ a ∈ b := by rfl

/-- Definitional unfolding of `godelOp3`. -/
theorem godelOp3_def (x y : ZFSet.{u}) : godelOp3 x y = x \ y := by rfl

/-- Definitional unfolding of `godelOp4`. -/
theorem godelOp4_def (x y : ZFSet.{u}) :
    godelOp4 x y = x.sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ a ∈ y := by rfl

/-- Definitional unfolding of `godelOp5`. -/
theorem godelOp5_def (x : ZFSet.{u}) :
    godelOp5 x = (ZFSet.sUnion (ZFSet.sUnion x)).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ x := by rfl

/-- Definitional unfolding of `godelOp6`. -/
theorem godelOp6_def (x : ZFSet.{u}) :
    godelOp6 x = ((ZFSet.sUnion (ZFSet.sUnion x)).prod (ZFSet.sUnion (ZFSet.sUnion x))).sep
      fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ ZFSet.pair b a ∈ x := by rfl

/-- Definitional unfolding of `godelOp7`. -/
theorem godelOp7_def (x : ZFSet.{u}) :
    godelOp7 x =
      let u2 := ZFSet.sUnion (ZFSet.sUnion x)
      let u4 := ZFSet.sUnion (ZFSet.sUnion u2)
      (u4.prod (u4.prod u2)).sep fun p ↦
        ∃ a b c, p = ZFSet.pair b (ZFSet.pair c a) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x := by
  rfl

/-- Definitional unfolding of `godelOp8`. -/
theorem godelOp8_def (x : ZFSet.{u}) :
    godelOp8 x =
      let u2 := ZFSet.sUnion (ZFSet.sUnion x)
      let u4 := ZFSet.sUnion (ZFSet.sUnion u2)
      (u2.prod (u4.prod u4)).sep fun p ↦
        ∃ a b c, p = ZFSet.pair a (ZFSet.pair c b) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x := by
  rfl

private lemma mem_sUnion_sUnion_of_pair_mem_left {a b x : ZFSet.{u}} (h : ZFSet.pair a b ∈ x) :
    a ∈ ZFSet.sUnion (ZFSet.sUnion x) := by
  have hs : ({a} : ZFSet.{u}) ∈ ZFSet.sUnion x :=
    ZFSet.mem_sUnion.mpr ⟨ZFSet.pair a b, h, by simp [ZFSet.pair]⟩
  exact ZFSet.mem_sUnion.mpr ⟨{a}, hs, ZFSet.mem_singleton.mpr rfl⟩

private lemma mem_sUnion_sUnion_of_pair_mem_right {a b x : ZFSet.{u}} (h : ZFSet.pair a b ∈ x) :
    b ∈ ZFSet.sUnion (ZFSet.sUnion x) := by
  have hp : ({a, b} : ZFSet.{u}) ∈ ZFSet.sUnion x :=
    ZFSet.mem_sUnion.mpr ⟨ZFSet.pair a b, h, by simp [ZFSet.pair]⟩
  exact ZFSet.mem_sUnion.mpr ⟨{a, b}, hp, by simp⟩

private lemma triple_mem_sUnion4 {a b c x : ZFSet.{u}}
    (h : ZFSet.pair a (ZFSet.pair b c) ∈ x) :
    a ∈ ZFSet.sUnion (ZFSet.sUnion x) ∧
      b ∈ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion x))) ∧
      c ∈ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion x))) :=
  have hbc := mem_sUnion_sUnion_of_pair_mem_right h
  ⟨mem_sUnion_sUnion_of_pair_mem_left h,
    mem_sUnion_sUnion_of_pair_mem_left hbc, mem_sUnion_sUnion_of_pair_mem_right hbc⟩

/-- Membership characterization of `godelOp1`. -/
@[simp]
theorem mem_godelOp1_iff {x y z : ZFSet.{u}} : z ∈ godelOp1 x y ↔ z = x ∨ z = y := by
  simp [godelOp1_def]

/-- Membership characterization of `godelOp2`. -/
theorem mem_godelOp2_iff {x z : ZFSet.{u}} :
    z ∈ godelOp2 x ↔ ∃ a ∈ x, ∃ b ∈ x, z = ZFSet.pair a b ∧ a ∈ b := by
  rw [godelOp2_def, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨⟨a, hax, b, hbx, rfl⟩, a', b', hEq, hab⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hEq
    exact ⟨a, hax, b, hbx, rfl, hab⟩
  · rintro ⟨a, hax, b, hbx, rfl, hab⟩; exact ⟨⟨a, hax, b, hbx, rfl⟩, a, b, rfl, hab⟩

/-- Membership characterization of `godelOp3`. -/
@[simp]
theorem mem_godelOp3_iff {x y z : ZFSet.{u}} : z ∈ godelOp3 x y ↔ z ∈ x ∧ z ∉ y := by
  rw [godelOp3_def, ZFSet.mem_sdiff]

/-- Membership characterization of `godelOp4`. -/
theorem mem_godelOp4_iff {x y z : ZFSet.{u}} :
    z ∈ godelOp4 x y ↔ z ∈ x ∧ ∃ a b, z = ZFSet.pair a b ∧ a ∈ y := by
  rw [godelOp4_def, ZFSet.mem_sep]

/-- Membership characterization of `godelOp5`. -/
theorem mem_godelOp5_iff {x a : ZFSet.{u}} : a ∈ godelOp5 x ↔ ∃ b, ZFSet.pair a b ∈ x := by
  rw [godelOp5_def, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨b, hb⟩ ↦ ⟨mem_sUnion_sUnion_of_pair_mem_left hb, b, hb⟩⟩

/-- Membership characterization of `godelOp6`. -/
theorem mem_godelOp6_iff {x z : ZFSet.{u}} :
    z ∈ godelOp6 x ↔ ∃ a b, z = ZFSet.pair a b ∧ ZFSet.pair b a ∈ x := by
  rw [godelOp6_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, b, hz, hba⟩ ↦ ?_⟩
  subst hz
  exact ⟨ZFSet.mem_prod.mpr ⟨a, mem_sUnion_sUnion_of_pair_mem_right hba,
    b, mem_sUnion_sUnion_of_pair_mem_left hba, rfl⟩, a, b, rfl, hba⟩

/-- Membership characterization of `godelOp7`. -/
theorem mem_godelOp7_iff {x z : ZFSet.{u}} :
    z ∈ godelOp7 x ↔
      ∃ a b c, z = ZFSet.pair b (ZFSet.pair c a) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x := by
  rw [godelOp7_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, b, c, hz, habc⟩ ↦ ?_⟩
  subst hz; obtain ⟨ha, hb, hc⟩ := triple_mem_sUnion4 habc
  exact ⟨ZFSet.mem_prod.mpr ⟨b, hb, ZFSet.pair c a, ZFSet.mem_prod.mpr ⟨c, hc, a, ha, rfl⟩, rfl⟩,
    a, b, c, rfl, habc⟩

/-- Membership characterization of `godelOp8`. -/
theorem mem_godelOp8_iff {x z : ZFSet.{u}} :
    z ∈ godelOp8 x ↔
      ∃ a b c, z = ZFSet.pair a (ZFSet.pair c b) ∧ ZFSet.pair a (ZFSet.pair b c) ∈ x := by
  rw [godelOp8_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, b, c, hz, habc⟩ ↦ ?_⟩
  subst hz; obtain ⟨ha, hb, hc⟩ := triple_mem_sUnion4 habc
  exact ⟨ZFSet.mem_prod.mpr ⟨a, ha, ZFSet.pair c b, ZFSet.mem_prod.mpr ⟨c, hc, b, hb, rfl⟩, rfl⟩,
    a, b, c, rfl, habc⟩

/-- Closure of a class `M : ZFClass.{u}` under all eight of Gödel's fundamental operations. -/
def ClosedUnderGodelOps (M : ZFClass.{u}) : Prop :=
  (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp1 x y ∈ M) ∧
  (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp2 x ∈ M) ∧
  (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp3 x y ∈ M) ∧
  (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp4 x y ∈ M) ∧
  (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp5 x ∈ M) ∧
  (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp6 x ∈ M) ∧
  (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp7 x ∈ M) ∧
  (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp8 x ∈ M)

/-- Definitional unfolding of `ClosedUnderGodelOps`. -/
theorem closedUnderGodelOps_def (M : ZFClass.{u}) :
    ClosedUnderGodelOps M =
      ((∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp1 x y ∈ M) ∧
       (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp2 x ∈ M) ∧
       (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp3 x y ∈ M) ∧
       (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp4 x y ∈ M) ∧
       (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp5 x ∈ M) ∧
       (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp6 x ∈ M) ∧
       (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp7 x ∈ M) ∧
       (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp8 x ∈ M)) := by delta ClosedUnderGodelOps; rfl

/-- Characterization of `ClosedUnderGodelOps`. -/
theorem closedUnderGodelOps_iff {M : ZFClass.{u}} :
    ClosedUnderGodelOps M ↔
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp1 x y ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp2 x ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp3 x y ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → godelOp4 x y ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp5 x ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp6 x ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp7 x ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → godelOp8 x ∈ M) := Iff.rfl

private def isSingletonFormula {M : ZFClass.{u}} {n : ℕ}
    (a s : Language.set.Term (M ⊕ Fin n)) : Language.set.BoundedFormula M n :=
  (((Term.var (Sum.inr (Fin.last n))).bdMem (s.liftAt 1 n)).iff
    ((Term.var (Sum.inr (Fin.last n))).bdEqual (a.liftAt 1 n))).all

private lemma realize_isSingletonFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (a s : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (isSingletonFormula a s).Realize id xs ↔
      (s.realize (Sum.elim id xs)).1 = ({(a.realize (Sum.elim id xs)).1} : ZFSet.{u}) := by
  simp only [isSingletonFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    Term.realize_bdMem, BoundedFormula.realize_bdEqual, ZFClass.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_liftAt_one_self, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by simp [h]⟩
  ext z; rw [ZFSet.mem_singleton]
  exact ⟨fun hzs ↦ (h ⟨z, hM.mem_of_mem (s.realize (Sum.elim id xs)).2 hzs⟩).mp hzs,
    fun hza ↦ hza ▸ (h (a.realize (Sum.elim id xs))).mpr rfl⟩

private def isPairFormula {M : ZFClass.{u}} {n : ℕ}
    (a b q : Language.set.Term (M ⊕ Fin n)) : Language.set.BoundedFormula M n :=
  let vs : Language.set.Term (M ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last n).castSucc)
  let vp : Language.set.Term (M ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last (n + 1)))
  let a' := (a.liftAt 1 n).liftAt 1 (n + 1)
  let b' := (b.liftAt 1 n).liftAt 1 (n + 1)
  let q' := (q.liftAt 1 n).liftAt 1 (n + 1)
  ((isSingletonFormula a' vs ⊓ ZFClass.isUpairFormula a' b' vp) ⊓
    ZFClass.isUpairFormula vs vp q').ex.ex

private lemma realize_isPairFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (a b q : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (isPairFormula a b q).Realize id xs ↔
      (q.realize (Sum.elim id xs)).1 =
        ZFSet.pair (a.realize (Sum.elim id xs)).1 (b.realize (Sum.elim id xs)).1 := by
  simp only [isPairFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isSingletonFormula hM, ZFClass.realize_isUpairFormula hM,
    Term.realize_liftAt_one_self, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun ⟨_, _, ⟨hs, hp⟩, hq⟩ ↦ by rw [hq, hs, hp]; rfl, fun hq ↦ ?_⟩
  have hqM : (q.realize (Sum.elim id xs)).1 ∈ M := (q.realize (Sum.elim id xs)).2
  exact ⟨⟨_, hM.mem_of_mem hqM (by rw [hq]; simp [ZFSet.pair])⟩,
    ⟨_, hM.mem_of_mem hqM (by rw [hq]; simp [ZFSet.pair])⟩, ⟨rfl, rfl⟩, hq⟩

private lemma pair_mem_trans_left {t a b : ZFSet.{u}} (ht : t.IsTransitive)
    (h : ZFSet.pair a b ∈ t) : a ∈ t :=
  ht.mem_trans (ZFSet.mem_singleton.mpr rfl) (ht.mem_trans (by simp [ZFSet.pair]) h)

private lemma pair_mem_trans_right {t a b : ZFSet.{u}} (ht : t.IsTransitive)
    (h : ZFSet.pair a b ∈ t) : b ∈ t :=
  ht.mem_trans (by simp : b ∈ ({a, b} : ZFSet.{u}))
    (ht.mem_trans (by simp [ZFSet.pair] : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b) h)

private lemma triple_mem_trans {t a b c : ZFSet.{u}} (ht : t.IsTransitive)
    (h : ZFSet.pair a (ZFSet.pair b c) ∈ t) :
    a ∈ t ∧ b ∈ t ∧ c ∈ t ∧ ZFSet.pair b c ∈ t :=
  have hbc := pair_mem_trans_right ht h
  ⟨pair_mem_trans_left ht h, pair_mem_trans_left ht hbc, pair_mem_trans_right ht hbc, hbc⟩

private lemma stage_le_add_two (α : Ordinal.{u}) :
    godelConstructibleStage α ⊆ godelConstructibleStage (α + 1 + 1) :=
  godelConstructibleStage_mono (le_trans (Order.le_succ α) (Order.le_succ (α + 1)))

private lemma add_three_eq (α : Ordinal.{u}) : α + (3 : Ordinal.{u}) = α + 1 + 1 + 1 := by
  simp only [show (3 : Ordinal.{u}) = ((1 + 1 + 1 : ℕ) : Ordinal.{u}) from rfl, Nat.cast_add,
    Nat.cast_one, add_assoc]

private lemma add_five_eq (α : Ordinal.{u}) :
    α + (5 : Ordinal.{u}) = α + 1 + 1 + 1 + 1 + 1 := by
  simp only [show (5 : Ordinal.{u}) = ((1 + 1 + 1 + 1 + 1 : ℕ) : Ordinal.{u}) from rfl,
    Nat.cast_add, Nat.cast_one, add_assoc]

/-- Stage bound for `godelOp1`: `x, y ∈ L_α → godelOp1 x y ∈ L_{α + 1}`. -/
theorem godelOp1_mem_constructibleStage_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) (hy : y ∈ godelConstructibleStage α) :
    godelOp1 x y ∈ godelConstructibleStage (α + 1) :=
  ZFSet.upair_mem_constructible_add_one hx hy

/-- Stage bound for `godelOp2`: `x ∈ L_α → godelOp2 x ∈ L_{α + 3}`. -/
theorem godelOp2_mem_constructibleStage_add_three {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) :
    godelOp2 x ∈ godelConstructibleStage (α + 3) := by
  rw [add_three_eq, godelConstructibleStage_succ]
  let t₂ := godelConstructibleStage (α + 1 + 1)
  have ht : (godelConstructibleStage α).IsTransitive := ZFSet.isTransitive_constructible α
  have ht₂ : t₂.IsTransitive := ZFSet.isTransitive_constructible (α + 1 + 1)
  have htt₂ := stage_le_add_two α
  have hsub : godelOp2 x ⊆ t₂ := fun z hz ↦ by
    obtain ⟨a, hax, b, hbx, rfl, _⟩ := mem_godelOp2_iff.mp hz
    exact ZFSet.pair_mem_constructible_add_two (ht.mem_trans hax hx) (ht.mem_trans hbx hx)
  let cx : Language.set.Term ((t₂ : ZFClass.{u}) ⊕ Fin 3) := Term.var (Sum.inl ⟨x, htt₂ hx⟩)
  let v : Fin 3 → Language.set.Term ((t₂ : ZFClass.{u}) ⊕ Fin 3) := fun i ↦ Term.var (Sum.inr i)
  let φ : Language.set.BoundedFormula (t₂ : ZFClass.{u}) 1 :=
    ((((v 1).bdMem cx) ⊓ ((v 2).bdMem cx)) ⊓ ((v 1).bdMem (v 2)) ⊓
      isPairFormula (v 1) (v 2) (v 0)).ex.ex
  refine mem_firstOrderDefinableSubsets_iff_boundedFormula.mpr ⟨hsub, φ, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairFormula (ZFClass.isTransitiveClass_coe_iff.mpr ht₂), Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, cx, v, mem_godelOp2_iff]
  exact ⟨fun ⟨a, hax, b, hbx, hp, hab⟩ ↦ ⟨⟨a, htt₂ (ht.mem_trans hax hx)⟩,
    ⟨b, htt₂ (ht.mem_trans hbx hx)⟩, ⟨⟨⟨hax, hbx⟩, hab⟩, hp⟩⟩,
    fun ⟨a, b, ⟨⟨⟨hax, hbx⟩, hab⟩, hp⟩⟩ ↦ ⟨a.1, hax, b.1, hbx, hp, hab⟩⟩

/-- Stage bound for `godelOp3`: `x, y ∈ L_α → godelOp3 x y ∈ L_{α + 1}`. -/
theorem godelOp3_mem_constructibleStage_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) (hy : y ∈ godelConstructibleStage α) :
    godelOp3 x y ∈ godelConstructibleStage (α + 1) :=
  ZFSet.sdiff_mem_constructible_add_one hx hy

/-- Stage bound for `godelOp4`: `x, y ∈ L_α → godelOp4 x y ∈ L_{α + 1}`. -/
theorem godelOp4_mem_constructibleStage_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) (hy : y ∈ godelConstructibleStage α) :
    godelOp4 x y ∈ godelConstructibleStage (α + 1) := by
  rw [godelConstructibleStage_succ]
  let t := godelConstructibleStage α
  have ht : t.IsTransitive := ZFSet.isTransitive_constructible α
  have hsub : godelOp4 x y ⊆ t := fun z hz ↦ ht.mem_trans (mem_godelOp4_iff.mp hz).1 hx
  let cx : Language.set.Term ((t : ZFClass.{u}) ⊕ Fin 3) := Term.var (Sum.inl ⟨x, hx⟩)
  let cy : Language.set.Term ((t : ZFClass.{u}) ⊕ Fin 3) := Term.var (Sum.inl ⟨y, hy⟩)
  let v : Fin 3 → Language.set.Term ((t : ZFClass.{u}) ⊕ Fin 3) := fun i ↦ Term.var (Sum.inr i)
  let φ : Language.set.BoundedFormula (t : ZFClass.{u}) 1 :=
    (((v 0).bdMem cx ⊓ (v 1).bdMem cy) ⊓ isPairFormula (v 1) (v 2) (v 0)).ex.ex
  refine mem_firstOrderDefinableSubsets_iff_boundedFormula.mpr ⟨hsub, φ, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairFormula (ZFClass.isTransitiveClass_coe_iff.mpr ht), Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, cx, cy, v, mem_godelOp4_iff]
  refine ⟨fun ⟨hzx, a, b, hp, hay⟩ ↦ ?_, fun ⟨a, b, ⟨hzx, hay⟩, hp⟩ ↦ ⟨hzx, a.1, b.1, hp, hay⟩⟩
  have hpt : ZFSet.pair a b ∈ t := hp ▸ ht.mem_trans hzx hx
  exact ⟨⟨a, pair_mem_trans_left ht hpt⟩, ⟨b, pair_mem_trans_right ht hpt⟩, ⟨⟨hzx, hay⟩, hp⟩⟩

/-- Stage bound for `godelOp5`: `x ∈ L_α → godelOp5 x ∈ L_{α + 1}`. -/
theorem godelOp5_mem_constructibleStage_add_one {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) :
    godelOp5 x ∈ godelConstructibleStage (α + 1) := by
  rw [godelConstructibleStage_succ]
  let t := godelConstructibleStage α
  have ht : t.IsTransitive := ZFSet.isTransitive_constructible α
  have hsub : godelOp5 x ⊆ t := fun a ha ↦ by
    obtain ⟨b, hab⟩ := mem_godelOp5_iff.mp ha
    exact pair_mem_trans_left ht (ht.mem_trans hab hx)
  let cx : Language.set.Term ((t : ZFClass.{u}) ⊕ Fin 3) := Term.var (Sum.inl ⟨x, hx⟩)
  let v : Fin 3 → Language.set.Term ((t : ZFClass.{u}) ⊕ Fin 3) := fun i ↦ Term.var (Sum.inr i)
  let φ : Language.set.BoundedFormula (t : ZFClass.{u}) 1 :=
    ((v 2).bdMem cx ⊓ isPairFormula (v 0) (v 1) (v 2)).ex.ex
  refine mem_firstOrderDefinableSubsets_iff_boundedFormula.mpr ⟨hsub, φ, fun a ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairFormula (ZFClass.isTransitiveClass_coe_iff.mpr ht), Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, cx, v, mem_godelOp5_iff]
  refine ⟨fun ⟨b, hqx⟩ ↦ ?_, fun ⟨b, _, hqx, hq⟩ ↦ ⟨b.1, hq ▸ hqx⟩⟩
  have hqt : ZFSet.pair a.1 b ∈ t := ht.mem_trans hqx hx
  exact ⟨⟨b, pair_mem_trans_right ht hqt⟩, ⟨ZFSet.pair a.1 b, hqt⟩, hqx, rfl⟩

/-- Stage bound for `godelOp6`: `x ∈ L_α → godelOp6 x ∈ L_{α + 3}`. -/
theorem godelOp6_mem_constructibleStage_add_three {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) :
    godelOp6 x ∈ godelConstructibleStage (α + 3) := by
  rw [add_three_eq, godelConstructibleStage_succ]
  let t := godelConstructibleStage α
  let t₂ := godelConstructibleStage (α + 1 + 1)
  have ht : t.IsTransitive := ZFSet.isTransitive_constructible α
  have ht₂ : t₂.IsTransitive := ZFSet.isTransitive_constructible (α + 1 + 1)
  have htt₂ := stage_le_add_two α
  have hsub : godelOp6 x ⊆ t₂ := fun z hz ↦ by
    obtain ⟨a, b, rfl, hba⟩ := mem_godelOp6_iff.mp hz
    have hbat : ZFSet.pair b a ∈ t := ht.mem_trans hba hx
    exact ZFSet.pair_mem_constructible_add_two
      (pair_mem_trans_right ht hbat) (pair_mem_trans_left ht hbat)
  let cx : Language.set.Term ((t₂ : ZFClass.{u}) ⊕ Fin 4) := Term.var (Sum.inl ⟨x, htt₂ hx⟩)
  let v : Fin 4 → Language.set.Term ((t₂ : ZFClass.{u}) ⊕ Fin 4) := fun i ↦ Term.var (Sum.inr i)
  let φ : Language.set.BoundedFormula (t₂ : ZFClass.{u}) 1 :=
    (((v 3).bdMem cx ⊓ isPairFormula (v 2) (v 1) (v 3)) ⊓ isPairFormula (v 1) (v 2) (v 0)).ex.ex.ex
  refine mem_firstOrderDefinableSubsets_iff_boundedFormula.mpr ⟨hsub, φ, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairFormula (ZFClass.isTransitiveClass_coe_iff.mpr ht₂), Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, cx, v, mem_godelOp6_iff]
  refine ⟨fun ⟨a, b, hp, hba⟩ ↦ ?_, fun ⟨a, b, _, ⟨hqx, hq⟩, hp⟩ ↦ ⟨a.1, b.1, hp, hq ▸ hqx⟩⟩
  have hbat : ZFSet.pair b a ∈ t := ht.mem_trans hba hx
  exact ⟨⟨a, htt₂ (pair_mem_trans_right ht hbat)⟩, ⟨b, htt₂ (pair_mem_trans_left ht hbat)⟩,
    ⟨ZFSet.pair b a, htt₂ hbat⟩, ⟨hba, rfl⟩, hp⟩

private lemma snoc6_coe_val {S : ZFClass.{u}} (z a b c u v w : ↥S) (k : Fin 3) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![z] : Fin 1 → ↥S) a) b) c)
      u) v) w : Fin 7 → ↥S) ⟨k.1 + 1, by omega⟩).1 = ![a.1, b.1, c.1] k := by
  fin_cases k <;> rfl

private lemma triplePerm_mem_stage_add_five {x S : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) (k₁ k₂ k₃ : Fin 3)
    (hS : ∀ z, z ∈ S ↔ ∃ a b c,
      z = ZFSet.pair (![a, b, c] k₁) (ZFSet.pair (![a, b, c] k₂) (![a, b, c] k₃)) ∧
        ZFSet.pair a (ZFSet.pair b c) ∈ x) :
    S ∈ godelConstructibleStage (α + 5) := by
  rw [add_five_eq, godelConstructibleStage_succ]
  let t := godelConstructibleStage α
  let t₄ := godelConstructibleStage (α + 1 + 1 + 1 + 1)
  have ht : t.IsTransitive := ZFSet.isTransitive_constructible α
  have ht₄ : t₄.IsTransitive := ZFSet.isTransitive_constructible (α + 1 + 1 + 1 + 1)
  have htt₂ := stage_le_add_two α
  have ht₂t₄ := stage_le_add_two (α + 1 + 1)
  have htt₄ := htt₂.trans ht₂t₄
  have hsub : S ⊆ t₄ := fun z hz ↦ by
    obtain ⟨a, b, c, rfl, habc⟩ := (hS z).mp hz
    obtain ⟨ha, hb, hc, _⟩ := triple_mem_trans ht (ht.mem_trans habc hx)
    have hm (k : Fin 3) : ![a, b, c] k ∈ t := by fin_cases k <;> assumption
    exact ZFSet.pair_mem_constructible_add_two (htt₂ (hm k₁))
      (ZFSet.pair_mem_constructible_add_two (hm k₂) (hm k₃))
  let cx : Language.set.Term ((t₄ : ZFClass.{u}) ⊕ Fin 7) := Term.var (Sum.inl ⟨x, htt₄ hx⟩)
  let v : Fin 7 → Language.set.Term ((t₄ : ZFClass.{u}) ⊕ Fin 7) := fun i ↦ Term.var (Sum.inr i)
  let p (k : Fin 3) := v ⟨k.1 + 1, by omega⟩
  let φ : Language.set.BoundedFormula (t₄ : ZFClass.{u}) 1 :=
    (((((v 4).bdMem cx) ⊓ isPairFormula (v 2) (v 3) (v 5)) ⊓ isPairFormula (v 1) (v 5) (v 4)) ⊓
      isPairFormula (p k₂) (p k₃) (v 6) ⊓ isPairFormula (p k₁) (v 6) (v 0)).ex.ex.ex.ex.ex.ex
  refine mem_firstOrderDefinableSubsets_iff_boundedFormula.mpr ⟨hsub, φ, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairFormula (ZFClass.isTransitiveClass_coe_iff.mpr ht₄), Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, cx, v, p, hS]
  constructor
  · rintro ⟨a, b, c, hp, habc⟩
    obtain ⟨ha, hb, hc, hbc⟩ := triple_mem_trans ht (ht.mem_trans habc hx)
    have hm (k : Fin 3) : ![a, b, c] k ∈ t := by fin_cases k <;> assumption
    refine ⟨⟨a, htt₄ ha⟩, ⟨b, htt₄ hb⟩, ⟨c, htt₄ hc⟩,
      ⟨_, htt₄ (ht.mem_trans habc hx)⟩, ⟨_, htt₄ hbc⟩,
      ⟨ZFSet.pair (![a, b, c] k₂) (![a, b, c] k₃),
        ht₂t₄ (ZFSet.pair_mem_constructible_add_two (hm k₂) (hm k₃))⟩,
      ⟨⟨⟨⟨habc, rfl⟩, rfl⟩, ?_⟩, ?_⟩⟩ <;> simp only [snoc6_coe_val]
    · rfl
    · exact hp
  · rintro ⟨a, b, c, _, _, w, ⟨⟨⟨⟨hux, hv⟩, hu⟩, hw⟩, hp⟩⟩
    simp only [snoc6_coe_val] at hw hp
    exact ⟨a.1, b.1, c.1, hw ▸ hp, hv ▸ hu ▸ hux⟩

/-- Stage bound for `godelOp7`: `x ∈ L_α → godelOp7 x ∈ L_{α + 5}`. -/
theorem godelOp7_mem_constructibleStage_add_five {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) :
    godelOp7 x ∈ godelConstructibleStage (α + 5) :=
  triplePerm_mem_stage_add_five hx 1 2 0 fun _ ↦ mem_godelOp7_iff

/-- Stage bound for `godelOp8`: `x ∈ L_α → godelOp8 x ∈ L_{α + 5}`. -/
theorem godelOp8_mem_constructibleStage_add_five {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ godelConstructibleStage α) :
    godelOp8 x ∈ godelConstructibleStage (α + 5) :=
  triplePerm_mem_stage_add_five hx 0 2 1 fun _ ↦ mem_godelOp8_iff

private lemma add_nat_lt_of_isSuccLimit {o β : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    (hβ : β < o) : ∀ n : ℕ, β + (n : Ordinal.{u}) < o
  | 0 => by simpa using hβ
  | n + 1 => by
      have ih := add_nat_lt_of_isSuccLimit ho hβ n
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      simpa only [Order.succ_eq_add_one] using ho.succ_lt ih

/-- Every limit stage `L_o` is closed under all eight of Gödel's fundamental operations. -/
theorem closedUnderGodelOps_constructibleStage_of_isSuccLimit {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    ClosedUnderGodelOps (godelConstructibleStage o : ZFClass.{u}) := by
  have hmem {x : ZFSet.{u}} (hx : x ∈ godelConstructibleStage o) :
      ∃ γ < o, x ∈ godelConstructibleStage γ :=
    (ZFSet.isCumulativeFiltration_constructible.mem_of_isSuccLimit_iff ho).mp hx
  have h1 {f : ZFSet.{u} → ZFSet.{u}} (k : ℕ)
      (hf : ∀ {x : ZFSet.{u}} {γ : Ordinal.{u}},
        x ∈ godelConstructibleStage γ → f x ∈ godelConstructibleStage (γ + k))
      ⦃x : ZFSet.{u}⦄ (hx : x ∈ godelConstructibleStage o) : f x ∈ godelConstructibleStage o := by
    obtain ⟨γ, hγo, hxγ⟩ := hmem hx
    exact godelConstructibleStage_mono (add_nat_lt_of_isSuccLimit ho hγo k).le (hf hxγ)
  have h2 {g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
      (hg : ∀ {x y : ZFSet.{u}} {γ : Ordinal.{u}},
        x ∈ godelConstructibleStage γ → y ∈ godelConstructibleStage γ →
          g x y ∈ godelConstructibleStage (γ + 1))
      ⦃x y : ZFSet.{u}⦄ (hx : x ∈ godelConstructibleStage o) (hy : y ∈ godelConstructibleStage o) :
      g x y ∈ godelConstructibleStage o := by
    obtain ⟨a, hao, hxa⟩ := hmem hx; obtain ⟨b, hbo, hyb⟩ := hmem hy
    exact godelConstructibleStage_mono
      (by simpa using (add_nat_lt_of_isSuccLimit ho (max_lt hao hbo) 1).le)
      (hg (godelConstructibleStage_mono (le_max_left a b) hxa)
        (godelConstructibleStage_mono (le_max_right a b) hyb))
  exact ⟨h2 godelOp1_mem_constructibleStage_add_one,
    h1 3 (by simpa using @godelOp2_mem_constructibleStage_add_three),
    h2 godelOp3_mem_constructibleStage_add_one, h2 godelOp4_mem_constructibleStage_add_one,
    h1 1 (by simpa using @godelOp5_mem_constructibleStage_add_one),
    h1 3 (by simpa using @godelOp6_mem_constructibleStage_add_three),
    h1 5 (by simpa using @godelOp7_mem_constructibleStage_add_five),
    h1 5 (by simpa using @godelOp8_mem_constructibleStage_add_five)⟩

/-- The constructible universe `L = ZFSet.constructibleClass` is closed under all eight of Gödel's
fundamental operations. -/
theorem closedUnderGodelOps_constructibleClass :
    ClosedUnderGodelOps ZFSet.constructibleClass.{u} := by
  have h1 {f : ZFSet.{u} → ZFSet.{u}} {k : Ordinal.{u}}
      (hf : ∀ {x : ZFSet.{u}} {γ : Ordinal.{u}},
        x ∈ godelConstructibleStage γ → f x ∈ godelConstructibleStage (γ + k))
      ⦃x : ZFSet.{u}⦄ (hx : x ∈ ZFSet.constructibleClass.{u}) :
      f x ∈ ZFSet.constructibleClass.{u} := by
    obtain ⟨γ, hxγ⟩ := ZFSet.mem_constructibleClass_iff.mp hx
    exact ZFSet.mem_constructibleClass_of_mem_constructible (hf hxγ)
  have h2 {g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
      (hg : ∀ {x y : ZFSet.{u}} {γ : Ordinal.{u}},
        x ∈ godelConstructibleStage γ → y ∈ godelConstructibleStage γ →
          g x y ∈ godelConstructibleStage (γ + 1))
      ⦃x y : ZFSet.{u}⦄ (hx : x ∈ ZFSet.constructibleClass.{u})
      (hy : y ∈ ZFSet.constructibleClass.{u}) : g x y ∈ ZFSet.constructibleClass.{u} := by
    obtain ⟨a, hxa⟩ := ZFSet.mem_constructibleClass_iff.mp hx
    obtain ⟨b, hyb⟩ := ZFSet.mem_constructibleClass_iff.mp hy
    exact ZFSet.mem_constructibleClass_of_mem_constructible
      (hg (godelConstructibleStage_mono (le_max_left a b) hxa)
        (godelConstructibleStage_mono (le_max_right a b) hyb))
  exact ⟨h2 godelOp1_mem_constructibleStage_add_one,
    h1 godelOp2_mem_constructibleStage_add_three,
    h2 godelOp3_mem_constructibleStage_add_one, h2 godelOp4_mem_constructibleStage_add_one,
    h1 godelOp5_mem_constructibleStage_add_one, h1 godelOp6_mem_constructibleStage_add_three,
    h1 godelOp7_mem_constructibleStage_add_five, h1 godelOp8_mem_constructibleStage_add_five⟩

/-! ### Explicit Gödel coding of formulas in `FirstOrder.Language.set` -/

private def setTermCode {n : ℕ} : Language.set.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.1
  | .func f _ => f.elim

private lemma setTermCode_injective {n : ℕ} : Function.Injective (@setTermCode n) := by
  rintro (⟨e | i⟩ | ⟨f, _⟩) (⟨e' | j⟩ | ⟨f', _⟩) h
  all_goals first | exact e.elim | exact e'.elim | exact f.elim | exact f'.elim |
    exact congrArg (fun k : Fin n ↦ Term.var (Sum.inr k)) (Fin.ext h)

/-- Explicit injective Gödel coding of bounded formulas in `FirstOrder.Language.set` with no free
variables and `n` bound variables, constructed recursively using `Nat.pair`. -/
def setFormulaCode : ∀ {n : ℕ}, Language.set.BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (setTermCode t₁) (setTermCode t₂))
  | _, .rel setRel.mem ts => Nat.pair 2 (Nat.pair (setTermCode (ts 0)) (setTermCode (ts 1)))
  | _, .imp φ₁ φ₂ => Nat.pair 3 (Nat.pair (setFormulaCode φ₁) (setFormulaCode φ₂))
  | _, .all φ => Nat.pair 4 (setFormulaCode φ)

/-- Gödel code of `.falsum`. -/
@[simp] theorem setFormulaCode_falsum {n : ℕ} :
    setFormulaCode (.falsum : Language.set.BoundedFormula Empty n) = Nat.pair 0 0 := by
  simp [setFormulaCode]

/-- Gödel code of an implication formula. -/
@[simp] theorem setFormulaCode_imp {n : ℕ} (φ₁ φ₂ : Language.set.BoundedFormula Empty n) :
    setFormulaCode (φ₁.imp φ₂) =
      Nat.pair 3 (Nat.pair (setFormulaCode φ₁) (setFormulaCode φ₂)) := by simp [setFormulaCode]

/-- Gödel code of a universally quantified formula. -/
@[simp] theorem setFormulaCode_all {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) :
    setFormulaCode φ.all = Nat.pair 4 (setFormulaCode φ) := by simp [setFormulaCode]

/-- Injectivity of `setFormulaCode` on bounded formulas of each arity `n`. -/
theorem setFormulaCode_injective : ∀ {n : ℕ}, Function.Injective (@setFormulaCode n) := by
  intro n φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h; cases φ₂ <;> (try cases ‹Language.set.Relations _›) <;>
      try exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    rfl
  | equal t₁ t₂ =>
    intro φ₂ h; cases φ₂ <;> (try cases ‹Language.set.Relations _›) <;>
      try exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [setTermCode_injective h1, setTermCode_injective h2]
  | rel R ts =>
    cases R; intro φ₂ h; cases φ₂ <;> (try cases ‹Language.set.Relations _›) <;>
      try exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    obtain ⟨h0, h1⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    refine congrArg (BoundedFormula.rel memSymb) (funext fun i ↦ ?_)
    fin_cases i
    · exact setTermCode_injective h0
    · exact setTermCode_injective h1
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro φ₂ h; cases φ₂ <;> (try cases ‹Language.set.Relations _›) <;>
      try exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [ih₁ h1, ih₂ h2]
  | all ψ ih =>
    intro φ₂ h; cases φ₂ <;> (try cases ‹Language.set.Relations _›) <;>
      try exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    rw [ih (Nat.pair_eq_pair.mp h).2]

/-! ### Parameterized definability and transfinite stage well-orderings -/

/-- Parameterized first-order definability over `x`: `y ⊆ x` is defined over `(x, ∈)` by the
`(n + 1)`-ary formula `φ` with parameter tuple `p : Fin n → x`. -/
def DefinesOver (x : ZFSet.{u}) (n : ℕ)
    (φ : Language.set.BoundedFormula Empty (n + 1))
    (p : Fin n → (x : ZFClass.{u})) (y : ZFSet.{u}) : Prop :=
  y ⊆ x ∧ ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize Empty.elim (Fin.snoc p z)

/-- Definitional unfolding of `DefinesOver`. -/
theorem definesOver_def (x : ZFSet.{u}) (n : ℕ)
    (φ : Language.set.BoundedFormula Empty (n + 1))
    (p : Fin n → (x : ZFClass.{u})) (y : ZFSet.{u}) :
    DefinesOver x n φ p y =
      (y ⊆ x ∧ ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize Empty.elim (Fin.snoc p z)) := by
  delta DefinesOver; rfl

private def substHead {α : Type*} {n : ℕ} (p : Fin n → α) :
    ∀ {m : ℕ}, Language.set.BoundedFormula Empty (n + m) → Language.set.BoundedFormula α m
  | _, .falsum => .falsum
  | m, .equal t₁ t₂ =>
      let f : Empty ⊕ Fin (n + m) → α ⊕ Fin m :=
        Sum.elim Empty.elim (Fin.addCases (Sum.inl ∘ p) Sum.inr)
      .equal (t₁.relabel f) (t₂.relabel f)
  | m, .rel R ts =>
      let f : Empty ⊕ Fin (n + m) → α ⊕ Fin m :=
        Sum.elim Empty.elim (Fin.addCases (Sum.inl ∘ p) Sum.inr)
      .rel R (fun i ↦ (ts i).relabel f)
  | _, .imp φ₁ φ₂ => .imp (substHead p φ₁) (substHead p φ₂)
  | _, .all φ => .all (substHead p φ)

private lemma substHead_comp {M : Type*} {n m : ℕ} (p : Fin n → M) (xs : Fin m → M) :
    Sum.elim id xs ∘ Sum.elim Empty.elim (Fin.addCases (Sum.inl ∘ p) Sum.inr) =
      Sum.elim Empty.elim (Fin.append p xs) := by
  ext (e | i)
  · exact e.elim
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append]

private lemma realize_substHead {M : Type*} [Language.set.Structure M] {n : ℕ}
    (p : Fin n → M) :
    ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty (n + m)) (xs : Fin m → M),
      (substHead p φ).Realize id xs ↔ φ.Realize Empty.elim (Fin.append p xs)
  | _, .falsum, _ => by simp [substHead, BoundedFormula.Realize]
  | _, .equal _ _, xs => by
      simp only [substHead, BoundedFormula.Realize, Term.realize_relabel, substHead_comp]
  | _, .rel _ _, xs => by
      simp only [substHead, BoundedFormula.Realize, Term.realize_relabel, substHead_comp]
  | _, .imp φ₁ φ₂, xs => by
      simp only [substHead, BoundedFormula.Realize, realize_substHead p φ₁ xs,
        realize_substHead p φ₂ xs]
  | _, .all φ, xs => by
      simp only [substHead, BoundedFormula.Realize]
      exact forall_congr' fun a ↦ (realize_substHead p φ (Fin.snoc xs a)).trans
        (by rw [Fin.append_snoc])

/-- Characterization of `firstOrderDefinableSubsets x` via formulas with empty free-variable type
and a finite tuple of parameters from `x`. -/
theorem mem_firstOrderDefinableSubsets_iff_exists_definesOver {x y : ZFSet.{u}} :
    y ∈ firstOrderDefinableSubsets x ↔
      ∃ (n : ℕ) (φ : Language.set.BoundedFormula Empty (n + 1))
        (p : Fin n → (x : ZFClass.{u})), DefinesOver x n φ p y := by
  classical
  rw [mem_firstOrderDefinableSubsets_iff_boundedFormula]
  constructor
  · rintro ⟨hyx, φ, hφ⟩
    let P : Finset (x : ZFClass.{u}) := φ.freeVarFinset
    let e : Fin P.card ≃ P := P.equivFin.symm
    let p : Fin P.card → (x : ZFClass.{u}) := fun i ↦ (e i).1
    let ψ₀ : Language.set.BoundedFormula (Fin P.card) 1 := φ.restrictFreeVar (fun a ↦ e.symm a)
    let ψ : Language.set.BoundedFormula Empty (P.card + 1) := ψ₀.relabel Sum.inr
    refine ⟨P.card, ψ, p, hyx, fun z ↦ (hφ z).trans ?_⟩
    have hrest : ψ₀.Realize p ![z] ↔ φ.Realize id ![z] :=
      BoundedFormula.realize_restrictFreeVar id (fun a ↦ by simp [p])
    have hrel : ψ.Realize Empty.elim (Fin.snoc p z) ↔ ψ₀.Realize p ![z] := by
      rw [BoundedFormula.realize_relabel]
      have h1 : Sum.elim Empty.elim (Fin.snoc p z ∘ Fin.castAdd 1) ∘ Sum.inr = p := by
        funext i; exact @Fin.snoc_castSucc P.card (fun _ ↦ (x : ZFClass.{u})) z p i
      have h2 : Fin.snoc p z ∘ Fin.natAdd P.card = ![z] := by
        funext i; fin_cases i; simp [Fin.snoc, Fin.natAdd]
      rw [h1, h2]
    exact hrest.symm.trans hrel.symm
  · rintro ⟨n, φ, p, hyx, hdef⟩
    refine ⟨hyx, substHead p φ, fun z ↦ (hdef z).trans ?_⟩
    rw [realize_substHead p φ (![z])]
    have hsnoc : Fin.append p ![z] = Fin.snoc p z := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.append, Fin.addCases]
    rw [hsnoc]

/-- A defining triple `(n, φ, p)` over stage `L_α`, consisting of an arity `n`, a bounded formula
`φ` in `Language.set` with `n + 1` bound variables, and an `n`-tuple `p` of parameters in `L_α`. -/
abbrev DefTriple (α : Ordinal.{u}) : Type (u + 1) :=
  Σ n : ℕ, Language.set.BoundedFormula Empty (n + 1) ×
    (Fin n → (godelConstructibleStage α : ZFClass.{u}))

private def DefinesOverTriple (α : Ordinal.{u}) (c : DefTriple α) (y : ZFSet.{u}) : Prop :=
  DefinesOver (godelConstructibleStage α) c.1 c.2.1 c.2.2 y

private lemma definesOverTriple_unique {α : Ordinal.{u}} {c : DefTriple α} {x y : ZFSet.{u}}
    (hx : DefinesOverTriple α c x) (hy : DefinesOverTriple α c y) : x = y := by
  ext z
  exact ⟨fun hzx ↦ (hy.2 ⟨z, hx.1 hzx⟩).mpr ((hx.2 ⟨z, hx.1 hzx⟩).mp hzx),
    fun hzy ↦ (hx.2 ⟨z, hy.1 hzy⟩).mpr ((hy.2 ⟨z, hy.1 hzy⟩).mp hzy)⟩

private def tripleLT (α : Ordinal.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (c₁ c₂ : DefTriple α) : Prop :=
  c₁.1 < c₂.1 ∨
    (c₁.1 = c₂.1 ∧ setFormulaCode c₁.2.1 < setFormulaCode c₂.2.1) ∨
    (∃ h : c₁.1 = c₂.1, setFormulaCode c₁.2.1 = setFormulaCode c₂.2.1 ∧
      Pi.Lex (· < ·) (fun a b : ↥(godelConstructibleStage α : ZFClass.{u}) ↦ r a.1 b.1)
        c₁.2.2 (c₂.2.2 ∘ Fin.cast h))

private lemma isWellOrder_mk {α : Type*} {r : α → α → Prop}
    (htrich : ∀ a b, r a b ∨ a = b ∨ r b a) (hwf : WellFounded r) : IsWellOrder α r where
  trichotomous a b hab hba := by
    rcases htrich a b with h | rfl | h
    · exact (hab h).elim
    · rfl
    · exact (hba h).elim
  wf := hwf

private lemma wo_trans {α : Type*} {r : α → α → Prop} (h : IsWellOrder α r)
    {a b c : α} (hab : r a b) (hbc : r b c) : r a c := by
  rcases @trichotomous_of _ r h.toTrichotomous a c with hac | rfl | hca
  · exact hac
  · exact (@WellFounded.asymmetric _ _ h.wf _ _ hab hbc).elim
  · exact (@WellFounded.asymmetric₃ _ _ h.wf _ _ _ hab hbc hca).elim

private lemma isWellOrder_tripleLT {α : Ordinal.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hr : IsWellOrder (godelConstructibleStage α : ZFClass.{u}) (fun a b ↦ r a.1 b.1)) :
    IsWellOrder (DefTriple α) (tripleLT α r) := by
  let R (a b : ↥(godelConstructibleStage α : ZFClass.{u})) : Prop := r a.1 b.1
  refine isWellOrder_mk ?_ ⟨fun ⟨n, φ, p⟩ ↦ ?_⟩
  · rintro ⟨n₁, φ₁, p₁⟩ ⟨n₂, φ₂, p₂⟩
    rcases lt_trichotomy n₁ n₂ with hn | rfl | hn
    · exact Or.inl (Or.inl hn)
    · rcases lt_trichotomy (setFormulaCode φ₁) (setFormulaCode φ₂) with hc | hc | hc
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, hc⟩))
      · obtain rfl := setFormulaCode_injective hc
        rcases @trichotomous_of _ (Pi.Lex (· < ·) R)
            (@Pi.trichotomous_lex _ _ _ _ (fun _ ↦ hr.toTrichotomous) wellFounded_lt)
            p₁ p₂ with hp | rfl | hp
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, hp⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hp⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩)))
    · exact Or.inr (Or.inr (Or.inl hn))
  · induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hwf_p : WellFounded (Pi.Lex (· < ·) (fun {_ : Fin n} ↦ R)) :=
        @Pi.Lex.wellFounded (Fin n) _ (· < ·) _ _ _ (fun _ ↦ hr.wf)
      generalize hc : setFormulaCode φ = k
      induction k using Nat.strong_induction_on generalizing φ p with
      | ind k ihk =>
        induction p using hwf_p.induction with
        | h p ihp =>
          refine Acc.intro (r := tripleLT α r) ⟨n, φ, p⟩ fun ⟨n', φ', p'⟩ hlt ↦ ?_
          dsimp only [tripleLT] at hlt
          rcases hlt with hn' | ⟨hn', hc'⟩ | ⟨hn', hcode, hlex⟩
          · exact ihn n' hn' φ' p'
          · subst hn'; exact ihk (setFormulaCode φ') (hc ▸ hc') φ' p' rfl
          · subst hn'
            obtain rfl := setFormulaCode_injective hcode
            exact ihp p' hlex

private def succStep (α : Ordinal.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (x y : ZFSet.{u}) : Prop :=
  (x ∈ godelConstructibleStage α ∧ y ∈ godelConstructibleStage α ∧ r x y) ∨
  (x ∈ godelConstructibleStage α ∧ y ∈ godelConstructibleStage (α + 1) ∧
    y ∉ godelConstructibleStage α) ∨
  (x ∈ godelConstructibleStage (α + 1) ∧ x ∉ godelConstructibleStage α ∧
   y ∈ godelConstructibleStage (α + 1) ∧ y ∉ godelConstructibleStage α ∧
   ∃ c₁ : DefTriple α, DefinesOverTriple α c₁ x ∧
     ∀ c₂ : DefTriple α, DefinesOverTriple α c₂ y → tripleLT α r c₁ c₂)

private noncomputable def stageOrderRel (α : Ordinal.{u}) : ZFSet.{u} → ZFSet.{u} → Prop :=
  Ordinal.limitRecOn α (fun _ _ ↦ False) (fun β r ↦ succStep β r)
    (fun o _ IH x y ↦ ∃ β : Ordinal.{u}, ∃ h : β < o, IH β h x y)

private lemma stageOrderRel_zero (x y : ZFSet.{u}) :
    stageOrderRel (0 : Ordinal.{u}) x y ↔ False := by simp [stageOrderRel]

private lemma stageOrderRel_succ (α : Ordinal.{u}) (x y : ZFSet.{u}) :
    stageOrderRel (α + 1) x y ↔ succStep α (stageOrderRel α) x y := by
  rw [stageOrderRel, Ordinal.limitRecOn_add_one]; rfl

private lemma stageOrderRel_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (x y : ZFSet.{u}) :
    stageOrderRel o x y ↔ ∃ β < o, stageOrderRel β x y := by
  rw [stageOrderRel, Ordinal.limitRecOn_limit o _ _ _ ho]
  exact exists_congr fun _ ↦ exists_prop

private structure StageOrderInv (α : Ordinal.{u}) : Prop where
  dom : ∀ x y, stageOrderRel α x y →
    x ∈ godelConstructibleStage α ∧ y ∈ godelConstructibleStage α
  wo : IsWellOrder (godelConstructibleStage α : ZFClass.{u})
    (fun x y ↦ stageOrderRel α x.1 y.1)
  agree : ∀ ⦃β : Ordinal.{u}⦄, β ≤ α → ∀ ⦃x y : ZFSet.{u}⦄,
    x ∈ godelConstructibleStage β → y ∈ godelConstructibleStage β →
      (stageOrderRel α x y ↔ stageOrderRel β x y)
  init : ∀ ⦃β : Ordinal.{u}⦄, β ≤ α → ∀ ⦃x y : ZFSet.{u}⦄,
    x ∈ godelConstructibleStage β → y ∈ godelConstructibleStage α →
      y ∉ godelConstructibleStage β → stageOrderRel α x y

private lemma stageOrderInv_not_gt {α β : Ordinal.{u}} (hα : StageOrderInv α) (hβα : β ≤ α)
    {x y : ZFSet.{u}} (hx : x ∈ godelConstructibleStage α) (hxβ : x ∉ godelConstructibleStage β)
    (hyβ : y ∈ godelConstructibleStage β) : ¬ stageOrderRel α x y := fun hxy ↦
  @WellFounded.asymmetric _ _ hα.wo.wf ⟨x, hx⟩ ⟨y, godelConstructibleStage_mono hβα hyβ⟩
    hxy (hα.init hβα hyβ hx hxβ)

private lemma stageOrderInv_succ {α : Ordinal.{u}} (ih : StageOrderInv α) :
    StageOrderInv (α + 1) := by
  classical
  have hwo_T := isWellOrder_tripleLT ih.wo
  have hsub := godelConstructibleStage_mono (Order.le_succ α)
  let NewSet := {x : ZFSet.{u} // x ∈ godelConstructibleStage (α + 1) ∧
    x ∉ godelConstructibleStage α}
  have hex : ∀ x : NewSet, {c : DefTriple α | DefinesOverTriple α c x.1}.Nonempty := fun x ↦ by
    have hxD : x.1 ∈ firstOrderDefinableSubsets (godelConstructibleStage α) := by
      rw [← godelConstructibleStage_succ α]; exact x.2.1
    obtain ⟨n, φ, p, hdef⟩ := mem_firstOrderDefinableSubsets_iff_exists_definesOver.mp hxD
    exact ⟨⟨n, φ, p⟩, hdef⟩
  let minCode (x : NewSet) : DefTriple α :=
    hwo_T.wf.min {c : DefTriple α | DefinesOverTriple α c x.1} (hex x)
  have hmin_def (x : NewSet) : DefinesOverTriple α (minCode x) x.1 := hwo_T.wf.min_mem _ (hex x)
  have hmin_le (x : NewSet) {c : DefTriple α} (hc : DefinesOverTriple α c x.1) :
      ¬ tripleLT α (stageOrderRel α) c (minCode x) := hwo_T.wf.not_lt_min _ hc
  have hmin_inj : Function.Injective minCode := fun x y hxy ↦
    Subtype.ext (definesOverTriple_unique (hmin_def x) (hxy ▸ hmin_def y))
  have hnew_iff (x y : NewSet) : stageOrderRel (α + 1) x.1 y.1 ↔
      tripleLT α (stageOrderRel α) (minCode x) (minCode y) := by
    rw [stageOrderRel_succ]
    refine ⟨?_, fun hlt ↦ Or.inr (Or.inr ⟨x.2.1, x.2.2, y.2.1, y.2.2, minCode x, hmin_def x, ?_⟩)⟩
    · rintro (⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨_, _, _, _, c₁, hc₁, hlt⟩)
      · exact (x.2.2 hx).elim
      · exact (x.2.2 hx).elim
      · have h1 := hlt (minCode y) (hmin_def y)
        rcases @trichotomous_of _ _ hwo_T.toTrichotomous (minCode x) c₁ with hmx | rfl | hcm
        · exact wo_trans hwo_T hmx h1
        · exact h1
        · exact (hmin_le x hc₁ hcm).elim
    · intro c₂ hc₂
      rcases @trichotomous_of _ _ hwo_T.toTrichotomous (minCode y) c₂ with hmy | rfl | hcm
      · exact wo_trans hwo_T hlt hmy
      · exact hlt
      · exact (hmin_le y hc₂ hcm).elim
  have hnew_wf := Subrelation.wf (fun h ↦ (hnew_iff _ _).mp h) (InvImage.wf minCode hwo_T.wf)
  let R1 (x y : ↥(godelConstructibleStage (α + 1) : ZFClass.{u})) : Prop :=
    stageOrderRel (α + 1) x.1 y.1
  have htrich (x y : ↥(godelConstructibleStage (α + 1) : ZFClass.{u})) :
      R1 x y ∨ x = y ∨ R1 y x := by
    by_cases hx : x.1 ∈ godelConstructibleStage α <;>
      by_cases hy : y.1 ∈ godelConstructibleStage α
    · rcases @trichotomous_of _ _ ih.wo.toTrichotomous ⟨x.1, hx⟩ ⟨y.1, hy⟩ with hlt | heq | hgt
      · exact Or.inl ((stageOrderRel_succ α x.1 y.1).mpr (Or.inl ⟨hx, hy, hlt⟩))
      · exact Or.inr (Or.inl (Subtype.ext (Subtype.mk.inj heq)))
      · exact Or.inr (Or.inr ((stageOrderRel_succ α y.1 x.1).mpr (Or.inl ⟨hy, hx, hgt⟩)))
    · exact Or.inl ((stageOrderRel_succ α x.1 y.1).mpr (Or.inr (Or.inl ⟨hx, y.2, hy⟩)))
    · exact Or.inr (Or.inr ((stageOrderRel_succ α y.1 x.1).mpr (Or.inr (Or.inl ⟨hy, x.2, hx⟩))))
    · rcases @trichotomous_of _ _ hwo_T.toTrichotomous
          (minCode ⟨x.1, x.2, hx⟩) (minCode ⟨y.1, y.2, hy⟩) with hlt | heq | hgt
      · exact Or.inl ((hnew_iff _ _).mpr hlt)
      · exact Or.inr (Or.inl (Subtype.ext (Subtype.mk.inj (hmin_inj heq))))
      · exact Or.inr (Or.inr ((hnew_iff _ _).mpr hgt))
  have hwf : WellFounded R1 := by
    have hacc_old : ∀ x : (godelConstructibleStage α : ZFClass.{u}),
        Acc R1 ⟨x.1, hsub x.2⟩ := fun x ↦ by
      induction x using ih.wo.wf.induction with
      | h x ihx =>
        refine Acc.intro (r := R1) ⟨x.1, hsub x.2⟩ fun y hyx ↦ ?_
        dsimp only [R1] at hyx; rw [stageOrderRel_succ] at hyx
        rcases hyx with ⟨hy, _, hr⟩ | ⟨_, _, hnx⟩ | ⟨_, _, _, hnx, _⟩
        exacts [ihx ⟨y.1, hy⟩ hr, (hnx x.2).elim, (hnx x.2).elim]
    have hacc_new : ∀ x : NewSet, Acc R1 ⟨x.1, x.2.1⟩ := fun x ↦ by
      induction x using hnew_wf.induction with
      | h x ihx =>
        refine Acc.intro (r := R1) ⟨x.1, x.2.1⟩ fun y hyx ↦ ?_
        by_cases hy : y.1 ∈ godelConstructibleStage α
        · exact hacc_old ⟨y.1, hy⟩
        · exact ihx ⟨y.1, y.2, hy⟩ hyx
    exact ⟨fun x ↦ if hx : x.1 ∈ godelConstructibleStage α then hacc_old ⟨x.1, hx⟩
      else hacc_new ⟨x.1, x.2, hx⟩⟩
  refine ⟨fun x y h ↦ ?_, isWellOrder_mk htrich hwf, fun β hβ x y hx hy ↦ ?_,
    fun β hβ x y hx hy hny ↦ ?_⟩
  · rw [stageOrderRel_succ] at h
    rcases h with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨hx, _, hy, _, _⟩
    exacts [⟨hsub hx, hsub hy⟩, ⟨hsub hx, hy⟩, ⟨hx, hy⟩]
  · rcases eq_or_lt_of_le hβ with rfl | hlt
    · exact Iff.rfl
    · have hβα := Order.le_of_lt_succ hlt
      have hxα := godelConstructibleStage_mono hβα hx
      have hyα := godelConstructibleStage_mono hβα hy
      rw [stageOrderRel_succ]
      refine ⟨?_, fun hr ↦ Or.inl ⟨hxα, hyα, (ih.agree hβα hx hy).mpr hr⟩⟩
      rintro (⟨_, _, hr⟩ | ⟨_, _, hny⟩ | ⟨_, hnx, _⟩)
      exacts [(ih.agree hβα hx hy).mp hr, (hny hyα).elim, (hnx hxα).elim]
  · rcases eq_or_lt_of_le hβ with rfl | hlt
    · exact (hny hy).elim
    · have hβα := Order.le_of_lt_succ hlt
      have hxα := godelConstructibleStage_mono hβα hx
      rw [stageOrderRel_succ]
      by_cases hyα : y ∈ godelConstructibleStage α
      · exact Or.inl ⟨hxα, hyα, ih.init hβα hx hyα hny⟩
      · exact Or.inr (Or.inl ⟨hxα, hy, hyα⟩)

private lemma stageOrderInv_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    (ih : ∀ β < o, StageOrderInv β) : StageOrderInv o := by
  have hmem_o {x : ZFSet.{u}} (hx : x ∈ godelConstructibleStage o) :
      ∃ β < o, x ∈ godelConstructibleStage β :=
    (ZFSet.isCumulativeFiltration_constructible.mem_of_isSuccLimit_iff ho).mp hx
  have hagree : ∀ ⦃β : Ordinal.{u}⦄, β ≤ o → ∀ ⦃x y : ZFSet.{u}⦄,
      x ∈ godelConstructibleStage β → y ∈ godelConstructibleStage β →
        (stageOrderRel o x y ↔ stageOrderRel β x y) := by
    intro β hβo x y hx hy
    rcases eq_or_lt_of_le hβo with rfl | hlt
    · exact Iff.rfl
    · rw [stageOrderRel_limit ho]
      refine ⟨?_, fun hβ ↦ ⟨β, hlt, hβ⟩⟩
      rintro ⟨γ, hγo, hγ⟩
      obtain ⟨hxγ, hyγ⟩ := (ih γ hγo).dom x y hγ
      exact ((ih (max β γ) (max_lt hlt hγo)).agree (le_max_left β γ) hx hy).mp
        (((ih (max β γ) (max_lt hlt hγo)).agree (le_max_right β γ) hxγ hyγ).mpr hγ)
  let Ro (x y : ↥(godelConstructibleStage o : ZFClass.{u})) : Prop := stageOrderRel o x.1 y.1
  have htrich (x y : ↥(godelConstructibleStage o : ZFClass.{u})) :
      Ro x y ∨ x = y ∨ Ro y x := by
    obtain ⟨β₁, hβ₁o, hx1⟩ := hmem_o x.2; obtain ⟨β₂, hβ₂o, hy2⟩ := hmem_o y.2
    have hδo := max_lt hβ₁o hβ₂o
    rcases @trichotomous_of _ _ (ih (max β₁ β₂) hδo).wo.toTrichotomous
        ⟨x.1, godelConstructibleStage_mono (le_max_left β₁ β₂) hx1⟩
        ⟨y.1, godelConstructibleStage_mono (le_max_right β₁ β₂) hy2⟩ with hlt | heq | hgt
    · exact Or.inl ((stageOrderRel_limit ho x.1 y.1).mpr ⟨max β₁ β₂, hδo, hlt⟩)
    · exact Or.inr (Or.inl (Subtype.ext (Subtype.mk.inj heq)))
    · exact Or.inr (Or.inr ((stageOrderRel_limit ho y.1 x.1).mpr ⟨max β₁ β₂, hδo, hgt⟩))
  have hwf : WellFounded Ro := ⟨fun x ↦ by
    obtain ⟨β, hβo, hxβ⟩ := hmem_o x.2
    have hacc_β : ∀ a : (godelConstructibleStage β : ZFClass.{u}),
        Acc Ro ⟨a.1, godelConstructibleStage_mono hβo.le a.2⟩ := fun a ↦ by
      induction a using (ih β hβo).wo.wf.induction with
      | h a iha =>
        refine Acc.intro (r := Ro) ⟨a.1, godelConstructibleStage_mono hβo.le a.2⟩ fun y hya ↦ ?_
        have hyβ : y.1 ∈ godelConstructibleStage β := by
          by_contra hny
          obtain ⟨γ, hγo, hγ⟩ := (stageOrderRel_limit ho y.1 a.1).mp hya
          obtain ⟨hyγ, haγ⟩ := (ih γ hγo).dom y.1 a.1 hγ
          exact stageOrderInv_not_gt (ih (max β γ) (max_lt hβo hγo)) (le_max_left β γ)
            (godelConstructibleStage_mono (le_max_right β γ) hyγ) hny a.2
            (((ih (max β γ) (max_lt hβo hγo)).agree (le_max_right β γ) hyγ haγ).mpr hγ)
        exact iha ⟨y.1, hyβ⟩ ((hagree hβo.le hyβ a.2).mp hya)
    exact hacc_β ⟨x.1, hxβ⟩⟩
  refine ⟨fun x y h ↦ ?_, isWellOrder_mk htrich hwf, hagree, fun β hβo x y hx hy hny ↦ ?_⟩
  · obtain ⟨β, hβo, hβ⟩ := (stageOrderRel_limit ho x y).mp h
    obtain ⟨hx, hy⟩ := (ih β hβo).dom x y hβ
    exact ⟨godelConstructibleStage_mono hβo.le hx, godelConstructibleStage_mono hβo.le hy⟩
  · rcases eq_or_lt_of_le hβo with rfl | hlt
    · exact (hny hy).elim
    · obtain ⟨γ, hγo, hyγ⟩ := hmem_o hy
      exact (stageOrderRel_limit ho x y).mpr ⟨max β γ, max_lt hlt hγo,
        (ih (max β γ) (max_lt hlt hγo)).init (le_max_left β γ) hx
          (godelConstructibleStage_mono (le_max_right β γ) hyγ) hny⟩

private lemma stageOrderInv (α : Ordinal.{u}) : StageOrderInv α := by
  refine Ordinal.limitRecOn α ?_ (fun β ih ↦ stageOrderInv_succ ih)
    (fun o ho ih ↦ stageOrderInv_limit ho ih)
  refine ⟨fun x y h ↦ False.elim ((stageOrderRel_zero x y).mp h), ?_, ?_, ?_⟩
  · refine isWellOrder_mk
      (fun a _ ↦ (ZFSet.notMem_empty a.1 (godelConstructibleStage_zero ▸ a.2)).elim)
      ⟨fun a ↦ (ZFSet.notMem_empty a.1 (godelConstructibleStage_zero ▸ a.2)).elim⟩
  · intro β hβ _ _ _ _; obtain rfl := nonpos_iff_eq_zero.1 hβ; exact Iff.rfl
  · intro β hβ x _ hx _ _
    obtain rfl := nonpos_iff_eq_zero.1 hβ
    exact (ZFSet.notMem_empty x (godelConstructibleStage_zero ▸ hx)).elim

/-- Canonical strict well-ordering on constructible stage `L_α`, constructed by transfinite
recursion along `(arity, setFormulaCode φ, Lex p)`. -/
noncomputable def stageOrder (α : Ordinal.{u})
    (x y : (godelConstructibleStage α : ZFClass.{u})) : Prop :=
  stageOrderRel α x.1 y.1

/-- `stageOrder α` is a strict well-order on `godelConstructibleStage α`. -/
theorem isWellOrder_stageOrder (α : Ordinal.{u}) :
    IsWellOrder (godelConstructibleStage α : ZFClass.{u}) (stageOrder α) :=
  (stageOrderInv α).wo

/-- Coherence of `stageOrder`: for `β ≤ α`, `stageOrder α` agrees with `stageOrder β` on `L_β`. -/
theorem stageOrder_agree {α β : Ordinal.{u}} (hβα : β ≤ α)
    {x y : (godelConstructibleStage β : ZFClass.{u})} :
    stageOrder α ⟨x.1, godelConstructibleStage_mono hβα x.2⟩
      ⟨y.1, godelConstructibleStage_mono hβα y.2⟩ ↔ stageOrder β x y :=
  (stageOrderInv α).agree hβα x.2 y.2

/-- Initial-segment property of `stageOrder`: for `β ≤ α`, every element of `L_β` precedes every
element of `L_α \ L_β` under `stageOrder α`. -/
theorem stageOrder_initialSegment {α β : Ordinal.{u}} (hβα : β ≤ α)
    {x y : (godelConstructibleStage α : ZFClass.{u})}
    (hx : x.1 ∈ godelConstructibleStage β) (hy : y.1 ∉ godelConstructibleStage β) :
    stageOrder α x y :=
  (stageOrderInv α).init hβα hx y.2 hy

/-! ### Global canonical well-ordering `<_L` on `ZFSet.constructibleClass` -/

/-- The least ordinal `α` such that `x ∈ L_α`, for `x ∈ L`. -/
noncomputable def constructibleStageOf (x : ZFSet.constructibleClass.{u}) : Ordinal.{u} :=
  WellFounded.min (@wellFounded_lt Ordinal.{u} _ _)
    {α : Ordinal.{u} | x.1 ∈ godelConstructibleStage α}
    (ZFSet.mem_constructibleClass_iff.mp x.2)

/-- Every constructible set belongs to its minimal constructible stage. -/
theorem mem_godelConstructibleStage_constructibleStageOf (x : ZFSet.constructibleClass.{u}) :
    x.1 ∈ godelConstructibleStage (constructibleStageOf x) := by
  delta constructibleStageOf
  exact WellFounded.min_mem (@wellFounded_lt Ordinal.{u} _ _)
    {α : Ordinal.{u} | x.1 ∈ godelConstructibleStage α}
    (ZFSet.mem_constructibleClass_iff.mp x.2)

/-- Minimality of `constructibleStageOf x`: if `x ∈ L_α`, then `constructibleStageOf x ≤ α`. -/
theorem constructibleStageOf_le_of_mem {x : ZFSet.constructibleClass.{u}} {α : Ordinal.{u}}
    (hx : x.1 ∈ godelConstructibleStage α) : constructibleStageOf x ≤ α := by
  delta constructibleStageOf
  exact le_of_not_gt (WellFounded.not_lt_min (@wellFounded_lt Ordinal.{u} _ _) _ hx)

/-- Characterization of stage membership via `constructibleStageOf`. -/
theorem mem_godelConstructibleStage_iff_constructibleStageOf_le
    {x : ZFSet.constructibleClass.{u}} {α : Ordinal.{u}} :
    x.1 ∈ godelConstructibleStage α ↔ constructibleStageOf x ≤ α :=
  ⟨constructibleStageOf_le_of_mem, fun h ↦
    godelConstructibleStage_mono h (mem_godelConstructibleStage_constructibleStageOf x)⟩

/-- Every constructible set has strictly positive minimal constructible stage. -/
theorem constructibleStageOf_pos (x : ZFSet.constructibleClass.{u}) :
    0 < constructibleStageOf x := by
  by_contra h
  have h0 : constructibleStageOf x = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt h)
  have hx := mem_godelConstructibleStage_constructibleStageOf x
  rw [h0, godelConstructibleStage_zero] at hx
  exact ZFSet.notMem_empty x.1 hx

/-- Gödel's canonical global well-ordering `<_L` on the constructible universe
`ZFSet.constructibleClass`. -/
noncomputable def constructibleLT (x y : ZFSet.constructibleClass.{u}) : Prop :=
  stageOrderRel (max (constructibleStageOf x) (constructibleStageOf y)) x.1 y.1

/-- Characterization of `constructibleLT` via agreement with any common stage `L_α`. -/
theorem constructibleLT_iff_stageOrder_of_mem {x y : ZFSet.constructibleClass.{u}}
    {α : Ordinal.{u}} (hx : x.1 ∈ godelConstructibleStage α)
    (hy : y.1 ∈ godelConstructibleStage α) :
    constructibleLT x y ↔ stageOrder α ⟨x.1, hx⟩ ⟨y.1, hy⟩ :=
  ((stageOrderInv α).agree
    (max_le (constructibleStageOf_le_of_mem hx) (constructibleStageOf_le_of_mem hy))
    (godelConstructibleStage_mono (le_max_left _ _)
      (mem_godelConstructibleStage_constructibleStageOf x))
    (godelConstructibleStage_mono (le_max_right _ _)
      (mem_godelConstructibleStage_constructibleStageOf y))).symm

/-- Stage coherence of `<_L`: strictly smaller constructible stage implies `constructibleLT`. -/
theorem constructibleLT_of_stage_lt {x y : ZFSet.constructibleClass.{u}}
    (h : constructibleStageOf x < constructibleStageOf y) : constructibleLT x y := by
  rw [constructibleLT, max_eq_right h.le]
  exact (stageOrderInv (constructibleStageOf y)).init h.le
    (mem_godelConstructibleStage_constructibleStageOf x)
    (mem_godelConstructibleStage_constructibleStageOf y)
    fun hyx ↦ not_le_of_gt h (constructibleStageOf_le_of_mem hyx)

/-- Monotonicity of `constructibleStageOf` along `constructibleLT`. -/
theorem constructibleStageOf_le_of_constructibleLT {x y : ZFSet.constructibleClass.{u}}
    (h : constructibleLT x y) : constructibleStageOf x ≤ constructibleStageOf y := by
  by_contra hlt
  have hyx := lt_of_not_ge hlt
  rw [constructibleLT, max_eq_left hyx.le] at h
  exact stageOrderInv_not_gt (stageOrderInv (constructibleStageOf x)) hyx.le
    (mem_godelConstructibleStage_constructibleStageOf x)
    (fun hxy ↦ not_le_of_gt hyx (constructibleStageOf_le_of_mem hxy))
    (mem_godelConstructibleStage_constructibleStageOf y) h

/-- Every stage `L_α` is an initial segment of `L` under `constructibleLT`. -/
theorem constructibleStage_initialSegment_constructibleLT {α : Ordinal.{u}}
    {x y : ZFSet.constructibleClass.{u}} (hy : y.1 ∈ godelConstructibleStage α)
    (hxy : constructibleLT x y) : x.1 ∈ godelConstructibleStage α :=
  mem_godelConstructibleStage_iff_constructibleStageOf_le.mpr
    ((constructibleStageOf_le_of_constructibleLT hxy).trans (constructibleStageOf_le_of_mem hy))

/-- Gödel's canonical relation `constructibleLT` (`<_L`) is a strict well-ordering of the entire
constructible universe `ZFSet.constructibleClass`. -/
theorem isWellOrder_constructibleLT :
    IsWellOrder ZFSet.constructibleClass.{u} constructibleLT := by
  refine isWellOrder_mk ?_ ⟨fun x ↦ ?_⟩
  · intro x y
    let α := max (constructibleStageOf x) (constructibleStageOf y)
    have hx : x.1 ∈ godelConstructibleStage α :=
      mem_godelConstructibleStage_iff_constructibleStageOf_le.mpr (le_max_left _ _)
    have hy : y.1 ∈ godelConstructibleStage α :=
      mem_godelConstructibleStage_iff_constructibleStageOf_le.mpr (le_max_right _ _)
    rcases @trichotomous_of _ _ (isWellOrder_stageOrder α).toTrichotomous
        ⟨x.1, hx⟩ ⟨y.1, hy⟩ with hlt | heq | hgt
    · exact Or.inl ((constructibleLT_iff_stageOrder_of_mem hx hy).mpr hlt)
    · exact Or.inr (Or.inl (Subtype.ext (Subtype.mk.inj heq)))
    · exact Or.inr (Or.inr ((constructibleLT_iff_stageOrder_of_mem hy hx).mpr hgt))
  · let α := constructibleStageOf x
    have hacc : ∀ a : (godelConstructibleStage α : ZFClass.{u}),
        Acc constructibleLT ⟨a.1, ZFSet.mem_constructibleClass_of_mem_constructible a.2⟩ :=
      fun a ↦ by
        induction a using (isWellOrder_stageOrder α).wf.induction with
        | h a iha =>
          refine Acc.intro (r := constructibleLT)
            ⟨a.1, ZFSet.mem_constructibleClass_of_mem_constructible a.2⟩ fun y hya ↦ ?_
          have hyα := constructibleStage_initialSegment_constructibleLT a.2 hya
          exact iha ⟨y.1, hyα⟩ ((constructibleLT_iff_stageOrder_of_mem hyα a.2).mp hya)
    exact hacc ⟨x.1, mem_godelConstructibleStage_constructibleStageOf x⟩

/-- Every nonempty subclass of `L` possesses a unique `<_L`-least element. -/
theorem exists_least_of_nonempty_constructible {S : Set ZFSet.constructibleClass.{u}}
    (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ constructibleLT x m ∧ (m = x ∨ constructibleLT m x) :=
  (WellFounded.isWellOrder_iff_exists_not_lt_and_eq_or_gt.mp isWellOrder_constructibleLT) S hS

/-! ### ZF axioms on `L` and limit reflection stages -/

private lemma wellFounded_zfSet_mem : WellFounded (fun x y : ZFSet.{u} ↦ x ∈ y) :=
  ⟨fun x ↦ ZFSet.inductionOn x fun _ ih ↦ ⟨_, ih⟩⟩

/-- The constructible universe `L = ZFSet.constructibleClass` satisfies extensionality, pairing,
union, foundation (`WellFounded (· ∈ ·)`), powerset, separation (`SatisfiesComprehension`), and
replacement (`SatisfiesReplacement`). -/
theorem constructibleClass_satisfies_zf_axioms :
    (∀ x y : ZFSet.constructibleClass.{u},
      (∀ z : ZFSet.constructibleClass.{u}, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ ZFSet.constructibleClass.{u} → y ∈ ZFSet.constructibleClass.{u} →
      ({x, y} : ZFSet.{u}) ∈ ZFSet.constructibleClass.{u}) ∧
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ ZFSet.constructibleClass.{u} →
      ZFSet.sUnion x ∈ ZFSet.constructibleClass.{u}) ∧
    WellFounded (fun x y : ZFSet.constructibleClass.{u} ↦ x.1 ∈ y.1) ∧
    ZFClass.SatisfiesPowerset ZFSet.constructibleClass.{u} ∧
    ZFClass.SatisfiesComprehension ZFSet.constructibleClass.{u} ∧
    ZFClass.SatisfiesReplacement ZFSet.constructibleClass.{u} := by
  refine ⟨?_, fun _ _ hx hy ↦ ZFSet.upair_mem_constructibleClass hx hy,
    fun _ hx ↦ ZFSet.sUnion_mem_constructibleClass hx, ?_,
    ZFSet.satisfiesPowerset_constructibleClass,
    ZFSet.satisfiesComprehension_constructibleClass,
    ZFSet.satisfiesReplacement_constructibleClass⟩
  · intro x y hxy; apply Subtype.ext; ext z
    exact ⟨fun hzx ↦
        (hxy ⟨z, ZFSet.isTransitiveClass_constructibleClass.mem_of_mem x.2 hzx⟩).mp hzx,
      fun hzy ↦
        (hxy ⟨z, ZFSet.isTransitiveClass_constructibleClass.mem_of_mem y.2 hzy⟩).mpr hzy⟩
  · exact InvImage.wf Subtype.val wellFounded_zfSet_mem

/-- Reflection to transitive, Gödel-closed limit stages: for any finite list of formulas `Φ` in
`Language.set` and any ordinal `β`, there exists a limit ordinal `α > max β ω` such that `L_α`
is transitive, closed under all eight Gödel operations (and rudimentarily closed), has exact
ordinal spine `α`, and hereditarily reflects every formula in `Φ` from `L`. -/
theorem exists_limit_reflection_stage_zf
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > max β (Ordinal.omega0 : Ordinal.{u}),
      Order.IsSuccLimit α ∧
      (godelConstructibleStage α).IsTransitive ∧
      ClosedUnderGodelOps (godelConstructibleStage α : ZFClass.{u}) ∧
      ZFClass.IsRudimentaryClosed (godelConstructibleStage α : ZFClass.{u}) ∧
      (godelConstructibleStage α).sep ZFSet.IsOrdinal = α.toZFSet ∧
      ZFClass.ReflectsFormulas Φ
        (ZFSet.isCumulativeFiltration_constructible.coe_subset α) := by
  obtain ⟨α, hα, hlim, hrefl⟩ :=
    ZFSet.exists_isSuccLimit_gt_reflectsFormulas_constructible Φ
      (max β (Ordinal.omega0 : Ordinal.{u}))
  have hω : (Ordinal.omega0 : Ordinal.{u}) < α := (le_max_right β _).trans_lt hα
  have hspine := constructibleStage_transitive_ordinalSpine α
  exact ⟨α, hα, hlim, hspine.1,
    closedUnderGodelOps_constructibleStage_of_isSuccLimit hlim,
    ZFSet.isRudimentaryClosed_constructible_of_omega0_lt_of_isSuccLimit hω hlim,
    hspine.2.2.2, hrefl⟩

/-- Sharpness witness: the singleton `{∅}` is not closed under Gödel's first operation. -/
theorem not_closedUnderGodelOps_singleton_empty :
    ¬ ClosedUnderGodelOps (({∅} : ZFSet.{u}) : ZFClass.{u}) := fun h ↦ by
  have hm : godelOp1 (∅ : ZFSet.{u}) ∅ ∈ ({∅} : ZFSet.{u}) :=
    h.1 (ZFSet.mem_singleton.mpr rfl) (ZFSet.mem_singleton.mpr rfl)
  rw [ZFSet.mem_singleton, godelOp1_def] at hm
  exact ZFSet.notMem_empty ∅
    (Eq.subst (motive := fun s ↦ (∅ : ZFSet.{u}) ∈ s) hm (by simp))

/-- Non-vacuity witness for `constructibleLT`: `∅ <_L {∅}` in `ZFSet.constructibleClass`. -/
theorem exists_constructibleLT : ∃ x y : ZFSet.constructibleClass.{u}, constructibleLT x y := by
  refine ⟨⟨∅, ZFSet.empty_mem_constructibleClass⟩,
    ⟨{∅}, ZFSet.singleton_mem_constructibleClass ZFSet.empty_mem_constructibleClass⟩,
    constructibleLT_of_stage_lt (lt_of_le_of_lt
      (constructibleStageOf_le_of_mem (ZFSet.empty_mem_constructible_iff.mpr one_pos)) ?_)⟩
  by_contra! hle
  have hy1 := mem_godelConstructibleStage_iff_constructibleStageOf_le.mpr hle
  rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, godelConstructibleStage_succ,
    godelConstructibleStage_zero, firstOrderDefinableSubsets_empty, ZFSet.mem_singleton] at hy1
  exact ZFSet.notMem_empty ∅
    (Eq.subst (motive := fun s ↦ (∅ : ZFSet.{u}) ∈ s) (hy1 : ({∅} : ZFSet.{u}) = ∅)
      (ZFSet.mem_singleton.mpr rfl))

end SetTheory.BaumgartnerMillikenDef
