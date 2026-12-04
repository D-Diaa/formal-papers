module

public import PaperLib.AlgebraicTopology.Equivariant.SubgroupTransfer.Compatibility
public import PaperLib.AlgebraicTopology.Equivariant.SubgroupTransfer.Properties

/-!
# Restriction Posets, Compatibility Failures, and the Single-Restriction Conjecture

This module develops the restriction partial order, strict non-reflexive restrictions, covering
relations, and compatibility success and failure predicates on transfers of categorical transfer
systems `PaperLib.AlgebraicTopology.LatticeTransfer P` and equivariant subgroup transfer systems
`PaperLib.AlgebraicTopology.SubgroupTransfer G`, together with the non-reflexive transfer poset
carrier `NonreflTransfer` and the open single-restriction conjecture of DeMark, Hill, Kamel, Niu,
Stoeckl, Van Niel, and Yan (2026, Conjecture 3.22).

## Main declarations

- `PaperLib.AlgebraicTopology.LatticeTransfer.IsRestriction`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsStrictNonreflRestriction`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsCoverRestriction`: restriction partial order,
  strict non-reflexive restriction (`r.2 < e.2` and `r.1 < r.2`), and covering relations in
  `LatticeTransfer P`, with well-foundedness when `[Finite P]`.
- `PaperLib.AlgebraicTopology.LatticeTransfer.IsCompatSuccess`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsCompatFailure`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsStrictCompatSuccess`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsStrictCompatFailure`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsCoveredCompatSuccess`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsCoveredCompatFailure`: compatibility success and
  failure predicates along general, strict non-reflexive, and covering restrictions.
- `PaperLib.AlgebraicTopology.LatticeTransfer.NonreflTransfer`: the poset of non-reflexive
  transfers in `O : LatticeTransfer P`, equipped with `PartialOrder`, `Finite` (for `[Finite P]`),
  and bridge equivalences `le_iff_isRestriction`, `lt_iff_isStrictNonreflRestriction`, and
  `covBy_iff_isCoverRestriction`.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.IsRestriction`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsStrictNonreflRestriction`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCoverRestriction`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCompatSuccess`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCompatFailure`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsStrictCompatSuccess`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsStrictCompatFailure`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCoveredCompatSuccess`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCoveredCompatFailure`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.NonreflTransfer`: equivariant subgroup counterparts,
  `toLatticeTransfer` equivalences, `PaperLib.Subgroup.conjMap` invariance, `OrderIso` with the
  underlying lattice non-reflexive transfer poset, and well-foundedness when `[Finite G]`.
- `PaperLib.AlgebraicTopology.LatticeTransfer.SingleRestrictionMaxCompat`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.SingleRestrictionMaxCompat`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.DisklikeSingleRestrictionConjecture`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.singleRestrictionMaxCompat_bot`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.singleRestrictionMaxCompat_top`: the
  single-restriction characterization of `maxCompatible`, the canonical open single-restriction
  conjecture for finite disklike `G`-transfer systems, its complement formulation, and
  unconditional verification on saturated transfer systems including `⊥`, `⊤`, and
  `SubgroupTransfer.tulip G`.

## References

- J. Rubin, *Combinatorial $N_\infty$ operads*, Algebraic & Geometric Topology **21** (2021),
  3513–3568. DOI: `10.2140/agt.2021.21.3513`.
- S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific
  Journal of Mathematics **315** (2021), 285–304. DOI: `10.2140/pjm.2021.315.285`.
- D. DeMark, M. A. Hill, H. Kamel, D. Niu, B. Stoeckl, K. Van Niel, and J. Yan, *Maximal
  compatibility of disklike $G$-transfer systems* (2026), Conjecture 3.22.
-/

public section

namespace PaperLib.AlgebraicTopology

/-! ### 1. Restriction Poset and Compatibility Failures on Meet-Semilattices -/

namespace LatticeTransfer

section RestrictionPoset
variable {P : Type*} [SemilatticeInf P]

/-- Restriction relation `r ≤ e` on pairs `r, e : P × P` inside `O : LatticeTransfer P`: both `r`
and `e` belong to `O`, `r.2 ≤ e.2`, and `r.1 = e.1 ⊓ r.2`. -/
def IsRestriction (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O r.1 r.2 ∧ O e.1 e.2 ∧ r.2 ≤ e.2 ∧ r.1 = e.1 ⊓ r.2

/-- Definitional unfolding of `LatticeTransfer.IsRestriction`. -/
theorem isRestriction_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsRestriction r e ↔ O r.1 r.2 ∧ O e.1 e.2 ∧ r.2 ≤ e.2 ∧ r.1 = e.1 ⊓ r.2 := by rfl

/-- Left membership `O r.1 r.2` extracted from `O.IsRestriction r e`. -/
theorem IsRestriction.apply_left {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : O r.1 r.2 := h.1

/-- Right membership `O e.1 e.2` extracted from `O.IsRestriction r e`. -/
theorem IsRestriction.apply_right {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : O e.1 e.2 := h.2.1

/-- Target inequality `r.2 ≤ e.2` extracted from `O.IsRestriction r e`. -/
theorem IsRestriction.snd_le_snd {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : r.2 ≤ e.2 := h.2.2.1

/-- Pullback identity `r.1 = e.1 ⊓ r.2` extracted from `O.IsRestriction r e`. -/
theorem IsRestriction.fst_eq_inf {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : r.1 = e.1 ⊓ r.2 := h.2.2.2

/-- Source inequality `r.1 ≤ e.1` implied by `O.IsRestriction r e`. -/
theorem IsRestriction.fst_le_fst {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : r.1 ≤ e.1 := h.2.2.2.trans_le inf_le_left

/-- Restricting a transfer `e` in `O` along `z ≤ e.2` produces a restriction `(e.1 ⊓ z, z) ≤ e`. -/
theorem IsRestriction.of_apply_right {O : LatticeTransfer P} {e : P × P} {z : P}
    (he : O e.1 e.2) (hz : z ≤ e.2) : O.IsRestriction (e.1 ⊓ z, z) e :=
  ⟨O.res_of_le he hz, he, hz, rfl⟩

/-- When `O.IsRestriction r e` holds, `r = e` if and only if their targets agree (`r.2 = e.2`). -/
theorem IsRestriction.eq_iff_snd_eq {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) : r = e ↔ r.2 = e.2 :=
  ⟨congrArg Prod.snd, fun hs ↦
    Prod.ext (by rw [h.2.2.2, hs, inf_eq_left.mpr (O.le_of_apply h.2.1)]) hs⟩

/-- Any transfer `e` lying above a non-reflexive transfer `r` (`r.1 < r.2`) in the restriction order
is itself non-reflexive (`e.1 < e.2`). -/
theorem IsRestriction.fst_lt_snd_right {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsRestriction r e) (hr : r.1 < r.2) : e.1 < e.2 :=
  lt_of_le_of_ne (O.le_of_apply h.2.1) fun hEq ↦
    hr.ne (by rw [h.2.2.2, hEq, inf_eq_right.mpr h.2.2.1])

/-- Reflexivity of `LatticeTransfer.IsRestriction` on transfers in `O`. -/
theorem IsRestriction.refl_of_apply {O : LatticeTransfer P} {e : P × P} (he : O e.1 e.2) :
    O.IsRestriction e e :=
  ⟨he, he, le_rfl, (inf_eq_left.mpr (O.le_of_apply he)).symm⟩

/-- Antisymmetry of `LatticeTransfer.IsRestriction`. -/
theorem IsRestriction.antisymm {O : LatticeTransfer P} {r e : P × P}
    (h₁ : O.IsRestriction r e) (h₂ : O.IsRestriction e r) : r = e :=
  h₁.eq_iff_snd_eq.mpr (le_antisymm h₁.2.2.1 h₂.2.2.1)

/-- Transitivity of `LatticeTransfer.IsRestriction`. -/
theorem IsRestriction.trans {O : LatticeTransfer P} {q r e : P × P}
    (h₁ : O.IsRestriction q r) (h₂ : O.IsRestriction r e) : O.IsRestriction q e := by
  refine ⟨h₁.1, h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, ?_⟩
  rw [h₁.2.2.2, h₂.2.2.2, inf_assoc, inf_eq_right.mpr h₁.2.2.1]

/-- Strict non-reflexive restriction `r < e` in `O : LatticeTransfer P`: `r` is a restriction of
`e`, `r ≠ e`, and `r` is non-reflexive (`r.1 < r.2`). -/
def IsStrictNonreflRestriction (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsRestriction r e ∧ r ≠ e ∧ r.1 < r.2

/-- Definitional unfolding of `LatticeTransfer.IsStrictNonreflRestriction`. -/
theorem isStrictNonreflRestriction_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictNonreflRestriction r e ↔ O.IsRestriction r e ∧ r ≠ e ∧ r.1 < r.2 := by rfl

/-- Underlying `IsRestriction` extracted from `IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.isRestriction {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsStrictNonreflRestriction r e) : O.IsRestriction r e := h.1

/-- Non-equality `r ≠ e` extracted from `IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.ne {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsStrictNonreflRestriction r e) : r ≠ e := h.2.1

/-- Non-reflexivity `r.1 < r.2` of the lower transfer in `IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.fst_lt_snd_left {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsStrictNonreflRestriction r e) : r.1 < r.2 := h.2.2

/-- Irreflexivity of `LatticeTransfer.IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.irrefl {O : LatticeTransfer P} (e : P × P) :
    ¬ O.IsStrictNonreflRestriction e e := fun h ↦ h.2.1 rfl

/-- Strict target inequality `r.2 < e.2` implied by `O.IsStrictNonreflRestriction r e`. -/
theorem IsStrictNonreflRestriction.snd_lt_snd {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsStrictNonreflRestriction r e) : r.2 < e.2 :=
  lt_of_le_of_ne h.1.2.2.1 fun hs ↦ h.2.1 (h.1.eq_iff_snd_eq.mpr hs)

/-- Any transfer `e` strictly above a non-reflexive transfer `r` is itself non-reflexive
(`e.1 < e.2`). -/
theorem IsStrictNonreflRestriction.fst_lt_snd_right {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsStrictNonreflRestriction r e) : e.1 < e.2 := h.1.fst_lt_snd_right h.2.2

/-- Right composition of `IsStrictNonreflRestriction` with `IsRestriction`. -/
theorem IsStrictNonreflRestriction.trans_isRestriction {O : LatticeTransfer P} {q r e : P × P}
    (h₁ : O.IsStrictNonreflRestriction q r) (h₂ : O.IsRestriction r e) :
    O.IsStrictNonreflRestriction q e :=
  ⟨h₁.1.trans h₂,
    fun hqe ↦ (lt_of_lt_of_le h₁.snd_lt_snd h₂.snd_le_snd).ne (congrArg Prod.snd hqe), h₁.2.2⟩

/-- Transitivity of `LatticeTransfer.IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.trans {O : LatticeTransfer P} {q r e : P × P}
    (h₁ : O.IsStrictNonreflRestriction q r) (h₂ : O.IsStrictNonreflRestriction r e) :
    O.IsStrictNonreflRestriction q e := h₁.trans_isRestriction h₂.1

/-- Covering relation `r ≺ e` in the restriction poset of `O : LatticeTransfer P`: `r` strictly
non-reflexively restricts `e` and there is no intermediate `q` with `r < q < e`. -/
def IsCoverRestriction (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsStrictNonreflRestriction r e ∧
    ∀ q : P × P, O.IsStrictNonreflRestriction r q → ¬ O.IsStrictNonreflRestriction q e

/-- Definitional unfolding of `LatticeTransfer.IsCoverRestriction`. -/
theorem isCoverRestriction_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsCoverRestriction r e ↔
      O.IsStrictNonreflRestriction r e ∧
        ∀ q : P × P, O.IsStrictNonreflRestriction r q → ¬ O.IsStrictNonreflRestriction q e := by
  rfl

/-- Every covering restriction is a strict non-reflexive restriction. -/
theorem IsCoverRestriction.isStrictNonreflRestriction {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsCoverRestriction r e) : O.IsStrictNonreflRestriction r e := h.1

/-- Irreflexivity of `LatticeTransfer.IsCoverRestriction`. -/
theorem IsCoverRestriction.irrefl {O : LatticeTransfer P} (e : P × P) :
    ¬ O.IsCoverRestriction e e := fun h ↦ h.1.irrefl

/-- Compatibility success `r ≤^S e` for a restriction `r ≤ e` in `O : LatticeTransfer P`:
`O.IsRestriction r e` holds and `O r.1 e.1 → O r.2 e.2`. -/
def IsCompatSuccess (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `LatticeTransfer.IsCompatSuccess`. -/
theorem isCompatSuccess_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsCompatSuccess r e ↔ O.IsRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- Compatibility failure `r ≤^F e` for a restriction `r ≤ e` in `O : LatticeTransfer P`:
`O.IsRestriction r e` holds together with `O r.1 e.1` and `¬ O r.2 e.2`. -/
def IsCompatFailure (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `LatticeTransfer.IsCompatFailure`. -/
theorem isCompatFailure_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsCompatFailure r e ↔ O.IsRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- Given `O.IsRestriction r e`, `r ≤ e` is a compatibility failure if and only if it is not a
compatibility success. -/
theorem isCompatFailure_iff_not_isCompatSuccess {O : LatticeTransfer P} {r e : P × P}
    (hr : O.IsRestriction r e) :
    O.IsCompatFailure r e ↔ ¬ O.IsCompatSuccess r e := by
  classical
  simp [isCompatFailure_def, isCompatSuccess_def, hr]

/-- Given `O.IsRestriction r e`, `r ≤ e` is a compatibility success if and only if it is not a
compatibility failure. -/
theorem isCompatSuccess_iff_not_isCompatFailure {O : LatticeTransfer P} {r e : P × P}
    (hr : O.IsRestriction r e) :
    O.IsCompatSuccess r e ↔ ¬ O.IsCompatFailure r e := by
  classical
  rw [isCompatFailure_iff_not_isCompatSuccess hr, not_not]

/-- A reflexive pair `r` with `r.1 = r.2` can never be a compatibility failure of any `e` in `O`,
because `O r.2 e.1` and `O e.1 e.2` compose transitively to `O r.2 e.2`. -/
theorem not_isCompatFailure_of_fst_eq_snd {O : LatticeTransfer P} {r e : P × P}
    (hr : r.1 = r.2) : ¬ O.IsCompatFailure r e :=
  fun ⟨hre, hr1e1, hnot⟩ ↦ hnot (O.trans_apply (hr ▸ hr1e1) hre.2.1)

/-- Every reflexive restriction `r ≤ e` (`r.1 = r.2`) is automatically a compatibility success. -/
theorem isCompatSuccess_of_fst_eq_snd {O : LatticeTransfer P} {r e : P × P}
    (hre : O.IsRestriction r e) (hr : r.1 = r.2) : O.IsCompatSuccess r e :=
  (isCompatSuccess_iff_not_isCompatFailure hre).mpr (not_isCompatFailure_of_fst_eq_snd hr)

/-- No pair `e` can be a compatibility failure of itself (`O e.2 e.2` holds by reflexivity). -/
@[simp] theorem not_isCompatFailure_self (O : LatticeTransfer P) (e : P × P) :
    ¬ O.IsCompatFailure e e :=
  fun h ↦ h.2.2 (O.refl_apply e.2)

/-- Every transfer `e` in `O` is a compatibility success of itself. -/
theorem isCompatSuccess_self {O : LatticeTransfer P} {e : P × P} (he : O e.1 e.2) :
    O.IsCompatSuccess e e :=
  ⟨IsRestriction.refl_of_apply he, fun _ ↦ O.refl_apply e.2⟩

/-- Every compatibility failure `O.IsCompatFailure r e` is automatically a strict non-reflexive
restriction `O.IsStrictNonreflRestriction r e`. -/
theorem IsCompatFailure.isStrictNonreflRestriction {O : LatticeTransfer P} {r e : P × P}
    (h : O.IsCompatFailure r e) : O.IsStrictNonreflRestriction r e :=
  ⟨h.1, fun hEq ↦ O.not_isCompatFailure_self e (hEq ▸ h),
    lt_of_le_of_ne (O.le_of_apply h.1.1) fun hr ↦ not_isCompatFailure_of_fst_eq_snd hr h⟩

/-- Strict compatibility success `r <^S e` in `O : LatticeTransfer P`. -/
def IsStrictCompatSuccess (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsStrictNonreflRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `LatticeTransfer.IsStrictCompatSuccess`. -/
theorem isStrictCompatSuccess_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictCompatSuccess r e ↔
      O.IsStrictNonreflRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- `O.IsStrictCompatSuccess r e` holds iff `r < e` and `O.IsCompatSuccess r e`. -/
theorem isStrictCompatSuccess_iff (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictCompatSuccess r e ↔ O.IsStrictNonreflRestriction r e ∧ O.IsCompatSuccess r e :=
  ⟨fun ⟨hs, hc⟩ ↦ ⟨hs, hs.1, hc⟩, fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩⟩

/-- Strict compatibility failure `r <^F e` in `O : LatticeTransfer P`. -/
def IsStrictCompatFailure (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsStrictNonreflRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `LatticeTransfer.IsStrictCompatFailure`. -/
theorem isStrictCompatFailure_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictCompatFailure r e ↔
      O.IsStrictNonreflRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- `O.IsStrictCompatFailure r e` holds iff `r < e` and `O.IsCompatFailure r e`. -/
theorem isStrictCompatFailure_iff (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictCompatFailure r e ↔ O.IsStrictNonreflRestriction r e ∧ O.IsCompatFailure r e :=
  ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨hs, hs.1, h1, h2⟩, fun ⟨hs, _, h1, h2⟩ ↦ ⟨hs, h1, h2⟩⟩

/-- Because reflexive and self restrictions never fail compatibility, `IsStrictCompatFailure` is
equivalent to `IsCompatFailure`. -/
theorem isStrictCompatFailure_iff_isCompatFailure (O : LatticeTransfer P) (r e : P × P) :
    O.IsStrictCompatFailure r e ↔ O.IsCompatFailure r e :=
  ⟨fun h ↦ ((O.isStrictCompatFailure_iff r e).mp h).2,
    fun h ↦ (O.isStrictCompatFailure_iff r e).mpr ⟨h.isStrictNonreflRestriction, h⟩⟩

/-- Covering compatibility success `r ≺^S e` in `O : LatticeTransfer P`. -/
def IsCoveredCompatSuccess (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsCoverRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `LatticeTransfer.IsCoveredCompatSuccess`. -/
theorem isCoveredCompatSuccess_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsCoveredCompatSuccess r e ↔ O.IsCoverRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- `O.IsCoveredCompatSuccess r e` holds iff `r ≺ e` and `O.IsCompatSuccess r e`. -/
theorem isCoveredCompatSuccess_iff (O : LatticeTransfer P) (r e : P × P) :
    O.IsCoveredCompatSuccess r e ↔ O.IsCoverRestriction r e ∧ O.IsCompatSuccess r e :=
  ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hc.1.1, hs⟩, fun ⟨hc, _, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- Covering compatibility failure `r ≺^F e` in `O : LatticeTransfer P`. -/
def IsCoveredCompatFailure (O : LatticeTransfer P) (r e : P × P) : Prop :=
  O.IsCoverRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `LatticeTransfer.IsCoveredCompatFailure`. -/
theorem isCoveredCompatFailure_def (O : LatticeTransfer P) (r e : P × P) :
    O.IsCoveredCompatFailure r e ↔
      O.IsCoverRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- `O.IsCoveredCompatFailure r e` holds iff `r ≺ e` and `O.IsCompatFailure r e`. -/
theorem isCoveredCompatFailure_iff (O : LatticeTransfer P) (r e : P × P) :
    O.IsCoveredCompatFailure r e ↔ O.IsCoverRestriction r e ∧ O.IsCompatFailure r e :=
  ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc, hc.1.1, h1, h2⟩, fun ⟨hc, _, h1, h2⟩ ↦ ⟨hc, h1, h2⟩⟩

/-- Single-edge compatibility `O.IsEdgeCompatible x y` is equivalent to membership `O x y` together
with compatibility success along every strict non-reflexive restriction `r < (x, y)`. -/
theorem isEdgeCompatible_iff_forall_isStrictNonreflRestriction (O : LatticeTransfer P) (x y : P) :
    O.IsEdgeCompatible x y ↔
      O x y ∧ ∀ ⦃r : P × P⦄,
        O.IsStrictNonreflRestriction r (x, y) → O.IsCompatSuccess r (x, y) := by
  rw [isEdgeCompatible_def]
  refine ⟨fun ⟨hxy, h⟩ ↦ ⟨hxy, fun r hr ↦ ⟨hr.1, fun hr1 ↦ h hr.1.2.2.1 (hr.1.2.2.2 ▸ hr1)⟩⟩,
    fun ⟨hxy, h⟩ ↦ ⟨hxy, fun z hz hxz ↦ ?_⟩⟩
  have hre : O.IsRestriction (x ⊓ z, z) (x, y) := IsRestriction.of_apply_right (e := (x, y)) hxy hz
  by_cases hEq : (x ⊓ z, z) = (x, y)
  · exact (Prod.mk.inj hEq).2.symm ▸ O.refl_apply y
  · rcases eq_or_lt_of_le (inf_le_right : x ⊓ z ≤ z) with hrefl | hlt
    · exact (isCompatSuccess_of_fst_eq_snd hre hrefl).2 hxz
    · exact (h ⟨hre, hEq, hlt⟩).2 hxz

/-! #### Non-Reflexive Transfer Poset Carrier `LatticeTransfer.NonreflTransfer` -/

/-- Carrier type of non-reflexive transfers `e = (fst, snd)` (`O fst snd` and `fst < snd`) in
`O : LatticeTransfer P`. -/
@[ext] structure NonreflTransfer (O : LatticeTransfer P) where
  /-- Source element of the non-reflexive transfer. -/
  fst : P
  /-- Target element of the non-reflexive transfer. -/
  snd : P
  /-- Membership of `(fst, snd)` in the transfer system `O`. -/
  rel : O fst snd
  /-- Strict order `fst < snd` expressing non-reflexivity. -/
  lt : fst < snd

/-- Restriction partial order on `O.NonreflTransfer`: `r ≤ e` holds when `r.snd ≤ e.snd` and
`r.fst = e.fst ⊓ r.snd`. -/
instance instPartialOrderNonreflTransfer (O : LatticeTransfer P) :
    PartialOrder O.NonreflTransfer where
  le r e := r.snd ≤ e.snd ∧ r.fst = e.fst ⊓ r.snd
  le_refl r := ⟨le_rfl, (inf_eq_left.mpr r.lt.le).symm⟩
  le_trans _ _ _ hqr hre :=
    ⟨hqr.1.trans hre.1, by rw [hqr.2, hre.2, inf_assoc, inf_eq_right.mpr hqr.1]⟩
  le_antisymm r e hre her := by
    have h2 : r.snd = e.snd := le_antisymm hre.1 her.1
    refine NonreflTransfer.ext ?_ h2
    rw [hre.2, h2, inf_eq_left.mpr e.lt.le]

/-- On `O.NonreflTransfer`, `r ≤ e` holds if and only if `O.IsRestriction (r.fst, r.snd)
(e.fst, e.snd)`. -/
theorem le_iff_isRestriction {O : LatticeTransfer P} {r e : O.NonreflTransfer} :
    r ≤ e ↔ O.IsRestriction (r.fst, r.snd) (e.fst, e.snd) :=
  ⟨fun h ↦ ⟨r.rel, e.rel, h.1, h.2⟩, fun h ↦ ⟨h.2.2.1, h.2.2.2⟩⟩

/-- On `O.NonreflTransfer`, `r < e` holds if and only if
`O.IsStrictNonreflRestriction (r.fst, r.snd) (e.fst, e.snd)`. -/
theorem lt_iff_isStrictNonreflRestriction {O : LatticeTransfer P} {r e : O.NonreflTransfer} :
    r < e ↔ O.IsStrictNonreflRestriction (r.fst, r.snd) (e.fst, e.snd) := by
  rw [lt_iff_le_and_ne, le_iff_isRestriction, isStrictNonreflRestriction_def]
  exact ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, fun h ↦ hne (NonreflTransfer.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h)), r.lt⟩,
    fun ⟨hle, hne, _⟩ ↦ ⟨hle, fun h ↦ hne (Prod.ext
      (congrArg NonreflTransfer.fst h) (congrArg NonreflTransfer.snd h))⟩⟩

/-- On `O.NonreflTransfer`, `r ⋖ e` holds if and only if
`O.IsCoverRestriction (r.fst, r.snd) (e.fst, e.snd)`. -/
theorem covBy_iff_isCoverRestriction {O : LatticeTransfer P} {r e : O.NonreflTransfer} :
    (r ⋖ e) ↔ O.IsCoverRestriction (r.fst, r.snd) (e.fst, e.snd) :=
  ⟨fun ⟨hlt, hcov⟩ ↦ ⟨lt_iff_isStrictNonreflRestriction.mp hlt, fun q hrq hqe ↦
      hcov (c := ⟨q.1, q.2, hqe.1.1, hqe.2.2⟩)
        (lt_iff_isStrictNonreflRestriction.mpr hrq)
        (lt_iff_isStrictNonreflRestriction.mpr hqe)⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨lt_iff_isStrictNonreflRestriction.mpr hlt, fun {q} hrq hqe ↦
      hcov (q.fst, q.snd) (lt_iff_isStrictNonreflRestriction.mp hrq)
        (lt_iff_isStrictNonreflRestriction.mp hqe)⟩⟩

/-- On a finite meet-semilattice `P`, the poset `O.NonreflTransfer` of non-reflexive transfers in
`O` is finite. -/
instance instFiniteNonreflTransfer [Finite P] (O : LatticeTransfer P) :
    Finite O.NonreflTransfer :=
  Finite.of_injective (fun e : O.NonreflTransfer ↦ (e.fst, e.snd)) fun _ _ h ↦
    NonreflTransfer.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- When `(· < ·)` on `P` is well-founded, `O.IsStrictNonreflRestriction` is well-founded via the
strictly monotone second-coordinate projection `e ↦ e.2`. -/
theorem wellFounded_isStrictNonreflRestriction_of_wellFoundedLT [WellFoundedLT P]
    (O : LatticeTransfer P) : WellFounded O.IsStrictNonreflRestriction :=
  Subrelation.wf (fun {_ _} h ↦ h.snd_lt_snd) (InvImage.wf Prod.snd wellFounded_lt)

/-- On a finite meet-semilattice `P`, `O.IsStrictNonreflRestriction` is well-founded. -/
theorem wellFounded_isStrictNonreflRestriction [Finite P] (O : LatticeTransfer P) :
    WellFounded O.IsStrictNonreflRestriction := by
  have hwfP : WellFounded ((· < ·) : P → P → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun {_ _} h ↦ h.snd_lt_snd) (InvImage.wf Prod.snd hwfP)

/-! #### Categorical Single-Restriction Property -/

/-- Predicate that the maximal compatible categorical transfer system `O.maxCompatible` of
`O : LatticeTransfer P` is cut out inside `O` by single-step strict compatibility successes
(`∀ r < e, r <^S e`). -/
def SingleRestrictionMaxCompat (O : LatticeTransfer P) : Prop :=
  ∀ ⦃x y : P⦄,
    O.maxCompatible x y ↔
      (O x y ∧ ∀ ⦃r : P × P⦄,
        O.IsStrictNonreflRestriction r (x, y) → O.IsCompatSuccess r (x, y))

/-- Definitional unfolding of `LatticeTransfer.SingleRestrictionMaxCompat`. -/
theorem singleRestrictionMaxCompat_def (O : LatticeTransfer P) :
    O.SingleRestrictionMaxCompat ↔
      ∀ ⦃x y : P⦄,
        O.maxCompatible x y ↔
          (O x y ∧ ∀ ⦃r : P × P⦄,
            O.IsStrictNonreflRestriction r (x, y) → O.IsCompatSuccess r (x, y)) := by rfl

/-- Complement formulation of `LatticeTransfer.SingleRestrictionMaxCompat`: `x → y` lies in
`O \ O.maxCompatible` if and only if `O x y` holds and some strict non-reflexive restriction
`r < (x, y)` is a compatibility failure. -/
theorem singleRestrictionMaxCompat_iff_compl (O : LatticeTransfer P) :
    O.SingleRestrictionMaxCompat ↔
      ∀ ⦃x y : P⦄,
        (O x y ∧ ¬ O.maxCompatible x y) ↔
          (O x y ∧ ∃ r : P × P,
            O.IsStrictNonreflRestriction r (x, y) ∧ O.IsCompatFailure r (x, y)) := by
  classical
  have hneg (x y : P) :
      (¬ ∀ ⦃r : P × P⦄,
          O.IsStrictNonreflRestriction r (x, y) → O.IsCompatSuccess r (x, y)) ↔
        ∃ r : P × P,
          O.IsStrictNonreflRestriction r (x, y) ∧ O.IsCompatFailure r (x, y) := by
    push Not
    exact exists_congr fun r ↦ and_congr_right fun hr ↦
      (isCompatFailure_iff_not_isCompatSuccess hr.1).symm
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h, not_and, ← hneg x y]
    exact ⟨fun ⟨hO, hm⟩ ↦ ⟨hO, hm hO⟩, fun ⟨hO, hns⟩ ↦ ⟨hO, fun _ ↦ hns⟩⟩
  · have hc := h (x := x) (y := y)
    rw [← hneg x y] at hc
    refine ⟨fun hm ↦ ?_, fun ⟨hO, hs⟩ ↦ ?_⟩
    · have hO : O x y := O.maxCompatible_le_self hm
      refine ⟨hO, by_contra fun hns ↦ ?_⟩
      exact (hc.mpr ⟨hO, hns⟩).2 hm
    · exact by_contra fun hnm ↦ (hc.mp ⟨hO, hnm⟩).2 hs

/-- `O.SingleRestrictionMaxCompat` holds if and only if `O.maxCompatible` coincides pointwise with
`O.IsEdgeCompatible`. -/
theorem singleRestrictionMaxCompat_iff_isEdgeCompatible (O : LatticeTransfer P) :
    O.SingleRestrictionMaxCompat ↔ ∀ ⦃x y : P⦄, O.maxCompatible x y ↔ O.IsEdgeCompatible x y := by
  simp_rw [singleRestrictionMaxCompat_def, isEdgeCompatible_iff_forall_isStrictNonreflRestriction]

/-- Every saturated categorical transfer system `O` is self-compatible and satisfies
`O.maxCompatible = O`. -/
theorem IsSaturated.maxCompatible_eq_self {O : LatticeTransfer P} (hsat : O.IsSaturated) :
    O.maxCompatible = O := by
  have hcomp : IsCompatible O O :=
    isCompatible_iff_forall_isEdgeCompatible.mpr fun x y hxy ↦
      (O.isEdgeCompatible_def x y).mpr
        ⟨hxy, fun z hz hxz ↦ (O.isSaturated_def.mp hsat) inf_le_right hz (O.trans_apply hxz hxy)⟩
  exact le_antisymm O.maxCompatible_le_self (isCompatible_iff_le_maxCompatible.mp hcomp)

/-- Every saturated categorical transfer system `O` satisfies `O.maxCompatible = O` and hence
`O.SingleRestrictionMaxCompat`. -/
theorem IsSaturated.singleRestrictionMaxCompat {O : LatticeTransfer P} (hsat : O.IsSaturated) :
    O.SingleRestrictionMaxCompat := by
  have hmax : O.maxCompatible = O := hsat.maxCompatible_eq_self
  have hcomp : IsCompatible O O := isCompatible_iff_le_maxCompatible.mpr hmax.ge
  rw [singleRestrictionMaxCompat_iff_isEdgeCompatible, hmax]
  exact fun x y ↦ ⟨isCompatible_iff_forall_isEdgeCompatible.mp hcomp (x := x) (y := y),
    fun hec ↦ ((O.isEdgeCompatible_def x y).mp hec).1⟩

/-- The trivial categorical transfer system `⊥` satisfies `SingleRestrictionMaxCompat`. -/
@[simp] theorem singleRestrictionMaxCompat_bot :
    (⊥ : LatticeTransfer P).SingleRestrictionMaxCompat :=
  isSaturated_bot.singleRestrictionMaxCompat

/-- The complete categorical transfer system `⊤` satisfies `SingleRestrictionMaxCompat`. -/
@[simp] theorem singleRestrictionMaxCompat_top :
    (⊤ : LatticeTransfer P).SingleRestrictionMaxCompat :=
  isSaturated_top.singleRestrictionMaxCompat

end RestrictionPoset
end LatticeTransfer

/-! ### 2. Restriction Poset and Compatibility Failures on Subgroup Lattices -/

namespace SubgroupTransfer

section RestrictionPoset
variable {G : Type*} [Group G]

/-- Restriction relation `r ≤ e` on subgroup pairs `r, e : Subgroup G × Subgroup G` inside
`O : SubgroupTransfer G`: both `r` and `e` belong to `O`, `r.2 ≤ e.2`, and `r.1 = e.1 ⊓ r.2`. -/
def IsRestriction (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O r.1 r.2 ∧ O e.1 e.2 ∧ r.2 ≤ e.2 ∧ r.1 = e.1 ⊓ r.2

/-- Definitional unfolding of `SubgroupTransfer.IsRestriction`. -/
theorem isRestriction_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsRestriction r e ↔ O r.1 r.2 ∧ O e.1 e.2 ∧ r.2 ≤ e.2 ∧ r.1 = e.1 ⊓ r.2 := by rfl

/-- `IsRestriction` on `O.toLatticeTransfer` simplifies to `SubgroupTransfer.IsRestriction`. -/
@[simp, grind =] theorem toLatticeTransfer_isRestriction (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsRestriction r e ↔ O.IsRestriction r e := by rfl

/-- Reflexivity of `SubgroupTransfer.IsRestriction` on transfers in `O`. -/
theorem IsRestriction.refl_of_apply {O : SubgroupTransfer G} {e : Subgroup G × Subgroup G}
    (he : O e.1 e.2) : O.IsRestriction e e :=
  LatticeTransfer.IsRestriction.refl_of_apply (O := O.toLatticeTransfer) he

/-- Antisymmetry of `SubgroupTransfer.IsRestriction`. -/
theorem IsRestriction.antisymm {O : SubgroupTransfer G} {r e : Subgroup G × Subgroup G}
    (h₁ : O.IsRestriction r e) (h₂ : O.IsRestriction e r) : r = e :=
  LatticeTransfer.IsRestriction.antisymm (O := O.toLatticeTransfer) h₁ h₂

/-- Transitivity of `SubgroupTransfer.IsRestriction`. -/
theorem IsRestriction.trans {O : SubgroupTransfer G} {q r e : Subgroup G × Subgroup G}
    (h₁ : O.IsRestriction q r) (h₂ : O.IsRestriction r e) : O.IsRestriction q e :=
  LatticeTransfer.IsRestriction.trans (O := O.toLatticeTransfer) h₁ h₂

/-- Restricting a subgroup transfer `e` in `O` along `L ≤ e.2` produces a restriction
`(e.1 ⊓ L, L) ≤ e`. -/
theorem IsRestriction.of_apply_right {O : SubgroupTransfer G} {e : Subgroup G × Subgroup G}
    {L : Subgroup G} (he : O e.1 e.2) (hL : L ≤ e.2) :
    O.IsRestriction (e.1 ⊓ L, L) e :=
  LatticeTransfer.IsRestriction.of_apply_right (O := O.toLatticeTransfer) he hL

/-- Strict non-reflexive restriction `r < e` in `O : SubgroupTransfer G`: `r` is a restriction of
`e`, `r ≠ e`, and `r.1 < r.2`. -/
def IsStrictNonreflRestriction (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsRestriction r e ∧ r ≠ e ∧ r.1 < r.2

/-- Definitional unfolding of `SubgroupTransfer.IsStrictNonreflRestriction`. -/
theorem isStrictNonreflRestriction_def (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.IsStrictNonreflRestriction r e ↔ O.IsRestriction r e ∧ r ≠ e ∧ r.1 < r.2 := by rfl

/-- `IsStrictNonreflRestriction` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsStrictNonreflRestriction`. -/
@[simp, grind =] theorem toLatticeTransfer_isStrictNonreflRestriction (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsStrictNonreflRestriction r e ↔ O.IsStrictNonreflRestriction r e := by rfl

/-- Irreflexivity of `SubgroupTransfer.IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.irrefl {O : SubgroupTransfer G} (e : Subgroup G × Subgroup G) :
    ¬ O.IsStrictNonreflRestriction e e :=
  LatticeTransfer.IsStrictNonreflRestriction.irrefl (O := O.toLatticeTransfer) e

/-- Transitivity of `SubgroupTransfer.IsStrictNonreflRestriction`. -/
theorem IsStrictNonreflRestriction.trans {O : SubgroupTransfer G}
    {q r e : Subgroup G × Subgroup G} (h₁ : O.IsStrictNonreflRestriction q r)
    (h₂ : O.IsStrictNonreflRestriction r e) : O.IsStrictNonreflRestriction q e :=
  LatticeTransfer.IsStrictNonreflRestriction.trans (O := O.toLatticeTransfer) h₁ h₂

/-- Strict target inclusion `r.2 < e.2` implied by `O.IsStrictNonreflRestriction r e`. -/
theorem IsStrictNonreflRestriction.snd_lt_snd {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (h : O.IsStrictNonreflRestriction r e) : r.2 < e.2 :=
  LatticeTransfer.IsStrictNonreflRestriction.snd_lt_snd (O := O.toLatticeTransfer) h

/-- Any subgroup transfer `e` strictly above a non-reflexive transfer `r` is itself non-reflexive
(`e.1 < e.2`). -/
theorem IsStrictNonreflRestriction.fst_lt_snd_right {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (h : O.IsStrictNonreflRestriction r e) : e.1 < e.2 :=
  LatticeTransfer.IsStrictNonreflRestriction.fst_lt_snd_right (O := O.toLatticeTransfer) h

/-- Covering relation `r ≺ e` in the restriction poset of `O : SubgroupTransfer G`: `r < e` and no
intermediate subgroup pair `q` satisfies `r < q < e`. -/
def IsCoverRestriction (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsStrictNonreflRestriction r e ∧
    ∀ q : Subgroup G × Subgroup G,
      O.IsStrictNonreflRestriction r q → ¬ O.IsStrictNonreflRestriction q e

/-- Definitional unfolding of `SubgroupTransfer.IsCoverRestriction`. -/
theorem isCoverRestriction_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCoverRestriction r e ↔
      O.IsStrictNonreflRestriction r e ∧
        ∀ q : Subgroup G × Subgroup G,
          O.IsStrictNonreflRestriction r q → ¬ O.IsStrictNonreflRestriction q e := by rfl

/-- `IsCoverRestriction` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsCoverRestriction`. -/
@[simp, grind =] theorem toLatticeTransfer_isCoverRestriction (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsCoverRestriction r e ↔ O.IsCoverRestriction r e := by rfl

/-- Compatibility success `r ≤^S e` in `O : SubgroupTransfer G`. -/
def IsCompatSuccess (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `SubgroupTransfer.IsCompatSuccess`. -/
theorem isCompatSuccess_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCompatSuccess r e ↔ O.IsRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- `IsCompatSuccess` on `O.toLatticeTransfer` simplifies to `SubgroupTransfer.IsCompatSuccess`. -/
@[simp, grind =] theorem toLatticeTransfer_isCompatSuccess (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsCompatSuccess r e ↔ O.IsCompatSuccess r e := by rfl

/-- Compatibility failure `r ≤^F e` in `O : SubgroupTransfer G`. -/
def IsCompatFailure (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `SubgroupTransfer.IsCompatFailure`. -/
theorem isCompatFailure_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCompatFailure r e ↔ O.IsRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- `IsCompatFailure` on `O.toLatticeTransfer` simplifies to `SubgroupTransfer.IsCompatFailure`. -/
@[simp, grind =] theorem toLatticeTransfer_isCompatFailure (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsCompatFailure r e ↔ O.IsCompatFailure r e := by rfl

/-- Given `O.IsRestriction r e`, `r ≤ e` is a compatibility failure in `O` if and only if it is not
a compatibility success. -/
theorem isCompatFailure_iff_not_isCompatSuccess {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (hr : O.IsRestriction r e) :
    O.IsCompatFailure r e ↔ ¬ O.IsCompatSuccess r e :=
  LatticeTransfer.isCompatFailure_iff_not_isCompatSuccess (O := O.toLatticeTransfer) hr

/-- Given `O.IsRestriction r e`, `r ≤ e` is a compatibility success in `O` if and only if it is not
a compatibility failure. -/
theorem isCompatSuccess_iff_not_isCompatFailure {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (hr : O.IsRestriction r e) :
    O.IsCompatSuccess r e ↔ ¬ O.IsCompatFailure r e :=
  LatticeTransfer.isCompatSuccess_iff_not_isCompatFailure (O := O.toLatticeTransfer) hr

/-- A reflexive subgroup pair `r` with `r.1 = r.2` can never be a compatibility failure of `e` in
`O`. -/
theorem not_isCompatFailure_of_fst_eq_snd {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (hr : r.1 = r.2) : ¬ O.IsCompatFailure r e :=
  LatticeTransfer.not_isCompatFailure_of_fst_eq_snd (O := O.toLatticeTransfer) hr

/-- Every reflexive restriction `r ≤ e` (`r.1 = r.2`) in `O : SubgroupTransfer G` is automatically
a compatibility success. -/
theorem isCompatSuccess_of_fst_eq_snd {O : SubgroupTransfer G} {r e : Subgroup G × Subgroup G}
    (hre : O.IsRestriction r e) (hr : r.1 = r.2) : O.IsCompatSuccess r e :=
  LatticeTransfer.isCompatSuccess_of_fst_eq_snd (O := O.toLatticeTransfer) hre hr

/-- No subgroup pair `e` can be a compatibility failure of itself in `O`. -/
@[simp] theorem not_isCompatFailure_self (O : SubgroupTransfer G)
    (e : Subgroup G × Subgroup G) : ¬ O.IsCompatFailure e e :=
  O.toLatticeTransfer.not_isCompatFailure_self e

/-- Every compatibility failure in `O : SubgroupTransfer G` is automatically a strict non-reflexive
restriction. -/
theorem IsCompatFailure.isStrictNonreflRestriction {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (h : O.IsCompatFailure r e) :
    O.IsStrictNonreflRestriction r e :=
  LatticeTransfer.IsCompatFailure.isStrictNonreflRestriction (O := O.toLatticeTransfer) h

/-- Strict compatibility success `r <^S e` in `O : SubgroupTransfer G`. -/
def IsStrictCompatSuccess (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsStrictNonreflRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `SubgroupTransfer.IsStrictCompatSuccess`. -/
theorem isStrictCompatSuccess_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatSuccess r e ↔
      O.IsStrictNonreflRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- `IsStrictCompatSuccess` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsStrictCompatSuccess`. -/
@[simp, grind =] theorem toLatticeTransfer_isStrictCompatSuccess (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsStrictCompatSuccess r e ↔ O.IsStrictCompatSuccess r e := by rfl

/-- `O.IsStrictCompatSuccess r e` holds iff `r < e` and `O.IsCompatSuccess r e`. -/
theorem isStrictCompatSuccess_iff (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatSuccess r e ↔ O.IsStrictNonreflRestriction r e ∧ O.IsCompatSuccess r e :=
  O.toLatticeTransfer.isStrictCompatSuccess_iff r e

/-- Strict compatibility failure `r <^F e` in `O : SubgroupTransfer G`. -/
def IsStrictCompatFailure (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsStrictNonreflRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `SubgroupTransfer.IsStrictCompatFailure`. -/
theorem isStrictCompatFailure_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatFailure r e ↔
      O.IsStrictNonreflRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- `IsStrictCompatFailure` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsStrictCompatFailure`. -/
@[simp, grind =] theorem toLatticeTransfer_isStrictCompatFailure (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsStrictCompatFailure r e ↔ O.IsStrictCompatFailure r e := by rfl

/-- `O.IsStrictCompatFailure r e` holds iff `r < e` and `O.IsCompatFailure r e`. -/
theorem isStrictCompatFailure_iff (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatFailure r e ↔ O.IsStrictNonreflRestriction r e ∧ O.IsCompatFailure r e :=
  O.toLatticeTransfer.isStrictCompatFailure_iff r e

/-- `IsStrictCompatFailure` is equivalent to `IsCompatFailure` in `SubgroupTransfer G`. -/
theorem isStrictCompatFailure_iff_isCompatFailure (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatFailure r e ↔ O.IsCompatFailure r e :=
  O.toLatticeTransfer.isStrictCompatFailure_iff_isCompatFailure r e

/-- Covering compatibility success `r ≺^S e` in `O : SubgroupTransfer G`. -/
def IsCoveredCompatSuccess (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsCoverRestriction r e ∧ (O r.1 e.1 → O r.2 e.2)

/-- Definitional unfolding of `SubgroupTransfer.IsCoveredCompatSuccess`. -/
theorem isCoveredCompatSuccess_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatSuccess r e ↔ O.IsCoverRestriction r e ∧ (O r.1 e.1 → O r.2 e.2) := by rfl

/-- `IsCoveredCompatSuccess` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsCoveredCompatSuccess`. -/
@[simp, grind =] theorem toLatticeTransfer_isCoveredCompatSuccess (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsCoveredCompatSuccess r e ↔ O.IsCoveredCompatSuccess r e := by rfl

/-- `O.IsCoveredCompatSuccess r e` holds iff `r ≺ e` and `O.IsCompatSuccess r e`. -/
theorem isCoveredCompatSuccess_iff (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatSuccess r e ↔ O.IsCoverRestriction r e ∧ O.IsCompatSuccess r e :=
  O.toLatticeTransfer.isCoveredCompatSuccess_iff r e

/-- Covering compatibility failure `r ≺^F e` in `O : SubgroupTransfer G`. -/
def IsCoveredCompatFailure (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) : Prop :=
  O.IsCoverRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2

/-- Definitional unfolding of `SubgroupTransfer.IsCoveredCompatFailure`. -/
theorem isCoveredCompatFailure_def (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatFailure r e ↔
      O.IsCoverRestriction r e ∧ O r.1 e.1 ∧ ¬ O r.2 e.2 := by rfl

/-- `IsCoveredCompatFailure` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.IsCoveredCompatFailure`. -/
@[simp, grind =] theorem toLatticeTransfer_isCoveredCompatFailure (O : SubgroupTransfer G)
    (r e : Subgroup G × Subgroup G) :
    O.toLatticeTransfer.IsCoveredCompatFailure r e ↔ O.IsCoveredCompatFailure r e := by rfl

/-- `O.IsCoveredCompatFailure r e` holds iff `r ≺ e` and `O.IsCompatFailure r e`. -/
theorem isCoveredCompatFailure_iff (O : SubgroupTransfer G) (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatFailure r e ↔ O.IsCoverRestriction r e ∧ O.IsCompatFailure r e :=
  O.toLatticeTransfer.isCoveredCompatFailure_iff r e

/-- Single-edge compatibility `O.IsEdgeCompatible K H` is equivalent to membership `O K H` together
with compatibility success along every strict non-reflexive restriction `r < (K, H)`. -/
theorem isEdgeCompatible_iff_forall_isStrictNonreflRestriction (O : SubgroupTransfer G)
    (K H : Subgroup G) :
    O.IsEdgeCompatible K H ↔
      O K H ∧ ∀ ⦃r : Subgroup G × Subgroup G⦄,
        O.IsStrictNonreflRestriction r (K, H) → O.IsCompatSuccess r (K, H) := by
  rw [O.isEdgeCompatible_iff_toLatticeTransfer]
  exact O.toLatticeTransfer.isEdgeCompatible_iff_forall_isStrictNonreflRestriction K H

/-! #### Conjugation Invariance on `SubgroupTransfer` -/

private lemma conjMap_lt_conjMap_iff {g : G} {K H : Subgroup G} :
    PaperLib.Subgroup.conjMap g K < PaperLib.Subgroup.conjMap g H ↔ K < H := by
  simp only [lt_iff_le_not_ge, PaperLib.Subgroup.conjMap_le_conjMap_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves `SubgroupTransfer.IsRestriction`. -/
@[simp, grind =] theorem isRestriction_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsRestriction (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsRestriction r e := by
  simp only [isRestriction_def, O.conj_iff, PaperLib.Subgroup.conjMap_le_conjMap_iff,
    ← PaperLib.Subgroup.conjMap_inf, PaperLib.Subgroup.conjMap_inj]

/-- Conjugating both subgroup pairs by `g : G` preserves
`SubgroupTransfer.IsStrictNonreflRestriction`. -/
@[simp, grind =] theorem isStrictNonreflRestriction_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsStrictNonreflRestriction
      (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsStrictNonreflRestriction r e := by
  simp only [isStrictNonreflRestriction_def, isRestriction_conjMap, ne_eq, Prod.mk.injEq,
    PaperLib.Subgroup.conjMap_inj, ← Prod.ext_iff, conjMap_lt_conjMap_iff]

private lemma IsCoverRestriction.conjMap_aux {O : SubgroupTransfer G}
    {r e : Subgroup G × Subgroup G} (g : G) (h : O.IsCoverRestriction r e) :
    O.IsCoverRestriction (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) := by
  refine ⟨(O.isStrictNonreflRestriction_conjMap g r e).mpr h.1, fun q hrq hqe ↦ ?_⟩
  let q₀ : Subgroup G × Subgroup G :=
    (PaperLib.Subgroup.conjMap g⁻¹ q.1, PaperLib.Subgroup.conjMap g⁻¹ q.2)
  have hq : (PaperLib.Subgroup.conjMap g q₀.1, PaperLib.Subgroup.conjMap g q₀.2) = q :=
    Prod.ext (PaperLib.Subgroup.conjMap_cancel_left g q.1)
      (PaperLib.Subgroup.conjMap_cancel_left g q.2)
  rw [← hq, isStrictNonreflRestriction_conjMap] at hrq hqe
  exact h.2 q₀ hrq hqe

/-- Conjugating both subgroup pairs by `g : G` preserves `SubgroupTransfer.IsCoverRestriction`. -/
@[simp, grind =] theorem isCoverRestriction_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsCoverRestriction (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsCoverRestriction r e :=
  ⟨fun h ↦ by simpa using h.conjMap_aux g⁻¹, fun h ↦ h.conjMap_aux g⟩

/-- Conjugating both subgroup pairs by `g : G` preserves `SubgroupTransfer.IsCompatSuccess`. -/
@[simp, grind =] theorem isCompatSuccess_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsCompatSuccess (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsCompatSuccess r e := by
  simp only [isCompatSuccess_def, isRestriction_conjMap, O.conj_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves `SubgroupTransfer.IsCompatFailure`. -/
@[simp, grind =] theorem isCompatFailure_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsCompatFailure (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsCompatFailure r e := by
  simp only [isCompatFailure_def, isRestriction_conjMap, O.conj_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves
`SubgroupTransfer.IsStrictCompatSuccess`. -/
@[simp, grind =] theorem isStrictCompatSuccess_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatSuccess (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsStrictCompatSuccess r e := by
  simp only [isStrictCompatSuccess_def, isStrictNonreflRestriction_conjMap, O.conj_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves
`SubgroupTransfer.IsStrictCompatFailure`. -/
@[simp, grind =] theorem isStrictCompatFailure_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsStrictCompatFailure (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsStrictCompatFailure r e := by
  simp only [isStrictCompatFailure_def, isStrictNonreflRestriction_conjMap, O.conj_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves
`SubgroupTransfer.IsCoveredCompatSuccess`. -/
@[simp, grind =] theorem isCoveredCompatSuccess_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatSuccess (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsCoveredCompatSuccess r e := by
  simp only [isCoveredCompatSuccess_def, isCoverRestriction_conjMap, O.conj_iff]

/-- Conjugating both subgroup pairs by `g : G` preserves
`SubgroupTransfer.IsCoveredCompatFailure`. -/
@[simp, grind =] theorem isCoveredCompatFailure_conjMap (O : SubgroupTransfer G) (g : G)
    (r e : Subgroup G × Subgroup G) :
    O.IsCoveredCompatFailure (PaperLib.Subgroup.conjMap g r.1, PaperLib.Subgroup.conjMap g r.2)
      (PaperLib.Subgroup.conjMap g e.1, PaperLib.Subgroup.conjMap g e.2) ↔
      O.IsCoveredCompatFailure r e := by
  simp only [isCoveredCompatFailure_def, isCoverRestriction_conjMap, O.conj_iff]

/-! #### Non-Reflexive Transfer Poset Carrier `SubgroupTransfer.NonreflTransfer` -/

/-- Carrier type of non-reflexive subgroup transfers `e = (fst, snd)` (`O fst snd` and
`fst < snd`) in `O : SubgroupTransfer G`. -/
@[ext] structure NonreflTransfer (O : SubgroupTransfer G) where
  /-- Source subgroup of the non-reflexive transfer. -/
  fst : Subgroup G
  /-- Target subgroup of the non-reflexive transfer. -/
  snd : Subgroup G
  /-- Membership of `(fst, snd)` in the transfer system `O`. -/
  rel : O fst snd
  /-- Strict subgroup inclusion `fst < snd` expressing non-reflexivity. -/
  lt : fst < snd

/-- Restriction partial order on `O.NonreflTransfer`: `r ≤ e` holds when `r.snd ≤ e.snd` and
`r.fst = e.fst ⊓ r.snd`. -/
instance instPartialOrderNonreflTransfer (O : SubgroupTransfer G) :
    PartialOrder O.NonreflTransfer where
  le r e := r.snd ≤ e.snd ∧ r.fst = e.fst ⊓ r.snd
  le_refl r := ⟨le_rfl, (inf_eq_left.mpr r.lt.le).symm⟩
  le_trans _ _ _ hqr hre :=
    ⟨hqr.1.trans hre.1, by rw [hqr.2, hre.2, inf_assoc, inf_eq_right.mpr hqr.1]⟩
  le_antisymm r e hre her := by
    have h2 : r.snd = e.snd := le_antisymm hre.1 her.1
    refine NonreflTransfer.ext ?_ h2
    rw [hre.2, h2, inf_eq_left.mpr e.lt.le]

/-- Canonical order isomorphism between `O.NonreflTransfer` and
`O.toLatticeTransfer.NonreflTransfer`. -/
def nonreflTransferOrderIso (O : SubgroupTransfer G) :
    O.NonreflTransfer ≃o O.toLatticeTransfer.NonreflTransfer where
  toFun e := ⟨e.fst, e.snd, e.rel, e.lt⟩
  invFun e := ⟨e.fst, e.snd, e.rel, e.lt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Source subgroup of `O.nonreflTransferOrderIso e`. -/
@[simp, grind =] theorem nonreflTransferOrderIso_fst (O : SubgroupTransfer G)
    (e : O.NonreflTransfer) : (O.nonreflTransferOrderIso e).fst = e.fst := by rfl

/-- Target subgroup of `O.nonreflTransferOrderIso e`. -/
@[simp, grind =] theorem nonreflTransferOrderIso_snd (O : SubgroupTransfer G)
    (e : O.NonreflTransfer) : (O.nonreflTransferOrderIso e).snd = e.snd := by rfl

/-- Source subgroup of `(O.nonreflTransferOrderIso).symm e`. -/
@[simp, grind =] theorem nonreflTransferOrderIso_symm_fst (O : SubgroupTransfer G)
    (e : O.toLatticeTransfer.NonreflTransfer) :
    (O.nonreflTransferOrderIso.symm e).fst = e.fst := by rfl

/-- Target subgroup of `(O.nonreflTransferOrderIso).symm e`. -/
@[simp, grind =] theorem nonreflTransferOrderIso_symm_snd (O : SubgroupTransfer G)
    (e : O.toLatticeTransfer.NonreflTransfer) :
    (O.nonreflTransferOrderIso.symm e).snd = e.snd := by rfl

/-- Over a finite group `G`, the poset `O.NonreflTransfer` of non-reflexive transfers in `O` is
finite. -/
instance instFiniteNonreflTransfer [Finite G] (O : SubgroupTransfer G) :
    Finite O.NonreflTransfer :=
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  Finite.of_equiv _ (O.nonreflTransferOrderIso.toEquiv.symm)

/-- On `O.NonreflTransfer`, `r ≤ e` holds if and only if
`O.IsRestriction (r.fst, r.snd) (e.fst, e.snd)`. -/
theorem le_iff_isRestriction {O : SubgroupTransfer G} {r e : O.NonreflTransfer} :
    r ≤ e ↔ O.IsRestriction (r.fst, r.snd) (e.fst, e.snd) :=
  LatticeTransfer.le_iff_isRestriction (O := O.toLatticeTransfer)
    (r := O.nonreflTransferOrderIso r) (e := O.nonreflTransferOrderIso e)

/-- On `O.NonreflTransfer`, `r < e` holds if and only if
`O.IsStrictNonreflRestriction (r.fst, r.snd) (e.fst, e.snd)`. -/
theorem lt_iff_isStrictNonreflRestriction {O : SubgroupTransfer G} {r e : O.NonreflTransfer} :
    r < e ↔ O.IsStrictNonreflRestriction (r.fst, r.snd) (e.fst, e.snd) :=
  LatticeTransfer.lt_iff_isStrictNonreflRestriction (O := O.toLatticeTransfer)
    (r := O.nonreflTransferOrderIso r) (e := O.nonreflTransferOrderIso e)

/-- On `O.NonreflTransfer`, `r ⋖ e` holds if and only if
`O.IsCoverRestriction (r.fst, r.snd) (e.fst, e.snd)`. -/
theorem covBy_iff_isCoverRestriction {O : SubgroupTransfer G} {r e : O.NonreflTransfer} :
    (r ⋖ e) ↔ O.IsCoverRestriction (r.fst, r.snd) (e.fst, e.snd) :=
  ⟨fun ⟨hlt, hcov⟩ ↦ ⟨lt_iff_isStrictNonreflRestriction.mp hlt, fun q hrq hqe ↦
      hcov (c := ⟨q.1, q.2, hqe.1.1, hqe.2.2⟩)
        (lt_iff_isStrictNonreflRestriction.mpr hrq)
        (lt_iff_isStrictNonreflRestriction.mpr hqe)⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨lt_iff_isStrictNonreflRestriction.mpr hlt, fun {q} hrq hqe ↦
      hcov (q.fst, q.snd) (lt_iff_isStrictNonreflRestriction.mp hrq)
        (lt_iff_isStrictNonreflRestriction.mp hqe)⟩⟩

/-- Over a finite group `G`, `O.IsStrictNonreflRestriction` is well-founded. -/
theorem wellFounded_isStrictNonreflRestriction [Finite G] (O : SubgroupTransfer G) :
    WellFounded O.IsStrictNonreflRestriction :=
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  O.toLatticeTransfer.wellFounded_isStrictNonreflRestriction

/-! ### 3. The Single-Restriction Conjecture for Finite Disklike `G`-Transfer Systems -/

/-- Predicate that the maximal compatible transfer system `O.maxCompatible` of `O` is cut out
inside `O` by single-step strict compatibility successes (`∀ r < e, r <^S e`). -/
def SingleRestrictionMaxCompat (O : SubgroupTransfer G) : Prop :=
  ∀ ⦃K H : Subgroup G⦄,
    O.maxCompatible K H ↔
      (O K H ∧ ∀ ⦃r : Subgroup G × Subgroup G⦄,
        O.IsStrictNonreflRestriction r (K, H) → O.IsCompatSuccess r (K, H))

/-- Definitional unfolding of `SubgroupTransfer.SingleRestrictionMaxCompat`. -/
theorem singleRestrictionMaxCompat_def (O : SubgroupTransfer G) :
    O.SingleRestrictionMaxCompat ↔
      ∀ ⦃K H : Subgroup G⦄,
        O.maxCompatible K H ↔
          (O K H ∧ ∀ ⦃r : Subgroup G × Subgroup G⦄,
            O.IsStrictNonreflRestriction r (K, H) → O.IsCompatSuccess r (K, H)) := by rfl

/-- `SubgroupTransfer.SingleRestrictionMaxCompat` agrees with
`LatticeTransfer.SingleRestrictionMaxCompat` on `O.toLatticeTransfer`. -/
theorem singleRestrictionMaxCompat_iff_toLatticeTransfer (O : SubgroupTransfer G) :
    O.SingleRestrictionMaxCompat ↔ O.toLatticeTransfer.SingleRestrictionMaxCompat := by
  simp only [singleRestrictionMaxCompat_def, LatticeTransfer.singleRestrictionMaxCompat_def,
    ← O.toLatticeTransfer_maxCompatible, toLatticeTransfer_apply,
    toLatticeTransfer_isStrictNonreflRestriction, toLatticeTransfer_isCompatSuccess]

/-- `SingleRestrictionMaxCompat` on `O.toLatticeTransfer` simplifies to
`SubgroupTransfer.SingleRestrictionMaxCompat`. -/
@[simp, grind =] theorem toLatticeTransfer_singleRestrictionMaxCompat (O : SubgroupTransfer G) :
    O.toLatticeTransfer.SingleRestrictionMaxCompat ↔ O.SingleRestrictionMaxCompat :=
  (O.singleRestrictionMaxCompat_iff_toLatticeTransfer).symm

/-- Complement formulation of `SubgroupTransfer.SingleRestrictionMaxCompat`: `K → H` lies in
`O \ O.maxCompatible` if and only if `O K H` holds and some strict non-reflexive restriction
`r < (K, H)` is a compatibility failure. -/
theorem singleRestrictionMaxCompat_iff_compl (O : SubgroupTransfer G) :
    O.SingleRestrictionMaxCompat ↔
      ∀ ⦃K H : Subgroup G⦄,
        (O K H ∧ ¬ O.maxCompatible K H) ↔
          (O K H ∧ ∃ r : Subgroup G × Subgroup G,
            O.IsStrictNonreflRestriction r (K, H) ∧ O.IsCompatFailure r (K, H)) := by
  rw [singleRestrictionMaxCompat_iff_toLatticeTransfer,
    LatticeTransfer.singleRestrictionMaxCompat_iff_compl]
  simp only [← O.toLatticeTransfer_maxCompatible, toLatticeTransfer_apply,
    toLatticeTransfer_isStrictNonreflRestriction, toLatticeTransfer_isCompatFailure]

/-- `O.SingleRestrictionMaxCompat` holds if and only if `O.maxCompatible` coincides pointwise with
`O.IsEdgeCompatible`. -/
theorem singleRestrictionMaxCompat_iff_isEdgeCompatible (O : SubgroupTransfer G) :
    O.SingleRestrictionMaxCompat ↔
      ∀ ⦃K H : Subgroup G⦄, O.maxCompatible K H ↔ O.IsEdgeCompatible K H := by
  simp_rw [singleRestrictionMaxCompat_def, isEdgeCompatible_iff_forall_isStrictNonreflRestriction]

/-- Every saturated `G`-transfer system `O` is self-compatible and satisfies
`O.maxCompatible = O`. -/
theorem IsSaturated.maxCompatible_eq_self {O : SubgroupTransfer G} (hsat : O.IsSaturated) :
    O.maxCompatible = O := by
  have hcomp : IsCompatible O O :=
    isCompatible_iff_toLatticeTransfer.mpr <|
      LatticeTransfer.isCompatible_iff_le_maxCompatible.mpr
        ((O.isSaturated_iff_toLatticeTransfer).mp hsat).maxCompatible_eq_self.ge
  exact le_antisymm O.maxCompatible_le_self (isCompatible_iff_le_maxCompatible.mp hcomp)

/-- Every saturated `G`-transfer system `O` satisfies `O.maxCompatible = O` and hence
`O.SingleRestrictionMaxCompat`. -/
theorem IsSaturated.singleRestrictionMaxCompat {O : SubgroupTransfer G} (hsat : O.IsSaturated) :
    O.SingleRestrictionMaxCompat :=
  (O.singleRestrictionMaxCompat_iff_toLatticeTransfer).mpr <|
    ((O.isSaturated_iff_toLatticeTransfer).mp hsat).singleRestrictionMaxCompat

/-- The trivial `G`-transfer system `⊥` satisfies `SingleRestrictionMaxCompat`. -/
@[simp] theorem singleRestrictionMaxCompat_bot :
    (⊥ : SubgroupTransfer G).SingleRestrictionMaxCompat :=
  isSaturated_bot.singleRestrictionMaxCompat

/-- The complete `G`-transfer system `⊤` satisfies `SingleRestrictionMaxCompat`. -/
@[simp] theorem singleRestrictionMaxCompat_top :
    (⊤ : SubgroupTransfer G).SingleRestrictionMaxCompat :=
  isSaturated_top.singleRestrictionMaxCompat

/-- The tulip `G`-transfer system `SubgroupTransfer.tulip G` satisfies
`SingleRestrictionMaxCompat`. -/
theorem singleRestrictionMaxCompat_tulip : (tulip G).SingleRestrictionMaxCompat :=
  isSaturated_tulip.singleRestrictionMaxCompat

end RestrictionPoset

section Conjecture
universe u

/-- Open conjecture of DeMark, Hill, Kamel, Niu, Stoeckl, Van Niel, and Yan
("Maximal compatibility of disklike $G$-transfer systems", 2026, Conjecture 3.22): every disklike
`G`-transfer system `O` over a finite group `G` satisfies `O.SingleRestrictionMaxCompat`, i.e.,
`M(O) = { e ∈ O | ∀ r < e, r <^S e }`. -/
def DisklikeSingleRestrictionConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (O : SubgroupTransfer G),
    O.IsDisklike → O.SingleRestrictionMaxCompat

/-- Definitional unfolding of `SubgroupTransfer.DisklikeSingleRestrictionConjecture`. -/
theorem disklikeSingleRestrictionConjecture_def :
    DisklikeSingleRestrictionConjecture.{u} =
      ∀ (G : Type u) [Group G] [Finite G] (O : SubgroupTransfer G),
        O.IsDisklike → O.SingleRestrictionMaxCompat := by rfl

/-- Pointwise characterization of `SubgroupTransfer.DisklikeSingleRestrictionConjecture` unfolded to
`maxCompatible`, `IsStrictNonreflRestriction`, and `IsCompatSuccess`. -/
theorem disklikeSingleRestrictionConjecture_iff :
    DisklikeSingleRestrictionConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] (O : SubgroupTransfer G),
        O.IsDisklike →
          ∀ ⦃K H : Subgroup G⦄,
            O.maxCompatible K H ↔
              (O K H ∧ ∀ ⦃r : Subgroup G × Subgroup G⦄,
                O.IsStrictNonreflRestriction r (K, H) → O.IsCompatSuccess r (K, H)) := by rfl

/-- Complement formulation of `SubgroupTransfer.DisklikeSingleRestrictionConjecture`: for every
finite group `G` and disklike `O : SubgroupTransfer G`, `O \ O.maxCompatible` consists of those
transfers `K → H` in `O` admitting a strict non-reflexive compatibility failure `r <^F (K, H)`. -/
theorem disklikeSingleRestrictionConjecture_iff_compl :
    DisklikeSingleRestrictionConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] (O : SubgroupTransfer G),
        O.IsDisklike →
          ∀ ⦃K H : Subgroup G⦄,
            (O K H ∧ ¬ O.maxCompatible K H) ↔
              (O K H ∧ ∃ r : Subgroup G × Subgroup G,
                O.IsStrictNonreflRestriction r (K, H) ∧ O.IsCompatFailure r (K, H)) := by
  simp_rw [disklikeSingleRestrictionConjecture_def, singleRestrictionMaxCompat_iff_compl]

/-- Conditional elimination helper applying `DisklikeSingleRestrictionConjecture` to a finite
disklike `G`-transfer system. -/
theorem DisklikeSingleRestrictionConjecture.singleRestrictionMaxCompat
    {G : Type u} [Group G] [Finite G] {O : SubgroupTransfer G}
    (hconj : DisklikeSingleRestrictionConjecture.{u}) (hd : O.IsDisklike) :
    O.SingleRestrictionMaxCompat :=
  hconj G O hd

end Conjecture

end SubgroupTransfer
end PaperLib.AlgebraicTopology
