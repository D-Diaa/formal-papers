module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finmap
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Control.Monad.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Option.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Logic.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Data.Option.Basic

/-!
# Option-Valued Partial Commutative Monoids, Frame-Preserving Updates, and Kleisli Laws

Develops `Option`-valued partial commutative monoids (`PartialCommMonoidOpt`) in the
Calcagno–O'Hearn–Yang resource-algebra style together with cancellative PCMs, the resource
extension preorder, separation-logic connectives (`optEmp`, `optSepConj`, `optSepWand`),
frame-preserving updates and the update modality (`bupd`) with full frame-rule soundness,
concrete finite disjoint-map heap and fractional-permission `(0, 1]` PCMs, the universal
free-pointed-object property of `Option`, and pure/`OptionT` Kleisli and exception-transformer
laws. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Data.Option.SeparationFrameKleisli.PartialCommMonoidOpt`,
  `PaperLib.Data.Option.SeparationFrameKleisli.CancellativePCMOpt`: `Option`-valued partial
  commutative monoids and their cancellative specialization.
- `PaperLib.Data.Option.SeparationFrameKleisli.pcmExtends`: resource extension preorder.
- `PaperLib.Data.Option.SeparationFrameKleisli.optEmp`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optSepConj`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optSepWand`: separation-logic assertions.
- `PaperLib.Data.Option.SeparationFrameKleisli.FramePreservingUpdate`,
  `PaperLib.Data.Option.SeparationFrameKleisli.bupd`: frame-preserving updates and the basic
  update modality.
- `PaperLib.Data.Option.SeparationFrameKleisli.finmapPCMOpt`,
  `PaperLib.Data.Option.SeparationFrameKleisli.FracPermOpt`,
  `PaperLib.Data.Option.SeparationFrameKleisli.fracPermPCMOpt`: finite disjoint-map heap and
  fractional-permission `(0, 1]` PCMs.
- `PaperLib.Data.Option.SeparationFrameKleisli.optionKleisliComp`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optionCatch`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optionTKleisliComp`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optionTLift`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optionTCatch`: pure and `OptionT` Kleisli
  composition, lifting, and exception handling.

## Main results

- `PaperLib.Data.Option.SeparationFrameKleisli.optSepWand_curry_iff`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optSepConj_wand_mp`: commutative monoid and
  residuation laws for separation-logic connectives.
- `PaperLib.Data.Option.SeparationFrameKleisli.framePreservingUpdate_sepConj`,
  `PaperLib.Data.Option.SeparationFrameKleisli.bupd_frame_rule`: soundness of the
  separation-logic frame rule for frame-preserving updates and `bupd`.
- `PaperLib.Data.Option.SeparationFrameKleisli.pcm_disjointHeap_framePreservingUpdate`: mutation,
  deallocation, and fresh-key allocation frame-preserving update laws on finite disjoint heaps.
- `PaperLib.Data.Option.SeparationFrameKleisli.fracPerm_split`,
  `PaperLib.Data.Option.SeparationFrameKleisli.fracPerm_fullPerm_exclusive`: fractional-permission
  splitting and full-permission exclusivity.
- `PaperLib.Data.Option.SeparationFrameKleisli.option_freePointed_existsUnique`,
  `PaperLib.Data.Option.SeparationFrameKleisli.optionKleisli_exceptionTransformer_laws`: universal
  property of `Option` as a free pointed object and pure/`OptionT` Kleisli and
  exception-transformer laws.

## References

- R. Bornat, C. Calcagno, P. W. O'Hearn, and M. Parkinson, *Permission accounting in separation
  logic*, Proceedings of POPL 2005, DOI `10.1145/1040305.1040327`.
- J. Boyland, *Checking Interference with Fractional Permissions*, Static Analysis (SAS 2003),
  LNCS, DOI `10.1007/3-540-44898-5_4`.
- S. S. Ishtiaq and P. W. O'Hearn, *BI as an assertion language for mutable data structures*,
  Proceedings of POPL 2001, DOI `10.1145/360204.375719`.
- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal, and D. Dreyer, *Iris from the
  ground up: A modular foundation for higher-order concurrent separation logic*, Journal of
  Functional Programming, 2018, DOI `10.1017/s0956796818000151`.
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal, and D. Dreyer, *Iris:
  Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*, Proceedings of
  POPL 2015, DOI `10.1145/2676726.2676980`.
- E. Moggi, *Notions of computation and monads*, Information and Computation, 1991,
  DOI `10.1016/0890-5401(91)90052-4`.
-/

public section

namespace PaperLib.Data.Option.SeparationFrameKleisli

universe u v w z

/-! ### `Option`-Valued Partial Commutative Monoids and Extension Preorder -/

/-- An `Option`-valued partial commutative monoid `(α, unit, op)` in the sense of Calcagno,
O'Hearn, and Yang, where composition `op a b` returns `some c` on compatible resources and `none`
on incompatible resources. -/
class PartialCommMonoidOpt (α : Type u) where
  /-- Neutral resource element. -/
  unit : α
  /-- Partial commutative monoid operation returning `none` when resources are incompatible. -/
  op : α → α → Option α
  /-- Right identity law for `unit`. -/
  op_unit : ∀ a : α, op a unit = some a
  /-- Commutativity of partial composition. -/
  op_comm : ∀ a b : α, op a b = op b a
  /-- Kleene associativity of partial composition via `Option.bind`. -/
  op_assoc : ∀ a b c : α,
    (op a b).bind (fun ab ↦ op ab c) = (op b c).bind (fun bc ↦ op a bc)

attribute [simp] PartialCommMonoidOpt.op_unit

/-- A partial commutative monoid is cancellative when right-compatible compositions with the same
result force equal left operands. -/
class CancellativePCMOpt (α : Type u) [PartialCommMonoidOpt α] : Prop where
  /-- Right cancellation for compatible partial composition. -/
  op_cancel_right : ∀ {a b c d : α},
    PartialCommMonoidOpt.op a c = some d →
    PartialCommMonoidOpt.op b c = some d →
    a = b

section BasicPCM

variable {α : Type u} [PartialCommMonoidOpt α]

/-- Left identity law for `PartialCommMonoidOpt.unit`. -/
@[simp]
theorem unit_op (a : α) : PartialCommMonoidOpt.op PartialCommMonoidOpt.unit a = some a := by
  rw [PartialCommMonoidOpt.op_comm, PartialCommMonoidOpt.op_unit]

/-- Characterization of defined ternary compositions under `PartialCommMonoidOpt.op`. -/
theorem op_assoc_some_iff (a b c d : α) :
    (∃ ab, PartialCommMonoidOpt.op a b = some ab ∧ PartialCommMonoidOpt.op ab c = some d) ↔
      ∃ bc, PartialCommMonoidOpt.op b c = some bc ∧ PartialCommMonoidOpt.op a bc = some d := by
  rw [← Option.bind_eq_some_iff, PartialCommMonoidOpt.op_assoc, Option.bind_eq_some_iff]

/-- Left cancellation in a cancellative `Option`-valued partial commutative monoid. -/
theorem op_cancel_left [CancellativePCMOpt α] {a b c d : α}
    (h₁ : PartialCommMonoidOpt.op c a = some d)
    (h₂ : PartialCommMonoidOpt.op c b = some d) : a = b := by
  rw [PartialCommMonoidOpt.op_comm c a] at h₁
  rw [PartialCommMonoidOpt.op_comm c b] at h₂
  exact CancellativePCMOpt.op_cancel_right h₁ h₂

/-- Resource extension preorder: `pcmExtends a b` holds when `b` arises by combining `a` with some
compatible frame resource `c`. -/
def pcmExtends (a b : α) : Prop :=
  ∃ c, PartialCommMonoidOpt.op a c = some b

/-- Definitional equation for `pcmExtends`. -/
theorem pcmExtends_def :
    (pcmExtends : α → α → Prop) = fun a b ↦ ∃ c, PartialCommMonoidOpt.op a c = some b := by
  unfold pcmExtends
  rfl

/-- Characterization of `pcmExtends`. -/
@[grind =]
theorem pcmExtends_iff (a b : α) :
    pcmExtends a b ↔ ∃ c, PartialCommMonoidOpt.op a c = some b :=
  Iff.rfl

/-- Reflexivity of the resource extension preorder `pcmExtends`. -/
theorem pcmExtends_refl (a : α) : pcmExtends a a :=
  ⟨PartialCommMonoidOpt.unit, PartialCommMonoidOpt.op_unit a⟩

/-- Transitivity of the resource extension preorder `pcmExtends`. -/
theorem pcmExtends_trans {a b c : α} (hab : pcmExtends a b) (hbc : pcmExtends b c) :
    pcmExtends a c := by
  rcases hab with ⟨x, hax⟩
  rcases hbc with ⟨y, hby⟩
  have hL : ∃ ab, PartialCommMonoidOpt.op a x = some ab ∧
      PartialCommMonoidOpt.op ab y = some c := ⟨b, hax, hby⟩
  rcases (op_assoc_some_iff a x y c).mp hL with ⟨xy, _, haxy⟩
  exact ⟨xy, haxy⟩

/-- `PartialCommMonoidOpt.unit` is bottom with respect to `pcmExtends`. -/
theorem unit_pcmExtends (a : α) : pcmExtends PartialCommMonoidOpt.unit a :=
  ⟨a, unit_op a⟩

/-- Left operand extends any defined composition. -/
theorem pcmExtends_op_left {a b c : α} (h : PartialCommMonoidOpt.op a b = some c) :
    pcmExtends a c :=
  ⟨b, h⟩

/-- Right operand extends any defined composition. -/
theorem pcmExtends_op_right {a b c : α} (h : PartialCommMonoidOpt.op a b = some c) :
    pcmExtends b c := by
  rw [PartialCommMonoidOpt.op_comm] at h
  exact ⟨a, h⟩

/-- Compatibility monotonicity on the left: if `a` extends to `a'` and `a'` composes with `b`, then
`a` also composes with `b`. -/
theorem op_isSome_of_pcmExtends {a a' b : α} (ha : pcmExtends a a')
    (hs : (PartialCommMonoidOpt.op a' b).isSome) :
    (PartialCommMonoidOpt.op a b).isSome := by
  rcases ha with ⟨c, hac⟩
  rcases Option.isSome_iff_exists.mp hs with ⟨d, ha'b⟩
  have hca : PartialCommMonoidOpt.op c a = some a' := by
    rw [PartialCommMonoidOpt.op_comm]
    exact hac
  have hL : ((PartialCommMonoidOpt.op c a).bind (fun ca ↦ PartialCommMonoidOpt.op ca b)) =
      some d := by
    rw [hca]
    exact ha'b
  rw [PartialCommMonoidOpt.op_assoc] at hL
  rcases Option.bind_eq_some_iff.mp hL with ⟨ab, hab, _⟩
  exact Option.isSome_iff_exists.mpr ⟨ab, hab⟩

/-- Compatibility monotonicity in both arguments: if `a ≼ a'`, `b ≼ b'`, and `op a' b'` is defined,
then `op a b` is defined. -/
theorem op_isSome_of_pcmExtends_both {a a' b b' : α}
    (ha : pcmExtends a a') (hb : pcmExtends b b')
    (hs : (PartialCommMonoidOpt.op a' b').isSome) :
    (PartialCommMonoidOpt.op a b).isSome := by
  have hs1 : (PartialCommMonoidOpt.op a b').isSome := op_isSome_of_pcmExtends ha hs
  have hs1' : (PartialCommMonoidOpt.op b' a).isSome := by
    rw [PartialCommMonoidOpt.op_comm]
    exact hs1
  have hs2 : (PartialCommMonoidOpt.op b a).isSome := op_isSome_of_pcmExtends hb hs1'
  rw [PartialCommMonoidOpt.op_comm] at hs2
  exact hs2

/-- One-sided monotonicity of `op` with respect to `pcmExtends`. -/
theorem pcmExtends_op_mono_left {a a' b ab a'b : α} (ha : pcmExtends a a')
    (hab : PartialCommMonoidOpt.op a b = some ab)
    (ha'b : PartialCommMonoidOpt.op a' b = some a'b) : pcmExtends ab a'b := by
  rcases ha with ⟨c, hac⟩
  have hca : PartialCommMonoidOpt.op c a = some a' := by
    rw [PartialCommMonoidOpt.op_comm]
    exact hac
  have hL : ((PartialCommMonoidOpt.op c a).bind (fun ca ↦ PartialCommMonoidOpt.op ca b)) =
      some a'b := by
    rw [hca]
    exact ha'b
  rw [PartialCommMonoidOpt.op_assoc] at hL
  rcases Option.bind_eq_some_iff.mp hL with ⟨x, hx, hcx⟩
  rw [hab] at hx
  injection hx with hxeq
  subst hxeq
  rw [PartialCommMonoidOpt.op_comm] at hcx
  exact ⟨c, hcx⟩

/-- Monotonicity of `op` with respect to `pcmExtends` in both arguments when both compositions are
defined. -/
theorem pcmExtends_op_mono {a a' b b' ab a'b' : α}
    (ha : pcmExtends a a') (hb : pcmExtends b b')
    (hab : PartialCommMonoidOpt.op a b = some ab)
    (ha'b' : PartialCommMonoidOpt.op a' b' = some a'b') : pcmExtends ab a'b' := by
  have hs' : (PartialCommMonoidOpt.op a' b').isSome := Option.isSome_iff_exists.mpr ⟨a'b', ha'b'⟩
  have hsa : (PartialCommMonoidOpt.op a b').isSome := op_isSome_of_pcmExtends ha hs'
  rcases Option.isSome_iff_exists.mp hsa with ⟨ab', hab'⟩
  have h1 : pcmExtends ab' a'b' := pcmExtends_op_mono_left ha hab' ha'b'
  have hba : PartialCommMonoidOpt.op b a = some ab := by
    rw [PartialCommMonoidOpt.op_comm]
    exact hab
  have hb'a : PartialCommMonoidOpt.op b' a = some ab' := by
    rw [PartialCommMonoidOpt.op_comm]
    exact hab'
  have h2 : pcmExtends ab ab' := pcmExtends_op_mono_left hb hba hb'a
  exact pcmExtends_trans h2 h1

/-- Existence and monotonicity of `op` under `pcmExtends`: if `a ≼ a'`, `b ≼ b'`, and `op a' b' =
some a'b'`, then `op a b = some ab` with `ab ≼ a'b'`. -/
theorem exists_op_pcmExtends_of_pcmExtends {a a' b b' a'b' : α}
    (ha : pcmExtends a a') (hb : pcmExtends b b')
    (ha'b' : PartialCommMonoidOpt.op a' b' = some a'b') :
    ∃ ab, PartialCommMonoidOpt.op a b = some ab ∧ pcmExtends ab a'b' := by
  have hs : (PartialCommMonoidOpt.op a b).isSome :=
    op_isSome_of_pcmExtends_both ha hb (Option.isSome_iff_exists.mpr ⟨a'b', ha'b'⟩)
  rcases Option.isSome_iff_exists.mp hs with ⟨ab, hab⟩
  exact ⟨ab, hab, pcmExtends_op_mono ha hb hab ha'b'⟩

end BasicPCM

/-! ### Separation-Logic Assertions on `PartialCommMonoidOpt` -/

section SeparationConnectives

variable {α : Type u} [PartialCommMonoidOpt α]

/-- Empty-heap assertion satisfied only by `PartialCommMonoidOpt.unit`. -/
def optEmp : α → Prop :=
  fun a ↦ a = PartialCommMonoidOpt.unit

/-- Definitional equation for `optEmp`. -/
theorem optEmp_def : (optEmp : α → Prop) = fun a ↦ a = PartialCommMonoidOpt.unit := by
  unfold optEmp
  rfl

/-- Application lemma for `optEmp`. -/
@[simp, grind =]
theorem optEmp_apply (a : α) : (optEmp : α → Prop) a ↔ a = PartialCommMonoidOpt.unit :=
  Iff.rfl

/-- Separating conjunction of resource predicates on `PartialCommMonoidOpt`. -/
def optSepConj (P Q : α → Prop) : α → Prop :=
  fun a ↦ ∃ a₁ a₂ : α, PartialCommMonoidOpt.op a₁ a₂ = some a ∧ P a₁ ∧ Q a₂

/-- Definitional equation for `optSepConj`. -/
theorem optSepConj_def (P Q : α → Prop) :
    optSepConj P Q =
      fun a ↦ ∃ a₁ a₂ : α, PartialCommMonoidOpt.op a₁ a₂ = some a ∧ P a₁ ∧ Q a₂ := by
  unfold optSepConj
  rfl

/-- Application lemma for `optSepConj`. -/
@[simp, grind =]
theorem optSepConj_apply (P Q : α → Prop) (a : α) :
    optSepConj P Q a ↔ ∃ a₁ a₂ : α, PartialCommMonoidOpt.op a₁ a₂ = some a ∧ P a₁ ∧ Q a₂ :=
  Iff.rfl

/-- Separating implication (magic wand) on `PartialCommMonoidOpt`. -/
def optSepWand (P Q : α → Prop) : α → Prop :=
  fun a ↦ ∀ a' c : α, PartialCommMonoidOpt.op a a' = some c → P a' → Q c

/-- Definitional equation for `optSepWand`. -/
theorem optSepWand_def (P Q : α → Prop) :
    optSepWand P Q = fun a ↦ ∀ a' c : α, PartialCommMonoidOpt.op a a' = some c → P a' → Q c := by
  unfold optSepWand
  rfl

/-- Application lemma for `optSepWand`. -/
@[simp, grind =]
theorem optSepWand_apply (P Q : α → Prop) (a : α) :
    optSepWand P Q a ↔ ∀ a' c : α, PartialCommMonoidOpt.op a a' = some c → P a' → Q c :=
  Iff.rfl

/-- Commutativity of separating conjunction `optSepConj`. -/
theorem optSepConj_comm (P Q : α → Prop) : optSepConj P Q = optSepConj Q P := by
  funext a
  apply propext
  constructor
  · rintro ⟨a₁, a₂, hop, hP, hQ⟩
    rw [PartialCommMonoidOpt.op_comm] at hop
    exact ⟨a₂, a₁, hop, hQ, hP⟩
  · rintro ⟨a₁, a₂, hop, hQ, hP⟩
    rw [PartialCommMonoidOpt.op_comm] at hop
    exact ⟨a₂, a₁, hop, hP, hQ⟩

/-- Associativity of separating conjunction `optSepConj`. -/
theorem optSepConj_assoc (P Q R : α → Prop) :
    optSepConj (optSepConj P Q) R = optSepConj P (optSepConj Q R) := by
  funext d
  apply propext
  constructor
  · rintro ⟨ab, c, habc, ⟨a, b, hab, hP, hQ⟩, hR⟩
    rcases (op_assoc_some_iff a b c d).mp ⟨ab, hab, habc⟩ with ⟨bc, hbc, habc'⟩
    exact ⟨a, bc, habc', hP, ⟨b, c, hbc, hQ, hR⟩⟩
  · rintro ⟨a, bc, habc, hP, ⟨b, c, hbc, hQ, hR⟩⟩
    rcases (op_assoc_some_iff a b c d).mpr ⟨bc, hbc, habc⟩ with ⟨ab, hab, habc'⟩
    exact ⟨ab, c, habc', ⟨a, b, hab, hP, hQ⟩, hR⟩

/-- Right unit law for `optEmp` under `optSepConj`. -/
@[simp]
theorem optSepConj_emp (P : α → Prop) : optSepConj P optEmp = P := by
  funext a
  apply propext
  constructor
  · rintro ⟨a₁, a₂, hop, hP, rfl⟩
    rw [PartialCommMonoidOpt.op_unit] at hop
    injection hop with h
    exact h ▸ hP
  · intro hP
    exact ⟨a, PartialCommMonoidOpt.unit, PartialCommMonoidOpt.op_unit a, hP, rfl⟩

/-- Left unit law for `optEmp` under `optSepConj`. -/
@[simp]
theorem emp_optSepConj (P : α → Prop) : optSepConj optEmp P = P := by
  rw [optSepConj_comm, optSepConj_emp]

/-- Monotonicity of `optSepConj` in both predicates. -/
theorem optSepConj_mono {P P' Q Q' : α → Prop}
    (hP : ∀ a, P a → P' a) (hQ : ∀ a, Q a → Q' a) {c : α}
    (hc : optSepConj P Q c) : optSepConj P' Q' c := by
  rcases hc with ⟨a, b, hop, ha, hb⟩
  exact ⟨a, b, hop, hP a ha, hQ b hb⟩

/-- Static frame rule for `optSepConj`. -/
theorem optSepConj_frame_static {P Q R : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ c, optSepConj P R c → optSepConj Q R c :=
  fun _ hc ↦ optSepConj_mono hPQ (fun _ h ↦ h) hc

/-- Residuation (currying adjunction) between `optSepConj` and `optSepWand`. -/
theorem optSepWand_curry_iff (P Q R : α → Prop) :
    (∀ c, optSepConj P Q c → R c) ↔ (∀ a, P a → optSepWand Q R a) := by
  constructor
  · intro h a ha b c hab hb
    exact h c ⟨a, b, hab, ha, hb⟩
  · intro h c ⟨a, b, hab, ha, hb⟩
    exact h a ha b c hab hb

/-- Modus ponens for separating implication `optSepWand`. -/
theorem optSepConj_wand_mp (P Q : α → Prop) {c : α}
    (hc : optSepConj P (optSepWand P Q) c) : Q c := by
  rcases hc with ⟨a, b, hab, hP, hW⟩
  rw [PartialCommMonoidOpt.op_comm] at hab
  exact hW a c hab hP

end SeparationConnectives

/-! ### Frame-Preserving Updates and the Update Modality -/

section FrameUpdates

variable {α : Type u} [PartialCommMonoidOpt α]

/-- Frame-preserving update `a ⇝ B`: every frame `f` compatible with `a` remains compatible with
some target resource `b` satisfying `B`. -/
def FramePreservingUpdate (a : α) (B : α → Prop) : Prop :=
  ∀ f : α, (PartialCommMonoidOpt.op a f).isSome →
    ∃ b, B b ∧ (PartialCommMonoidOpt.op b f).isSome

/-- Definitional equation for `FramePreservingUpdate`. -/
theorem framePreservingUpdate_def :
    (FramePreservingUpdate : α → (α → Prop) → Prop) =
      fun a B ↦ ∀ f : α, (PartialCommMonoidOpt.op a f).isSome →
        ∃ b, B b ∧ (PartialCommMonoidOpt.op b f).isSome := by
  unfold FramePreservingUpdate
  rfl

/-- Characterization of `FramePreservingUpdate`. -/
theorem framePreservingUpdate_iff (a : α) (B : α → Prop) :
    FramePreservingUpdate a B ↔
      ∀ f : α, (PartialCommMonoidOpt.op a f).isSome →
        ∃ b, B b ∧ (PartialCommMonoidOpt.op b f).isSome :=
  Iff.rfl

/-- Basic update modality `bupd P`: resources capable of a frame-preserving update into `P`. -/
def bupd (P : α → Prop) : α → Prop :=
  fun a ↦ FramePreservingUpdate a P

/-- Definitional equation for `bupd`. -/
theorem bupd_def (P : α → Prop) : (bupd P : α → Prop) = fun a ↦ FramePreservingUpdate a P := by
  unfold bupd
  rfl

/-- Application lemma for `bupd`. -/
@[simp, grind =]
theorem bupd_apply (P : α → Prop) (a : α) : bupd P a ↔ FramePreservingUpdate a P :=
  Iff.rfl

/-- Reflexivity of `FramePreservingUpdate`: any resource satisfying `B` updates to `B`. -/
theorem framePreservingUpdate_refl {a : α} {B : α → Prop} (h : B a) :
    FramePreservingUpdate a B :=
  fun _ hs ↦ ⟨a, h, hs⟩

/-- Reflexivity of `FramePreservingUpdate` at a singleton predicate. -/
theorem framePreservingUpdate_self (a : α) : FramePreservingUpdate a (· = a) :=
  framePreservingUpdate_refl rfl

/-- Monotonicity of `FramePreservingUpdate` in the target predicate. -/
theorem framePreservingUpdate_mono {a : α} {B C : α → Prop} (hBC : ∀ b, B b → C b)
    (h : FramePreservingUpdate a B) : FramePreservingUpdate a C := by
  intro f hs
  rcases h f hs with ⟨b, hb, hbf⟩
  exact ⟨b, hBC b hb, hbf⟩

/-- Transitivity of `FramePreservingUpdate`. -/
theorem framePreservingUpdate_trans {a : α} {B C : α → Prop}
    (hab : FramePreservingUpdate a B) (hbc : ∀ b, B b → FramePreservingUpdate b C) :
    FramePreservingUpdate a C := by
  intro f hs
  rcases hab f hs with ⟨b, hb, hbf⟩
  exact hbc b hb f hbf

/-- Introduction rule for the update modality `bupd`. -/
theorem bupd_intro {P : α → Prop} {a : α} (h : P a) : bupd P a :=
  framePreservingUpdate_refl h

/-- Monotonicity of the update modality `bupd`. -/
theorem bupd_mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) {a : α} (h : bupd P a) :
    bupd Q a :=
  framePreservingUpdate_mono hPQ h

/-- Idempotence of the update modality `bupd`. -/
@[simp]
theorem bupd_bupd (P : α → Prop) : bupd (bupd P) = bupd P := by
  funext a
  apply propext
  constructor
  · intro h
    exact framePreservingUpdate_trans h (fun _ hb ↦ hb)
  · intro h
    exact bupd_intro h

/-- Soundness of the separation-logic frame rule for `FramePreservingUpdate`: a pointwise
frame-preserving update from `P` to `Q` lifts across separating conjunction with any frame `R`. -/
theorem framePreservingUpdate_sepConj {P Q R : α → Prop}
    (h : ∀ a, P a → FramePreservingUpdate a Q) {c : α} (hc : optSepConj P R c) :
    FramePreservingUpdate c (optSepConj Q R) := by
  rcases hc with ⟨a, r, har, ha, hr⟩
  intro f hcf
  rcases Option.isSome_iff_exists.mp hcf with ⟨cf, hcf_eq⟩
  have hL : ((PartialCommMonoidOpt.op a r).bind (fun ar ↦ PartialCommMonoidOpt.op ar f)) =
      some cf := by
    rw [har]
    exact hcf_eq
  rw [PartialCommMonoidOpt.op_assoc] at hL
  rcases Option.bind_eq_some_iff.mp hL with ⟨rf, hrf, harf⟩
  have hs_arf : (PartialCommMonoidOpt.op a rf).isSome := Option.isSome_iff_exists.mpr ⟨cf, harf⟩
  rcases h a ha rf hs_arf with ⟨q, hq, hs_qrf⟩
  rcases Option.isSome_iff_exists.mp hs_qrf with ⟨qf, hqf⟩
  have hR : ((PartialCommMonoidOpt.op r f).bind (fun rf' ↦ PartialCommMonoidOpt.op q rf')) =
      some qf := by
    rw [hrf]
    exact hqf
  rw [← PartialCommMonoidOpt.op_assoc] at hR
  rcases Option.bind_eq_some_iff.mp hR with ⟨qr, hqr, hqrf⟩
  refine ⟨qr, ⟨q, r, hqr, hq, hr⟩, ?_⟩
  exact Option.isSome_iff_exists.mpr ⟨qf, hqrf⟩

/-- Frame rule for the update modality `bupd`. -/
theorem bupd_frame_rule {P Q R : α → Prop} (h : ∀ a, P a → bupd Q a) {c : α}
    (hc : optSepConj P R c) : bupd (optSepConj Q R) c :=
  framePreservingUpdate_sepConj h hc

/-- Frame-commutativity of `bupd` across `optSepConj`. -/
theorem bupd_sepConj_frame (P R : α → Prop) {c : α}
    (hc : optSepConj (bupd P) R c) : bupd (optSepConj P R) c :=
  bupd_frame_rule (fun _ h ↦ h) hc

end FrameUpdates

/-! ### Finite Disjoint-Map Heap PCM -/

section FinmapHeap

/-- `Option`-valued partial commutative monoid structure on finite maps `Finmap (fun _ : κ ↦ ν)`
with disjoint union and empty-map unit. -/
@[instance_reducible]
def finmapPCMOpt (κ : Type u) (ν : Type v) [DecidableEq κ] :
    PartialCommMonoidOpt (Finmap fun _ : κ ↦ ν) where
  unit := ∅
  op m₁ m₂ := if m₁.Disjoint m₂ then some (m₁ ∪ m₂) else none
  op_unit m := by
    have h : m.Disjoint (∅ : Finmap fun _ : κ ↦ ν) :=
      (Finmap.disjoint_empty m).symm
    simp [h, Finmap.union_empty]
  op_comm m₁ m₂ := by
    by_cases h : m₁.Disjoint m₂
    · have h' : m₂.Disjoint m₁ := h.symm
      simp [h, h', Finmap.union_comm_of_disjoint h]
    · have h' : ¬ m₂.Disjoint m₁ := fun h2 ↦ h h2.symm
      simp [h, h']
  op_assoc m₁ m₂ m₃ := by
    by_cases h₁₂ : m₁.Disjoint m₂ <;> by_cases h₂₃ : m₂.Disjoint m₃
    · simp only [h₁₂, ↓reduceIte, h₂₃, Option.bind_some]
      by_cases h₁₃ : m₁.Disjoint m₃
      · have hL : (m₁ ∪ m₂).Disjoint m₃ := (Finmap.disjoint_union_left m₁ m₂ m₃).mpr ⟨h₁₃, h₂₃⟩
        have hR : m₁.Disjoint (m₂ ∪ m₃) := (Finmap.disjoint_union_right m₁ m₂ m₃).mpr ⟨h₁₂, h₁₃⟩
        simp [hL, hR, Finmap.union_assoc]
      · have hL : ¬ (m₁ ∪ m₂).Disjoint m₃ := fun h ↦
          h₁₃ ((Finmap.disjoint_union_left m₁ m₂ m₃).mp h).1
        have hR : ¬ m₁.Disjoint (m₂ ∪ m₃) := fun h ↦
          h₁₃ ((Finmap.disjoint_union_right m₁ m₂ m₃).mp h).2
        simp [hL, hR]
    · have hL : ¬ (m₁ ∪ m₂).Disjoint m₃ := fun h ↦
        h₂₃ ((Finmap.disjoint_union_left m₁ m₂ m₃).mp h).2
      simp [h₁₂, h₂₃, hL]
    · have hR : ¬ m₁.Disjoint (m₂ ∪ m₃) := fun h ↦
        h₁₂ ((Finmap.disjoint_union_right m₁ m₂ m₃).mp h).1
      simp [h₁₂, h₂₃, hR]
    · simp [h₁₂, h₂₃]

/-- Scoped `PartialCommMonoidOpt` instance for `Finmap (fun _ : κ ↦ ν)`. -/
scoped instance instPartialCommMonoidOptFinmap {κ : Type u} {ν : Type v} [DecidableEq κ] :
    PartialCommMonoidOpt (Finmap fun _ : κ ↦ ν) :=
  finmapPCMOpt κ ν

/-- Characterization of `op` on `Finmap (fun _ : κ ↦ ν)`. -/
@[simp]
theorem finmapPCMOpt_op {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m₁ m₂ : Finmap fun _ : κ ↦ ν) :
    PartialCommMonoidOpt.op m₁ m₂ = if m₁.Disjoint m₂ then some (m₁ ∪ m₂) else none := by
  unfold PartialCommMonoidOpt.op instPartialCommMonoidOptFinmap finmapPCMOpt
  rfl

/-- Characterization of `unit` on `Finmap (fun _ : κ ↦ ν)`. -/
@[simp]
theorem finmapPCMOpt_unit {κ : Type u} {ν : Type v} [DecidableEq κ] :
    (PartialCommMonoidOpt.unit : Finmap fun _ : κ ↦ ν) = ∅ := by
  unfold PartialCommMonoidOpt.unit instPartialCommMonoidOptFinmap finmapPCMOpt
  rfl

/-- Compatibility in the finite-map heap PCM coincides with `Finmap.Disjoint`. -/
theorem finmapPCMOpt_isSome_iff {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m₁ m₂ : Finmap fun _ : κ ↦ ν) :
    (PartialCommMonoidOpt.op m₁ m₂).isSome ↔ m₁.Disjoint m₂ := by
  by_cases h : m₁.Disjoint m₂ <;> simp [h]

/-- Scoped cancellativity instance for `Finmap (fun _ : κ ↦ ν)`. -/
scoped instance instCancellativePCMOptFinmap {κ : Type u} {ν : Type v} [DecidableEq κ] :
    CancellativePCMOpt (Finmap fun _ : κ ↦ ν) where
  op_cancel_right {m₁ m₂ m₃ d} h₁ h₂ := by
    simp only [finmapPCMOpt_op] at h₁ h₂
    split_ifs at h₁ h₂ with h₁₃ h₂₃
    · injection h₁ with he₁
      injection h₂ with he₂
      exact (Finmap.union_cancel h₁₃ h₂₃).mp (he₁.trans he₂.symm)

/-- Owned-key mutation is frame-preserving on finite disjoint heaps. -/
theorem finmap_framePreservingUpdate_insert_of_mem {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m : Finmap fun _ : κ ↦ ν) {k : κ} (hk : k ∈ m) (v' : ν) :
    FramePreservingUpdate m (· = m.insert k v') := by
  intro f hf
  rw [finmapPCMOpt_isSome_iff] at hf
  refine ⟨m.insert k v', rfl, ?_⟩
  rw [finmapPCMOpt_isSome_iff]
  intro x hx
  rw [Finmap.mem_insert] at hx
  rcases hx with rfl | hxm
  · exact hf x hk
  · exact hf x hxm

/-- Key deallocation is frame-preserving on finite disjoint heaps. -/
theorem finmap_framePreservingUpdate_erase {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m : Finmap fun _ : κ ↦ ν) (k : κ) :
    FramePreservingUpdate m (· = m.erase k) := by
  intro f hf
  rw [finmapPCMOpt_isSome_iff] at hf
  refine ⟨m.erase k, rfl, ?_⟩
  rw [finmapPCMOpt_isSome_iff]
  intro x hx
  rw [Finmap.mem_erase] at hx
  exact hf x hx.2

/-- Fresh-key allocation is frame-preserving on finite disjoint heaps over an infinite key type. -/
theorem finmap_framePreservingUpdate_alloc {κ : Type u} {ν : Type v} [DecidableEq κ] [Infinite κ]
    (m : Finmap fun _ : κ ↦ ν) (v : ν) :
    FramePreservingUpdate m (fun m' ↦ ∃ k ∉ m, m' = m.insert k v) := by
  intro f hf
  rw [finmapPCMOpt_isSome_iff] at hf
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (m.keys ∪ f.keys)
  have hkm : k ∉ m := fun hm ↦ hk (Finset.mem_union_left f.keys (Finmap.mem_keys.mpr hm))
  have hkf : k ∉ f := fun hfk ↦ hk (Finset.mem_union_right m.keys (Finmap.mem_keys.mpr hfk))
  refine ⟨m.insert k v, ⟨k, hkm, rfl⟩, ?_⟩
  rw [finmapPCMOpt_isSome_iff]
  intro x hx
  rw [Finmap.mem_insert] at hx
  rcases hx with rfl | hxm
  · exact hkf
  · exact hf x hxm

/-- Exact frame-preserving update laws for finite disjoint heaps (`Finmap`): owned-key mutation,
key deallocation, and fresh-key allocation over infinite key types. -/
theorem pcm_disjointHeap_framePreservingUpdate {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m : Finmap fun _ : κ ↦ ν) (k : κ) (v : ν) :
    (k ∈ m → FramePreservingUpdate m (· = m.insert k v)) ∧
      FramePreservingUpdate m (· = m.erase k) ∧
      (∀ [Infinite κ], FramePreservingUpdate m fun m' ↦ ∃ k' ∉ m, m' = m.insert k' v) :=
  ⟨fun hk ↦ finmap_framePreservingUpdate_insert_of_mem m hk v,
   finmap_framePreservingUpdate_erase m k,
   fun {hInf} ↦ @finmap_framePreservingUpdate_alloc κ ν _ hInf m v⟩

end FinmapHeap

/-! ### Fractional-Permission `(0, 1]` PCM and Concrete Witnesses -/

section FracPerm

/-- Fractional permissions on `(0, 1]` adjoined with `none` representing the empty
permission `0`. -/
abbrev FracPermOpt : Type :=
  Option {q : ℚ // 0 < q ∧ q ≤ 1}

/-- Full exclusive fractional permission `1`. -/
def fullPerm : {q : ℚ // 0 < q ∧ q ≤ 1} :=
  ⟨1, zero_lt_one, le_rfl⟩

/-- Value of `fullPerm`. -/
@[simp]
theorem fullPerm_val : fullPerm.1 = 1 := by
  unfold fullPerm
  rfl

/-- Half of a fractional permission `p ∈ (0, 1]`. -/
def halfPerm (p : {q : ℚ // 0 < q ∧ q ≤ 1}) : {q : ℚ // 0 < q ∧ q ≤ 1} :=
  ⟨p.1 / 2, by positivity [p.2.1], by linarith [p.2.2]⟩

/-- Value of `halfPerm`. -/
@[simp]
theorem halfPerm_val (p : {q : ℚ // 0 < q ∧ q ≤ 1}) : (halfPerm p).1 = p.1 / 2 := by
  unfold halfPerm
  rfl

private def fracPermOp (x y : FracPermOpt) : Option FracPermOpt :=
  match x, y with
  | none, b => some b
  | a, none => some a
  | some p, some q =>
    if h : p.1 + q.1 ≤ 1 then
      some (some ⟨p.1 + q.1, add_pos p.2.1 q.2.1, h⟩)
    else
      none

private theorem fracPermOp_none_left (y : FracPermOpt) : fracPermOp none y = some y := by
  cases y <;> rfl

private theorem fracPermOp_none_right (x : FracPermOpt) : fracPermOp x none = some x := by
  cases x <;> rfl

private theorem fracPermOp_some_some (p q : {q : ℚ // 0 < q ∧ q ≤ 1}) :
    fracPermOp (some p) (some q) =
      if h : p.1 + q.1 ≤ 1 then some (some ⟨p.1 + q.1, add_pos p.2.1 q.2.1, h⟩) else none :=
  rfl

/-- Partial commutative monoid structure on `FracPermOpt` with `none` as unit and bounded addition
capped at `1`. -/
@[instance_reducible]
def fracPermPCMOpt : PartialCommMonoidOpt FracPermOpt where
  unit := none
  op := fracPermOp
  op_unit x := fracPermOp_none_right x
  op_comm x y := by
    cases x with
    | none => rw [fracPermOp_none_left, fracPermOp_none_right]
    | some p =>
      cases y with
      | none => rw [fracPermOp_none_left, fracPermOp_none_right]
      | some q =>
        simp only [fracPermOp_some_some]
        by_cases hpq : p.1 + q.1 ≤ 1 <;> by_cases hqp : q.1 + p.1 ≤ 1
        · simp only [hpq, hqp, ↓reduceDIte]
          congr 2
          exact Subtype.ext (add_comm p.1 q.1)
        · exact False.elim (hqp (by linarith))
        · exact False.elim (hpq (by linarith))
        · simp [hpq, hqp]
  op_assoc x y z := by
    cases x with
    | none => simp [fracPermOp_none_left]
    | some p =>
      cases y with
      | none => simp [fracPermOp_none_left, fracPermOp_none_right]
      | some q =>
        cases z with
        | none =>
          rw [fracPermOp_none_right, Option.bind_some]
          cases h : fracPermOp (some p) (some q) with
          | none => rfl
          | some ab => exact fracPermOp_none_right ab
        | some r =>
          rw [fracPermOp_some_some (p := p) (q := q), fracPermOp_some_some (p := q) (q := r)]
          by_cases hpq : p.1 + q.1 ≤ 1 <;> by_cases hqr : q.1 + r.1 ≤ 1
          · simp only [hpq, hqr, ↓reduceDIte, Option.bind_some, fracPermOp_some_some]
            by_cases hpqr : (p.1 + q.1) + r.1 ≤ 1 <;> by_cases hpqr' : p.1 + (q.1 + r.1) ≤ 1
            · simp only [hpqr, hpqr', ↓reduceDIte]
              congr 2
              exact Subtype.ext (add_assoc p.1 q.1 r.1)
            · exact False.elim (hpqr' (by linarith))
            · exact False.elim (hpqr (by linarith))
            · simp [hpqr, hpqr']
          · simp only [hpq, hqr, ↓reduceDIte, Option.bind_some, Option.bind_none,
              fracPermOp_some_some]
            have hnot : ¬ ((p.1 + q.1) + r.1 ≤ 1) := by linarith [p.2.1]
            exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
          · simp only [hpq, hqr, ↓reduceDIte, Option.bind_none, Option.bind_some,
              fracPermOp_some_some]
            have hnot : ¬ (p.1 + (q.1 + r.1) ≤ 1) := by linarith [r.2.1]
            exact (dite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
          · simp [hpq, hqr]

/-- Scoped `PartialCommMonoidOpt` instance for `FracPermOpt`. -/
scoped instance instPartialCommMonoidOptFracPerm : PartialCommMonoidOpt FracPermOpt :=
  fracPermPCMOpt

/-- Characterization of `op` on two compatible positive fractional permissions. -/
theorem fracPerm_op_some_some_of_le {p q : {q : ℚ // 0 < q ∧ q ≤ 1}}
    (h : p.1 + q.1 ≤ 1) :
    ∃ r : {q : ℚ // 0 < q ∧ q ≤ 1},
      r.1 = p.1 + q.1 ∧
      PartialCommMonoidOpt.op (some p : FracPermOpt) (some q) = some (some r) := by
  refine ⟨⟨p.1 + q.1, add_pos p.2.1 q.2.1, h⟩, rfl, ?_⟩
  unfold PartialCommMonoidOpt.op instPartialCommMonoidOptFracPerm fracPermPCMOpt fracPermOp
  dsimp only
  split_ifs
  rfl

/-- Characterization of `op` on two incompatible positive fractional permissions. -/
theorem fracPerm_op_some_some_of_gt {p q : {q : ℚ // 0 < q ∧ q ≤ 1}}
    (h : ¬ p.1 + q.1 ≤ 1) :
    PartialCommMonoidOpt.op (some p : FracPermOpt) (some q) = none := by
  unfold PartialCommMonoidOpt.op instPartialCommMonoidOptFracPerm fracPermPCMOpt fracPermOp
  dsimp only
  exact dite_eq_right_iff.mpr fun hle ↦ absurd hle h

/-- Underlying rational option characterization of `op` on two positive permissions. -/
theorem fracPerm_op_some_some_unattach (p q : {q : ℚ // 0 < q ∧ q ≤ 1}) :
    (PartialCommMonoidOpt.op (some p : FracPermOpt) (some q)).map Option.unattach =
      if p.1 + q.1 ≤ 1 then some (some (p.1 + q.1)) else none := by
  by_cases h : p.1 + q.1 ≤ 1
  · rcases fracPerm_op_some_some_of_le h with ⟨r, hr, hop⟩
    simp [hop, h, hr]
  · rw [fracPerm_op_some_some_of_gt h]
    simp [h]

/-- Characterization of `PartialCommMonoidOpt.unit` on `FracPermOpt`. -/
@[simp]
theorem fracPerm_unit_eq : (PartialCommMonoidOpt.unit : FracPermOpt) = none := by
  unfold PartialCommMonoidOpt.unit instPartialCommMonoidOptFracPerm fracPermPCMOpt
  rfl

/-- Two `FracPermOpt` elements coincide iff their underlying rational options coincide via
`Option.unattach`. -/
theorem fracPerm_eq_iff_unattach (x y : FracPermOpt) :
    x = y ↔ x.unattach = y.unattach :=
  Option.unattach_inj.symm

/-- Scoped cancellativity instance for `FracPermOpt`. -/
scoped instance instCancellativePCMOptFracPerm : CancellativePCMOpt FracPermOpt where
  op_cancel_right {a b c d} h₁ h₂ := by
    cases c with
    | none =>
      rw [← fracPerm_unit_eq, PartialCommMonoidOpt.op_unit] at h₁ h₂
      injection h₁ with h1
      injection h₂ with h2
      exact h1.trans h2.symm
    | some r =>
      cases a with
      | none =>
        rw [← fracPerm_unit_eq, unit_op] at h₁
        cases b with
        | none => rfl
        | some q =>
          by_cases hqr : q.1 + r.1 ≤ 1
          · rcases fracPerm_op_some_some_of_le hqr with ⟨s, hs, hop⟩
            rw [hop] at h₂
            have hq : (some r : FracPermOpt) = some s := by
              have hd := h₁.trans h₂.symm
              injection hd
            have hv : r.1 = s.1 := congrArg (fun o ↦ (Option.unattach o).getD 0) hq
            exfalso
            linarith [q.2.1, hs]
          · rw [fracPerm_op_some_some_of_gt hqr] at h₂
            cases h₂
      | some p =>
        by_cases hpr : p.1 + r.1 ≤ 1
        · rcases fracPerm_op_some_some_of_le hpr with ⟨s₁, hs₁, hop₁⟩
          rw [hop₁] at h₁
          cases b with
          | none =>
            rw [← fracPerm_unit_eq, unit_op] at h₂
            have hp : (some s₁ : FracPermOpt) = some r := by
              have hd := h₁.trans h₂.symm
              injection hd
            have hv : s₁.1 = r.1 := congrArg (fun o ↦ (Option.unattach o).getD 0) hp
            exfalso
            linarith [p.2.1, hs₁]
          | some q =>
            by_cases hqr : q.1 + r.1 ≤ 1
            · rcases fracPerm_op_some_some_of_le hqr with ⟨s₂, hs₂, hop₂⟩
              rw [hop₂] at h₂
              have hpq : (some s₁ : FracPermOpt) = some s₂ := by
                have hd := h₁.trans h₂.symm
                injection hd
              have hv : s₁.1 = s₂.1 := congrArg (fun o ↦ (Option.unattach o).getD 0) hpq
              congr 1
              exact Subtype.ext (by linarith)
            · rw [fracPerm_op_some_some_of_gt hqr] at h₂
              cases h₂
        · rw [fracPerm_op_some_some_of_gt hpr] at h₁
          cases h₁

/-- Every positive fractional permission splits into two halves under `op`. -/
theorem fracPerm_split (p : {q : ℚ // 0 < q ∧ q ≤ 1}) :
    PartialCommMonoidOpt.op (some (halfPerm p) : FracPermOpt) (some (halfPerm p)) =
      some (some p) := by
  have hle : (halfPerm p).1 + (halfPerm p).1 ≤ 1 := by
    simp only [halfPerm_val]
    linarith [p.2.2]
  rcases fracPerm_op_some_some_of_le hle with ⟨r, hr, hop⟩
  rw [hop]
  congr 2
  apply Subtype.ext
  simp only [halfPerm_val] at hr
  linarith

/-- Full permission `1` is exclusive: combining `some fullPerm` with any positive permission
returns `none`. -/
theorem fracPerm_fullPerm_exclusive (q : {q : ℚ // 0 < q ∧ q ≤ 1}) :
    PartialCommMonoidOpt.op (some fullPerm : FracPermOpt) (some q) = none := by
  have hgt : ¬ (fullPerm.1 + q.1 ≤ 1) := by
    simp only [fullPerm_val]
    linarith [q.2.1]
  exact fracPerm_op_some_some_of_gt hgt

/-- Concrete fractional-permission witness: `1/2 + 1/2 = 1`. -/
theorem fracPerm_half_add_half :
    PartialCommMonoidOpt.op
        (some ⟨1 / 2, by norm_num, by norm_num⟩ : FracPermOpt)
        (some ⟨1 / 2, by norm_num, by norm_num⟩) =
      some (some fullPerm) := by
  have hle : (1 / 2 : ℚ) + 1 / 2 ≤ 1 := by norm_num
  rcases fracPerm_op_some_some_of_le (p := ⟨1 / 2, by norm_num, by norm_num⟩)
      (q := ⟨1 / 2, by norm_num, by norm_num⟩) hle with ⟨r, hr, hop⟩
  rw [hop]
  congr 2
  apply Subtype.ext
  norm_num at hr ⊢
  exact hr

/-- Concrete fractional-permission incompatibility witness: `1/2 + 2/3 = none`. -/
theorem fracPerm_half_add_two_thirds_none :
    PartialCommMonoidOpt.op
        (some ⟨1 / 2, by norm_num, by norm_num⟩ : FracPermOpt)
        (some ⟨2 / 3, by norm_num, by norm_num⟩) =
      none := by
  have hgt : ¬ ((1 / 2 : ℚ) + 2 / 3 ≤ 1) := by norm_num
  exact fracPerm_op_some_some_of_gt (p := ⟨1 / 2, by norm_num, by norm_num⟩)
    (q := ⟨2 / 3, by norm_num, by norm_num⟩) hgt

/-- Non-degenerate finite-map disjoint-heap witness together with overlap incompatibility and
unowned-key mutation sharpness counterexamples. -/
theorem finmap_disjoint_witness_and_overlap_sharpness :
    let m₁ : Finmap (fun _ : ℕ ↦ ℤ) := Finmap.singleton 0 10
    let m₂ : Finmap (fun _ : ℕ ↦ ℤ) := Finmap.singleton 1 20
    let m₃ : Finmap (fun _ : ℕ ↦ ℤ) := Finmap.singleton 0 30
    m₁ ≠ ∅ ∧ m₂ ≠ ∅ ∧
      PartialCommMonoidOpt.op m₁ m₂ = some (m₁ ∪ m₂) ∧
      optSepConj (· = m₁) (· = m₂) (m₁ ∪ m₂) ∧
      PartialCommMonoidOpt.op m₁ m₃ = none ∧
      ¬ FramePreservingUpdate (∅ : Finmap (fun _ : ℕ ↦ ℤ))
          (· = (∅ : Finmap (fun _ : ℕ ↦ ℤ)).insert 0 1) := by
  dsimp only
  have hm1_ne : (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) ≠ ∅ := by
    intro h
    have h0 : (0 : ℕ) ∈ (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) :=
      (Finmap.mem_singleton 0 0 10).mpr rfl
    rw [h] at h0
    exact Finmap.notMem_empty h0
  have hm2_ne : (Finmap.singleton 1 (20 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) ≠ ∅ := by
    intro h
    have h1 : (1 : ℕ) ∈ (Finmap.singleton 1 (20 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) :=
      (Finmap.mem_singleton 1 1 20).mpr rfl
    rw [h] at h1
    exact Finmap.notMem_empty h1
  have h12 : (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ).Disjoint
      (Finmap.singleton 1 (20 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) := by
    intro x hx hy
    rw [Finmap.mem_singleton] at hx hy
    omega
  have hop12 : PartialCommMonoidOpt.op (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ)
      (Finmap.singleton 1 (20 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) =
      some ((Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) ∪
        (Finmap.singleton 1 (20 : ℤ) : Finmap fun _ : ℕ ↦ ℤ)) := by
    simp [h12]
  have h13 : ¬ (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ).Disjoint
      (Finmap.singleton 0 (30 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) := by
    intro hd
    exact hd 0 ((Finmap.mem_singleton 0 0 10).mpr rfl) ((Finmap.mem_singleton 0 0 30).mpr rfl)
  have hop13 : PartialCommMonoidOpt.op (Finmap.singleton 0 (10 : ℤ) : Finmap fun _ : ℕ ↦ ℤ)
      (Finmap.singleton 0 (30 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) = none := by
    simp [h13]
  have hsharp : ¬ FramePreservingUpdate (∅ : Finmap (fun _ : ℕ ↦ ℤ))
      (· = (∅ : Finmap (fun _ : ℕ ↦ ℤ)).insert 0 1) := by
    intro hupd
    have hf : (PartialCommMonoidOpt.op (∅ : Finmap (fun _ : ℕ ↦ ℤ))
        (Finmap.singleton 0 (2 : ℤ) : Finmap fun _ : ℕ ↦ ℤ)).isSome := by
      rw [finmapPCMOpt_isSome_iff]
      exact Finmap.disjoint_empty _
    rcases hupd (Finmap.singleton 0 (2 : ℤ) : Finmap fun _ : ℕ ↦ ℤ) hf with ⟨b, rfl, hbf⟩
    rw [finmapPCMOpt_isSome_iff] at hbf
    exact hbf 0 ((Finmap.mem_insert).mpr (Or.inl rfl)) ((Finmap.mem_singleton 0 0 2).mpr rfl)
  exact ⟨hm1_ne, hm2_ne, hop12, ⟨_, _, hop12, rfl, rfl⟩, hop13, hsharp⟩

end FracPerm

/-! ### Universal Free-Pointed-Object Property and Kleisli / Exception-Transformer Laws -/

section FreePointedAndKleisli

/-- Universal property of `Option α` as the free pointed object on `α`: for any `b₀ : β` and
`f : α → β`, there is a unique function `g : Option α → β` sending `none` to `b₀` and `some a` to
`f a`, realized by `fun o ↦ Option.elim o b₀ f`. -/
theorem option_freePointed_existsUnique {α : Type u} {β : Type v} (b₀ : β) (f : α → β) :
    ∃! g : Option α → β, g none = b₀ ∧ ∀ a, g (some a) = f a := by
  refine ⟨fun o ↦ Option.elim o b₀ f, ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
  rintro g ⟨hg0, hgs⟩
  funext o
  cases o with
  | none => exact hg0
  | some a => exact hgs a

/-- Pre-composition naturality of the free pointed map `Option.elim` under `Option.map`. -/
theorem option_freePointed_map_naturality {α : Type u} {α' : Type w} {β : Type v}
    (h : α → α') (b₀ : β) (f : α' → β) :
    (fun o ↦ Option.elim o b₀ f) ∘ Option.map h = fun o ↦ Option.elim o b₀ (f ∘ h) := by
  funext o
  cases o <;> rfl

/-- Post-composition naturality of `Option.elim`. -/
theorem option_freePointed_comp_naturality {α : Type u} {β : Type v} {γ : Type w}
    (φ : β → γ) (b₀ : β) (f : α → β) :
    φ ∘ (fun o ↦ Option.elim o b₀ f) = fun o ↦ Option.elim o (φ b₀) (φ ∘ f) := by
  funext o
  exact (Option.elim_comp φ).symm

/-- Kleisli composition for `Option`-returning arrows `f : α → Option β` and `g : β → Option γ`. -/
def optionKleisliComp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) : α → Option γ :=
  fun a ↦ (f a).bind g

/-- Definitional equation for `optionKleisliComp`. -/
theorem optionKleisliComp_def {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) :
    optionKleisliComp f g = fun a ↦ (f a).bind g := by
  unfold optionKleisliComp
  rfl

/-- Application lemma for `optionKleisliComp`. -/
@[simp]
theorem optionKleisliComp_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) (a : α) :
    optionKleisliComp f g a = (f a).bind g := by
  unfold optionKleisliComp
  rfl

/-- Left unit law for `optionKleisliComp`. -/
@[simp]
theorem optionKleisliComp_pure_left {α : Type u} {β : Type v} (f : α → Option β) :
    optionKleisliComp some f = f := by
  unfold optionKleisliComp
  rfl

/-- Right unit law for `optionKleisliComp`. -/
@[simp]
theorem optionKleisliComp_pure_right {α : Type u} {β : Type v} (f : α → Option β) :
    optionKleisliComp f some = f := by
  funext a
  simp only [optionKleisliComp_apply]
  cases f a <;> rfl

/-- Associativity law for `optionKleisliComp`. -/
theorem optionKleisliComp_assoc {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) :
    optionKleisliComp (optionKleisliComp f g) h = optionKleisliComp f (optionKleisliComp g h) := by
  funext a
  simp only [optionKleisliComp_apply]
  cases f a <;> rfl

/-- Left abort law for `optionKleisliComp`. -/
@[simp]
theorem optionKleisliComp_none_left {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) :
    optionKleisliComp (fun _ : α ↦ (none : Option β)) g = fun _ ↦ none := by
  unfold optionKleisliComp
  rfl

/-- Right abort law for `optionKleisliComp`. -/
@[simp]
theorem optionKleisliComp_none_right {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) :
    optionKleisliComp f (fun _ : β ↦ (none : Option γ)) = fun _ ↦ none := by
  funext a
  simp only [optionKleisliComp_apply]
  cases f a <;> rfl

/-- Exception-handling operator on `Option α`: returns the first successful `some a` value,
falling back to `y` on `none`. -/
def optionCatch {α : Type u} (x y : Option α) : Option α :=
  match x with
  | some a => some a
  | none => y

/-- Definitional equation for `optionCatch`. -/
theorem optionCatch_def {α : Type u} (x y : Option α) :
    optionCatch x y = match x with | some a => some a | none => y := by
  unfold optionCatch
  rfl

/-- Left identity law for `optionCatch` with `none`. -/
@[simp]
theorem optionCatch_none_left {α : Type u} (x : Option α) :
    optionCatch none x = x := by
  unfold optionCatch
  rfl

/-- Right identity law for `optionCatch` with `none`. -/
@[simp]
theorem optionCatch_none_right {α : Type u} (x : Option α) :
    optionCatch x none = x := by
  cases x <;> rfl

/-- Left short-circuit law for `optionCatch` on `some a`. -/
@[simp]
theorem optionCatch_some_left {α : Type u} (a : α) (y : Option α) :
    optionCatch (some a) y = some a := by
  unfold optionCatch
  rfl

/-- Associativity of `optionCatch`. -/
theorem optionCatch_assoc {α : Type u} (x y z : Option α) :
    optionCatch (optionCatch x y) z = optionCatch x (optionCatch y z) := by
  cases x <;> rfl

/-- Kleisli composition for the `OptionT` exception transformer on arrows `α → m (Option β)`. -/
def optionTKleisliComp {m : Type u → Type v} [Monad m] {α : Type w} {β γ : Type u}
    (f : α → m (Option β)) (g : β → m (Option γ)) : α → m (Option γ) :=
  fun a ↦ f a >>= fun ob ↦ match ob with | some b => g b | none => pure none

/-- Definitional equation for `optionTKleisliComp`. -/
theorem optionTKleisliComp_def {m : Type u → Type v} [Monad m] {α : Type w} {β γ : Type u}
    (f : α → m (Option β)) (g : β → m (Option γ)) :
    optionTKleisliComp f g =
      fun a ↦ f a >>= fun ob ↦ match ob with | some b => g b | none => pure none := by
  unfold optionTKleisliComp
  rfl

/-- Application lemma for `optionTKleisliComp`. -/
@[simp]
theorem optionTKleisliComp_apply {m : Type u → Type v} [Monad m] {α : Type w} {β γ : Type u}
    (f : α → m (Option β)) (g : β → m (Option γ)) (a : α) :
    optionTKleisliComp f g a =
      f a >>= fun ob ↦ match ob with | some b => g b | none => pure none := by
  unfold optionTKleisliComp
  rfl

/-- Lifting of a base computation `x : m α` into the `OptionT` transformer `m (Option α)`. -/
def optionTLift {m : Type u → Type v} [Monad m] {α : Type u} (x : m α) : m (Option α) :=
  some <$> x

/-- Definitional equation for `optionTLift`. -/
theorem optionTLift_def {m : Type u → Type v} [Monad m] {α : Type u} (x : m α) :
    optionTLift x = some <$> x := by
  unfold optionTLift
  rfl

/-- `optionTLift` preserves `pure`. -/
@[simp]
theorem optionTLift_pure {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u} (a : α) :
    optionTLift (pure a : m α) = pure (some a) := by
  simp [optionTLift_def]

/-- Exception-handling operator for `OptionT` computations `m (Option α)`. -/
def optionTCatch {m : Type u → Type v} [Monad m] {α : Type u} (x y : m (Option α)) :
    m (Option α) :=
  x >>= fun oa ↦ match oa with | some a => pure (some a) | none => y

/-- Definitional equation for `optionTCatch`. -/
theorem optionTCatch_def {m : Type u → Type v} [Monad m] {α : Type u} (x y : m (Option α)) :
    optionTCatch x y = x >>= fun oa ↦ match oa with | some a => pure (some a) | none => y := by
  unfold optionTCatch
  rfl

/-- Left unit law for `optionTCatch` with `pure none`. -/
@[simp]
theorem optionTCatch_pure_none_left {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u}
    (y : m (Option α)) :
    optionTCatch (pure none) y = y := by
  simp [optionTCatch_def]

/-- Right unit law for `optionTCatch` with `pure none`. -/
@[simp]
theorem optionTCatch_pure_none_right {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u}
    (x : m (Option α)) :
    optionTCatch x (pure none) = x := by
  rw [optionTCatch_def]
  calc
    (x >>= fun oa ↦ match oa with | some a => pure (some a) | none => pure none) =
        x >>= pure := by
      congr 1
      funext oa
      cases oa <;> rfl
    _ = x := bind_pure x

/-- Short-circuit law for `optionTCatch` on `pure (some a)`. -/
@[simp]
theorem optionTCatch_pure_some_left {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u}
    (a : α) (y : m (Option α)) :
    optionTCatch (pure (some a)) y = pure (some a) := by
  simp [optionTCatch_def]

/-- A lifted base computation ignores the fallback handler in `optionTCatch`. -/
@[simp]
theorem optionTCatch_lift_left {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u}
    (x : m α) (y : m (Option α)) :
    optionTCatch (optionTLift x) y = optionTLift x := by
  rw [optionTCatch_def, optionTLift_def, map_eq_bind_pure_comp m, bind_assoc]
  simp [Function.comp_def]

/-- Associativity of `optionTCatch` for any lawful monad `m`. -/
theorem optionTCatch_assoc {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u}
    (x y z : m (Option α)) :
    optionTCatch (optionTCatch x y) z = optionTCatch x (optionTCatch y z) := by
  rw [optionTCatch_def, optionTCatch_def, bind_assoc]
  congr 1
  funext oa
  cases oa with
  | none => rfl
  | some a => simp

/-- Left identity law for `optionTKleisliComp`. -/
@[simp]
theorem optionTKleisliComp_pure_left {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (g : α → m (Option β)) :
    optionTKleisliComp (fun a : α ↦ pure (some a)) g = g := by
  funext a
  simp [optionTKleisliComp_apply]

/-- Right identity law for `optionTKleisliComp`. -/
@[simp]
theorem optionTKleisliComp_pure_right {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β : Type u} (f : α → m (Option β)) :
    optionTKleisliComp f (fun b : β ↦ pure (some b)) = f := by
  funext a
  rw [optionTKleisliComp_apply]
  calc
    (f a >>= fun ob ↦ match ob with | some b => pure (some b) | none => pure none) =
        f a >>= pure := by
      congr 1
      funext ob
      cases ob <;> rfl
    _ = f a := bind_pure (f a)

/-- Associativity law for `optionTKleisliComp` for any lawful monad `m`. -/
theorem optionTKleisliComp_assoc {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β γ δ : Type u}
    (f : α → m (Option β)) (g : β → m (Option γ)) (h : γ → m (Option δ)) :
    optionTKleisliComp (optionTKleisliComp f g) h =
      optionTKleisliComp f (optionTKleisliComp g h) := by
  funext a
  simp only [optionTKleisliComp_apply, bind_assoc]
  congr 1
  funext ob
  cases ob with
  | none => simp
  | some b => rfl

/-- Left abort law for `optionTKleisliComp`. -/
@[simp]
theorem optionTKleisliComp_none_left {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β γ : Type u} (g : β → m (Option γ)) :
    optionTKleisliComp (fun _ : α ↦ pure (none : Option β)) g = fun _ ↦ pure none := by
  funext a
  simp [optionTKleisliComp_apply]

/-- `optionTLift` is a monad morphism preserving Kleisli composition. -/
@[simp]
theorem optionTKleisliComp_lift {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β γ : Type u} (f : α → m β) (g : β → m γ) :
    optionTKleisliComp (fun a ↦ optionTLift (f a)) (fun b ↦ optionTLift (g b)) =
      fun a ↦ optionTLift (f a >>= g) := by
  funext a
  rw [optionTKleisliComp_apply, optionTLift_def, optionTLift_def,
    map_eq_bind_pure_comp m, map_eq_bind_pure_comp m, bind_assoc, bind_assoc]
  congr 1
  funext b
  simp only [Function.comp_def, pure_bind]
  rw [optionTLift_def, map_eq_bind_pure_comp m]
  rfl

/-- Combined Kleisli category, exception-monoid, and `OptionT` lifting laws over any lawful
monad `m`. -/
theorem optionKleisli_exceptionTransformer_laws
    (m : Type u → Type v) [Monad m] [LawfulMonad m] :
    (∀ {α β : Type u} (f : α → Option β), optionKleisliComp some f = f) ∧
      (∀ {α β : Type u} (f : α → Option β), optionKleisliComp f some = f) ∧
      (∀ {α β γ δ : Type u} (f : α → Option β) (g : β → Option γ) (h : γ → Option δ),
        optionKleisliComp (optionKleisliComp f g) h =
          optionKleisliComp f (optionKleisliComp g h)) ∧
      (∀ {α : Type u} (x y z : Option α),
        optionCatch (optionCatch x y) z = optionCatch x (optionCatch y z)) ∧
      (∀ {α : Type u} (x : Option α), optionCatch x none = x) ∧
      (∀ {α β γ δ : Type u} (f : α → m (Option β)) (g : β → m (Option γ))
          (h : γ → m (Option δ)),
        optionTKleisliComp (optionTKleisliComp f g) h =
          optionTKleisliComp f (optionTKleisliComp g h)) ∧
      (∀ {α β γ : Type u} (f : α → m β) (g : β → m γ),
        optionTKleisliComp (fun a ↦ optionTLift (f a)) (fun b ↦ optionTLift (g b)) =
          fun a ↦ optionTLift (f a >>= g)) :=
  ⟨fun f ↦ optionKleisliComp_pure_left f,
   fun f ↦ optionKleisliComp_pure_right f,
   fun f g h ↦ optionKleisliComp_assoc f g h,
   fun x y z ↦ optionCatch_assoc x y z,
   fun x ↦ optionCatch_none_right x,
   fun f g h ↦ optionTKleisliComp_assoc f g h,
   fun f g ↦ optionTKleisliComp_lift f g⟩

end FreePointedAndKleisli

end PaperLib.Data.Option.SeparationFrameKleisli
