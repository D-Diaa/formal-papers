module

public import TauCeti.Computability.Approximation.Modulus
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic

import PaperLib.Computability.TuringDegree.LimitApproximation
import PaperLib.Computability.TuringDegree.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Post's Hierarchy Theorem, Shoenfield's Limit Characterization, and Iterated Approximations

This module establishes the relativized Post hierarchy and complementation theorems across all
finite iterates of the Turing jump, lifts the relativized Limit Lemma from `ℕ → ℕ` to arbitrary
`Primcodable` types, proves Shoenfield's limit characterization of $\Delta^0_2(Z)$, and develops
$n$-fold iterated stagewise convergence (`PaperLib.Approximation.StageParams` and
`PaperLib.Approximation.IterConverges`) culminating in the iterated Shoenfield limit theorem for
$Z^{(n)}$-computability and $\Delta^0_{n+1}(Z)$ predicates.

## Main declarations

- `PaperLib.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero`,
  `isSigma_zero_empty_iff_computablePred`, `isDelta_one_empty_iff_computablePred`,
  `isSigma_zero_mem_iff_turingReducible`, `isDelta_one_mem_iff_turingReducible`: relativized Post
  complementation at level `1`, identification of unrelativized $\Sigma^0_0$ and $\Delta^0_1$ with
  `ComputablePred`, and Turing-reducibility characterization on sets of natural numbers.
- `PaperLib.Approximation.Converges.computableIn_jump_of_primcodable`,
  `computableIn_jump_iff_exists_converges_primcodable`,
  `computableIn_jump_iff_exists_converges_nat`, `computableIn_jump_iff_exists_converges_bool`:
  the relativized Limit Lemma lifted to total functions between `Primcodable` types.
- `PaperLib.ArithmeticalHierarchy.isDelta_two_iff_isSigma_zero_jump`,
  `isDelta_two_iff_exists_converges_indicator`, `isDelta_two_iff_exists_converges_bool`,
  `isDelta_two_mem_iff_turingReducible_jump`, `isDelta_two_empty_mem_iff_exists_converges`:
  Shoenfield's limit characterization of $\Delta^0_2(Z)$ predicates and sets.
- `PaperLib.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump`,
  `isSigma_add_two_iff_isSigma_jump`, `isPi_add_two_iff_isPi_jump`,
  `isDelta_add_two_iff_isDelta_jump`, `isSigma_succ_iff_isSigma_one_iterate_jump`,
  `isPi_succ_iff_isPi_one_iterate_jump`, `isDelta_succ_iff_isSigma_zero_iterate_jump`,
  `isSigma_succ_iff_exists_recursiveIn_iterate_jump`,
  `isSigma_succ_iff_oneOneReducible_iterate_jump`,
  `isSigma_succ_iff_manyOneReducible_iterate_jump`,
  `isDelta_succ_mem_iff_turingReducible_iterate_jump`, `isSigma_succ_mem_iterate_jump`,
  `not_isPi_succ_mem_iterate_jump`, `not_isDelta_succ_mem_iterate_jump`,
  `not_isSigma_mem_iterate_jump_of_le`: relativized Post's hierarchy theorem and strictness across
  all iterated jumps `Set.jump^[n] Z`.
- `PaperLib.Approximation.StageParams`, `instPrimcodableStageParams`, `IterConverges`,
  `forall_iterConverges_iff_uncurry`, `IterConverges.computableIn_iterate_jump`,
  `computableIn_iterate_jump_iff_exists_iterConverges`,
  `turingReducible_iterate_jump_iff_exists_iterConverges`,
  `PaperLib.ArithmeticalHierarchy.isDelta_succ_iff_exists_iterConverges_indicator`: $n$-stage
  iterated convergence and the iterated Shoenfield limit theorem.
-/

public section

open Encodable Filter

/-! ### Internal oracle-computability helpers -/

section OracleHelpers

private theorem computableIn_find_bool {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {c : α × ℕ → Bool} (hc : ComputableIn O c) (hex : ∀ x, ∃ y, c (x, y) = true) :
    ComputableIn O (fun x ↦ Nat.find (hex x)) := by
  classical
  have hnot : ComputableIn O (fun a : α × ℕ ↦ !c a) := Primrec.not.computableIn.comp hc
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none =>
    simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some x =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some,
      encode_nat]
    have hrfind : (Nat.rfind fun y ↦ Part.some (decide (encode (!c (x, y)) = 0))) =
        Nat.rfind fun y ↦ Part.some (c (x, y)) := by
      congr 1
      funext y
      cases c (x, y) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    refine Nat.mem_rfind.2 ⟨?_, fun {y} hy ↦ ?_⟩
    · simp [Nat.find_spec (hex x)]
    · simp [Bool.eq_false_iff.2 (Nat.find_min (hex x) hy)]

private theorem computableIn_empty_oracle_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} :
    ComputableIn {(∅ : Set ℕ).oracle} g ↔ Computable g := by
  constructor
  · intro hg
    rw [Set.oracle_empty] at hg
    exact hg.partrec_of_const
  · exact Computable.computableIn

private theorem computableIn₂_empty_oracle_iff {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] {f : α → β → γ} :
    ComputableIn₂ {(∅ : Set ℕ).oracle} f ↔ Computable₂ f :=
  computableIn_empty_oracle_iff

private theorem computableIn_encode_decode_getD {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {g : α → β} (hg : ComputableIn O g) :
    ComputableIn O (fun n : ℕ ↦ ((decode (α := α) n).map fun x ↦ encode (g x)).getD 0) := by
  have hc : ComputableIn O (fun n : ℕ ↦ (decode (α := α) n).isSome) :=
    (Primrec.option_isSome.comp Primrec.decode).computableIn
  have hcond := Nat.RecursiveIn.cond hc hg (Nat.Primrec.const 0).recursiveIn
  refine RecursiveIn.iff_nat.2 (hcond.of_eq fun n ↦ ?_)
  cases e : decode (α := α) n <;> simp [e]

private theorem computableIn₂_encode_decode_getD {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f : ℕ → α → β} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O
      (fun s n : ℕ ↦ ((decode (α := α) n).map fun x ↦ encode (f s x)).getD 0) := by
  have hc : ComputableIn O (fun p : ℕ ↦ (decode (α := α) p.unpair.2).isSome) :=
    (Primrec.option_isSome.comp (Primrec.decode.comp
      (Primrec.snd.comp Primrec.unpair))).computableIn
  have hcond := Nat.RecursiveIn.cond hc hf (Nat.Primrec.const 0).recursiveIn
  refine ComputableIn₂.iff_nat.2 (hcond.of_eq fun p ↦ ?_)
  cases e : decode (α := α) p.unpair.2 <;> simp [decode_prod_val, e]

end OracleHelpers

/-! ### Relativized Post complementation at level one -/

namespace PaperLib.ArithmeticalHierarchy

open TauCeti.ArithmeticalHierarchy

section LevelOne

variable {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}

/-- **Relativized Post complementation theorem at level `1`.** A predicate on any `Primcodable`
type is $\Delta^0_1$ relative to `Z` if and only if it is $\Sigma^0_0$ relative to `Z` (decidable
by a total `Z`-computable Boolean procedure). -/
theorem isDelta_one_iff_isSigma_zero : IsDelta Z 1 p ↔ IsSigma Z 0 p := by
  classical
  refine ⟨fun h ↦ ?_, IsSigma.delta_succ⟩
  obtain ⟨hp, hnp⟩ := isDelta_iff.1 h
  obtain ⟨b₁, hb₁, heq₁⟩ := isSigma_one_iff.1 hp
  obtain ⟨b₂, hb₂, heq₂⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hnp)
  let c : α × ℕ → Bool := fun a ↦ b₁ a || b₂ a
  have hc : ComputableIn {Z.oracle} c := Primrec.or.computableIn.comp (hb₁.pair hb₂)
  have hex : ∀ x, ∃ y, c (x, y) = true := fun x ↦ by
    by_cases hpx : p x
    · obtain ⟨y, hy⟩ := (heq₁ x).1 hpx
      exact ⟨y, by simp [c, hy]⟩
    · obtain ⟨y, hy⟩ := (heq₂ x).1 hpx
      exact ⟨y, by simp [c, hy]⟩
  have hm : ComputableIn {Z.oracle} (fun x ↦ Nat.find (hex x)) := computableIn_find_bool hc hex
  refine isSigma_zero_iff.2 ⟨fun x ↦ b₁ (x, Nat.find (hex x)),
    hb₁.comp (ComputableIn.id.pair hm), fun x ↦ ?_⟩
  constructor
  · intro hb
    exact (heq₁ x).2 ⟨Nat.find (hex x), hb⟩
  · intro hpx
    have hspec : b₁ (x, Nat.find (hex x)) = true ∨ b₂ (x, Nat.find (hex x)) = true := by
      simpa [c] using Nat.find_spec (hex x)
    rcases hspec with h₁ | h₂
    · exact h₁
    · exact False.elim (((heq₂ x).2 ⟨Nat.find (hex x), h₂⟩) hpx)

/-- A predicate on a `Primcodable` type is $\Sigma^0_0(Z)$ if and only if its `{0, 1}`-valued
indicator function is computable in `Z`. -/
theorem isSigma_zero_iff_computableIn_indicator :
    IsSigma Z 0 p ↔ ComputableIn {Z.oracle} ({x | p x}.indicator (1 : α → ℕ)) := by
  classical
  rw [isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    have hcond : ComputableIn {Z.oracle} (fun x ↦ cond (b x) (1 : ℕ) 0) :=
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp hb
    refine RecursiveIn.of_eq hcond fun x ↦ ?_
    by_cases hpx : p x
    · simp [hpx, (heq x).2 hpx]
    · have hbf : b x = false := Bool.eq_false_iff.2 fun hbt ↦ hpx ((heq x).1 hbt)
      simp [hpx, hbf]
  · intro hχ
    refine ⟨fun x ↦ {x | p x}.indicator (1 : α → ℕ) x == 1,
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp hχ, fun x ↦ ?_⟩
    by_cases hpx : p x <;> simp [hpx]

/-- A predicate on a `Primcodable` type is $\Delta^0_1(Z)$ if and only if its `{0, 1}`-valued
indicator function is computable in `Z`. -/
theorem isDelta_one_iff_computableIn_indicator :
    IsDelta Z 1 p ↔ ComputableIn {Z.oracle} ({x | p x}.indicator (1 : α → ℕ)) :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_iff_computableIn_indicator

/-- At the empty oracle, $\Sigma^0_0$ membership coincides with Mathlib's `ComputablePred`. -/
theorem isSigma_zero_empty_iff_computablePred : IsSigma ∅ 0 p ↔ ComputablePred p := by
  rw [isSigma_zero_iff, ComputablePred.computable_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    refine ⟨b, computableIn_empty_oracle_iff.1 hb, funext fun x ↦ propext ?_⟩
    simpa using (heq x).symm
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb.computableIn, fun _ ↦ Iff.rfl⟩

/-- **Unrelativized Post's theorem at level `1`.** At the empty oracle, $\Delta^0_1$ membership
coincides with Mathlib's `ComputablePred`. -/
theorem isDelta_one_empty_iff_computablePred : IsDelta ∅ 1 p ↔ ComputablePred p :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_empty_iff_computablePred

/-- Every relative $\Sigma^0_1(Z)$ predicate is characterized by one-one reducibility to
`Z.jump`. -/
theorem isSigma_one_iff_oneOneReducible_jump :
    IsSigma Z 1 p ↔ OneOneReducible p (· ∈ Z.jump) := by
  refine ⟨IsSigma.oneOneReducible_jump, fun ⟨f, hf, _, heq⟩ ↦ ?_⟩
  exact (isSigma_one_jump.preimage hf.computableIn).of_eq fun x ↦ (heq x).symm

/-- Every relative $\Sigma^0_1(Z)$ predicate is characterized by many-one reducibility to
`Z.jump`. -/
theorem isSigma_one_iff_manyOneReducible_jump :
    IsSigma Z 1 p ↔ ManyOneReducible p (· ∈ Z.jump) := by
  refine ⟨fun h ↦ h.oneOneReducible_jump.to_many_one, fun ⟨f, hf, heq⟩ ↦ ?_⟩
  exact (isSigma_one_jump.preimage hf.computableIn).of_eq fun x ↦ (heq x).symm

end LevelOne

section LevelOneSets

variable {Z A : Set ℕ}

/-- Membership in `A : Set ℕ` is $\Sigma^0_0$ relative to `Z` if and only if `A` is Turing
reducible to `Z`. -/
theorem isSigma_zero_mem_iff_turingReducible :
    IsSigma Z 0 (· ∈ A) ↔ TuringReducible A.oracle Z.oracle := by
  rw [isSigma_zero_iff_computableIn_indicator, A.turingReducible_iff_computableIn_indicator]
  rfl

/-- Membership in `A : Set ℕ` is $\Delta^0_1$ relative to `Z` if and only if `A` is Turing
reducible to `Z`. -/
theorem isDelta_one_mem_iff_turingReducible :
    IsDelta Z 1 (· ∈ A) ↔ TuringReducible A.oracle Z.oracle :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_mem_iff_turingReducible

end LevelOneSets

end PaperLib.ArithmeticalHierarchy

/-! ### The relativized Limit Lemma on arbitrary `Primcodable` types -/

namespace PaperLib.Approximation

open TauCeti.Approximation

section ConvergesCombinators

variable {α β γ : Type*}

/-- Pointwise convergence of a family of approximations indexed by `γ` is equivalent to
convergence of the uncurried approximation on `γ × α`. -/
theorem forall_converges_iff_uncurry {F : ℕ → γ × α → β} {H : γ → α → β} :
    (∀ s : γ, Converges (fun t x ↦ F t (s, x)) (H s)) ↔ Converges F (fun p ↦ H p.1 p.2) := by
  simp only [converges_iff_eventually, Prod.forall]

end ConvergesCombinators

section LimitPrimcodable

variable {Z : Set ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- **Limit Lemma on `Primcodable` types, forward direction.** If a uniformly `Z`-computable
sequence `f : ℕ → α → β` converges pointwise to `g : α → β`, then `g` is computable in `Z.jump`.
No `[Inhabited β]` assumption is required. -/
theorem Converges.computableIn_jump_of_primcodable {f : ℕ → α → β} {g : α → β}
    (h : Converges f g) (hf : ComputableIn₂ {Z.oracle} f) :
    ComputableIn {Z.jump.oracle} g := by
  let fNat : ℕ → ℕ → ℕ := fun s n ↦ ((decode (α := α) n).map fun x ↦ encode (f s x)).getD 0
  let gNat : ℕ → ℕ := fun n ↦ ((decode (α := α) n).map fun x ↦ encode (g x)).getD 0
  have hfNat : ComputableIn₂ {Z.oracle} fNat := computableIn₂_encode_decode_getD hf
  have hconvNat : Converges fNat gNat := by
    apply converges_iff_eventually.2
    intro n
    cases e : decode (α := α) n with
    | none => exact Eventually.of_forall fun _ ↦ by simp [fNat, gNat, e]
    | some x =>
      exact (converges_iff_eventually.1 h x).mono fun _ hs ↦ by simp [fNat, gNat, e, hs]
  have hgNat : ComputableIn {Z.jump.oracle} gNat := hconvNat.computableIn_jump hfNat
  have hc : ComputableIn {Z.jump.oracle} (fun n : ℕ ↦ (decode (α := α) n).isSome) :=
    (Primrec.option_isSome.comp Primrec.decode).computableIn
  have hcond := Nat.RecursiveIn.cond hc (RecursiveIn.iff_nat.1 hgNat)
    (RecursiveIn.iff_nat.1 RecursiveIn.none)
  refine Nat.RecursiveIn.of_eq hcond fun n ↦ ?_
  cases e : decode (α := α) n <;> simp [gNat, e]

/-- **Limit Lemma on `Primcodable` types, approximation direction.** Every total function
`g : α → β` between `Primcodable` types that is computable in `Z.jump` is the pointwise limit of
a uniformly `Z`-computable sequence `f : ℕ → α → β` (with no `Inhabited β` assumption needed). -/
theorem exists_computableIn_converges_of_computableIn_jump_primcodable {g : α → β}
    (hg : ComputableIn {Z.jump.oracle} g) :
    ∃ f : ℕ → α → β, ComputableIn₂ {Z.oracle} f ∧ Converges f g := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨x₀⟩ := hα
    let b₀ : β := g x₀
    have hgNat : ComputableIn {Z.jump.oracle}
        (fun n : ℕ ↦ ((decode (α := α) n).map fun x ↦ encode (g x)).getD 0) :=
      computableIn_encode_decode_getD hg
    obtain ⟨fNat, hfNat, hconvNat⟩ := exists_computableIn_converges_of_computableIn_jump hgNat
    let f : ℕ → α → β := fun s x ↦ (decode (α := β) (fNat s (encode x))).getD b₀
    refine ⟨f, ?_, ?_⟩
    · have hpair : ComputableIn {Z.oracle} (fun p : ℕ × α ↦ (p.1, encode p.2)) :=
        ComputableIn.fst.pair (Primrec.encode.computableIn.comp ComputableIn.snd)
      have hdec : ComputableIn {Z.oracle} (fun m : ℕ ↦ (decode (α := β) m).getD b₀) :=
        (Computable.option_getD Computable.decode (Computable.const b₀)).computableIn
      exact hdec.comp (hfNat.comp hpair)
    · apply converges_iff_eventually.2
      intro x
      refine (converges_iff_eventually.1 hconvNat (encode x)).mono fun s hs ↦ ?_
      simp [f, hs, encodek]
  · have hEmpty : IsEmpty α := not_nonempty_iff.1 hα
    refine ⟨fun _ ↦ g, ?_, converges_const g⟩
    exact RecursiveIn.none.of_eq fun p ↦ (hEmpty.false p.2).elim

/-- **Relativized Limit Lemma on `Primcodable` types.** For any `Primcodable` types `α` and `β`,
a total function `g : α → β` is computable in `Z.jump` if and only if it is the pointwise limit
of a uniformly `Z`-computable sequence `f : ℕ → α → β`. -/
theorem computableIn_jump_iff_exists_converges_primcodable {g : α → β} :
    ComputableIn {Z.jump.oracle} g ↔
      ∃ f : ℕ → α → β, ComputableIn₂ {Z.oracle} f ∧ Converges f g :=
  ⟨exists_computableIn_converges_of_computableIn_jump_primcodable,
    fun ⟨_, hf, h⟩ ↦ Converges.computableIn_jump_of_primcodable h hf⟩

/-- **Relativized Limit Lemma for natural-valued functions on `Primcodable` domains.** -/
theorem computableIn_jump_iff_exists_converges_nat {g : α → ℕ} :
    ComputableIn {Z.jump.oracle} g ↔
      ∃ f : ℕ → α → ℕ, ComputableIn₂ {Z.oracle} f ∧ Converges f g :=
  computableIn_jump_iff_exists_converges_primcodable

/-- **Relativized Limit Lemma for Boolean-valued functions on `Primcodable` domains.** -/
theorem computableIn_jump_iff_exists_converges_bool {g : α → Bool} :
    ComputableIn {Z.jump.oracle} g ↔
      ∃ f : ℕ → α → Bool, ComputableIn₂ {Z.oracle} f ∧ Converges f g :=
  computableIn_jump_iff_exists_converges_primcodable

end LimitPrimcodable

end PaperLib.Approximation

/-! ### Shoenfield's limit characterization of $\Delta^0_2(Z)$ -/

namespace PaperLib.ArithmeticalHierarchy

open TauCeti.ArithmeticalHierarchy TauCeti.Approximation PaperLib.Approximation

section ShoenfieldDeltaTwo

variable {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}

private theorem isSigma_one_jump_of_isSigma_two (h : IsSigma Z 2 p) : IsSigma Z.jump 1 p := by
  classical
  obtain ⟨r, hr, heq⟩ := isSigma_succ_iff.1 h
  obtain ⟨k, hk, _, hred⟩ := (isSigma_not_iff.2 hr).oneOneReducible_jump
  have hmem : IsSigma Z.jump 0 (· ∈ Z.jump) :=
    isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl _)
  have hnmem : IsPi Z.jump 0 (fun n ↦ n ∉ Z.jump) :=
    isPi_zero_iff.2 (isSigma_not_iff.2 (isPi_zero_iff.2 hmem))
  have hrJ : IsPi Z.jump 0 r :=
    (hnmem.preimage hk.computableIn).of_eq fun a ↦ not_iff_comm.1 (hred a)
  exact isSigma_succ_iff.2 ⟨r, hrJ, heq⟩

private theorem isSigma_two_of_converges_bool {f : ℕ → α → Bool} {b : α → Bool}
    (hf : ComputableIn₂ {Z.oracle} f) (hconv : Converges f b) :
    IsSigma Z 2 (fun x ↦ b x = true) := by
  have hm : ComputableIn {Z.oracle} (fun q : (α × ℕ) × ℕ ↦ f (q.1.2 + q.2) q.1.1) :=
    hf.comp ((Primrec.nat_add.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd)).pair
      (ComputableIn.fst.comp ComputableIn.fst))
  have hr : IsSigma Z 0 (fun q : (α × ℕ) × ℕ ↦ f (q.1.2 + q.2) q.1.1 = true) :=
    isSigma_zero_iff.2 ⟨_, hm, fun _ ↦ Iff.rfl⟩
  have hq : IsPi Z 1 (fun a : α × ℕ ↦ ∀ t, f (a.2 + t) a.1 = true) :=
    isPi_succ_iff.2 ⟨_, hr, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hq, fun x ↦ ⟨fun hbx ↦ ?_, fun ⟨s₀, hs₀⟩ ↦ ?_⟩⟩
  · obtain ⟨s₀, hs₀⟩ := converges_iff_forall_exists.1 hconv x
    exact ⟨s₀, fun t ↦ (hs₀ (s₀ + t) (Nat.le_add_right s₀ t)).trans hbx⟩
  · obtain ⟨s₁, hs₁⟩ := converges_iff_forall_exists.1 hconv x
    exact (hs₁ (s₀ + s₁) (Nat.le_add_left s₁ s₀)).symm.trans (hs₀ s₁)

private theorem isDelta_two_of_converges_bool {f : ℕ → α → Bool} {b : α → Bool}
    (hf : ComputableIn₂ {Z.oracle} f) (hconv : Converges f b) :
    IsDelta Z 2 (fun x ↦ b x = true) := by
  have hpos : IsSigma Z 2 (fun x ↦ b x = true) := isSigma_two_of_converges_bool hf hconv
  have hfnot : ComputableIn₂ {Z.oracle} (fun s x ↦ !f s x) := Primrec.not.computableIn.comp hf
  have hneg : IsSigma Z 2 (fun x ↦ (!b x) = true) :=
    isSigma_two_of_converges_bool hfnot (PaperLib.Approximation.Converges.map hconv (!·))
  have hpi : IsPi Z 2 (fun x ↦ b x = true) :=
    isSigma_not_iff.1 (hneg.of_eq fun x ↦ by cases b x <;> simp)
  exact isDelta_iff.2 ⟨hpos, hpi⟩

/-- **Jump characterization of $\Delta^0_2(Z)$.** A predicate on any `Primcodable` type is
$\Delta^0_2$ relative to `Z` if and only if it is $\Sigma^0_0$ (computable) relative to `Z.jump`. -/
theorem isDelta_two_iff_isSigma_zero_jump : IsDelta Z 2 p ↔ IsSigma Z.jump 0 p := by
  constructor
  · intro h
    obtain ⟨hp, hnp⟩ := isDelta_iff.1 h
    have hpJ : IsSigma Z.jump 1 p := isSigma_one_jump_of_isSigma_two hp
    have hnpJ : IsPi Z.jump 1 p :=
      isSigma_not_iff.1 (isSigma_one_jump_of_isSigma_two (isSigma_not_iff.2 hnp))
    exact isDelta_one_iff_isSigma_zero.1 (isDelta_iff.2 ⟨hpJ, hnpJ⟩)
  · intro h
    obtain ⟨b, hb, heq⟩ := isSigma_zero_iff.1 h
    obtain ⟨f, hf, hconv⟩ := computableIn_jump_iff_exists_converges_bool.1 hb
    exact (isDelta_two_of_converges_bool hf hconv).of_eq heq

/-- **Shoenfield's Limit Characterization of $\Delta^0_2(Z)$ (indicator form).** A predicate `p`
on a `Primcodable` type is $\Delta^0_2(Z)$ if and only if its `{0, 1}`-valued indicator function is
the pointwise limit of a uniformly `Z`-computable sequence `f : ℕ → α → ℕ`. -/
theorem isDelta_two_iff_exists_converges_indicator :
    IsDelta Z 2 p ↔
      ∃ f : ℕ → α → ℕ, ComputableIn₂ {Z.oracle} f ∧ Converges f ({x | p x}.indicator 1) :=
  isDelta_two_iff_isSigma_zero_jump.trans
    (isSigma_zero_iff_computableIn_indicator.trans computableIn_jump_iff_exists_converges_nat)

/-- **Shoenfield's Limit Characterization of $\Delta^0_2(Z)$ (Boolean form).** A predicate `p` on
a `Primcodable` type is $\Delta^0_2(Z)$ if and only if it is represented by a Boolean function
`b : α → Bool` that is the pointwise limit of a uniformly `Z`-computable Boolean approximation
`f : ℕ → α → Bool`. -/
theorem isDelta_two_iff_exists_converges_bool :
    IsDelta Z 2 p ↔
      ∃ (f : ℕ → α → Bool) (b : α → Bool),
        ComputableIn₂ {Z.oracle} f ∧ Converges f b ∧ ∀ x, b x = true ↔ p x := by
  rw [isDelta_two_iff_isSigma_zero_jump, isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    obtain ⟨f, hf, hconv⟩ := computableIn_jump_iff_exists_converges_bool.1 hb
    exact ⟨f, b, hf, hconv, heq⟩
  · rintro ⟨f, b, hf, hconv, heq⟩
    exact ⟨b, Converges.computableIn_jump_of_primcodable hconv hf, heq⟩

end ShoenfieldDeltaTwo

section ShoenfieldDeltaTwoSets

variable {Z A : Set ℕ}

/-- **Post–Shoenfield characterization of $\Delta^0_2(Z)$ sets.** Membership in `A : Set ℕ` is
$\Delta^0_2$ relative to `Z` if and only if `A` is Turing reducible to `Z.jump`. -/
theorem isDelta_two_mem_iff_turingReducible_jump :
    IsDelta Z 2 (· ∈ A) ↔ TuringReducible A.oracle Z.jump.oracle :=
  isDelta_two_iff_isSigma_zero_jump.trans isSigma_zero_mem_iff_turingReducible

/-- **Unrelativized Shoenfield Limit Lemma for $\Delta^0_2$ sets.** Membership in `A : Set ℕ` is
$\Delta^0_2$ (at the empty oracle) if and only if `A.indicator 1` is the pointwise limit of a
uniformly computable sequence `f : ℕ → ℕ → ℕ`. -/
theorem isDelta_two_empty_mem_iff_exists_converges :
    IsDelta ∅ 2 (· ∈ A) ↔ ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ Converges f (A.indicator 1) := by
  rw [isDelta_two_iff_exists_converges_indicator]
  exact exists_congr fun f ↦ and_congr computableIn₂_empty_oracle_iff Iff.rfl

end ShoenfieldDeltaTwoSets

/-! ### Relativized Post's Hierarchy Theorem across all iterated jumps -/

section PostHierarchy

variable {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {p : α → Prop}

/-- **Base jump-shift equivalence for $\Sigma^0_2(Z)$.** A predicate is $\Sigma^0_2$ relative to
`Z` if and only if it is $\Sigma^0_1$ relative to `Z.jump`. -/
theorem isSigma_two_iff_isSigma_one_jump : IsSigma Z 2 p ↔ IsSigma Z.jump 1 p := by
  refine ⟨isSigma_one_jump_of_isSigma_two, fun h ↦ ?_⟩
  obtain ⟨q, hq, heq⟩ := isSigma_succ_iff.1 h
  have hq₂ : IsSigma Z 2 q :=
    (isDelta_iff.1 (isDelta_two_iff_isSigma_zero_jump.2 (isPi_zero_iff.1 hq))).1
  exact hq₂.exists_nat.of_eq fun x ↦ (heq x).symm

/-- **Jump-shift equivalence for $\Sigma^0_{n+2}(Z)$.** Passing from oracle `Z` to `Z.jump` lowers
the existential hierarchy level by one at every level `n + 2`. -/
theorem isSigma_add_two_iff_isSigma_jump : IsSigma Z (n + 2) p ↔ IsSigma Z.jump (n + 1) p := by
  induction n generalizing α with
  | zero => exact isSigma_two_iff_isSigma_one_jump
  | succ n ih =>
    rw [isSigma_succ_iff, isSigma_succ_iff]
    refine exists_congr fun q ↦ and_congr ?_ Iff.rfl
    rw [← isSigma_not_iff, ih, isSigma_not_iff]

/-- **Jump-shift equivalence for $\Pi^0_{n+2}(Z)$.** Passing from oracle `Z` to `Z.jump` lowers
the universal hierarchy level by one at every level `n + 2`. -/
theorem isPi_add_two_iff_isPi_jump : IsPi Z (n + 2) p ↔ IsPi Z.jump (n + 1) p := by
  rw [← isSigma_not_iff, isSigma_add_two_iff_isSigma_jump, isSigma_not_iff]

/-- **Jump-shift equivalence for $\Delta^0_{n+2}(Z)$.** Passing from oracle `Z` to `Z.jump` lowers
the $\Delta^0$ hierarchy level by one at every level `n + 2`. -/
theorem isDelta_add_two_iff_isDelta_jump : IsDelta Z (n + 2) p ↔ IsDelta Z.jump (n + 1) p := by
  rw [isDelta_iff, isDelta_iff, isSigma_add_two_iff_isSigma_jump, isPi_add_two_iff_isPi_jump]

/-- **Relativized Post's Theorem ($\Sigma^0_{n+1}$ jump reduction).** A predicate is
$\Sigma^0_{n+1}$ relative to `Z` if and only if it is $\Sigma^0_1$ relative to the $n$-th jump
`Set.jump^[n] Z`. -/
theorem isSigma_succ_iff_isSigma_one_iterate_jump :
    IsSigma Z (n + 1) p ↔ IsSigma (Set.jump^[n] Z) 1 p := by
  induction n generalizing Z with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact isSigma_add_two_iff_isSigma_jump.trans ih

/-- **Relativized Post's Theorem ($\Pi^0_{n+1}$ jump reduction).** A predicate is
$\Pi^0_{n+1}$ relative to `Z` if and only if it is $\Pi^0_1$ relative to `Set.jump^[n] Z`. -/
theorem isPi_succ_iff_isPi_one_iterate_jump :
    IsPi Z (n + 1) p ↔ IsPi (Set.jump^[n] Z) 1 p := by
  rw [← isSigma_not_iff, isSigma_succ_iff_isSigma_one_iterate_jump, isSigma_not_iff]

/-- **Relativized Post's Theorem ($\Delta^0_{n+1}$ computability in the $n$-th jump).** A
predicate is $\Delta^0_{n+1}$ relative to `Z` if and only if it is $\Sigma^0_0$ (decidable)
relative to `Set.jump^[n] Z`. -/
theorem isDelta_succ_iff_isSigma_zero_iterate_jump :
    IsDelta Z (n + 1) p ↔ IsSigma (Set.jump^[n] Z) 0 p := by
  rw [isDelta_iff, isSigma_succ_iff_isSigma_one_iterate_jump,
    isPi_succ_iff_isPi_one_iterate_jump, ← isDelta_iff, isDelta_one_iff_isSigma_zero]

/-- **Relativized Post's Theorem (partial-recursive domain form).** A predicate is
$\Sigma^0_{n+1}(Z)$ if and only if it is the domain of a partial function recursive in
`Set.jump^[n] Z`. -/
theorem isSigma_succ_iff_exists_recursiveIn_iterate_jump :
    IsSigma Z (n + 1) p ↔
      ∃ f : α →. ℕ, RecursiveIn {(Set.jump^[n] Z).oracle} f ∧ ∀ x, p x ↔ (f x).Dom :=
  isSigma_succ_iff_isSigma_one_iterate_jump.trans isSigma_one_iff_exists_recursiveIn_domain

/-- **Relativized Post's Theorem ($1$-completeness of $Z^{(n+1)}$).** A predicate is
$\Sigma^0_{n+1}(Z)$ if and only if it is one-one reducible to `Set.jump^[n + 1] Z`. -/
theorem isSigma_succ_iff_oneOneReducible_iterate_jump :
    IsSigma Z (n + 1) p ↔ OneOneReducible p (· ∈ Set.jump^[n + 1] Z) := by
  rw [Function.iterate_succ_apply']
  exact isSigma_succ_iff_isSigma_one_iterate_jump.trans isSigma_one_iff_oneOneReducible_jump

/-- **Relativized Post's Theorem ($m$-completeness of $Z^{(n+1)}$).** A predicate is
$\Sigma^0_{n+1}(Z)$ if and only if it is many-one reducible to `Set.jump^[n + 1] Z`. -/
theorem isSigma_succ_iff_manyOneReducible_iterate_jump :
    IsSigma Z (n + 1) p ↔ ManyOneReducible p (· ∈ Set.jump^[n + 1] Z) := by
  rw [Function.iterate_succ_apply']
  exact isSigma_succ_iff_isSigma_one_iterate_jump.trans isSigma_one_iff_manyOneReducible_jump

end PostHierarchy

section PostHierarchySetsAndStrictness

/-- **Relativized Post's Theorem for $\Delta^0_{n+1}(Z)$ sets.** Membership in `A : Set ℕ` is
$\Delta^0_{n+1}(Z)$ if and only if `A` is Turing reducible to `Set.jump^[n] Z`. -/
theorem isDelta_succ_mem_iff_turingReducible_iterate_jump {Z A : Set ℕ} {n : ℕ} :
    IsDelta Z (n + 1) (· ∈ A) ↔ TuringReducible A.oracle (Set.jump^[n] Z).oracle :=
  isDelta_succ_iff_isSigma_zero_iterate_jump.trans isSigma_zero_mem_iff_turingReducible

/-- The $(n + 1)$-st Turing jump `Set.jump^[n + 1] Z` belongs to $\Sigma^0_{n+1}(Z)$. -/
theorem isSigma_succ_mem_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsSigma Z (n + 1) (· ∈ Set.jump^[n + 1] Z) :=
  isSigma_succ_iff_oneOneReducible_iterate_jump.2 (oneOneReducible_refl _)

/-- **Strictness of $\Delta^0_{n+1}(Z)$ below $\Sigma^0_{n+1}(Z)$.** The $(n + 1)$-st Turing jump
`Set.jump^[n + 1] Z` does not belong to $\Delta^0_{n+1}(Z)$. -/
theorem not_isDelta_succ_mem_iterate_jump (Z : Set ℕ) (n : ℕ) :
    ¬ IsDelta Z (n + 1) (· ∈ Set.jump^[n + 1] Z) := by
  intro h
  have hT : TuringReducible (Set.jump^[n + 1] Z).oracle (Set.jump^[n] Z).oracle :=
    isDelta_succ_mem_iff_turingReducible_iterate_jump.1 h
  exact Nat.not_succ_le_self n ((Set.turingReducible_iterate_jump_iff Z).1 hT)

/-- **Strict separation of $\Sigma^0_{n+1}(Z)$ and $\Pi^0_{n+1}(Z)$.** The $(n + 1)$-st Turing
jump `Set.jump^[n + 1] Z` does not belong to $\Pi^0_{n+1}(Z)$. -/
theorem not_isPi_succ_mem_iterate_jump (Z : Set ℕ) (n : ℕ) :
    ¬ IsPi Z (n + 1) (· ∈ Set.jump^[n + 1] Z) := fun hPi ↦
  not_isDelta_succ_mem_iterate_jump Z n
    (isDelta_iff.2 ⟨isSigma_succ_mem_iterate_jump Z n, hPi⟩)

/-- **Strictness of the arithmetical hierarchy across levels.** For every `m ≤ n`, the $(n + 1)$-st
Turing jump `Set.jump^[n + 1] Z` does not belong to $\Sigma^0_m(Z)$. -/
theorem not_isSigma_mem_iterate_jump_of_le {Z : Set ℕ} {m n : ℕ} (h : m ≤ n) :
    ¬ IsSigma Z m (· ∈ Set.jump^[n + 1] Z) := fun hm ↦
  not_isDelta_succ_mem_iterate_jump Z n (hm.of_le h).delta_succ

/-- For every `m ≤ n`, the $(n + 1)$-st Turing jump `Set.jump^[n + 1] Z` does not belong to
$\Pi^0_m(Z)$. -/
theorem not_isPi_mem_iterate_jump_of_le {Z : Set ℕ} {m n : ℕ} (h : m ≤ n) :
    ¬ IsPi Z m (· ∈ Set.jump^[n + 1] Z) := fun hm ↦
  not_isDelta_succ_mem_iterate_jump Z n (hm.of_le h).delta_succ

/-- **Strict containment of $\Sigma^0_{n+1}(Z) \cup \Pi^0_{n+1}(Z)$ inside $\Delta^0_{n+2}(Z)$.**
For every `Z` and `n`, the parity join `(Set.jump^[n + 1] Z).join (Set.jump^[n + 1] Z)ᶜ` belongs to
$\Delta^0_{n+2}(Z)$ while belonging to neither $\Sigma^0_{n+1}(Z)$ nor $\Pi^0_{n+1}(Z)$. -/
theorem exists_isDelta_add_two_and_not_isSigma_and_not_isPi (Z : Set ℕ) (n : ℕ) :
    ∃ A : Set ℕ, IsDelta Z (n + 2) (· ∈ A) ∧
      ¬ IsSigma Z (n + 1) (· ∈ A) ∧ ¬ IsPi Z (n + 1) (· ∈ A) := by
  let W := Set.jump^[n + 1] Z
  refine ⟨W.join Wᶜ, ?_, ?_, ?_⟩
  · rw [isDelta_succ_mem_iff_turingReducible_iterate_jump, Set.join_turingReducible_iff]
    exact ⟨TuringReducible.refl _, Set.turingReducible_compl W⟩
  · intro hS
    have hodd : ComputableIn {Z.oracle} (fun x : ℕ ↦ 2 * x + 1) :=
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).computableIn
    have hWc : IsSigma Z (n + 1) (· ∉ W) :=
      (hS.preimage hodd).of_eq fun x ↦ Set.two_mul_add_one_mem_join
    exact not_isPi_succ_mem_iterate_jump Z n (isSigma_not_iff.1 hWc)
  · intro hP
    have heven : ComputableIn {Z.oracle} (fun x : ℕ ↦ 2 * x) :=
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn
    have hW : IsPi Z (n + 1) (· ∈ W) :=
      (hP.preimage heven).of_eq fun x ↦ Set.two_mul_mem_join
    exact not_isPi_succ_mem_iterate_jump Z n hW

end PostHierarchySetsAndStrictness

end PaperLib.ArithmeticalHierarchy

/-! ### Iterated multi-stage limit approximations and the iterated Shoenfield Limit Theorem -/

namespace PaperLib.Approximation

open TauCeti.Approximation

/-- The type of $n$-stage parameter vectors: `Unit` at stage depth `0` and `ℕ × StageParams n` at
stage depth `n + 1`. -/
@[expose] def StageParams : ℕ → Type
  | 0 => Unit
  | n + 1 => ℕ × StageParams n

/-- At depth `0`, `StageParams 0` is `Unit`. -/
theorem stageParams_zero : StageParams 0 = Unit :=
  rfl

/-- At depth `n + 1`, `StageParams (n + 1)` is `ℕ × StageParams n`. -/
theorem stageParams_succ (n : ℕ) : StageParams (n + 1) = (ℕ × StageParams n) :=
  rfl

/-- Canonical default stage vector `(0, …, 0, ())` at every depth `n`. -/
instance instInhabitedStageParams (n : ℕ) : Inhabited (StageParams n) :=
  match n with
  | 0 => inferInstanceAs (Inhabited Unit)
  | n + 1 =>
    let _ : Inhabited (StageParams n) := instInhabitedStageParams n
    inferInstanceAs (Inhabited (ℕ × StageParams n))

/-- Every `StageParams n` is `Primcodable` via nested natural-number pairing over `Unit`. -/
instance instPrimcodableStageParams (n : ℕ) : Primcodable (StageParams n) :=
  match n with
  | 0 => inferInstanceAs (Primcodable Unit)
  | n + 1 =>
    let _ : Primcodable (StageParams n) := instPrimcodableStageParams n
    inferInstanceAs (Primcodable (ℕ × StageParams n))

/-- Iterated $n$-stage pointwise convergence of `f : StageParams n → α → β` to `g : α → β`. At
depth `0`, `f ()` agrees pointwise with `g`; at depth `n + 1`, there exists an intermediate
sequence `h : ℕ → α → β` such that each slice `t ↦ f (s, t)` $n$-converges to `h s` and `h`
converges pointwise to `g`. -/
def IterConverges : (n : ℕ) → {α β : Type*} → (StageParams n → α → β) → (α → β) → Prop
  | 0, _, _, f, g => ∀ x, f () x = g x
  | n + 1, α, β, f, g =>
    ∃ h : ℕ → α → β, (∀ s, IterConverges n (fun t x ↦ f (s, t) x) (h s)) ∧ Converges h g

section IterConvergesBasic

variable {n : ℕ} {α β γ : Type*}

/-- Unfolding `IterConverges` at depth `0`: `f ()` agrees pointwise with `g`. -/
@[grind =]
theorem iterConverges_zero_iff {f : StageParams 0 → α → β} {g : α → β} :
    IterConverges 0 f g ↔ ∀ x, f () x = g x :=
  Iff.rfl

/-- Unfolding `IterConverges` at depth `n + 1`. -/
theorem iterConverges_succ_iff {f : StageParams (n + 1) → α → β} {g : α → β} :
    IterConverges (n + 1) f g ↔
      ∃ h : ℕ → α → β, (∀ s, IterConverges n (fun t x ↦ f (s, t) x) (h s)) ∧ Converges h g :=
  Iff.rfl

/-- A stage-independent sequence $n$-converges to its constant value at every depth `n`. -/
@[simp]
theorem iterConverges_const (n : ℕ) (g : α → β) : IterConverges n (fun _ ↦ g) g := by
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih => exact ⟨fun _ ↦ g, fun _ ↦ ih, converges_const g⟩

/-- At depth `1`, `IterConverges 1 f g` is ordinary single-stage convergence `Converges`. -/
theorem iterConverges_one_iff {f : StageParams 1 → α → β} {g : α → β} :
    IterConverges 1 f g ↔ Converges (fun s x ↦ f (s, ()) x) g := by
  rw [iterConverges_succ_iff]
  constructor
  · rintro ⟨h, hh, hconv⟩
    have heq : h = fun s x ↦ f (s, ()) x :=
      funext fun s ↦ funext fun x ↦ ((iterConverges_zero_iff.1 (hh s)) x).symm
    exact heq ▸ hconv
  · intro hconv
    exact ⟨fun s x ↦ f (s, ()) x, fun _ _ ↦ rfl, hconv⟩

/-- **Uniqueness of iterated limits.** An $n$-stage approximation has at most one limit. -/
theorem IterConverges.unique {f : StageParams n → α → β} {g g' : α → β}
    (h : IterConverges n f g) (h' : IterConverges n f g') : g = g' := by
  induction n generalizing g g' with
  | zero =>
    exact funext fun x ↦ (iterConverges_zero_iff.1 h x).symm.trans (iterConverges_zero_iff.1 h' x)
  | succ n ih =>
    obtain ⟨k, hk, hconv⟩ := iterConverges_succ_iff.1 h
    obtain ⟨k', hk', hconv'⟩ := iterConverges_succ_iff.1 h'
    have hkk : k = k' := funext fun s ↦ ih (hk s) (hk' s)
    exact hconv.unique (hkk ▸ hconv')

/-- Iterated convergence is preserved under postcomposition with any function `φ : β → γ`. -/
theorem IterConverges.map {f : StageParams n → α → β} {g : α → β}
    (h : IterConverges n f g) (φ : β → γ) :
    IterConverges n (fun t x ↦ φ (f t x)) (fun x ↦ φ (g x)) := by
  induction n generalizing g with
  | zero => exact iterConverges_zero_iff.2 fun x ↦ congrArg φ (iterConverges_zero_iff.1 h x)
  | succ n ih =>
    obtain ⟨k, hk, hconv⟩ := iterConverges_succ_iff.1 h
    exact iterConverges_succ_iff.2
      ⟨fun s x ↦ φ (k s x), fun s ↦ ih (hk s), Converges.map hconv φ⟩

private theorem iterConverges_mem_range {f : StageParams n → α → γ} {h : α → γ}
    (hf : IterConverges n f h) {φ : β → γ} (hr : ∀ t x, f t x ∈ Set.range φ) :
    ∀ x, h x ∈ Set.range φ := by
  induction n generalizing h with
  | zero => exact fun x ↦ iterConverges_zero_iff.1 hf x ▸ hr () x
  | succ n ih =>
    obtain ⟨k, hk, hconv⟩ := iterConverges_succ_iff.1 hf
    intro x
    obtain ⟨s₀, hs₀⟩ := converges_iff_forall_exists.1 hconv x
    exact hs₀ s₀ le_rfl ▸ ih (hk s₀) (fun t y ↦ hr (s₀, t) y) x

/-- Postcomposing with an injective map `φ : β → γ` reflects and preserves $n$-stage iterated
convergence. -/
theorem iterConverges_map_iff_of_injective {f : StageParams n → α → β} {g : α → β} {φ : β → γ}
    (hφ : Function.Injective φ) :
    IterConverges n (fun t x ↦ φ (f t x)) (fun x ↦ φ (g x)) ↔ IterConverges n f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ⟩
  induction n generalizing g with
  | zero => exact iterConverges_zero_iff.2 fun x ↦ hφ (iterConverges_zero_iff.1 h x)
  | succ n ih =>
    classical
    obtain ⟨k', hk', hconv'⟩ := iterConverges_succ_iff.1 h
    have hmem : ∀ s x, ∃ b, φ b = k' s x := fun s x ↦
      iterConverges_mem_range (hk' s) (fun t y ↦ ⟨f (s, t) y, rfl⟩) x
    choose k hk using hmem
    have hk_eq : k' = fun s x ↦ φ (k s x) := funext fun s ↦ funext fun x ↦ (hk s x).symm
    subst hk_eq
    exact iterConverges_succ_iff.2
      ⟨k, fun s ↦ ih (hk' s), (converges_map_iff_of_injective hφ).1 hconv'⟩

/-- **Parameter commutation for iterated convergence.** A family of $n$-stage approximations
indexed by an external parameter `s : γ` converges for every `s` if and only if the uncurried
approximation on `γ × α` $n$-converges. -/
theorem forall_iterConverges_iff_uncurry {F : StageParams n → γ × α → β} {H : γ → α → β} :
    (∀ s : γ, IterConverges n (fun t x ↦ F t (s, x)) (H s)) ↔
      IterConverges n F (fun p ↦ H p.1 p.2) := by
  classical
  induction n generalizing α γ with
  | zero => simp only [iterConverges_zero_iff, Prod.forall]
  | succ n ih =>
    rw [iterConverges_succ_iff]
    constructor
    · intro h
      choose k hk_iter hk_conv using fun s ↦ iterConverges_succ_iff.1 (h s)
      refine ⟨fun m p ↦ k p.1 m p.2, fun m ↦ ?_, forall_converges_iff_uncurry.1 hk_conv⟩
      exact (ih (F := fun t p ↦ F (m, t) p) (H := fun s x ↦ k s m x)).1 fun s ↦ hk_iter s m
    · rintro ⟨K, hK_iter, hK_conv⟩ s
      refine iterConverges_succ_iff.2 ⟨fun m x ↦ K m (s, x), fun m ↦ ?_,
        (forall_converges_iff_uncurry.2 hK_conv) s⟩
      exact ((ih (F := fun t p ↦ F (m, t) p) (H := fun c x ↦ K m (c, x))).2 (hK_iter m)) s

/-- Non-tautology witness on `ℕ`: the constant zero approximation does not $n$-converge to the
constant one function at any depth `n`. -/
theorem exists_not_iterConverges_nat (n : ℕ) :
    ∃ f : StageParams n → ℕ → ℕ, ¬ IterConverges n f (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩
  have heq := (iterConverges_const n (fun _ : ℕ ↦ (0 : ℕ))).unique h
  exact absurd (congrFun heq 0) (by decide)

/-- Divergence witness on `ℕ`: at every positive depth `n + 1`, parity oscillation in the outer
stage `s` admits no iterated limit `g : ℕ → ℕ`. -/
theorem exists_forall_not_iterConverges_succ (n : ℕ) :
    ∃ f : StageParams (n + 1) → ℕ → ℕ, ∀ g : ℕ → ℕ, ¬ IterConverges (n + 1) f g := by
  refine ⟨fun st _ ↦ st.1 % 2, fun g h ↦ ?_⟩
  obtain ⟨k, hk, hconv⟩ := iterConverges_succ_iff.1 h
  have hk_eq : ∀ s, k s = fun _ ↦ s % 2 := fun s ↦
    (hk s).unique (iterConverges_const n (fun _ : ℕ ↦ s % 2))
  obtain ⟨s₀, hs₀⟩ := converges_iff_forall_exists.1 hconv 0
  have h₀ : (2 * s₀) % 2 = g 0 := by
    simpa [hk_eq] using hs₀ (2 * s₀) (by omega)
  have h₁ : (2 * s₀ + 1) % 2 = g 0 := by
    simpa [hk_eq] using hs₀ (2 * s₀ + 1) (by omega)
  omega

end IterConvergesBasic

section IteratedLimitTheorem

variable {Z : Set ℕ} {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-- **Iterated Shoenfield Limit Theorem, forward direction.** If `f : StageParams n → α → β` is
uniformly computable in `Z` and $n$-converges to `g : α → β`, then `g` is computable in the
$n$-th jump `Set.jump^[n] Z`. No `[Inhabited β]` hypothesis is required. -/
theorem IterConverges.computableIn_iterate_jump {f : StageParams n → α → β} {g : α → β}
    (h : IterConverges n f g) (hf : ComputableIn₂ {Z.oracle} f) :
    ComputableIn {(Set.jump^[n] Z).oracle} g := by
  induction n generalizing α with
  | zero =>
    have hf₀ : ComputableIn {Z.oracle} (fun x ↦ f () x) :=
      hf.comp ((ComputableIn.const ()).pair ComputableIn.id)
    exact RecursiveIn.of_eq hf₀ fun x ↦ congrArg Part.some (iterConverges_zero_iff.1 h x)
  | succ n ih =>
    obtain ⟨k, hk, hconv⟩ := iterConverges_succ_iff.1 h
    let F : StageParams n → ℕ × α → β := fun t p ↦ f (p.1, t) p.2
    have hF_iter : IterConverges n F (fun p ↦ k p.1 p.2) :=
      forall_iterConverges_iff_uncurry.1 hk
    have hperm : ComputableIn {Z.oracle}
        (fun q : StageParams n × (ℕ × α) ↦ (((q.2.1, q.1) : StageParams (n + 1)), q.2.2)) :=
      ((ComputableIn.fst.comp ComputableIn.snd).pair ComputableIn.fst).pair
        (ComputableIn.snd.comp ComputableIn.snd)
    have hF_comp : ComputableIn₂ {Z.oracle} F := hf.comp hperm
    have hk_comp : ComputableIn₂ {(Set.jump^[n] Z).oracle} k := ih hF_iter hF_comp
    rw [Function.iterate_succ_apply']
    exact Converges.computableIn_jump_of_primcodable hconv hk_comp

/-- **Iterated Shoenfield Limit Theorem, approximation direction.** Every total function
`g : α → β` between `Primcodable` types that is computable in `Set.jump^[n] Z` is the $n$-stage
iterated limit of a uniformly `Z`-computable family `f : StageParams n → α → β`. -/
theorem exists_computableIn_iterConverges_of_computableIn_iterate_jump {g : α → β}
    (hg : ComputableIn {(Set.jump^[n] Z).oracle} g) :
    ∃ f : StageParams n → α → β, ComputableIn₂ {Z.oracle} f ∧ IterConverges n f g := by
  induction n generalizing α with
  | zero =>
    exact ⟨fun _ ↦ g, hg.comp ComputableIn.snd, iterConverges_const 0 g⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hg
    obtain ⟨k, hk_comp, hconv⟩ :=
      exists_computableIn_converges_of_computableIn_jump_primcodable hg
    obtain ⟨F, hF_comp, hF_iter⟩ := ih (g := fun p : ℕ × α ↦ k p.1 p.2) hk_comp
    let f : StageParams (n + 1) → α → β := fun st x ↦ F st.2 (st.1, x)
    have hperm : ComputableIn {Z.oracle}
        (fun q : StageParams (n + 1) × α ↦ (q.1.2, (q.1.1, q.2))) :=
      (ComputableIn.snd.comp ComputableIn.fst).pair
        ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)
    exact ⟨f, hF_comp.comp hperm,
      iterConverges_succ_iff.2 ⟨k, forall_iterConverges_iff_uncurry.2 hF_iter, hconv⟩⟩

/-- **Iterated Shoenfield Limit Theorem.** For any `Primcodable` types `α` and `β`, a total
function `g : α → β` is computable in `Set.jump^[n] Z` if and only if it is the $n$-stage iterated
limit of a uniformly `Z`-computable family `f : StageParams n → α → β`. -/
theorem computableIn_iterate_jump_iff_exists_iterConverges {g : α → β} :
    ComputableIn {(Set.jump^[n] Z).oracle} g ↔
      ∃ f : StageParams n → α → β, ComputableIn₂ {Z.oracle} f ∧ IterConverges n f g :=
  ⟨exists_computableIn_iterConverges_of_computableIn_iterate_jump,
    fun ⟨_, hf, h⟩ ↦ h.computableIn_iterate_jump hf⟩

/-- **Iterated Shoenfield Limit Theorem for natural-valued functions.** -/
theorem computableIn_iterate_jump_iff_exists_iterConverges_nat {g : α → ℕ} :
    ComputableIn {(Set.jump^[n] Z).oracle} g ↔
      ∃ f : StageParams n → α → ℕ, ComputableIn₂ {Z.oracle} f ∧ IterConverges n f g :=
  computableIn_iterate_jump_iff_exists_iterConverges

/-- **Iterated Shoenfield Limit Theorem for Boolean-valued functions.** -/
theorem computableIn_iterate_jump_iff_exists_iterConverges_bool {g : α → Bool} :
    ComputableIn {(Set.jump^[n] Z).oracle} g ↔
      ∃ f : StageParams n → α → Bool, ComputableIn₂ {Z.oracle} f ∧ IterConverges n f g :=
  computableIn_iterate_jump_iff_exists_iterConverges

end IteratedLimitTheorem

section IteratedLimitSets

/-- **Iterated Shoenfield Limit Theorem for sets.** A set `A : Set ℕ` is Turing reducible to
`Set.jump^[n] Z` if and only if its `{0, 1}`-valued indicator function is the $n$-stage iterated
limit of a uniformly `Z`-computable family `f : StageParams n → ℕ → ℕ`. -/
theorem turingReducible_iterate_jump_iff_exists_iterConverges {Z A : Set ℕ} {n : ℕ} :
    TuringReducible A.oracle (Set.jump^[n] Z).oracle ↔
      ∃ f : StageParams n → ℕ → ℕ,
        ComputableIn₂ {Z.oracle} f ∧ IterConverges n f (A.indicator 1) := by
  rw [A.turingReducible_iff_computableIn_indicator,
    computableIn_iterate_jump_iff_exists_iterConverges_nat]

/-- **Active $n$-stage approximation witness for $Z^{(n)}$.** For every `Z` and `n`, the
indicator function `(Set.jump^[n] Z).indicator 1` admits a uniformly `Z`-computable $n$-stage
iterated approximation. -/
theorem exists_computableIn_iterConverges_iterate_jump (Z : Set ℕ) (n : ℕ) :
    ∃ f : StageParams n → ℕ → ℕ,
      ComputableIn₂ {Z.oracle} f ∧ IterConverges n f ((Set.jump^[n] Z).indicator 1) :=
  turingReducible_iterate_jump_iff_exists_iterConverges.1 (TuringReducible.refl _)

/-- **Strictness of stage depth for computable iterated approximations.** For every `Z` and `n`,
`(Set.jump^[n + 1] Z).indicator 1` has a uniformly `Z`-computable $(n + 1)$-stage iterated
approximation, whereas no uniformly `Z`-computable $n$-stage approximation $n$-converges to it. -/
theorem not_exists_computableIn_iterConverges_iterate_jump_succ (Z : Set ℕ) (n : ℕ) :
    ¬ ∃ f : StageParams n → ℕ → ℕ,
      ComputableIn₂ {Z.oracle} f ∧ IterConverges n f ((Set.jump^[n + 1] Z).indicator 1) := by
  intro h
  have hT : TuringReducible (Set.jump^[n + 1] Z).oracle (Set.jump^[n] Z).oracle :=
    turingReducible_iterate_jump_iff_exists_iterConverges.2 h
  exact Nat.not_succ_le_self n ((Set.turingReducible_iterate_jump_iff Z).1 hT)

end IteratedLimitSets

end PaperLib.Approximation

namespace PaperLib.ArithmeticalHierarchy

open TauCeti.ArithmeticalHierarchy TauCeti.Approximation PaperLib.Approximation

section IteratedDeltaCharacterization

variable {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {p : α → Prop}

/-- **Iterated Shoenfield Limit Characterization of $\Delta^0_{n+1}(Z)$ (indicator form).** A
predicate `p` on any `Primcodable` type is $\Delta^0_{n+1}$ relative to `Z` if and only if its
`{0, 1}`-valued indicator function is the $n$-stage iterated limit of a uniformly `Z`-computable
family `f : StageParams n → α → ℕ`. -/
theorem isDelta_succ_iff_exists_iterConverges_indicator :
    IsDelta Z (n + 1) p ↔
      ∃ f : StageParams n → α → ℕ,
        ComputableIn₂ {Z.oracle} f ∧ IterConverges n f ({x | p x}.indicator 1) :=
  isDelta_succ_iff_isSigma_zero_iterate_jump.trans
    (isSigma_zero_iff_computableIn_indicator.trans
      computableIn_iterate_jump_iff_exists_iterConverges_nat)

/-- **Iterated Shoenfield Limit Characterization of $\Delta^0_{n+1}(Z)$ (Boolean form).** A
predicate `p` on any `Primcodable` type is $\Delta^0_{n+1}$ relative to `Z` if and only if it is
represented by a Boolean function `b : α → Bool` that is the $n$-stage iterated limit of a
uniformly `Z`-computable family `f : StageParams n → α → Bool`. -/
theorem isDelta_succ_iff_exists_iterConverges_bool :
    IsDelta Z (n + 1) p ↔
      ∃ (f : StageParams n → α → Bool) (b : α → Bool),
        ComputableIn₂ {Z.oracle} f ∧ IterConverges n f b ∧ ∀ x, b x = true ↔ p x := by
  rw [isDelta_succ_iff_isSigma_zero_iterate_jump, isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    obtain ⟨f, hf, hconv⟩ := computableIn_iterate_jump_iff_exists_iterConverges_bool.1 hb
    exact ⟨f, b, hf, hconv, heq⟩
  · rintro ⟨f, b, hf, hconv, heq⟩
    exact ⟨b, hconv.computableIn_iterate_jump hf, heq⟩

end IteratedDeltaCharacterization

end PaperLib.ArithmeticalHierarchy
