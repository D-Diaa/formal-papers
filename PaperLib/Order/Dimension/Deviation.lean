module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.OrderIsoNat

/-!
# Order Deviation of Preorders and Modular Lattices

This module develops the Gabriel–Rentschler / Gordon–Robson transfinite ordinal deviation of
preorders and closed intervals (`PaperLib.Order.HasIntervalDeviationLe`,
`PaperLib.Order.HasDeviationLe`, `PaperLib.Order.intervalDeviation`, `PaperLib.Order.deviation`),
together with its invariance properties, modular lattice splitting, finite Goldie dimension for
compactly generated modular lattices, critical minimal-deviation element existence, and concrete
`[Nontrivial]` witnesses.

## Main declarations

- `PaperLib.Order.HasIntervalDeviationLe`, `PaperLib.Order.HasDeviationLe`,
  `PaperLib.Order.HasIntervalDeviation`, `PaperLib.Order.HasDeviation`: predicates asserting that
  a closed interval or preorder has deviation at most `o : WithBot Ordinal.{w}` (where `⊥` encodes
  `¬ (a < b)` and `0` encodes descending chain condition), or admits some ordinal deviation.
- `PaperLib.Order.intervalDeviation`, `PaperLib.Order.deviation`: `WithBot (WithTop Ordinal.{u})`-
  valued minimal deviation of an interval `[a, b]` or preorder `P`, taking `⊥` when no strict
  relation exists and `⊤` when no ordinal deviation exists.
- `PaperLib.Order.hasIntervalDeviationLe_coe_iff_forall_eventually`,
  `PaperLib.Order.hasDeviationLe_coe_iff_forall_eventually`: tail stabilization along antitone
  sequences.
- `PaperLib.Order.hasDeviationLe_iff_hasIntervalDeviationLe_bot_top`,
  `PaperLib.Order.deviation_eq_intervalDeviation_bot_top`: bounded-order bridge between global and
  `[⊥, ⊤]` deviation.
- `PaperLib.Order.hasIntervalDeviationLe_lift_iff`, `PaperLib.Order.hasDeviationLe_lift_iff`,
  `PaperLib.Order.hasIntervalDeviation_of_hasIntervalDeviationLe`,
  `PaperLib.Order.hasDeviation_of_hasDeviationLe`: universe-lift invariance and cardinality
  stabilization into the host universe.
- `PaperLib.Order.hasDeviationLe_zero_iff_wellFoundedLT`,
  `PaperLib.Order.hasIntervalDeviationLe_iff_hasDeviationLe_Icc`,
  `PaperLib.Order.intervalDeviation_eq_deviation_Icc`: equivalence of deviation `≤ 0` with
  well-foundedness of `<` and interval subtype equivalence.
- `PaperLib.OrderEmbedding.hasIntervalDeviationLe`, `PaperLib.OrderEmbedding.hasDeviationLe`,
  `PaperLib.OrderEmbedding.deviation_le`, `PaperLib.OrderIso.deviation_eq`: monotonicity and
  invariance under order embeddings and order isomorphisms.
- `PaperLib.IsModularLattice.hasIntervalDeviationLe_iff_of_le`,
  `PaperLib.IsModularLattice.intervalDeviation_eq_max`: modular lattice splitting of interval
  deviation across an intermediate point.
- `PaperLib.IsModularLattice.not_exists_iSupIndep_nat_of_hasIntervalDeviationLe`,
  `PaperLib.IsModularLattice.not_exists_iSupIndep_nat_of_hasDeviation`,
  `PaperLib.IsModularLattice.finite_of_iSupIndep_of_hasDeviation`: finite Goldie dimension in
  compactly generated modular lattices with deviation.
- `PaperLib.Order.exists_critical_of_hasDeviation`,
  `PaperLib.Order.exists_critical_intervalDeviation_of_hasDeviation`: existence of critical
  nonzero elements of minimal interval deviation in nontrivial bounded posets with deviation.
- `PaperLib.Order.deviation_punit`, `PaperLib.Order.deviation_bool`,
  `PaperLib.Order.deviation_nat`, `PaperLib.Order.deviation_int`,
  `PaperLib.Order.not_hasDeviation_rat`, `PaperLib.Order.deviation_rat`,
  `PaperLib.Order.not_hasDeviation_set_nat`, `PaperLib.Order.deviation_set_nat`: concrete
  witnesses realizing `⊥`, `0`, `1`, and `⊤`.
-/

public section

universe u v w

namespace PaperLib

namespace Order

section Definitions

/-- Predicate asserting that the interval `[a, b]` in a preorder `P` has Gabriel–Rentschler /
Gordon–Robson deviation at most `o : WithBot Ordinal.{w}`. At `⊥` this means `¬ (a < b)`; at an
ordinal `α` it means every antitone sequence in `[a, b]` admits a step `(f (n + 1), f n)` of
deviation strictly less than `α`. -/
@[expose]
def HasIntervalDeviationLe (P : Type u) [Preorder P] :
    WithBot Ordinal.{w} → P → P → Prop
  | ⊥, a, b => ¬ (a < b)
  | (α : Ordinal.{w}), a, b =>
    Ordinal.lt_wf.fix (motive := fun _ ↦ P → P → Prop)
      (fun _ ih a b ↦
        ∀ f : ℕ → P, (∀ n, a ≤ f n ∧ f n ≤ b) → Antitone f →
          ∃ n : ℕ, (¬ (f (n + 1) < f n)) ∨
            ∃ (β : Ordinal.{w}) (h : β < _), ih β h (f (n + 1)) (f n))
      α a b

/-- Predicate asserting that a preorder `P` has global deviation at most `o : WithBot Ordinal.{w}`.
At `⊥` this means no strict relation `a < b` exists in `P`; at an ordinal `α` it means every
antitone sequence in `P` admits a step `(f (n + 1), f n)` of interval deviation strictly less
than `α`. -/
@[expose]
def HasDeviationLe (P : Type u) [Preorder P] : WithBot Ordinal.{w} → Prop
  | ⊥ => ∀ a b : P, ¬ (a < b)
  | (α : Ordinal.{w}) =>
    ∀ f : ℕ → P, Antitone f →
      ∃ n : ℕ, ∃ o : WithBot Ordinal.{w}, o < (α : WithBot Ordinal.{w}) ∧
        HasIntervalDeviationLe P o (f (n + 1)) (f n)

/-- Predicate asserting that the interval `[a, b]` in a preorder `P` has ordinal deviation. -/
@[expose]
def HasIntervalDeviation (P : Type u) [Preorder P] (a b : P) : Prop :=
  ∃ o : WithBot Ordinal.{u}, HasIntervalDeviationLe P o a b

/-- Predicate asserting that a preorder `P` has ordinal deviation. -/
@[expose]
def HasDeviation (P : Type u) [Preorder P] : Prop :=
  ∃ o : WithBot Ordinal.{u}, HasDeviationLe P o

/-- The Gabriel–Rentschler / Gordon–Robson deviation of an interval `[a, b]` in a preorder `P`,
taking values in `WithBot (WithTop Ordinal.{u})`. It equals `⊥` when `¬ (a < b)`, the least
ordinal `α` with `HasIntervalDeviationLe P α a b` when one exists, and `⊤` otherwise. -/
@[expose]
noncomputable def intervalDeviation (P : Type u) [Preorder P] (a b : P) :
    WithBot (WithTop Ordinal.{u}) := by
  classical
  exact if HasIntervalDeviationLe.{u, u} P ⊥ a b then ⊥
    else if h : ∃ α : Ordinal.{u}, HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b then
      ((Ordinal.lt_wf.min {α : Ordinal.{u} |
        HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b} h : WithTop Ordinal.{u}) :
        WithBot (WithTop Ordinal.{u}))
    else ⊤

/-- The Gabriel–Rentschler / Gordon–Robson deviation of a preorder `P`, taking values in
`WithBot (WithTop Ordinal.{u})`. It equals `⊥` when `<` is empty on `P`, the least ordinal `α`
with `HasDeviationLe P α` when one exists, and `⊤` when `P` has no deviation. -/
@[expose]
noncomputable def deviation (P : Type u) [Preorder P] : WithBot (WithTop Ordinal.{u}) := by
  classical
  exact if HasDeviationLe.{u, u} P ⊥ then ⊥
    else if h : ∃ α : Ordinal.{u}, HasDeviationLe P (α : WithBot Ordinal.{u}) then
      ((Ordinal.lt_wf.min {α : Ordinal.{u} |
        HasDeviationLe P (α : WithBot Ordinal.{u})} h : WithTop Ordinal.{u}) :
        WithBot (WithTop Ordinal.{u}))
    else ⊤

end Definitions

section BasicAPI

variable {P : Type u} [Preorder P]

/-- Unfolding characterization of `Order.HasIntervalDeviationLe` at `⊥`. -/
@[simp, grind =]
theorem hasIntervalDeviationLe_bot_iff (a b : P) :
    HasIntervalDeviationLe P (⊥ : WithBot Ordinal.{w}) a b ↔ ¬ (a < b) :=
  Iff.rfl

/-- Definitional equation for `Order.HasIntervalDeviationLe` at `⊥`. -/
theorem hasIntervalDeviationLe_bot_def (a b : P) :
    HasIntervalDeviationLe P (⊥ : WithBot Ordinal.{w}) a b = ¬ (a < b) :=
  rfl

/-- Recursive unfolding characterization of `Order.HasIntervalDeviationLe` at an ordinal
`α : Ordinal.{w}`. -/
theorem hasIntervalDeviationLe_coe_iff (α : Ordinal.{w}) (a b : P) :
    HasIntervalDeviationLe P (α : WithBot Ordinal.{w}) a b ↔
      ∀ f : ℕ → P, (∀ n, a ≤ f n ∧ f n ≤ b) → Antitone f →
        ∃ n : ℕ, ∃ o : WithBot Ordinal.{w}, o < (α : WithBot Ordinal.{w}) ∧
          HasIntervalDeviationLe P o (f (n + 1)) (f n) := by
  dsimp only [HasIntervalDeviationLe]
  rw [WellFoundedLT.fix_eq]
  constructor
  · intro h f hf hanti
    obtain ⟨n, hn | ⟨β, hβα, hβ⟩⟩ := h f hf hanti
    · exact ⟨n, ⊥, WithBot.bot_lt_coe α, hn⟩
    · exact ⟨n, β, WithBot.coe_lt_coe.mpr hβα, hβ⟩
  · intro h f hf hanti
    obtain ⟨n, o, ho, hdev⟩ := h f hf hanti
    cases o with
    | bot => exact ⟨n, Or.inl hdev⟩
    | coe β => exact ⟨n, Or.inr ⟨β, WithBot.coe_lt_coe.mp ho, hdev⟩⟩

/-- Definitional equation for `Order.HasIntervalDeviationLe`. -/
theorem hasIntervalDeviationLe_def (o : WithBot Ordinal.{w}) (a b : P) :
    HasIntervalDeviationLe P o a b =
      match o with
      | ⊥ => ¬ (a < b)
      | (α : Ordinal.{w}) =>
        ∀ f : ℕ → P, (∀ n, a ≤ f n ∧ f n ≤ b) → Antitone f →
          ∃ n : ℕ, ∃ o' : WithBot Ordinal.{w}, o' < (α : WithBot Ordinal.{w}) ∧
            HasIntervalDeviationLe P o' (f (n + 1)) (f n) := by
  cases o with
  | bot => rfl
  | coe α => exact propext (hasIntervalDeviationLe_coe_iff α a b)

/-- Characterization of `Order.HasIntervalDeviationLe` at ordinal `0`. -/
theorem hasIntervalDeviationLe_zero_iff (a b : P) :
    HasIntervalDeviationLe P (0 : WithBot Ordinal.{w}) a b ↔
      ∀ f : ℕ → P, (∀ n, a ≤ f n ∧ f n ≤ b) → Antitone f →
        ∃ n : ℕ, ¬ (f (n + 1) < f n) := by
  rw [← WithBot.coe_zero, hasIntervalDeviationLe_coe_iff]
  refine ⟨fun h f hf hanti ↦ ?_, fun h f hf hanti ↦ ?_⟩
  · obtain ⟨n, o, ho, hdev⟩ := h f hf hanti
    cases o with
    | bot => exact ⟨n, hdev⟩
    | coe β => exact False.elim (not_lt_bot (WithBot.coe_lt_coe.mp ho))
  · obtain ⟨n, hn⟩ := h f hf hanti
    exact ⟨n, ⊥, WithBot.bot_lt_coe 0, hn⟩

/-- Unfolding characterization of `PaperLib.Order.HasDeviationLe` at `⊥`. -/
@[grind =]
theorem hasDeviationLe_bot_iff :
    HasDeviationLe P (⊥ : WithBot Ordinal.{w}) ↔ ∀ a b : P, ¬ (a < b) :=
  Iff.rfl

/-- Definitional equation for `Order.HasDeviationLe` at `⊥`. -/
theorem hasDeviationLe_bot_def :
    HasDeviationLe P (⊥ : WithBot Ordinal.{w}) = (∀ a b : P, ¬ (a < b)) :=
  rfl

/-- Unfolding characterization of `Order.HasDeviationLe` at an ordinal `α : Ordinal.{w}`. -/
theorem hasDeviationLe_coe_iff (α : Ordinal.{w}) :
    HasDeviationLe P (α : WithBot Ordinal.{w}) ↔
      ∀ f : ℕ → P, Antitone f →
        ∃ n : ℕ, ∃ o : WithBot Ordinal.{w}, o < (α : WithBot Ordinal.{w}) ∧
          HasIntervalDeviationLe P o (f (n + 1)) (f n) :=
  Iff.rfl

/-- Definitional equation for `Order.HasDeviationLe`. -/
theorem hasDeviationLe_def (o : WithBot Ordinal.{w}) :
    HasDeviationLe P o =
      match o with
      | ⊥ => ∀ a b : P, ¬ (a < b)
      | (α : Ordinal.{w}) =>
        ∀ f : ℕ → P, Antitone f →
          ∃ n : ℕ, ∃ o' : WithBot Ordinal.{w}, o' < (α : WithBot Ordinal.{w}) ∧
            HasIntervalDeviationLe P o' (f (n + 1)) (f n) := by
  cases o <;> rfl

/-- Characterization of `Order.HasDeviationLe` at ordinal `0`. -/
theorem hasDeviationLe_zero_iff :
    HasDeviationLe P (0 : WithBot Ordinal.{w}) ↔
      ∀ f : ℕ → P, Antitone f → ∃ n : ℕ, ¬ (f (n + 1) < f n) := by
  rw [← WithBot.coe_zero, hasDeviationLe_coe_iff]
  refine ⟨fun h f hanti ↦ ?_, fun h f hanti ↦ ?_⟩
  · obtain ⟨n, o, ho, hdev⟩ := h f hanti
    cases o with
    | bot => exact ⟨n, hdev⟩
    | coe β => exact False.elim (not_lt_bot (WithBot.coe_lt_coe.mp ho))
  · obtain ⟨n, hn⟩ := h f hanti
    exact ⟨n, ⊥, WithBot.bot_lt_coe 0, hn⟩

/-- Definitional equation for `Order.HasIntervalDeviation`. -/
theorem hasIntervalDeviation_def (a b : P) :
    HasIntervalDeviation P a b = ∃ o : WithBot Ordinal.{u}, HasIntervalDeviationLe P o a b :=
  rfl

/-- Unfolding characterization of `Order.HasIntervalDeviation`. -/
@[grind =]
theorem hasIntervalDeviation_iff (a b : P) :
    HasIntervalDeviation P a b ↔ ∃ o : WithBot Ordinal.{u}, HasIntervalDeviationLe P o a b :=
  Iff.rfl

/-- Definitional equation for `Order.HasDeviation`. -/
theorem hasDeviation_def :
    HasDeviation P = ∃ o : WithBot Ordinal.{u}, HasDeviationLe P o :=
  rfl

/-- Unfolding characterization of `Order.HasDeviation`. -/
@[grind =]
theorem hasDeviation_iff :
    HasDeviation P ↔ ∃ o : WithBot Ordinal.{u}, HasDeviationLe P o :=
  Iff.rfl

/-- Definitional equation for `Order.intervalDeviation`. -/
theorem intervalDeviation_def (a b : P) :
    intervalDeviation P a b =
      by
        classical
        exact if HasIntervalDeviationLe.{u, u} P ⊥ a b then ⊥
          else if h : ∃ α : Ordinal.{u}, HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b
          then ((Ordinal.lt_wf.min {α : Ordinal.{u} |
              HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b} h : WithTop Ordinal.{u}) :
              WithBot (WithTop Ordinal.{u}))
          else ⊤ :=
  rfl

/-- Definitional equation for `Order.deviation`. -/
theorem deviation_def :
    deviation P =
      by
        classical
        exact if HasDeviationLe.{u, u} P ⊥ then ⊥
          else if h : ∃ α : Ordinal.{u}, HasDeviationLe P (α : WithBot Ordinal.{u}) then
            ((Ordinal.lt_wf.min {α : Ordinal.{u} |
              HasDeviationLe P (α : WithBot Ordinal.{u})} h : WithTop Ordinal.{u}) :
              WithBot (WithTop Ordinal.{u}))
          else ⊤ :=
  rfl

/-- Monotonicity of `Order.HasIntervalDeviationLe` in the ordinal bound `o`. -/
theorem HasIntervalDeviationLe.mono {o₁ o₂ : WithBot Ordinal.{w}} (hle : o₁ ≤ o₂) {a b : P}
    (h : HasIntervalDeviationLe P o₁ a b) : HasIntervalDeviationLe P o₂ a b := by
  cases o₁ with
  | bot =>
    cases o₂ with
    | bot => exact h
    | coe β =>
      rw [hasIntervalDeviationLe_coe_iff]
      intro f hf _
      exact ⟨0, ⊥, WithBot.bot_lt_coe β, fun hlt ↦ h ((hf 1).1.trans_lt (hlt.trans_le (hf 0).2))⟩
  | coe α =>
    cases o₂ with
    | bot => exact False.elim ((WithBot.not_coe_le_bot α) hle)
    | coe β =>
      rw [hasIntervalDeviationLe_coe_iff] at h ⊢
      intro f hf hanti
      obtain ⟨n, o', ho', hdev⟩ := h f hf hanti
      exact ⟨n, o', lt_of_lt_of_le ho' hle, hdev⟩

/-- Monotonicity of `Order.HasDeviationLe` in the ordinal bound `o`. -/
theorem HasDeviationLe.mono {o₁ o₂ : WithBot Ordinal.{w}} (hle : o₁ ≤ o₂)
    (h : HasDeviationLe P o₁) : HasDeviationLe P o₂ := by
  cases o₁ with
  | bot =>
    cases o₂ with
    | bot => exact h
    | coe β =>
      rw [hasDeviationLe_coe_iff]
      intro f _
      exact ⟨0, ⊥, WithBot.bot_lt_coe β, h _ _⟩
  | coe α =>
    cases o₂ with
    | bot => exact False.elim ((WithBot.not_coe_le_bot α) hle)
    | coe β =>
      rw [hasDeviationLe_coe_iff] at h ⊢
      intro f hanti
      obtain ⟨n, o', ho', hdev⟩ := h f hanti
      exact ⟨n, o', lt_of_lt_of_le ho' hle, hdev⟩

/-- Subinterval monotonicity: if `[a, b]` has deviation at most `o`, then every subinterval
`[c, d]` with `a ≤ c` and `d ≤ b` also has deviation at most `o`. -/
theorem HasIntervalDeviationLe.of_subinterval {o : WithBot Ordinal.{w}} {a b c d : P}
    (hac : a ≤ c) (hdb : d ≤ b) (h : HasIntervalDeviationLe P o a b) :
    HasIntervalDeviationLe P o c d := by
  cases o with
  | bot => exact fun hcd ↦ h (hac.trans_lt (hcd.trans_le hdb))
  | coe α =>
    rw [hasIntervalDeviationLe_coe_iff] at h ⊢
    intro f hf hanti
    exact h f (fun n ↦ ⟨hac.trans (hf n).1, (hf n).2.trans hdb⟩) hanti

/-- Existence of ordinal deviation is inherited by subintervals. -/
theorem HasIntervalDeviation.of_subinterval {a b c d : P} (hac : a ≤ c) (hdb : d ≤ b)
    (h : HasIntervalDeviation P a b) : HasIntervalDeviation P c d :=
  let ⟨o, ho⟩ := h
  ⟨o, ho.of_subinterval hac hdb⟩

/-- Global deviation bound `HasDeviationLe P o` implies `HasIntervalDeviationLe P o a b` for
every pair `a, b : P`. -/
theorem HasDeviationLe.hasIntervalDeviationLe {o : WithBot Ordinal.{w}} (h : HasDeviationLe P o)
    (a b : P) : HasIntervalDeviationLe P o a b := by
  cases o with
  | bot => exact h a b
  | coe α =>
    rw [hasIntervalDeviationLe_coe_iff]
    intro f _ hanti
    exact h f hanti

/-- Global `HasDeviation P` implies `HasIntervalDeviation P a b` for every pair `a, b : P`. -/
theorem HasDeviation.hasIntervalDeviation (h : HasDeviation P) (a b : P) :
    HasIntervalDeviation P a b :=
  let ⟨o, ho⟩ := h
  ⟨o, ho.hasIntervalDeviationLe a b⟩

private lemma deviationITE_eq_bot_iff {Pbot : Prop} {Pord : Ordinal.{u} → Prop} :
    (by classical
      exact if Pbot then (⊥ : WithBot (WithTop Ordinal.{u}))
        else if h : ∃ α : Ordinal.{u}, Pord α then
          ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} h : WithTop Ordinal.{u}) :
            WithBot (WithTop Ordinal.{u}))
        else ⊤) = ⊥ ↔ Pbot := by
  classical
  split_ifs with hb hco
  · exact ⟨fun _ ↦ hb, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim (WithBot.coe_ne_bot h), fun h ↦ False.elim (hb h)⟩
  · exact ⟨fun h ↦ False.elim (WithBot.coe_ne_bot h), fun h ↦ False.elim (hb h)⟩

private lemma deviationITE_eq_top_iff {Pbot : Prop} {Pord : Ordinal.{u} → Prop}
    (hb : Pbot → Pord 0) :
    (by classical
      exact if Pbot then (⊥ : WithBot (WithTop Ordinal.{u}))
        else if h : ∃ α : Ordinal.{u}, Pord α then
          ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} h : WithTop Ordinal.{u}) :
            WithBot (WithTop Ordinal.{u}))
        else ⊤) = ⊤ ↔ ¬ ∃ α : Ordinal.{u}, Pord α := by
  classical
  split_ifs with hbot hco
  · exact ⟨fun h ↦ False.elim (bot_ne_top h), fun h ↦ False.elim (h ⟨0, hb hbot⟩)⟩
  · exact ⟨fun h ↦ False.elim (WithTop.coe_ne_top (WithBot.coe_inj.mp h)),
      fun h ↦ False.elim (h hco)⟩
  · exact ⟨fun _ ↦ hco, fun _ ↦ rfl⟩

private lemma deviationITE_eq_coe_iff {Pbot : Prop} {Pord : Ordinal.{u} → Prop}
    {α : Ordinal.{u}} :
    (by classical
      exact if Pbot then (⊥ : WithBot (WithTop Ordinal.{u}))
        else if h : ∃ α : Ordinal.{u}, Pord α then
          ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} h : WithTop Ordinal.{u}) :
            WithBot (WithTop Ordinal.{u}))
        else ⊤) =
        ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔
      ¬ Pbot ∧ Pord α ∧ ∀ β < α, ¬ Pord β := by
  classical
  split_ifs with hbot hco
  · exact ⟨fun h ↦ False.elim (WithBot.bot_ne_coe h), fun h ↦ False.elim (h.1 hbot)⟩
  · constructor
    · intro h
      have hmin : Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} hco = α :=
        WithTop.coe_inj.mp (WithBot.coe_inj.mp h)
      refine ⟨hbot, hmin ▸ Ordinal.lt_wf.min_mem {α | Pord α} hco, fun β hβα hβ ↦ ?_⟩
      exact (WellFoundedLT.min_le (s := {α | Pord α}) hβ).not_gt (hmin ▸ hβα)
    · rintro ⟨_, hα, hmin⟩
      have heq : Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} hco = α := by
        refine le_antisymm (WellFoundedLT.min_le (s := {α | Pord α}) hα) (le_of_not_gt fun hlt ↦ ?_)
        exact hmin _ hlt (Ordinal.lt_wf.min_mem {α | Pord α} hco)
      rw [heq]
  · exact ⟨fun h ↦ False.elim (WithTop.top_ne_coe (WithBot.coe_inj.mp h)),
      fun h ↦ False.elim (hco ⟨α, h.2.1⟩)⟩

private lemma deviationITE_congr {Pbot₁ Pbot₂ : Prop} {Pord₁ Pord₂ : Ordinal.{u} → Prop}
    (hbot : Pbot₁ ↔ Pbot₂) (hord : ∀ α, Pord₁ α ↔ Pord₂ α) :
    (by classical
      exact if Pbot₁ then (⊥ : WithBot (WithTop Ordinal.{u}))
        else if h : ∃ α : Ordinal.{u}, Pord₁ α then
          ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord₁ α} h : WithTop Ordinal.{u}) :
            WithBot (WithTop Ordinal.{u}))
        else ⊤) =
      (by classical
        exact if Pbot₂ then (⊥ : WithBot (WithTop Ordinal.{u}))
          else if h : ∃ α : Ordinal.{u}, Pord₂ α then
            ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord₂ α} h : WithTop Ordinal.{u}) :
              WithBot (WithTop Ordinal.{u}))
          else ⊤) := by
  have hP : Pbot₁ = Pbot₂ := propext hbot
  have hO : Pord₁ = Pord₂ := funext fun α ↦ propext (hord α)
  subst hP hO
  rfl

private lemma deviationITE_le_coe_iff {Pbot : Prop} {Pord : Ordinal.{u} → Prop}
    (hmono : ∀ {α β : Ordinal.{u}}, α ≤ β → Pord α → Pord β) (hb : Pbot → Pord 0)
    {α : Ordinal.{u}} :
    (by classical
      exact if Pbot then (⊥ : WithBot (WithTop Ordinal.{u}))
        else if h : ∃ α : Ordinal.{u}, Pord α then
          ((Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} h : WithTop Ordinal.{u}) :
            WithBot (WithTop Ordinal.{u}))
        else ⊤) ≤
        ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔ Pord α := by
  classical
  split_ifs with hbot hco
  · exact ⟨fun _ ↦ hmono bot_le (hb hbot), fun _ ↦ bot_le⟩
  · refine ⟨fun hle ↦ ?_, fun hα ↦ ?_⟩
    · have hmin : Ordinal.lt_wf.min {α : Ordinal.{u} | Pord α} hco ≤ α :=
        WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle)
      exact hmono hmin (Ordinal.lt_wf.min_mem {α | Pord α} hco)
    · exact WithBot.coe_le_coe.mpr
        (WithTop.coe_le_coe.mpr (WellFoundedLT.min_le (s := {α | Pord α}) hα))
  · refine ⟨fun hle ↦ ?_, fun hα ↦ False.elim (hco ⟨α, hα⟩)⟩
    exact False.elim ((WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top α)).not_ge hle)

/-- `intervalDeviation P a b = ⊥` if and only if `¬ (a < b)`. -/
@[simp, grind =]
theorem intervalDeviation_eq_bot_iff {a b : P} :
    intervalDeviation P a b = ⊥ ↔ ¬ (a < b) :=
  deviationITE_eq_bot_iff

/-- `intervalDeviation P a b = ⊤` if and only if `¬ HasIntervalDeviation P a b`. -/
@[simp, grind =]
theorem intervalDeviation_eq_top_iff {a b : P} :
    intervalDeviation P a b = ⊤ ↔ ¬ HasIntervalDeviation P a b := by
  rw [intervalDeviation_def, deviationITE_eq_top_iff (fun h ↦ h.mono bot_le)]
  refine not_congr ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα⟩, fun ⟨o, ho⟩ ↦ ?_⟩
  cases o with
  | bot => exact ⟨0, ho.mono bot_le⟩
  | coe α => exact ⟨α, ho⟩

/-- `intervalDeviation P a b ≠ ⊤` if and only if `HasIntervalDeviation P a b`. -/
theorem intervalDeviation_ne_top_iff {a b : P} :
    intervalDeviation P a b ≠ ⊤ ↔ HasIntervalDeviation P a b := by
  rw [ne_eq, intervalDeviation_eq_top_iff, not_not]

/-- Characterization of when `intervalDeviation P a b` equals a coerced ordinal `α`. -/
theorem intervalDeviation_eq_coe_iff {a b : P} {α : Ordinal.{u}} :
    intervalDeviation P a b =
        ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔
      a < b ∧ HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b ∧
        ∀ β < α, ¬ HasIntervalDeviationLe P (β : WithBot Ordinal.{u}) a b := by
  rw [intervalDeviation_def, deviationITE_eq_coe_iff, hasIntervalDeviationLe_bot_iff, not_not]

/-- Bound comparison for `intervalDeviation` against `WithBot.map (↑) o`. -/
theorem intervalDeviation_le_iff {o : WithBot Ordinal.{u}} {a b : P} :
    intervalDeviation P a b ≤ WithBot.map ((↑) : Ordinal.{u} → WithTop Ordinal.{u}) o ↔
      HasIntervalDeviationLe P o a b := by
  cases o with
  | bot => simp [le_bot_iff]
  | coe α =>
    simpa only [WithBot.map_coe, intervalDeviation_def] using
      deviationITE_le_coe_iff
        (Pord := fun α ↦ HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b)
        (fun hle h ↦ h.mono (WithBot.coe_le_coe.mpr hle))
        (fun h ↦ h.mono bot_le) (α := α)

/-- Bound comparison for `intervalDeviation` against a coerced ordinal `α`. -/
theorem intervalDeviation_le_coe_iff {α : Ordinal.{u}} {a b : P} :
    intervalDeviation P a b ≤ ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔
      HasIntervalDeviationLe P (α : WithBot Ordinal.{u}) a b :=
  intervalDeviation_le_iff (o := (α : WithBot Ordinal.{u}))

/-- Every diagonal interval `[a, a]` has deviation `⊥`. -/
@[simp]
theorem intervalDeviation_self (a : P) : intervalDeviation P a a = ⊥ :=
  intervalDeviation_eq_bot_iff.mpr (lt_irrefl a)

/-- Any interval `[a, b]` with `¬ (a < b)` has deviation `⊥`. -/
theorem intervalDeviation_of_not_lt {a b : P} (h : ¬ (a < b)) : intervalDeviation P a b = ⊥ :=
  intervalDeviation_eq_bot_iff.mpr h

/-- Subinterval monotonicity for `Order.intervalDeviation`. -/
theorem intervalDeviation_mono_subinterval {a b c d : P} (hac : a ≤ c) (hdb : d ≤ b) :
    intervalDeviation P c d ≤ intervalDeviation P a b := by
  cases hval : intervalDeviation P a b with
  | bot =>
    rw [le_bot_iff, intervalDeviation_eq_bot_iff]
    exact fun hcd ↦ (intervalDeviation_eq_bot_iff.mp hval) (hac.trans_lt (hcd.trans_le hdb))
  | coe x =>
    cases x with
    | top => exact le_top
    | coe α =>
      rw [intervalDeviation_le_coe_iff]
      exact (intervalDeviation_eq_coe_iff.mp hval).2.1.of_subinterval hac hdb

/-- `deviation P = ⊥` if and only if no strict relation `a < b` exists in `P`. -/
@[grind =]
theorem deviation_eq_bot_iff : deviation P = ⊥ ↔ ∀ a b : P, ¬ (a < b) :=
  deviationITE_eq_bot_iff

/-- `deviation P = ⊤` if and only if `¬ HasDeviation P`. -/
@[simp, grind =]
theorem deviation_eq_top_iff : deviation P = ⊤ ↔ ¬ HasDeviation P := by
  rw [deviation_def, deviationITE_eq_top_iff (fun h ↦ h.mono bot_le)]
  refine not_congr ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα⟩, fun ⟨o, ho⟩ ↦ ?_⟩
  cases o with
  | bot => exact ⟨0, ho.mono bot_le⟩
  | coe α => exact ⟨α, ho⟩

/-- `deviation P ≠ ⊤` if and only if `HasDeviation P`. -/
theorem deviation_ne_top_iff : deviation P ≠ ⊤ ↔ HasDeviation P := by
  rw [ne_eq, deviation_eq_top_iff, not_not]

/-- Characterization of when `deviation P` equals a coerced ordinal `α`. -/
theorem deviation_eq_coe_iff {α : Ordinal.{u}} :
    deviation P = ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔
      (∃ a b : P, a < b) ∧ HasDeviationLe P (α : WithBot Ordinal.{u}) ∧
        ∀ β < α, ¬ HasDeviationLe P (β : WithBot Ordinal.{u}) := by
  rw [deviation_def, deviationITE_eq_coe_iff, hasDeviationLe_bot_iff]
  simp only [not_forall, not_not]

/-- Bound comparison for `deviation` against `WithBot.map (↑) o`. -/
theorem deviation_le_iff {o : WithBot Ordinal.{u}} :
    deviation P ≤ WithBot.map ((↑) : Ordinal.{u} → WithTop Ordinal.{u}) o ↔ HasDeviationLe P o := by
  cases o with
  | bot => simp [le_bot_iff, deviation_eq_bot_iff, hasDeviationLe_bot_iff]
  | coe α =>
    simpa only [WithBot.map_coe, deviation_def] using
      deviationITE_le_coe_iff (Pord := fun α ↦ HasDeviationLe P (α : WithBot Ordinal.{u}))
        (fun hle h ↦ h.mono (WithBot.coe_le_coe.mpr hle))
        (fun h ↦ h.mono bot_le) (α := α)

/-- Bound comparison for `deviation` against a coerced ordinal `α`. -/
theorem deviation_le_coe_iff {α : Ordinal.{u}} :
    deviation P ≤ ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ↔
      HasDeviationLe P (α : WithBot Ordinal.{u}) :=
  deviation_le_iff (o := (α : WithBot Ordinal.{u}))

/-- The deviation of any interval `[a, b]` is bounded above by the global deviation of `P`. -/
theorem intervalDeviation_le_deviation (a b : P) : intervalDeviation P a b ≤ deviation P := by
  cases hval : deviation P with
  | bot =>
    rw [le_bot_iff, intervalDeviation_eq_bot_iff]
    exact (deviation_eq_bot_iff.mp hval) a b
  | coe x =>
    cases x with
    | top => exact le_top
    | coe α =>
      rw [intervalDeviation_le_coe_iff]
      exact (deviation_eq_coe_iff.mp hval).2.1.hasIntervalDeviationLe a b

end BasicAPI

section StabilizationAndBounds

variable {P : Type u} [Preorder P]

private lemma exists_strictMono_subseq_of_unbounded {Q : ℕ → Prop}
    (hQ : ∀ N : ℕ, ∃ n ≥ N, Q n) :
    ∃ idx : ℕ → ℕ, Monotone idx ∧ (∀ k, idx k + 1 ≤ idx (k + 1)) ∧ ∀ k, Q (idx k) := by
  classical
  let idx : ℕ → ℕ := Nat.rec (hQ 0).choose fun _ prev ↦ (hQ (prev + 1)).choose
  refine ⟨idx, monotone_nat_of_le_succ fun k ↦ Nat.le_of_succ_le (hQ (idx k + 1)).choose_spec.1,
    fun k ↦ (hQ (idx k + 1)).choose_spec.1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hQ 0).choose_spec.2
  | succ k => exact (hQ (idx k + 1)).choose_spec.2

/-- Tail stabilization for interval deviation: `HasIntervalDeviationLe P α a b` holds if and only
if for every antitone sequence `f` in `[a, b]`, eventually every step `(f (n + 1), f n)` has
interval deviation strictly less than `α`. -/
theorem hasIntervalDeviationLe_coe_iff_forall_eventually (α : Ordinal.{w}) (a b : P) :
    HasIntervalDeviationLe P (α : WithBot Ordinal.{w}) a b ↔
      ∀ f : ℕ → P, (∀ n, a ≤ f n ∧ f n ≤ b) → Antitone f →
        ∃ N : ℕ, ∀ n ≥ N, ∃ o : WithBot Ordinal.{w}, o < (α : WithBot Ordinal.{w}) ∧
          HasIntervalDeviationLe P o (f (n + 1)) (f n) := by
  rw [hasIntervalDeviationLe_coe_iff]
  refine ⟨fun h f hf hanti ↦ ?_, fun h f hf hanti ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨idx, hidx_mono, hidx_step, hidx_bad⟩ := exists_strictMono_subseq_of_unbounded hnot
    obtain ⟨k, o, ho, hdev⟩ := h (fun k ↦ f (idx k)) (fun k ↦ hf (idx k))
      (hanti.comp_monotone hidx_mono)
    exact hidx_bad k o ho (hdev.of_subinterval (hanti (hidx_step k)) le_rfl)
  · obtain ⟨N, hN⟩ := h f hf hanti
    exact ⟨N, hN N le_rfl⟩

/-- Tail stabilization for global deviation: `HasDeviationLe P α` holds if and only if for every
antitone sequence `f` in `P`, eventually every step `(f (n + 1), f n)` has interval deviation
strictly less than `α`. -/
theorem hasDeviationLe_coe_iff_forall_eventually (α : Ordinal.{w}) :
    HasDeviationLe P (α : WithBot Ordinal.{w}) ↔
      ∀ f : ℕ → P, Antitone f →
        ∃ N : ℕ, ∀ n ≥ N, ∃ o : WithBot Ordinal.{w}, o < (α : WithBot Ordinal.{w}) ∧
          HasIntervalDeviationLe P o (f (n + 1)) (f n) := by
  rw [hasDeviationLe_coe_iff]
  refine ⟨fun h f hanti ↦ ?_, fun h f hanti ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨idx, hidx_mono, hidx_step, hidx_bad⟩ := exists_strictMono_subseq_of_unbounded hnot
    obtain ⟨k, o, ho, hdev⟩ := h (fun k ↦ f (idx k)) (hanti.comp_monotone hidx_mono)
    exact hidx_bad k o ho (hdev.of_subinterval (hanti (hidx_step k)) le_rfl)
  · obtain ⟨N, hN⟩ := h f hanti
    exact ⟨N, hN N le_rfl⟩

/-- On a bounded preorder, global deviation at most `o` is equivalent to `[⊥, ⊤]` having
deviation at most `o`. -/
theorem hasDeviationLe_iff_hasIntervalDeviationLe_bot_top [BoundedOrder P]
    (o : WithBot Ordinal.{w}) :
    HasDeviationLe P o ↔ HasIntervalDeviationLe P o ⊥ ⊤ := by
  refine ⟨fun h ↦ h.hasIntervalDeviationLe ⊥ ⊤, fun h ↦ ?_⟩
  cases o with
  | bot =>
    rw [hasDeviationLe_bot_iff]
    intro a b hab
    exact (hasIntervalDeviationLe_bot_iff ⊥ ⊤).mp h (bot_le.trans_lt (hab.trans_le le_top))
  | coe α =>
    rw [hasDeviationLe_coe_iff]
    rw [hasIntervalDeviationLe_coe_iff] at h
    intro f hanti
    exact h f (fun n ↦ ⟨bot_le, le_top⟩) hanti

/-- On a bounded preorder, `HasDeviation P` is equivalent to `HasIntervalDeviation P ⊥ ⊤`. -/
theorem hasDeviation_iff_hasIntervalDeviation_bot_top [BoundedOrder P] :
    HasDeviation P ↔ HasIntervalDeviation P ⊥ ⊤ := by
  simp only [HasDeviation, HasIntervalDeviation, hasDeviationLe_iff_hasIntervalDeviationLe_bot_top]

/-- On a bounded preorder, global deviation equals the interval deviation of `[⊥, ⊤]`. -/
theorem deviation_eq_intervalDeviation_bot_top [BoundedOrder P] :
    deviation P = intervalDeviation P ⊥ ⊤ :=
  deviationITE_congr (hasDeviationLe_iff_hasIntervalDeviationLe_bot_top ⊥)
    fun α ↦ hasDeviationLe_iff_hasIntervalDeviationLe_bot_top α

/-- Cross-universe invariance of `Order.HasIntervalDeviationLe` under `Ordinal.lift`. -/
theorem hasIntervalDeviationLe_lift_iff (o : WithBot Ordinal.{w}) (a b : P) :
    HasIntervalDeviationLe P (WithBot.map Ordinal.lift.{v, w} o) a b ↔
      HasIntervalDeviationLe P o a b := by
  cases o with
  | bot => rfl
  | coe α =>
    induction α using Ordinal.lt_wf.induction generalizing a b with
    | ind α ih =>
      simp only [WithBot.map_coe]
      rw [hasIntervalDeviationLe_coe_iff, hasIntervalDeviationLe_coe_iff]
      refine ⟨fun h f hf hanti ↦ ?_, fun h f hf hanti ↦ ?_⟩
      · obtain ⟨n, o', ho', hdev⟩ := h f hf hanti
        cases o' with
        | bot => exact ⟨n, ⊥, WithBot.bot_lt_coe α, hdev⟩
        | coe γ =>
          obtain ⟨β, hβα, rfl⟩ := Ordinal.lt_lift_iff.mp (WithBot.coe_lt_coe.mp ho')
          exact ⟨n, β, WithBot.coe_lt_coe.mpr hβα, (ih β hβα (f (n + 1)) (f n)).mp hdev⟩
      · obtain ⟨n, o', ho', hdev⟩ := h f hf hanti
        cases o' with
        | bot => exact ⟨n, ⊥, WithBot.bot_lt_coe _, hdev⟩
        | coe β =>
          have hβα : β < α := WithBot.coe_lt_coe.mp ho'
          exact ⟨n, Ordinal.lift.{v, w} β, WithBot.coe_lt_coe.mpr (Ordinal.lift_lt.mpr hβα),
            (ih β hβα (f (n + 1)) (f n)).mpr hdev⟩

/-- Cross-universe invariance of `Order.HasDeviationLe` under `Ordinal.lift`. -/
theorem hasDeviationLe_lift_iff (o : WithBot Ordinal.{w}) :
    HasDeviationLe P (WithBot.map Ordinal.lift.{v, w} o) ↔ HasDeviationLe P o := by
  cases o with
  | bot => rfl
  | coe α =>
    simp only [WithBot.map_coe]
    rw [hasDeviationLe_coe_iff, hasDeviationLe_coe_iff]
    refine ⟨fun h f hanti ↦ ?_, fun h f hanti ↦ ?_⟩
    · obtain ⟨n, o', ho', hdev⟩ := h f hanti
      cases o' with
      | bot => exact ⟨n, ⊥, WithBot.bot_lt_coe α, hdev⟩
      | coe γ =>
        obtain ⟨β, hβα, rfl⟩ := Ordinal.lt_lift_iff.mp (WithBot.coe_lt_coe.mp ho')
        exact ⟨n, β, WithBot.coe_lt_coe.mpr hβα,
          (hasIntervalDeviationLe_lift_iff (β : WithBot Ordinal.{w}) _ _).mp hdev⟩
    · obtain ⟨n, o', ho', hdev⟩ := h f hanti
      cases o' with
      | bot => exact ⟨n, ⊥, WithBot.bot_lt_coe _, hdev⟩
      | coe β =>
        have hβα : β < α := WithBot.coe_lt_coe.mp ho'
        exact ⟨n, Ordinal.lift.{v, w} β, WithBot.coe_lt_coe.mpr (Ordinal.lift_lt.mpr hβα),
          (hasIntervalDeviationLe_lift_iff (β : WithBot Ordinal.{w}) _ _).mpr hdev⟩

section Stabilization

open scoped Cardinal

private lemma exists_stabilization_ordinal_of_preorder :
    ∃ ξ₀ : Ordinal.{u}, ∀ γ : Ordinal.{max u w}, Ordinal.lift.{w, u} ξ₀ ≤ γ →
      ∀ x y : P, HasIntervalDeviationLe.{u, max u w} P (γ : WithBot Ordinal.{max u w}) x y →
        HasIntervalDeviationLe.{u, u} P (ξ₀ : WithBot Ordinal.{u}) x y := by
  let S : Ordinal.{max u w} → Set (P × P) :=
    fun γ ↦ {p : P × P | HasIntervalDeviationLe.{u, max u w} P (γ : WithBot Ordinal.{max u w})
      p.1 p.2}
  let L : Ordinal.{u} → Ordinal.{max u w} := Ordinal.lift.{w, u}
  let μ : Ordinal.{u} := (_root_.Order.succ #(P × P)).ord
  have hS_mono : ∀ {γ₁ γ₂ : Ordinal.{max u w}}, γ₁ ≤ γ₂ → S γ₁ ⊆ S γ₂ :=
    fun hle _ hp ↦ hp.mono (WithBot.coe_le_coe.mpr hle)
  have hex : ∃ ξ₀ : Ordinal.{u}, S (L ξ₀) = S (L ξ₀ + 1) := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ ξ : μ.ToType, ∃ p : P × P, p ∈ S (L ξ.toOrd.1 + 1) ∧ p ∉ S (L ξ.toOrd.1) :=
      fun ξ ↦ Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr
        ⟨hS_mono (_root_.Order.le_succ (L ξ.toOrd.1)), hnone ξ.toOrd.1⟩)
    choose p hp_in hp_out using hstrict
    have hinj : Function.Injective p := by
      intro ξ₁ ξ₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hstep : L ξ₁.toOrd.1 + 1 ≤ L ξ₂.toOrd.1 :=
          _root_.Order.succ_le_iff.mpr
            (Ordinal.lift_lt.mpr (Ordinal.ToType.mk.symm.strictMono hlt))
        exact hp_out ξ₂ (heq ▸ hS_mono hstep (hp_in ξ₁))
      · have hstep : L ξ₂.toOrd.1 + 1 ≤ L ξ₁.toOrd.1 :=
          _root_.Order.succ_le_iff.mpr
            (Ordinal.lift_lt.mpr (Ordinal.ToType.mk.symm.strictMono hlt))
        exact hp_out ξ₁ (heq.symm ▸ hS_mono hstep (hp_in ξ₂))
    have hcard : #μ.ToType ≤ #(P × P) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_toType, Cardinal.card_ord] at hcard
    exact (_root_.Order.lt_succ #(P × P)).not_ge hcard
  obtain ⟨ξ₀, hstab⟩ := hex
  have hS_const : ∀ γ : Ordinal.{max u w}, L ξ₀ ≤ γ → S γ = S (L ξ₀) := by
    intro γ
    induction γ using Ordinal.lt_wf.induction with
    | ind γ ih =>
      intro hle
      refine Set.Subset.antisymm ?_ (hS_mono hle)
      intro q hq
      rw [hstab]
      change HasIntervalDeviationLe.{u, max u w} P ((L ξ₀ + 1 : Ordinal.{max u w}) : WithBot _)
        q.1 q.2
      rw [hasIntervalDeviationLe_coe_iff]
      rw [Set.mem_ofPred_eq, hasIntervalDeviationLe_coe_iff] at hq
      intro f hf hanti
      obtain ⟨n, o', ho', hdev⟩ := hq f hf hanti
      refine ⟨n, L ξ₀, WithBot.coe_lt_coe.mpr (_root_.Order.lt_succ (L ξ₀)), ?_⟩
      cases o' with
      | bot => exact hdev.mono bot_le
      | coe δ =>
        have hδγ : δ < γ := WithBot.coe_lt_coe.mp ho'
        rcases le_or_gt δ (L ξ₀) with hle' | hgt'
        · exact hdev.mono (WithBot.coe_le_coe.mpr hle')
        · have hmem : (f (n + 1), f n) ∈ S δ := hdev
          rwa [ih δ hδγ hgt'.le] at hmem
  refine ⟨ξ₀, fun γ hle x y hxy ↦ ?_⟩
  have hmem : (x, y) ∈ S γ := hxy
  rw [hS_const γ hle] at hmem
  exact (hasIntervalDeviationLe_lift_iff.{u, w, u} (ξ₀ : WithBot Ordinal.{u}) x y).mp hmem

end Stabilization

/-- Universe stabilization for interval deviation: if `[a, b]` has deviation at most
`o : WithBot Ordinal.{w}` in any universe `w`, then it already admits a deviation ordinal in `P`'s
own universe `u`. -/
theorem hasIntervalDeviation_of_hasIntervalDeviationLe {o : WithBot Ordinal.{w}} {a b : P}
    (h : HasIntervalDeviationLe P o a b) : HasIntervalDeviation P a b := by
  cases o with
  | bot => exact ⟨⊥, h⟩
  | coe α =>
    obtain ⟨ξ₀, hξ₀⟩ := exists_stabilization_ordinal_of_preorder (P := P)
    have hlift : HasIntervalDeviationLe.{u, max u w} P
        (Ordinal.lift.{u, w} α : WithBot Ordinal.{max u w}) a b :=
      (hasIntervalDeviationLe_lift_iff.{u, u, w} (α : WithBot Ordinal.{w}) a b).mpr h
    let γ : Ordinal.{max u w} := max (Ordinal.lift.{w, u} ξ₀) (Ordinal.lift.{u, w} α)
    have hγ : HasIntervalDeviationLe.{u, max u w} P (γ : WithBot Ordinal.{max u w}) a b :=
      hlift.mono (WithBot.coe_le_coe.mpr (le_max_right _ _))
    exact ⟨ξ₀, hξ₀ γ (le_max_left _ _) a b hγ⟩

/-- Universe stabilization for global deviation: if `P` has deviation at most
`o : WithBot Ordinal.{w}` in any universe `w`, then `HasDeviation P` holds in `P`'s own
universe `u`. -/
theorem hasDeviation_of_hasDeviationLe {o : WithBot Ordinal.{w}} (h : HasDeviationLe P o) :
    HasDeviation P := by
  cases o with
  | bot => exact ⟨⊥, h⟩
  | coe α =>
    obtain ⟨ξ₀, hξ₀⟩ := exists_stabilization_ordinal_of_preorder (P := P)
    have hlift : HasDeviationLe.{u, max u w} P
        (Ordinal.lift.{u, w} α : WithBot Ordinal.{max u w}) :=
      (hasDeviationLe_lift_iff.{u, u, w} (α : WithBot Ordinal.{w})).mpr h
    refine ⟨(ξ₀ + 1 : Ordinal.{u}), ?_⟩
    rw [hasDeviationLe_coe_iff]
    rw [hasDeviationLe_coe_iff] at hlift
    intro f hanti
    obtain ⟨n, o', ho', hdev⟩ := hlift f hanti
    refine ⟨n, ξ₀, WithBot.coe_lt_coe.mpr (_root_.Order.lt_succ ξ₀), ?_⟩
    cases o' with
    | bot =>
      exact HasIntervalDeviationLe.mono bot_le ((hasIntervalDeviationLe_bot_iff _ _).mpr hdev)
    | coe δ =>
      let γ : Ordinal.{max u w} := max (Ordinal.lift.{w, u} ξ₀) δ
      have hγ : HasIntervalDeviationLe.{u, max u w} P (γ : WithBot Ordinal.{max u w})
          (f (n + 1)) (f n) :=
        hdev.mono (WithBot.coe_le_coe.mpr (le_max_right _ _))
      exact hξ₀ γ (le_max_left _ _) (f (n + 1)) (f n) hγ

/-- A preorder has deviation at most `0` if and only if `<` is well-founded (`WellFoundedLT P`). -/
theorem hasDeviationLe_zero_iff_wellFoundedLT :
    HasDeviationLe P (0 : WithBot Ordinal.{w}) ↔ WellFoundedLT P := by
  rw [hasDeviationLe_zero_iff]
  constructor
  · intro h
    rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun g ↦ ?_⟩
    have hg_anti : Antitone (fun n ↦ g n) := fun m n hmn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (g.map_rel_iff.mpr hlt).le
    obtain ⟨n, hn⟩ := h g hg_anti
    exact hn (g.map_rel_iff.mpr (Nat.lt_succ_self n))
  · intro h f _
    by_contra hlt
    push Not at hlt
    exact (RelEmbedding.natGT f hlt).not_wellFounded h

/-- In a partial order, deviation at most `0` is equivalent to every antitone sequence being
eventually constant. -/
theorem hasDeviationLe_zero_iff_antitone_eventually_eq {Q : Type u} [PartialOrder Q] :
    HasDeviationLe Q (0 : WithBot Ordinal.{w}) ↔
      ∀ f : ℕ → Q, Antitone f → ∃ n : ℕ, ∀ m ≥ n, f n = f m := by
  rw [hasDeviationLe_zero_iff_wellFoundedLT]
  constructor
  · intro _ f hf
    exact WellFoundedLT.antitone_chain_condition hf
  · intro h
    rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun g ↦ ?_⟩
    have hg_anti : Antitone (fun n ↦ g n) := fun m n hmn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (g.map_rel_iff.mpr hlt).le
    obtain ⟨n, hn⟩ := h g hg_anti
    have hlt : g (n + 1) < g n := g.map_rel_iff.mpr (Nat.lt_succ_self n)
    rw [← hn (n + 1) (Nat.le_succ n)] at hlt
    exact lt_irrefl _ hlt

/-- Any well-founded preorder with a strict inequality `a < b` has deviation equal to `0`. -/
theorem deviation_eq_zero_of_wellFoundedLT [WellFoundedLT P] (h : ∃ a b : P, a < b) :
    deviation P = 0 := by
  rw [← WithBot.coe_zero, ← WithTop.coe_zero, deviation_eq_coe_iff]
  exact ⟨h, hasDeviationLe_zero_iff_wellFoundedLT.mpr inferInstance,
    fun β hβ ↦ False.elim (not_lt_bot hβ)⟩

/-- Subinterval deviation inside `Set.Icc a b` agrees with interval deviation in the ambient
preorder `P`. -/
theorem hasIntervalDeviationLe_Icc_iff {a b : P} (o : WithBot Ordinal.{w}) (u v : Set.Icc a b) :
    HasIntervalDeviationLe (Set.Icc a b) o u v ↔ HasIntervalDeviationLe P o u.1 v.1 := by
  cases o with
  | bot => rfl
  | coe α =>
    induction α using Ordinal.lt_wf.induction generalizing u v with
    | ind α ih =>
      rw [hasIntervalDeviationLe_coe_iff, hasIntervalDeviationLe_coe_iff]
      constructor
      · intro h f hf hanti
        let g : ℕ → Set.Icc a b := fun n ↦
          ⟨f n, u.2.1.trans (hf n).1, (hf n).2.trans v.2.2⟩
        obtain ⟨n, o', ho', hdev⟩ := h g (fun n ↦ ⟨(hf n).1, (hf n).2⟩) (fun _ _ hmn ↦ hanti hmn)
        refine ⟨n, o', ho', ?_⟩
        cases o' with
        | bot => exact hdev
        | coe β => exact (ih β (WithBot.coe_lt_coe.mp ho') (g (n + 1)) (g n)).mp hdev
      · intro h g hg hanti
        obtain ⟨n, o', ho', hdev⟩ := h (fun n ↦ (g n).1) (fun n ↦ ⟨(hg n).1, (hg n).2⟩)
          (fun _ _ hmn ↦ hanti hmn)
        refine ⟨n, o', ho', ?_⟩
        cases o' with
        | bot => exact hdev
        | coe β => exact (ih β (WithBot.coe_lt_coe.mp ho') (g (n + 1)) (g n)).mpr hdev

/-- Interval deviation of `[a, b]` in `P` equals the global deviation of the subtype
`Set.Icc a b`. -/
theorem hasIntervalDeviationLe_iff_hasDeviationLe_Icc (o : WithBot Ordinal.{w}) (a b : P) :
    HasIntervalDeviationLe P o a b ↔ HasDeviationLe (Set.Icc a b) o := by
  cases o with
  | bot =>
    rw [hasIntervalDeviationLe_bot_iff, hasDeviationLe_bot_iff]
    refine ⟨fun hab u v huv ↦ hab (u.2.1.trans_lt ((Subtype.coe_lt_coe.mpr huv).trans_le v.2.2)),
      fun h hab ↦ h ⟨a, le_rfl, hab.le⟩ ⟨b, hab.le, le_rfl⟩ hab⟩
  | coe α =>
    rw [hasIntervalDeviationLe_coe_iff, hasDeviationLe_coe_iff]
    constructor
    · intro h g hg
      obtain ⟨n, o', ho', hdev⟩ := h (fun n ↦ (g n).1) (fun n ↦ (g n).2) (fun _ _ hmn ↦ hg hmn)
      exact ⟨n, o', ho', (hasIntervalDeviationLe_Icc_iff o' (g (n + 1)) (g n)).mpr hdev⟩
    · intro h f hf hanti
      let g : ℕ → Set.Icc a b := fun n ↦ ⟨f n, hf n⟩
      obtain ⟨n, o', ho', hdev⟩ := h g (fun _ _ hmn ↦ hanti hmn)
      exact ⟨n, o', ho', (hasIntervalDeviationLe_Icc_iff o' (g (n + 1)) (g n)).mp hdev⟩

/-- The interval deviation of `[a, b]` in `P` equals the global deviation of `Set.Icc a b`. -/
theorem intervalDeviation_eq_deviation_Icc (a b : P) :
    intervalDeviation P a b = deviation (Set.Icc a b) :=
  deviationITE_congr (hasIntervalDeviationLe_iff_hasDeviationLe_Icc ⊥ a b)
    fun α ↦ hasIntervalDeviationLe_iff_hasDeviationLe_Icc α a b

end StabilizationAndBounds

end Order

section Functoriality

open _root_.PaperLib.Order

namespace OrderEmbedding

/-- Pulling back interval deviation along an order embedding `P ↪o Q`. -/
theorem hasIntervalDeviationLe {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ↪o Q) {o : WithBot Ordinal.{w}} {a b : P}
    (h : HasIntervalDeviationLe Q o (e a) (e b)) : HasIntervalDeviationLe P o a b := by
  cases o with
  | bot => exact fun hab ↦ h (e.lt_iff_lt.mpr hab)
  | coe α =>
    induction α using Ordinal.lt_wf.induction generalizing a b with
    | ind α ih =>
      rw [hasIntervalDeviationLe_coe_iff] at h ⊢
      intro f hf hanti
      obtain ⟨n, o', ho', hdev⟩ := h (fun n ↦ e (f n))
        (fun n ↦ ⟨e.monotone (hf n).1, e.monotone (hf n).2⟩) (e.monotone.comp_antitone hanti)
      refine ⟨n, o', ho', ?_⟩
      cases o' with
      | bot => exact fun hlt ↦ hdev (e.lt_iff_lt.mpr hlt)
      | coe β => exact ih β (WithBot.coe_lt_coe.mp ho') hdev

/-- Pulling back global deviation bounds along an order embedding `P ↪o Q`. -/
theorem hasDeviationLe {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ↪o Q) {o : WithBot Ordinal.{w}} (h : HasDeviationLe Q o) : HasDeviationLe P o := by
  cases o with
  | bot => exact fun a b hab ↦ h (e a) (e b) (e.lt_iff_lt.mpr hab)
  | coe α =>
    rw [hasDeviationLe_coe_iff] at h ⊢
    intro f hanti
    obtain ⟨n, o', ho', hdev⟩ := h (fun n ↦ e (f n)) (e.monotone.comp_antitone hanti)
    exact ⟨n, o', ho', OrderEmbedding.hasIntervalDeviationLe e hdev⟩

/-- Pulling back existence of deviation along an order embedding `P ↪o Q`. -/
theorem hasDeviation {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (h : HasDeviation Q) : HasDeviation P :=
  let ⟨_, ho⟩ := h
  hasDeviation_of_hasDeviationLe (OrderEmbedding.hasDeviationLe e ho)

/-- Monotonicity of `PaperLib.Order.deviation` under same-universe order embeddings `P ↪o Q`. -/
theorem deviation_le {P Q : Type u} [Preorder P] [Preorder Q] (e : P ↪o Q) :
    deviation P ≤ deviation Q := by
  cases hval : deviation Q with
  | bot =>
    rw [le_bot_iff, deviation_eq_bot_iff]
    exact fun a b hab ↦ (deviation_eq_bot_iff.mp hval) (e a) (e b) (e.lt_iff_lt.mpr hab)
  | coe x =>
    cases x with
    | top => exact le_top
    | coe α =>
      rw [deviation_le_coe_iff]
      exact OrderEmbedding.hasDeviationLe e (deviation_eq_coe_iff.mp hval).2.1

end OrderEmbedding

namespace OrderIso

/-- Invariance of `PaperLib.Order.HasIntervalDeviationLe` under an order isomorphism `P ≃o Q`. -/
theorem hasIntervalDeviationLe_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {o : WithBot Ordinal.{w}} {a b : P} :
    HasIntervalDeviationLe P o a b ↔ HasIntervalDeviationLe Q o (e a) (e b) := by
  refine ⟨fun h ↦ ?_, OrderEmbedding.hasIntervalDeviationLe e.toOrderEmbedding⟩
  have h' : HasIntervalDeviationLe P o (e.symm (e a)) (e.symm (e b)) := by simpa using h
  exact OrderEmbedding.hasIntervalDeviationLe e.symm.toOrderEmbedding h'

/-- Invariance of `PaperLib.Order.HasDeviationLe` under an order isomorphism `P ≃o Q`. -/
theorem hasDeviationLe_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {o : WithBot Ordinal.{w}} :
    HasDeviationLe P o ↔ HasDeviationLe Q o :=
  ⟨OrderEmbedding.hasDeviationLe e.symm.toOrderEmbedding,
    OrderEmbedding.hasDeviationLe e.toOrderEmbedding⟩

/-- Invariance of `PaperLib.Order.HasDeviation` under an order isomorphism `P ≃o Q`. -/
theorem hasDeviation_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : HasDeviation P ↔ HasDeviation Q :=
  ⟨OrderEmbedding.hasDeviation e.symm.toOrderEmbedding,
    OrderEmbedding.hasDeviation e.toOrderEmbedding⟩

/-- Invariance of `PaperLib.Order.intervalDeviation` under same-universe order isomorphisms
`P ≃o Q`. -/
theorem intervalDeviation_eq {P Q : Type u} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (a b : P) : intervalDeviation P a b = intervalDeviation Q (e a) (e b) :=
  deviationITE_congr (OrderIso.hasIntervalDeviationLe_iff e (o := ⊥))
    fun α ↦ OrderIso.hasIntervalDeviationLe_iff e (o := (α : WithBot Ordinal.{u}))

/-- Invariance of `PaperLib.Order.deviation` under same-universe order isomorphisms `P ≃o Q`. -/
theorem deviation_eq {P Q : Type u} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    deviation P = deviation Q :=
  le_antisymm (OrderEmbedding.deviation_le e.toOrderEmbedding)
    (OrderEmbedding.deviation_le e.symm.toOrderEmbedding)

end OrderIso

end Functoriality

namespace IsModularLattice

open _root_.PaperLib.Order

/-- Modular lattice splitting of interval deviation: for `a ≤ x ≤ b` in a modular lattice `P`,
`[a, b]` has deviation at most `o` if and only if both `[a, x]` and `[x, b]` have deviation at
most `o`. -/
theorem hasIntervalDeviationLe_iff_of_le {P : Type u} [Lattice P] [IsModularLattice P]
    {o : WithBot Ordinal.{w}} {a x b : P} (hax : a ≤ x) (hxb : x ≤ b) :
    HasIntervalDeviationLe P o a b ↔
      HasIntervalDeviationLe P o a x ∧ HasIntervalDeviationLe P o x b := by
  refine ⟨fun h ↦ ⟨h.of_subinterval le_rfl hxb, h.of_subinterval hax le_rfl⟩, ?_⟩
  rintro ⟨hl, hr⟩
  induction o using WellFoundedLT.induction generalizing a x b with
  | ind o ih =>
    cases o with
    | bot =>
      rw [hasIntervalDeviationLe_bot_iff] at hl hr ⊢
      rw [eq_of_le_of_not_lt hax hl, eq_of_le_of_not_lt hxb hr]
      exact lt_irrefl b
    | coe α =>
      rw [hasIntervalDeviationLe_coe_iff_forall_eventually] at hl hr
      rw [hasIntervalDeviationLe_coe_iff]
      intro f hf hanti
      obtain ⟨N₁, hN₁⟩ := hl (fun n ↦ f n ⊓ x) (fun n ↦ ⟨le_inf (hf n).1 hax, inf_le_right⟩)
        (fun _ _ hmn ↦ inf_le_inf_right x (hanti hmn))
      obtain ⟨N₂, hN₂⟩ := hr (fun n ↦ f n ⊔ x) (fun n ↦ ⟨le_sup_right, sup_le (hf n).2 hxb⟩)
        (fun _ _ hmn ↦ sup_le_sup_right (hanti hmn) x)
      let n := max N₁ N₂
      obtain ⟨o₁, ho₁, hdev₁⟩ := hN₁ n (le_max_left N₁ N₂)
      obtain ⟨o₂, ho₂, hdev₂⟩ := hN₂ n (le_max_right N₁ N₂)
      let o' := max o₁ o₂
      let u := f (n + 1)
      let v := f n
      let m := u ⊔ (v ⊓ x)
      have huv : u ≤ v := hanti (Nat.le_succ n)
      let e₁ : Set.Icc (u ⊓ x) (v ⊓ x) ≃o Set.Icc u m :=
        (Set.orderIsoOfEq _ _ (by rw [inf_right_comm, inf_eq_right.mpr huv])).trans
          ((infIccOrderIsoIccSup (v ⊓ x) u).trans
            (Set.orderIsoOfEq _ _ (by rw [sup_comm (v ⊓ x) u])))
      let e₂ : Set.Icc m v ≃o Set.Icc (u ⊔ x) (v ⊔ x) :=
        (Set.orderIsoOfEq _ _ (by
          rw [inf_comm, sup_inf_assoc_of_le x huv, inf_comm x v])).trans
          ((infIccOrderIsoIccSup v (u ⊔ x)).trans
            (Set.orderIsoOfEq _ _ (by rw [← sup_assoc, sup_eq_left.mpr huv])))
      have hdev_um : HasIntervalDeviationLe P o' u m := by
        rw [hasIntervalDeviationLe_iff_hasDeviationLe_Icc, ← OrderIso.hasDeviationLe_iff e₁,
          ← hasIntervalDeviationLe_iff_hasDeviationLe_Icc]
        exact hdev₁.mono (le_max_left o₁ o₂)
      have hdev_mv : HasIntervalDeviationLe P o' m v := by
        rw [hasIntervalDeviationLe_iff_hasDeviationLe_Icc, OrderIso.hasDeviationLe_iff e₂,
          ← hasIntervalDeviationLe_iff_hasDeviationLe_Icc]
        exact hdev₂.mono (le_max_right o₁ o₂)
      exact ⟨n, o', max_lt ho₁ ho₂, ih o' (max_lt ho₁ ho₂) le_sup_left
        (sup_le huv inf_le_left) hdev_um hdev_mv⟩

/-- In a modular lattice `P`, for `a ≤ x ≤ b`, the interval deviation of `[a, b]` equals the
maximum of the interval deviations of `[a, x]` and `[x, b]`. -/
theorem intervalDeviation_eq_max {P : Type u} [Lattice P] [IsModularLattice P] {a x b : P}
    (hax : a ≤ x) (hxb : x ≤ b) :
    intervalDeviation P a b = max (intervalDeviation P a x) (intervalDeviation P x b) := by
  refine le_antisymm ?_ (max_le (intervalDeviation_mono_subinterval le_rfl hxb)
    (intervalDeviation_mono_subinterval hax le_rfl))
  cases hm : max (intervalDeviation P a x) (intervalDeviation P x b) with
  | bot =>
    rw [max_eq_bot] at hm
    rw [eq_of_le_of_not_lt hax (intervalDeviation_eq_bot_iff.mp hm.1),
      eq_of_le_of_not_lt hxb (intervalDeviation_eq_bot_iff.mp hm.2), intervalDeviation_self]
  | coe y =>
    cases y with
    | top => exact le_top
    | coe α =>
      have hl : intervalDeviation P a x ≤
          ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
        hm ▸ le_max_left _ _
      have hr : intervalDeviation P x b ≤
          ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
        hm ▸ le_max_right _ _
      rw [intervalDeviation_le_coe_iff] at hl hr ⊢
      exact (hasIntervalDeviationLe_iff_of_le hax hxb).mpr ⟨hl, hr⟩

/-- Local Goldie-dimension obstruction: in a compactly generated modular complete lattice `P`, if
an initial interval `[⊥, b]` has deviation at most `o`, then there is no countably infinite
sup-independent family of nonzero elements bounded above by `b`. -/
theorem not_exists_iSupIndep_nat_of_hasIntervalDeviationLe {P : Type u} [CompleteLattice P]
    [IsModularLattice P] [IsCompactlyGenerated P] {o : WithBot Ordinal.{w}} {b : P}
    (hb : HasIntervalDeviationLe P o ⊥ b) :
    ¬ ∃ f : ℕ → P, (∀ n, f n ≠ ⊥ ∧ f n ≤ b) ∧ iSupIndep f := by
  induction o using WellFoundedLT.induction generalizing b with
  | ind o ih =>
    rintro ⟨f, hf, h_ind⟩
    cases o with
    | bot =>
      have hb_bot : b = ⊥ := by
        by_contra hne
        exact (hasIntervalDeviationLe_bot_iff ⊥ b).mp hb (bot_lt_iff_ne_bot.mpr hne)
      exact (hf 0).1 (le_bot_iff.mp ((hf 0).2.trans_eq hb_bot))
    | coe α =>
      let g : ℕ → P := fun k ↦ ⨆ m : ℕ, f (Nat.pair k m)
      let D : ℕ → P := fun k ↦ ⨆ (r : ℕ) (_ : k ≤ r), g r
      have hg_le : ∀ k, g k ≤ b := fun k ↦ iSup_le fun m ↦ (hf (Nat.pair k m)).2
      have hD_anti : Antitone D :=
        antitone_nat_of_succ_le fun k ↦ iSup₂_le fun r hr ↦
          le_iSup₂_of_le r (Nat.le_of_succ_le hr) le_rfl
      rw [hasIntervalDeviationLe_coe_iff] at hb
      obtain ⟨k, o', ho', hdev⟩ := hb D (fun k ↦ ⟨bot_le, iSup₂_le fun r _ ↦ hg_le r⟩) hD_anti
      have hdisj : Disjoint (g k) (D (k + 1)) := by
        let s : Set ℕ := {i | ∃ m, Nat.pair k m = i}
        let t : Set ℕ := {i | ∃ r ≥ k + 1, ∃ m, Nat.pair r m = i}
        have hst : Disjoint s t := Set.disjoint_left.mpr fun i ⟨m, hm⟩ ⟨r, hr, m', hm'⟩ ↦ by
          have hp := Nat.pair_eq_pair.mp (hm.trans hm'.symm)
          omega
        have hgs : g k = ⨆ i ∈ s, f i :=
          le_antisymm (iSup_le fun m ↦ le_iSup₂_of_le (Nat.pair k m) ⟨m, rfl⟩ le_rfl)
            (iSup₂_le fun i ⟨m, hm⟩ ↦ hm ▸ le_iSup (fun m ↦ f (Nat.pair k m)) m)
        have hDt : D (k + 1) = ⨆ i ∈ t, f i := le_antisymm
          (iSup₂_le fun r hr ↦ iSup_le fun m ↦ le_iSup₂_of_le (Nat.pair r m) ⟨r, hr, m, rfl⟩ le_rfl)
          (iSup₂_le fun i ⟨r, hr, m, hm⟩ ↦ hm ▸
            le_iSup₂_of_le r hr (le_iSup (fun m ↦ f (Nat.pair r m)) m))
        rw [hgs, hDt]
        exact h_ind.disjoint_biSup_biSup hst
      have hsup : g k ⊔ D (k + 1) = D k := by
        refine le_antisymm (sup_le (le_iSup₂_of_le k le_rfl le_rfl) (hD_anti (Nat.le_succ k))) ?_
        refine iSup₂_le fun r hr ↦ ?_
        rcases eq_or_lt_of_le hr with rfl | hlt
        · exact le_sup_left
        · exact (le_iSup₂_of_le (f := fun r _ ↦ g r) r (Nat.succ_le_of_lt hlt) le_rfl).trans
            le_sup_right
      let e : Set.Icc ⊥ (g k) ≃o Set.Icc (D (k + 1)) (D k) :=
        (Set.orderIsoOfEq _ _ (by rw [hdisj.eq_bot])).trans
          ((infIccOrderIsoIccSup (g k) (D (k + 1))).trans (Set.orderIsoOfEq _ _ (by rw [hsup])))
      have hdev_gk : HasIntervalDeviationLe P o' ⊥ (g k) := by
        rw [hasIntervalDeviationLe_iff_hasDeviationLe_Icc, OrderIso.hasDeviationLe_iff e,
          ← hasIntervalDeviationLe_iff_hasDeviationLe_Icc]
        exact hdev
      refine ih o' ho' hdev_gk ⟨fun m ↦ f (Nat.pair k m), fun m ↦
        ⟨(hf (Nat.pair k m)).1, le_iSup (fun m ↦ f (Nat.pair k m)) m⟩,
        h_ind.comp fun m₁ m₂ hm ↦ (Nat.pair_eq_pair.mp hm).2⟩

/-- Finite Goldie dimension from deviation: in a compactly generated modular complete lattice `P`
with deviation (`HasDeviation P`), there is no countably infinite sup-independent family of nonzero
elements. -/
theorem not_exists_iSupIndep_nat_of_hasDeviation {P : Type u} [CompleteLattice P]
    [IsModularLattice P] [IsCompactlyGenerated P] (hdev : HasDeviation P) :
    ¬ ∃ f : ℕ → P, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := by
  obtain ⟨o, ho⟩ := hdev
  intro ⟨f, hf_ne, hf_ind⟩
  exact not_exists_iSupIndep_nat_of_hasIntervalDeviationLe (ho.hasIntervalDeviationLe ⊥ ⊤)
    ⟨f, fun n ↦ ⟨hf_ne n, le_top⟩, hf_ind⟩

/-- Every sup-independent family of nonzero elements in a compactly generated modular complete
lattice with deviation has finite index type. -/
theorem finite_of_iSupIndep_of_hasDeviation {P : Type u} {ι : Type*} [CompleteLattice P]
    [IsModularLattice P] [IsCompactlyGenerated P] (hdev : HasDeviation P)
    {f : ι → P} (hf_ind : iSupIndep f) (hf_ne : ∀ i, f i ≠ ⊥) : Finite ι := by
  by_contra hinf
  have : Infinite ι := not_finite_iff_infinite.mp hinf
  let e := Infinite.natEmbedding ι
  exact not_exists_iSupIndep_nat_of_hasDeviation hdev
    ⟨f ∘ e, fun n ↦ hf_ne (e n), hf_ind.comp e.injective⟩

/-- Every sup-independent family in a compactly generated modular complete lattice with deviation
has finite nonzero support. -/
theorem finite_ne_bot_of_iSupIndep_of_hasDeviation {P : Type u} {ι : Type*} [CompleteLattice P]
    [IsModularLattice P] [IsCompactlyGenerated P] (hdev : HasDeviation P)
    {f : ι → P} (hf_ind : iSupIndep f) : Set.Finite {i | f i ≠ ⊥} := by
  have : Finite {i | f i ≠ ⊥} :=
    finite_of_iSupIndep_of_hasDeviation hdev (hf_ind.comp Subtype.coe_injective) fun i ↦ i.2
  exact Set.toFinite _

end IsModularLattice

namespace Order

section CriticalElement

/-- Existence of a critical element: in a nontrivial bounded partial order `P` with deviation
(`HasDeviation P`), there exist a least nonzero deviation ordinal `β : Ordinal.{u}` and an element
`c : P` with `⊥ < c` such that `intervalDeviation P ⊥ c = ↑↑β`, `intervalDeviation P ⊥ c` is
minimal among all `x > ⊥`, and every proper subinterval `[d, c]` (`⊥ < d ≤ c`) has strictly
smaller deviation. -/
theorem exists_critical_of_hasDeviation {P : Type u} [PartialOrder P] [BoundedOrder P]
    [Nontrivial P] (hdev : HasDeviation P) :
    ∃ (β : Ordinal.{u}) (c : P), ⊥ < c ∧
      intervalDeviation P ⊥ c =
        ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ∧
      (∀ x : P, ⊥ < x → intervalDeviation P ⊥ c ≤ intervalDeviation P ⊥ x) ∧
      (∀ d : P, ⊥ < d → d ≤ c →
        intervalDeviation P d c <
          ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u}))) := by
  classical
  let S : Set Ordinal.{u} :=
    {α : Ordinal.{u} | ∃ x : P, ⊥ < x ∧
      intervalDeviation P ⊥ x = ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u}))}
  have hmem_S : ∀ x : P, ⊥ < x →
      ∃ α : Ordinal.{u}, intervalDeviation P ⊥ x =
        ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    intro x hx
    cases hval : intervalDeviation P ⊥ x with
    | bot => exact False.elim ((intervalDeviation_eq_bot_iff.mp hval) hx)
    | coe y =>
      cases y with
      | top =>
        exact False.elim ((intervalDeviation_eq_top_iff.mp hval)
          (hdev.hasIntervalDeviation ⊥ x))
      | coe α => exact ⟨α, rfl⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨α, hα⟩ := hmem_S ⊤ bot_lt_top
    exact ⟨α, ⊤, bot_lt_top, hα⟩
  let β := Ordinal.lt_wf.min S hS_ne
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := Ordinal.lt_wf.min_mem S hS_ne
  have hmin : ∀ x : P, ⊥ < x →
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ≤ intervalDeviation P ⊥ x := by
    intro x hx
    obtain ⟨γ, hγ⟩ := hmem_S x hx
    rw [hγ]
    exact WithBot.coe_le_coe.mpr
      (WithTop.coe_le_coe.mpr (WellFoundedLT.min_le (s := S) ⟨x, hx, hγ⟩))
  have hcrit : ∃ c : P, ⊥ < c ∧ c ≤ x₀ ∧
      ∀ d : P, ⊥ < d → d ≤ c →
        intervalDeviation P d c <
          ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    by_contra hnone
    push Not at hnone
    let CSub := {c : P // ⊥ < c ∧ c ≤ x₀}
    have hstep : ∀ c : CSub, ∃ d : CSub, d.1 ≤ c.1 ∧
        ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) ≤
          intervalDeviation P d.1 c.1 := by
      intro c
      obtain ⟨d, hd_pos, hdc, hnotlt⟩ := hnone c.1 c.2.1 c.2.2
      exact ⟨⟨d, hd_pos, hdc.trans c.2.2⟩, hdc, hnotlt⟩
    choose next hnext_le hnext_dev using hstep
    let seq : ℕ → CSub := Nat.rec ⟨x₀, hx₀_pos, le_rfl⟩ fun _ prev ↦ next prev
    have hx₀_le : HasIntervalDeviationLe P (β : WithBot Ordinal.{u}) ⊥ x₀ :=
      (intervalDeviation_eq_coe_iff.mp hx₀_eq).2.1
    rw [hasIntervalDeviationLe_coe_iff] at hx₀_le
    obtain ⟨n, o', ho', hdev'⟩ := hx₀_le (fun n ↦ (seq n).1)
      (fun n ↦ ⟨bot_le, (seq n).2.2⟩) (antitone_nat_of_succ_le fun n ↦ hnext_le (seq n))
    have hlt_map :
        WithBot.map ((↑) : Ordinal.{u} → WithTop Ordinal.{u}) o' <
          ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
      cases o' with
      | bot => exact WithBot.bot_lt_coe _
      | coe γ => exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mp ho'))
    exact (hnext_dev (seq n)).not_gt ((intervalDeviation_le_iff.mpr hdev').trans_lt hlt_map)
  obtain ⟨c, hc_pos, hc_le, hc_crit⟩ := hcrit
  have hc_eq : intervalDeviation P ⊥ c =
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
    le_antisymm ((intervalDeviation_mono_subinterval le_rfl hc_le).trans_eq hx₀_eq) (hmin c hc_pos)
  exact ⟨β, c, hc_pos, hc_eq, fun x hx ↦ hc_eq.symm ▸ hmin x hx, hc_crit⟩

/-- Clean `WithBot (WithTop Ordinal)` formulation of critical minimal-deviation element existence
in a nontrivial bounded partial order with deviation. -/
theorem exists_critical_intervalDeviation_of_hasDeviation {P : Type u} [PartialOrder P]
    [BoundedOrder P] [Nontrivial P] (hdev : HasDeviation P) :
    ∃ c : P, ⊥ < c ∧
      (∀ x : P, ⊥ < x → intervalDeviation P ⊥ c ≤ intervalDeviation P ⊥ x) ∧
      (∀ d : P, ⊥ < d → d ≤ c → intervalDeviation P d c < intervalDeviation P ⊥ c) := by
  obtain ⟨β, c, hc_pos, hc_eq, hc_min, hc_crit⟩ := exists_critical_of_hasDeviation hdev
  exact ⟨c, hc_pos, hc_min, fun d hd hdc ↦ hc_eq.symm ▸ hc_crit d hd hdc⟩

end CriticalElement

section ConcreteWitnesses

/-- No strict interval `[a, b]` (`a < b`) in a densely ordered preorder can have ordinal
deviation. -/
theorem not_hasIntervalDeviationLe_of_denselyOrdered {P : Type u} [Preorder P] [DenselyOrdered P]
    (o : WithBot Ordinal.{w}) {a b : P} (hab : a < b) :
    ¬ HasIntervalDeviationLe P o a b := by
  induction o using WellFoundedLT.induction generalizing a b with
  | ind o ih =>
    cases o with
    | bot =>
      rw [hasIntervalDeviationLe_bot_iff, not_not]
      exact hab
    | coe α =>
      rw [hasIntervalDeviationLe_coe_iff]
      intro h
      let Sub := {z : P // a < z ∧ z ≤ b}
      have hstep : ∀ z : Sub, ∃ z' : Sub, z'.1 < z.1 := by
        intro z
        obtain ⟨w, haw, hwz⟩ := exists_between z.2.1
        exact ⟨⟨w, haw, hwz.le.trans z.2.2⟩, hwz⟩
      choose next hnext using hstep
      let seq : ℕ → Sub := Nat.rec ⟨b, hab, le_rfl⟩ fun _ prev ↦ next prev
      obtain ⟨n, o', ho', hdev'⟩ := h (fun n ↦ (seq n).1)
        (fun n ↦ ⟨(seq n).2.1.le, (seq n).2.2⟩)
        (antitone_nat_of_succ_le fun n ↦ (hnext (seq n)).le)
      exact ih o' ho' (hnext (seq n)) hdev'

/-- No strict interval `[a, b]` (`a < b`) in a densely ordered preorder has deviation. -/
theorem not_hasIntervalDeviation_of_denselyOrdered {P : Type u} [Preorder P] [DenselyOrdered P]
    {a b : P} (hab : a < b) : ¬ HasIntervalDeviation P a b :=
  fun ⟨o, ho⟩ ↦ not_hasIntervalDeviationLe_of_denselyOrdered o hab ho

/-- Witness: `PUnit` has deviation `⊥`. -/
theorem deviation_punit : deviation PUnit = ⊥ :=
  deviation_eq_bot_iff.mpr fun _ _ ↦ lt_irrefl _

/-- Positive `[Nontrivial]` witness: `Bool` has deviation `0`. -/
theorem deviation_bool : deviation Bool = 0 :=
  deviation_eq_zero_of_wellFoundedLT ⟨false, true, Bool.false_lt_true⟩

/-- Positive `[Nontrivial]` witness: `ℕ` has deviation `0`. -/
theorem deviation_nat : deviation ℕ = 0 :=
  deviation_eq_zero_of_wellFoundedLT ⟨0, 1, Nat.zero_lt_one⟩

/-- Positive `[Nontrivial]` witness: `ℤ` has deviation `1`. -/
theorem deviation_int : deviation ℤ = 1 := by
  rw [← WithBot.coe_one, ← WithTop.coe_one, deviation_eq_coe_iff]
  refine ⟨⟨0, 1, Int.zero_lt_one⟩, ?_, fun β hβ hdev ↦ ?_⟩
  · rw [hasDeviationLe_coe_iff]
    intro f _
    refine ⟨0, (0 : WithBot Ordinal.{0}), WithBot.coe_lt_coe.mpr zero_lt_one, ?_⟩
    rw [hasIntervalDeviationLe_iff_hasDeviationLe_Icc, hasDeviationLe_zero_iff_wellFoundedLT]
    let emb : Set.Icc (f 1) (f 0) ↪o ℕ :=
      ⟨⟨fun x ↦ (x.1 - f 1).toNat, fun x y hxy ↦ by
        apply Subtype.ext
        have hx : 0 ≤ x.1 - f 1 := Int.sub_nonneg.mpr x.2.1
        have hy : 0 ≤ y.1 - f 1 := Int.sub_nonneg.mpr y.2.1
        have hlin : (x.1 - f 1).toNat = (y.1 - f 1).toNat := hxy
        omega⟩, fun {x y} ↦ by
        have hx : 0 ≤ x.1 - f 1 := Int.sub_nonneg.mpr x.2.1
        have hy : 0 ≤ y.1 - f 1 := Int.sub_nonneg.mpr y.2.1
        change (x.1 - f 1).toNat ≤ (y.1 - f 1).toNat ↔ x.1 ≤ y.1
        omega⟩
    exact emb.wellFoundedLT
  · rw [_root_.Order.lt_one_iff] at hβ
    subst hβ
    rw [WithBot.coe_zero, hasDeviationLe_zero_iff_wellFoundedLT] at hdev
    exact (RelEmbedding.natGT (fun n : ℕ ↦ -(n : ℤ)) (fun n ↦ by omega)).not_wellFounded hdev

/-- Negative `[Nontrivial]` witness: `ℚ` does not have ordinal deviation. -/
theorem not_hasDeviation_rat : ¬ HasDeviation ℚ :=
  fun h ↦ not_hasIntervalDeviation_of_denselyOrdered (zero_lt_one' ℚ) (h.hasIntervalDeviation 0 1)

/-- Negative `[Nontrivial]` witness: `deviation ℚ = ⊤`. -/
theorem deviation_rat : deviation ℚ = ⊤ :=
  deviation_eq_top_iff.mpr not_hasDeviation_rat

/-- Negative `[Nontrivial]` witness: `Set ℕ` does not have ordinal deviation. -/
theorem not_hasDeviation_set_nat : ¬ HasDeviation (Set ℕ) := by
  intro hdev
  refine IsModularLattice.not_exists_iSupIndep_nat_of_hasDeviation hdev
    ⟨fun n ↦ ({n} : Set ℕ), fun n ↦ Set.singleton_ne_empty n, ?_⟩
  rw [iSupIndep_iff_pairwiseDisjoint]
  intro m n hmn
  exact Set.disjoint_singleton.mpr hmn

/-- Negative `[Nontrivial]` witness: `deviation (Set ℕ) = ⊤`. -/
theorem deviation_set_nat : deviation (Set ℕ) = ⊤ :=
  deviation_eq_top_iff.mpr not_hasDeviation_set_nat

end ConcreteWitnesses

end Order

end PaperLib
