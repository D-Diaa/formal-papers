module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Dynamic Treatment Regimes: Prefix Histories and Measurable Policies

This module develops finite-horizon prefix histories and stagewise decision rules over arbitrary
action and state spaces:

1. **Prefix types (`ActPrefix`, `StatePrefix`, `Hist`, `PolicySeq`)**: zero-cast dependent
   action prefixes `A_{< k}`, state prefixes `S_{\le k}`, observable histories
   `H_t = (A_{< t}, S_{\le t})`, and dynamic treatment regimes `π`.
2. **Prefix operations and measurability**: `restrictActPrefix`, `extendActPrefix`,
   `restrictStatePrefix`, `truncHist`, and `PolicyMeasurable`, together with projection, extension,
   truncation, and product-measurability APIs.
-/

public section

noncomputable section

namespace ProbabilityTheory

section PrefixHistories

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*}

/-- Action history prefix over stages `s : Fin T` strictly preceding `k : ℕ`. -/
abbrev ActPrefix {T : ℕ} (Act : Fin T → Type*) (k : ℕ) : Type _ :=
  (s : {s : Fin T // (s : ℕ) < k}) → Act s.1

/-- State history prefix over stages `s : Fin T` up to `k : ℕ`. -/
abbrev StatePrefix {T : ℕ} (State : Fin T → Type*) (k : ℕ) : Type _ :=
  (s : {s : Fin T // (s : ℕ) ≤ k}) → State s.1

/-- Observable history `(A_{< t}, S_{\le t})` at stage `t : Fin T`. -/
abbrev Hist {T : ℕ} (Act : Fin T → Type*) (State : Fin T → Type*) (t : Fin T) : Type _ :=
  ActPrefix Act t.1 × StatePrefix State t.1

/-- Dynamic treatment regime (sequence of stagewise decision rules). -/
abbrev PolicySeq {T : ℕ} (Act : Fin T → Type*) (State : Fin T → Type*) : Type _ :=
  (t : Fin T) → Hist Act State t → Act t

/-- Restrict an action prefix from length `k₂` to `k₁ ≤ k₂`. -/
def restrictActPrefix {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (a : ActPrefix Act k₂) : ActPrefix Act k₁ :=
  fun s ↦ a ⟨s.1, lt_of_lt_of_le s.2 h⟩

/-- Pointwise evaluation of `ProbabilityTheory.restrictActPrefix`. -/
@[simp] theorem restrictActPrefix_apply {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (a : ActPrefix Act k₂)
    (s : {s : Fin T // (s : ℕ) < k₁}) :
    restrictActPrefix h a s = a ⟨s.1, lt_of_lt_of_le s.2 h⟩ := by rw [restrictActPrefix]

/-- Definitional unfolding of `ProbabilityTheory.restrictActPrefix`. -/
theorem restrictActPrefix_def {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (a : ActPrefix Act k₂) :
    restrictActPrefix h a = fun s : {s : Fin T // (s : ℕ) < k₁} ↦
      a ⟨s.1, lt_of_lt_of_le s.2 h⟩ := funext (restrictActPrefix_apply h a)

/-- Restricting an action prefix along `k ≤ k` is the identity. -/
@[simp] theorem restrictActPrefix_refl {k : ℕ} (a : ActPrefix Act k) :
    restrictActPrefix le_rfl a = a := by ext s; simp

/-- Composition of `restrictActPrefix` restrictions. -/
@[simp] theorem restrictActPrefix_trans {k₁ k₂ k₃ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃)
    (a : ActPrefix Act k₃) :
    restrictActPrefix h₁ (restrictActPrefix h₂ a) = restrictActPrefix (h₁.trans h₂) a := by
  ext s; simp

/-- `restrictActPrefix` is measurable on product spaces. -/
theorem measurable_restrictActPrefix [∀ t, MeasurableSpace (Act t)] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Measurable (restrictActPrefix (Act := Act) h) :=
  Measurable.of_eval fun s ↦ by
    simpa only [restrictActPrefix_apply] using
      measurable_pi_apply (⟨s.1, lt_of_lt_of_le s.2 h⟩ : {u : Fin T // (u : ℕ) < k₂})

/-- Extend a length-`t` action prefix by an action at stage `t`. -/
def extendActPrefix {t : Fin T} (a : ActPrefix Act t.1) (aₜ : Act t) :
    ActPrefix Act (t.1 + 1) :=
  fun s ↦ if hs : (s.1 : ℕ) < t.1 then a ⟨s.1, hs⟩
    else Eq.rec (motive := fun u _ ↦ Act u) aₜ
      (Fin.ext (Nat.eq_of_lt_succ_of_not_lt s.2 hs)).symm

/-- Definitional unfolding of `ProbabilityTheory.extendActPrefix`. -/
theorem extendActPrefix_def {t : Fin T} (a : ActPrefix Act t.1) (aₜ : Act t) :
    extendActPrefix a aₜ = fun s : {s : Fin T // (s : ℕ) < t.1 + 1} ↦
      if hs : (s.1 : ℕ) < t.1 then a ⟨s.1, hs⟩
      else Eq.rec (motive := fun u _ ↦ Act u) aₜ
        (Fin.ext (Nat.eq_of_lt_succ_of_not_lt s.2 hs)).symm := by
  funext s; rw [extendActPrefix]

/-- Evaluating `extendActPrefix a aₜ` at stages strictly before `t` recovers `a`. -/
@[simp] theorem extendActPrefix_lt {t : Fin T} (a : ActPrefix Act t.1) (aₜ : Act t)
    (s : {s : Fin T // (s : ℕ) < t.1 + 1}) (hs : (s.1 : ℕ) < t.1) :
    extendActPrefix a aₜ s = a ⟨s.1, hs⟩ := by
  rw [extendActPrefix_def]; dsimp only; rw [dite_eq_left hs]

/-- Evaluating `extendActPrefix a aₜ` at stage `t` yields `aₜ`. -/
@[simp] theorem extendActPrefix_self {t : Fin T} (a : ActPrefix Act t.1) (aₜ : Act t) :
    extendActPrefix a aₜ ⟨t, Nat.lt_succ_self t.1⟩ = aₜ := by
  rw [extendActPrefix_def]; dsimp only; rw [dite_eq_right (Nat.lt_irrefl (t : ℕ))]

/-- Restricting `extendActPrefix a aₜ` back to `t` recovers `a`. -/
@[simp] theorem restrictActPrefix_extendActPrefix {t : Fin T} (a : ActPrefix Act t.1)
    (aₜ : Act t) :
    restrictActPrefix (Nat.le_succ t.1) (extendActPrefix a aₜ) = a := by
  ext s; exact extendActPrefix_lt a aₜ ⟨s.1, Nat.lt_succ_of_lt s.2⟩ s.2

/-- Extending the restriction of a `(t + 1)`-prefix by its `t`-th coordinate recovers it. -/
@[simp] theorem extendActPrefix_restrictActPrefix {t : Fin T} (a : ActPrefix Act (t.1 + 1)) :
    extendActPrefix (restrictActPrefix (Nat.le_succ t.1) a)
      (a ⟨t, Nat.lt_succ_self t.1⟩) = a := by
  ext ⟨s, hs_lt⟩
  by_cases hs : (s : ℕ) < t.1
  · exact extendActPrefix_lt _ _ ⟨s, hs_lt⟩ hs
  · rw [extendActPrefix_def]; dsimp only; rw [dite_eq_right hs]
    cases (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hs_lt hs)).symm; rfl

/-- `extendActPrefix` is jointly measurable in `(a, aₜ)`. -/
theorem measurable_extendActPrefix [∀ t, MeasurableSpace (Act t)] (t : Fin T) :
    Measurable (fun p : ActPrefix Act t.1 × Act t ↦ extendActPrefix p.1 p.2) := by
  refine Measurable.of_eval fun ⟨s, hs_lt⟩ ↦ ?_
  by_cases hs : (s : ℕ) < t.1
  · simp_rw [extendActPrefix_lt _ _ ⟨s, hs_lt⟩ hs]
    exact (measurable_pi_apply (⟨s, hs⟩ : {u : Fin T // (u : ℕ) < t.1})).comp measurable_fst
  · simp_rw [extendActPrefix_def]
    cases (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hs_lt hs)).symm
    simpa [dite_eq_right (Nat.lt_irrefl (t : ℕ))] using measurable_snd

/-- Restrict a state prefix from length `k₂` to `k₁ ≤ k₂`. -/
def restrictStatePrefix {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : StatePrefix State k₂) :
    StatePrefix State k₁ := fun s ↦ x ⟨s.1, le_trans s.2 h⟩

/-- Pointwise evaluation of `ProbabilityTheory.restrictStatePrefix`. -/
@[simp] theorem restrictStatePrefix_apply {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : StatePrefix State k₂)
    (s : {s : Fin T // (s : ℕ) ≤ k₁}) :
    restrictStatePrefix h x s = x ⟨s.1, le_trans s.2 h⟩ := by rw [restrictStatePrefix]

/-- Definitional unfolding of `ProbabilityTheory.restrictStatePrefix`. -/
theorem restrictStatePrefix_def {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : StatePrefix State k₂) :
    restrictStatePrefix h x = fun s : {s : Fin T // (s : ℕ) ≤ k₁} ↦
      x ⟨s.1, le_trans s.2 h⟩ := funext (restrictStatePrefix_apply h x)

/-- `restrictStatePrefix` is measurable on product spaces. -/
theorem measurable_restrictStatePrefix [∀ t, MeasurableSpace (State t)] {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : Measurable (restrictStatePrefix (State := State) h) :=
  Measurable.of_eval fun s ↦ by
    simpa only [restrictStatePrefix_apply] using
      measurable_pi_apply (⟨s.1, le_trans s.2 h⟩ : {u : Fin T // (u : ℕ) ≤ k₂})

/-- Truncate a stage-`t` history to an earlier stage `ℓ ≤ t`. -/
def truncHist {ℓ t : Fin T} (h : (ℓ : ℕ) ≤ t) (ht : Hist Act State t) : Hist Act State ℓ :=
  (restrictActPrefix h ht.1, restrictStatePrefix h ht.2)

/-- First projection of `truncHist`. -/
@[simp] theorem truncHist_fst {ℓ t : Fin T} (h : (ℓ : ℕ) ≤ t) (ht : Hist Act State t) :
    (truncHist h ht).1 = restrictActPrefix h ht.1 := by rw [truncHist]

/-- Second projection of `truncHist`. -/
@[simp] theorem truncHist_snd {ℓ t : Fin T} (h : (ℓ : ℕ) ≤ t) (ht : Hist Act State t) :
    (truncHist h ht).2 = restrictStatePrefix h ht.2 := by rw [truncHist]

/-- Definitional unfolding of `ProbabilityTheory.truncHist`. -/
theorem truncHist_def {ℓ t : Fin T} (h : (ℓ : ℕ) ≤ t) (ht : Hist Act State t) :
    truncHist h ht = (restrictActPrefix h ht.1, restrictStatePrefix h ht.2) :=
  Prod.ext (truncHist_fst h ht) (truncHist_snd h ht)

/-- `truncHist` is measurable. -/
theorem measurable_truncHist [∀ t, MeasurableSpace (Act t)] [∀ t, MeasurableSpace (State t)]
    {ℓ t : Fin T} (h : (ℓ : ℕ) ≤ t) :
    Measurable (truncHist (Act := Act) (State := State) h) := by
  have heq : truncHist (Act := Act) (State := State) h =
      fun ht ↦ (restrictActPrefix h ht.1, restrictStatePrefix h ht.2) :=
    funext (truncHist_def h)
  rw [heq]
  exact ((measurable_restrictActPrefix h).comp measurable_fst).prodMk
    ((measurable_restrictStatePrefix h).comp measurable_snd)

/-- Composition with `truncHist` preserves measurability. -/
theorem measurable_comp_truncHist {α : Type*} [MeasurableSpace α]
    [∀ t, MeasurableSpace (Act t)] [∀ t, MeasurableSpace (State t)]
    {ℓ t : Fin T} {f : α → Hist Act State t} (hf : Measurable f) (h : (ℓ : ℕ) ≤ t) :
    Measurable (fun x ↦ truncHist h (f x)) := (measurable_truncHist h).comp hf

/-- Truncating a history to its own stage is the identity. -/
@[simp] theorem truncHist_refl {t : Fin T} (ht : Hist Act State t) :
    truncHist le_rfl ht = ht := by ext s <;> simp

/-- Composition of history truncations. -/
@[simp] theorem truncHist_truncHist {ℓ₁ ℓ₂ t : Fin T} (h₁ : (ℓ₁ : ℕ) ≤ ℓ₂)
    (h₂ : (ℓ₂ : ℕ) ≤ t) (ht : Hist Act State t) :
    truncHist h₁ (truncHist h₂ ht) = truncHist (h₁.trans h₂) ht := by ext s <;> simp

/-- Stagewise measurability of a dynamic treatment regime `π`. -/
def PolicyMeasurable [∀ t, MeasurableSpace (Act t)] [∀ t, MeasurableSpace (State t)]
    (π : PolicySeq Act State) : Prop := ∀ t : Fin T, Measurable (π t)

/-- Definitional unfolding of `ProbabilityTheory.PolicyMeasurable`. -/
theorem policyMeasurable_def [∀ t, MeasurableSpace (Act t)] [∀ t, MeasurableSpace (State t)]
    (π : PolicySeq Act State) : PolicyMeasurable π = (∀ t : Fin T, Measurable (π t)) := by
  rw [PolicyMeasurable]

/-- Characterization of `ProbabilityTheory.PolicyMeasurable`. -/
@[simp] theorem policyMeasurable_iff [∀ t, MeasurableSpace (Act t)]
    [∀ t, MeasurableSpace (State t)] {π : PolicySeq Act State} :
    PolicyMeasurable π ↔ ∀ t : Fin T, Measurable (π t) := by
  rw [policyMeasurable_def]

end PrefixHistories

end ProbabilityTheory
