module

public import PaperLib.Computability.TuringDegree.Priority.TrueStage
public import TauCeti.Computability.Approximation.Modulus
public import TauCeti.Computability.Priority.Injury.Basic
public import TauCeti.Computability.SingleOracle.Evaln

import TauCeti.Computability.Approximation.Limit
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Limit

/-!
# Yates Permitting and True-Stage Oracle Approximations

Permitting (Yates 1965; Soare 1987, Chapter V.3) and true-stage oracle evaluation (Lachlan; Soare
1987, Chapter VIII.3) provide the primary mechanisms for bounding the Turing degree of a
constructed computably enumerable set below a prescribed noncomputable c.e. oracle `C` and for
certifying relative $\Sigma^0_1(A)$ oracle computations along a finite-stage enumeration of `A`
without false positives.

Given finite-stage sequences `A, C : ℕ → Finset ℕ` with fresh batches `fresh A s = A (s + 1) \ A s`
and `fresh C s = C (s + 1) \ C s`, `C` *permits* `A` via bound `f : ℕ → ℕ` from stage `s₀`
(`PermitsViaFrom C A f s₀`) when every fresh entry `x ∈ fresh A s` at any stage `s ≥ s₀` is
accompanied by some `y ∈ fresh C s` satisfying `y ≤ f x`. Setting `s₀ = 0` (`PermitsVia C A f`) and
`f = id` (`Permits C A`) recovers global bounded permitting and Yates's direct permitting.
Equivalently, `C` permits `A` via `f` from `s₀` iff for every `x` and every stage `s ≥ s₀` at which
`x ∈ fresh A s`, the singleton restraint `fun _ _ ↦ some (f x)` on `C` experiences a nonempty
injury batch `injuriesAt C (fun _ _ ↦ some (f x)) 0 s`, connecting Yates permitting directly to
`TauCeti.Priority.injuriesAt` and `notMem_fresh_of_injuriesAt_eq_empty`.

Under monotone stages, prefix settlement on `[0, f x]` transfers from `C` to membership settlement
at `x` in `A`. When `f` and the binary finite-set codes of `C` are computable, unbounded search
relative to `stageLimit C` computes a modulus `m : ℕ → ℕ` for the indicator approximation of
`stageLimit A`, yielding Yates's permitting reduction `stageLimit A ≤ᵀ stageLimit C`. Conversely,
whenever `stageLimit C` is noncomputable, every computable stage schedule `g : ℕ → ℕ` admits a
permitting event `y ∈ fresh C t` with `t ≥ g n` and `y ≤ n`.

Finally, along Dekker's true stages `trueStages A`, any bounded oracle run against `A (s + 1)`
whose use satisfies `d.use ≤ leastFresh A s + 1` persists unchanged at all later stages `t ≥ s + 1`
and against `stageLimit A`, while for infinite `stageLimit A` every convergent oracle computation
relative to `stageLimit A` is certified at all sufficiently large true stages.

## Main declarations

* `PaperLib.Priority.PermitsViaFrom`, `PaperLib.Priority.PermitsVia`,
  `PaperLib.Priority.Permits`: stagewise bounded permitting from stage `s₀`, global bounded
  permitting, and direct permitting.
* `PaperLib.Priority.permitsViaFrom_iff_injuriesAt_nonempty`,
  `PaperLib.Priority.permitsVia_iff_injuriesAt_nonempty`,
  `PaperLib.Priority.permits_iff_injuriesAt_nonempty`,
  `PaperLib.Priority.PermitsViaFrom.notMem_fresh_of_injuriesAt_eq_empty`,
  `PaperLib.Priority.PermitsViaFrom.mem_iff_mem_stageLimit_of_forall_injuriesAt_eq_empty`:
  carrier bridges connecting Yates permitting to `TauCeti.Priority.injuriesAt` and restraint
  preservation.
* `PaperLib.Priority.permits_iff_leastFresh`, `PaperLib.Priority.permitsViaFrom_iff_leastFresh`,
  `PaperLib.Priority.permitsVia_iff_leastFresh`: `leastFresh` characterizations of permitting
  without monotonicity of the stage sequences.
* `PaperLib.Priority.PermitsViaFrom.trans`, `PaperLib.Priority.PermitsVia.trans`,
  `PaperLib.Priority.Permits.trans`: composition of permitting relations.
* `PaperLib.Priority.PermitsViaFrom.mem_iff_mem_of_le`,
  `PaperLib.Priority.PermitsViaFrom.mem_iff_mem_stageLimit`,
  `PaperLib.Priority.Permits.mem_iff_mem_stageLimit`: stage-to-stage and limit prefix settlement
  transfer under monotone enumerations.
* `PaperLib.Priority.exists_computableIn_isModulus_indicator_of_permitsViaFrom`,
  `PaperLib.Priority.turingReducible_stageLimit_of_permitsViaFrom`,
  `PaperLib.Priority.turingReducible_stageLimit_of_permitsVia`,
  `PaperLib.Priority.turingReducible_stageLimit_of_permits`,
  `PaperLib.Priority.toAntisymmetrization_stageLimit_le_of_permitsViaFrom`,
  `PaperLib.Priority.toAntisymmetrization_stageLimit_le_of_permitsVia`,
  `PaperLib.Priority.toAntisymmetrization_stageLimit_le_of_permits`,
  `PaperLib.Priority.computablePred_mem_stageLimit_of_permitsViaFrom`: Yates's `C`-computable
  modulus construction, Turing reduction `stageLimit A ≤ᵀ stageLimit C`, and computability
  transfer.
* `PaperLib.Priority.computablePred_mem_stageLimit_of_forall_fresh_gt`,
  `PaperLib.Priority.exists_mem_fresh_le_of_not_computablePred`,
  `PaperLib.Priority.exists_fresh_nonempty_and_leastFresh_le_of_not_computablePred`: permitting
  liveness of noncomputable enumerations against arbitrary computable stage schedules.
* `PaperLib.Priority.IsTrueStage.evaln_setAnswers_stageLimit_eq_some`,
  `PaperLib.Priority.IsTrueStage.evaln_setAnswers_eq_some_of_ge`,
  `PaperLib.Priority.IsTrueStage.output_mem_eval_stageLimit`,
  `PaperLib.Priority.exists_halt_forall_trueStages_evaln_eq_some_of_mem_eval`,
  `PaperLib.Priority.mem_eval_stageLimit_iff_exists_trueStage`: soundness without false
  positives and completeness of bounded oracle computations along `trueStages A`.
-/

public section

open Filter Set TauCeti.Approximation TauCeti.Enumeration TauCeti.Oracle.Single TauCeti.Priority
open scoped Computability

namespace PaperLib.Priority

/-! ### Stagewise bounded permitting and direct permitting -/

section Defs

/-- Finite-stage sequence `C` **permits** `A` via bound `f` from stage `s₀` if at every stage
`s ≥ s₀`, every fresh entry `x ∈ fresh A s` is accompanied by some fresh entry `y ∈ fresh C s`
satisfying `y ≤ f x`. -/
def PermitsViaFrom (C A : ℕ → Finset ℕ) (f : ℕ → ℕ) (s₀ : ℕ) : Prop :=
  ∀ s ≥ s₀, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x

/-- Definitional formula for `PermitsViaFrom`. -/
theorem permitsViaFrom_def (C A : ℕ → Finset ℕ) (f : ℕ → ℕ) (s₀ : ℕ) :
    PermitsViaFrom C A f s₀ = (∀ s ≥ s₀, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x) := by rfl

/-- Finite-stage sequence `C` **permits** `A` via bound `f` if at every stage `s`, every fresh
entry `x ∈ fresh A s` is accompanied by some fresh entry `y ∈ fresh C s` satisfying `y ≤ f x`. -/
def PermitsVia (C A : ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x

/-- Definitional formula for `PermitsVia`. -/
theorem permitsVia_def (C A : ℕ → Finset ℕ) (f : ℕ → ℕ) :
    PermitsVia C A f = (∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x) := by rfl

/-- Finite-stage sequence `C` **directly permits** `A` if at every stage `s`, every fresh entry
`x ∈ fresh A s` is accompanied by some fresh entry `y ∈ fresh C s` satisfying `y ≤ x`. -/
def Permits (C A : ℕ → Finset ℕ) : Prop :=
  ∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ x

/-- Definitional formula for `Permits`. -/
theorem permits_def (C A : ℕ → Finset ℕ) :
    Permits C A = (∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ x) := by rfl

variable {C A : ℕ → Finset ℕ} {f g : ℕ → ℕ} {s₀ s₁ : ℕ}

/-- Logical characterization of `PermitsViaFrom`. -/
theorem permitsViaFrom_iff :
    PermitsViaFrom C A f s₀ ↔ ∀ s ≥ s₀, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x := by rfl

/-- Logical characterization of `PermitsVia`. -/
theorem permitsVia_iff :
    PermitsVia C A f ↔ ∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ f x := by rfl

/-- Logical characterization of `Permits`. -/
theorem permits_iff :
    Permits C A ↔ ∀ s, ∀ x ∈ fresh A s, ∃ y ∈ fresh C s, y ≤ x := by rfl

/-- Permitting via `f` from stage `0` simplifies to `PermitsVia C A f`. -/
@[simp] theorem permitsViaFrom_zero_iff : PermitsViaFrom C A f 0 ↔ PermitsVia C A f := by
  simp only [permitsViaFrom_iff, permitsVia_iff, zero_le, forall_const]

/-- Global bounded permitting `PermitsVia C A f` is equivalent to `PermitsViaFrom C A f 0`. -/
theorem permitsVia_iff_permitsViaFrom_zero : PermitsVia C A f ↔ PermitsViaFrom C A f 0 :=
  permitsViaFrom_zero_iff.symm

/-- Permitting via `id` simplifies to direct permitting `Permits C A`. -/
@[simp] theorem permitsVia_id_iff : PermitsVia C A id ↔ Permits C A := by rfl

/-- Direct permitting `Permits C A` is equivalent to permitting via `id`. -/
theorem permits_iff_permitsVia_id : Permits C A ↔ PermitsVia C A id := by rfl

/-- Direct permitting `Permits C A` is equivalent to permitting via `id` from stage `0`. -/
theorem permits_iff_permitsViaFrom_id_zero : Permits C A ↔ PermitsViaFrom C A id 0 :=
  permitsVia_id_iff.symm.trans permitsVia_iff_permitsViaFrom_zero

/-- Increasing the initial stage threshold weakens `PermitsViaFrom`. -/
theorem PermitsViaFrom.mono_stage (h : PermitsViaFrom C A f s₀) (hs : s₀ ≤ s₁) :
    PermitsViaFrom C A f s₁ :=
  permitsViaFrom_iff.mpr fun s hs' ↦ permitsViaFrom_iff.mp h s (hs.trans hs')

/-- Pointwise increasing the permitting bound weakens `PermitsViaFrom`. -/
theorem PermitsViaFrom.mono_bound (h : PermitsViaFrom C A f s₀) (hfg : ∀ x, f x ≤ g x) :
    PermitsViaFrom C A g s₀ := permitsViaFrom_iff.mpr fun s hs x hx ↦ by
  obtain ⟨y, hy, hyf⟩ := permitsViaFrom_iff.mp h s hs x hx
  exact ⟨y, hy, hyf.trans (hfg x)⟩

/-- Pointwise increasing the permitting bound weakens `PermitsVia`. -/
theorem PermitsVia.mono_bound (h : PermitsVia C A f) (hfg : ∀ x, f x ≤ g x) : PermitsVia C A g := by
  rw [permitsVia_iff_permitsViaFrom_zero] at h ⊢
  exact h.mono_bound hfg

/-- Global bounded permitting implies bounded permitting from every stage `s₀`. -/
theorem PermitsVia.permitsViaFrom (h : PermitsVia C A f) (s₀ : ℕ) : PermitsViaFrom C A f s₀ :=
  (permitsVia_iff_permitsViaFrom_zero.mp h).mono_stage (Nat.zero_le s₀)

/-- Direct permitting implies bounded permitting via any function dominating `id`. -/
theorem Permits.permitsVia_of_id_le (h : Permits C A) (hf : ∀ x, x ≤ f x) : PermitsVia C A f :=
  (permits_iff_permitsVia_id.mp h).mono_bound hf

/-- Direct permitting implies bounded permitting via `id`. -/
theorem Permits.permitsVia_id (h : Permits C A) : PermitsVia C A id :=
  permits_iff_permitsVia_id.mp h

/-- Direct permitting implies bounded permitting via `id` from every stage `s₀`. -/
theorem Permits.permitsViaFrom_id (h : Permits C A) (s₀ : ℕ) : PermitsViaFrom C A id s₀ :=
  h.permitsVia_id.permitsViaFrom s₀

/-- Every finite-stage sequence directly permits itself. -/
@[simp] theorem permits_self (A : ℕ → Finset ℕ) : Permits A A :=
  permits_iff.mpr fun _ x hx ↦ ⟨x, hx, le_rfl⟩

/-- Every finite-stage sequence permits itself via `id`. -/
theorem permitsVia_id_self (A : ℕ → Finset ℕ) : PermitsVia A A id := (permits_self A).permitsVia_id

/-- Every finite-stage sequence permits itself via `id` from any stage `s₀`. -/
theorem permitsViaFrom_id_self (A : ℕ → Finset ℕ) (s₀ : ℕ) : PermitsViaFrom A A id s₀ :=
  (permitsVia_id_self A).permitsViaFrom s₀

/-- If `fresh A s = ∅` for all `s ≥ s₀`, then every sequence `C` permits `A` via `f` from `s₀`. -/
theorem permitsViaFrom_of_forall_fresh_eq_empty (h : ∀ s ≥ s₀, fresh A s = ∅) :
    PermitsViaFrom C A f s₀ := permitsViaFrom_iff.mpr fun s hs x hx ↦ by
  rw [h s hs] at hx; exact absurd hx (Finset.notMem_empty x)

/-- If `fresh A s = ∅` for all `s`, then every sequence `C` permits `A` via `f`. -/
theorem permitsVia_of_forall_fresh_eq_empty (h : ∀ s, fresh A s = ∅) : PermitsVia C A f :=
  permitsVia_iff_permitsViaFrom_zero.mpr (permitsViaFrom_of_forall_fresh_eq_empty fun s _ ↦ h s)

/-- If `fresh A s = ∅` for all `s`, then every sequence `C` directly permits `A`. -/
theorem permits_of_forall_fresh_eq_empty (h : ∀ s, fresh A s = ∅) : Permits C A :=
  permits_iff_permitsVia_id.mpr (permitsVia_of_forall_fresh_eq_empty h)

/-- Every sequence `C` permits a constant finite-set sequence via `f` from `s₀`. -/
@[simp] theorem permitsViaFrom_const (C : ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (s₀ : ℕ) :
    PermitsViaFrom C (fun _ ↦ S) f s₀ :=
  permitsViaFrom_of_forall_fresh_eq_empty fun _ _ ↦ by ext x; simp

/-- Every sequence `C` permits a constant finite-set sequence via `f`. -/
@[simp] theorem permitsVia_const (C : ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :
    PermitsVia C (fun _ ↦ S) f :=
  permitsVia_iff_permitsViaFrom_zero.mpr (permitsViaFrom_const C S f 0)

/-- Every sequence `C` directly permits a constant finite-set sequence. -/
@[simp] theorem permits_const (C : ℕ → Finset ℕ) (S : Finset ℕ) : Permits C (fun _ ↦ S) :=
  permits_iff_permitsVia_id.mpr (permitsVia_const C S id)

/-- At any active stage `s ≥ s₀` where `fresh A s` is nonempty, `PermitsViaFrom C A f s₀` forces
`fresh C s` to be nonempty. -/
theorem PermitsViaFrom.nonempty_fresh {s : ℕ} (h : PermitsViaFrom C A f s₀) (hs : s₀ ≤ s)
    (hne : (fresh A s).Nonempty) : (fresh C s).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, -⟩ := permitsViaFrom_iff.mp h s hs x hx
  exact ⟨y, hy⟩

/-- If `fresh C s = ∅` at stage `s ≥ s₀`, then `PermitsViaFrom C A f s₀` forces `fresh A s = ∅`. -/
theorem PermitsViaFrom.fresh_eq_empty {s : ℕ} (h : PermitsViaFrom C A f s₀) (hs : s₀ ≤ s)
    (hC : fresh C s = ∅) : fresh A s = ∅ := by
  by_contra hne
  exact (h.nonempty_fresh hs (Finset.nonempty_iff_ne_empty.mpr hne)).ne_empty hC

/-- Characterization of stagewise bounded permitting via `TauCeti.Priority.injuriesAt`: `C` permits
`A` via `f` from `s₀` iff whenever `x ∈ fresh A s` at `s ≥ s₀`, the singleton restraint
`fun _ _ ↦ some (f x)` on `C` suffers a nonempty injury batch at stage `s`. -/
theorem permitsViaFrom_iff_injuriesAt_nonempty :
    PermitsViaFrom C A f s₀ ↔
      ∀ s ≥ s₀, ∀ x ∈ fresh A s, (injuriesAt C (fun _ _ ↦ some (f x)) 0 s).Nonempty := by
  simp [permitsViaFrom_iff, Finset.Nonempty, mem_injuriesAt, mem_fresh, and_assoc]

/-- Characterization of global bounded permitting via `TauCeti.Priority.injuriesAt`: `C` permits
`A` via `f` iff whenever `x ∈ fresh A s`, the singleton restraint `fun _ _ ↦ some (f x)` on `C`
suffers a nonempty injury batch at stage `s`. -/
theorem permitsVia_iff_injuriesAt_nonempty :
    PermitsVia C A f ↔
      ∀ s, ∀ x ∈ fresh A s, (injuriesAt C (fun _ _ ↦ some (f x)) 0 s).Nonempty := by
  rw [permitsVia_iff_permitsViaFrom_zero, permitsViaFrom_iff_injuriesAt_nonempty]
  simp only [zero_le, forall_const]

/-- Characterization of direct permitting via `TauCeti.Priority.injuriesAt`: `C` directly permits
`A` iff whenever `x ∈ fresh A s`, the singleton restraint `fun _ _ ↦ some x` on `C` suffers a
nonempty injury batch at stage `s`. -/
theorem permits_iff_injuriesAt_nonempty :
    Permits C A ↔
      ∀ s, ∀ x ∈ fresh A s, (injuriesAt C (fun _ _ ↦ some x) 0 s).Nonempty := by
  rw [permits_iff_permitsVia_id, permitsVia_iff_injuriesAt_nonempty]; rfl

end Defs

/-! ### Concrete permitting examples and separation on infinite monotone enumerations -/

section Examples

/-- `Finset.range` directly permits `s ↦ Finset.range (2 * s)`, since `s ∈ fresh Finset.range s`
lies at or below both `2 * s` and `2 * s + 1`. -/
theorem permits_range_two_mul : Permits Finset.range (fun s ↦ Finset.range (2 * s)) := by
  rw [permits_iff]; intro s x hx
  rw [mem_fresh, Finset.mem_range, Finset.mem_range] at hx
  exact ⟨s, by rw [fresh_range, Finset.mem_singleton], by omega⟩

/-- There exist distinct monotone finite-stage enumerations `C` and `A` with infinite limits and
nonempty fresh batches at every stage such that `C` directly permits `A`. -/
theorem exists_monotone_infinite_permits_strict :
    ∃ C A : ℕ → Finset ℕ,
      Monotone C ∧ Monotone A ∧ (stageLimit C).Infinite ∧ (stageLimit A).Infinite ∧
        (∀ s, (fresh A s).Nonempty) ∧ C ≠ A ∧ Permits C A := by
  let A : ℕ → Finset ℕ := fun s ↦ Finset.range (2 * s)
  have hA_mono : Monotone A := fun _ _ hst ↦ Finset.range_mono (by omega)
  have hC_lim : stageLimit Finset.range = Set.univ := by
    ext x; simp only [mem_stageLimit, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  have hA_lim : stageLimit A = Set.univ := by
    ext x; simp only [A, mem_stageLimit, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨x + 1, by omega⟩
  have hA_ne : ∀ s, (fresh A s).Nonempty := fun s ↦
    ⟨2 * s, mem_fresh.mpr ⟨Finset.mem_range.mpr (by omega),
      fun h ↦ absurd (Finset.mem_range.mp h) (by omega)⟩⟩
  have hne : Finset.range ≠ A := fun heq ↦ by
    have hmem : 1 ∈ A 1 := Finset.mem_range.mpr (by omega)
    rw [← congrFun heq 1, Finset.mem_range] at hmem; omega
  exact ⟨Finset.range, A, Finset.range_mono, hA_mono, hC_lim ▸ Set.infinite_univ,
    hA_lim ▸ Set.infinite_univ, hA_ne, hne, permits_range_two_mul⟩

/-- Bounded permitting strictly generalizes direct permitting: there exist monotone finite-stage
enumerations `C` and `A` with infinite limits and nonempty fresh batches at every stage such that
`C` permits `A` via `x ↦ x + 1` while `C` does not directly permit `A` (since `A` enumerates `0`
at stage `0` whereas `C` only enumerates elements `≥ 1`). -/
theorem exists_monotone_infinite_not_permits :
    ∃ C A : ℕ → Finset ℕ,
      Monotone C ∧ Monotone A ∧ (stageLimit C).Infinite ∧ (stageLimit A).Infinite ∧
        (∀ s, (fresh C s).Nonempty) ∧ (∀ s, (fresh A s).Nonempty) ∧
          PermitsVia C A (· + 1) ∧ ¬ Permits C A := by
  let succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let C : ℕ → Finset ℕ := fun s ↦ (Finset.range s).map succEmb
  have hC_mono : Monotone C := fun _ _ hst ↦ Finset.map_subset_map.mpr (Finset.range_mono hst)
  have hfreshC : ∀ s, fresh C s = {s + 1} := fun s ↦ by
    ext y
    simp only [C, succEmb, mem_fresh, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      by_contra hne; exact hnot ⟨a, by omega, rfl⟩
    · rintro rfl
      exact ⟨⟨s, Nat.lt_succ_self s, rfl⟩, fun ⟨a, ha, heq⟩ ↦ by omega⟩
  have hC_lim : (stageLimit C).Infinite := by
    refine Set.Infinite.mono (s := Set.range Nat.succ) ?_
      (Set.infinite_range_of_injective Nat.succ_injective)
    rintro _ ⟨n, rfl⟩
    exact mem_stageLimit.mpr ⟨n + 1, Finset.mem_map.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hA_lim : stageLimit Finset.range = Set.univ := by
    ext x; simp only [mem_stageLimit, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  have hvia : PermitsVia C Finset.range (· + 1) := permitsVia_iff.mpr fun s x hx ↦ by
    rw [fresh_range, Finset.mem_singleton] at hx; rcases hx with rfl
    exact ⟨x + 1, by rw [hfreshC, Finset.mem_singleton], le_rfl⟩
  have hnot : ¬ Permits C Finset.range := fun hp ↦ by
    obtain ⟨y, hy, hy0⟩ := permits_iff.mp hp 0 0 (by rw [fresh_range, Finset.mem_singleton])
    rw [hfreshC 0, Finset.mem_singleton] at hy; omega
  exact ⟨C, Finset.range, hC_mono, Finset.range_mono, hC_lim, hA_lim ▸ Set.infinite_univ,
    fun s ↦ hfreshC s ▸ Finset.singleton_nonempty (s + 1),
    fun s ↦ fresh_range s ▸ Finset.singleton_nonempty s, hvia, hnot⟩

/-- There exist monotone finite-stage enumerations `C` and `A` with infinite limits and nonempty
fresh batches at every stage such that `C` fails to permit `A` via `x ↦ x + 1` from every initial
stage `s₀`. -/
theorem exists_monotone_infinite_not_permitsViaFrom :
    ∃ C A : ℕ → Finset ℕ,
      Monotone C ∧ Monotone A ∧ (stageLimit C).Infinite ∧ (stageLimit A).Infinite ∧
        (∀ s, (fresh C s).Nonempty) ∧ (∀ s, (fresh A s).Nonempty) ∧
          ¬ PermitsVia C A (· + 1) ∧ ∀ s₀, ¬ PermitsViaFrom C A (· + 1) s₀ := by
  let C : ℕ → Finset ℕ := fun s ↦ (Finset.range s).image fun n ↦ 2 * n + 2
  have hC_mono : Monotone C := fun _ _ hst ↦ Finset.image_subset_image (Finset.range_mono hst)
  have hfreshC : ∀ s, fresh C s = {2 * s + 2} := fun s ↦ by
    ext y
    simp only [C, mem_fresh, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      by_contra hne; exact hnot ⟨a, by omega, rfl⟩
    · rintro rfl
      exact ⟨⟨s, Nat.lt_succ_self s, rfl⟩, fun ⟨a, ha, heq⟩ ↦ by omega⟩
  have hC_lim : (stageLimit C).Infinite := by
    refine Set.Infinite.mono (s := Set.range fun n ↦ 2 * n + 2) ?_
      (Set.infinite_range_of_injective fun _ _ h ↦ by omega)
    rintro _ ⟨n, rfl⟩
    exact mem_stageLimit.mpr
      ⟨n + 1, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hA_lim : stageLimit Finset.range = Set.univ := by
    ext x; simp only [mem_stageLimit, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  have hnotFrom : ∀ s₀, ¬ PermitsViaFrom C Finset.range (· + 1) s₀ := fun s₀ hp ↦ by
    obtain ⟨y, hy, hyle⟩ := permitsViaFrom_iff.mp hp s₀ le_rfl s₀
      (by rw [fresh_range, Finset.mem_singleton])
    rw [hfreshC s₀, Finset.mem_singleton] at hy; omega
  exact ⟨C, Finset.range, hC_mono, Finset.range_mono, hC_lim, hA_lim ▸ Set.infinite_univ,
    fun s ↦ hfreshC s ▸ Finset.singleton_nonempty (2 * s + 2),
    fun s ↦ fresh_range s ▸ Finset.singleton_nonempty s,
    fun h ↦ hnotFrom 0 (h.permitsViaFrom 0), hnotFrom⟩

end Examples

/-! ### Least-entry characterization, composition, and prefix settlement transfer -/

section StructuralTheory

variable {C B A : ℕ → Finset ℕ} {g f : ℕ → ℕ} {s₀ s₁ : ℕ}

/-- A fresh batch `fresh C s` contains an element `≤ b` if and only if `fresh C s` is nonempty and
`leastFresh C s ≤ b` (without assuming monotonicity of `C`). -/
theorem exists_mem_fresh_le_iff_leastFresh_le {s b : ℕ} :
    (∃ y ∈ fresh C s, y ≤ b) ↔ (fresh C s).Nonempty ∧ leastFresh C s ≤ b :=
  ⟨fun ⟨y, hy, hyb⟩ ↦ ⟨⟨y, hy⟩, (leastFresh_le_of_mem_fresh hy).trans hyb⟩,
    fun ⟨hne, hle⟩ ↦ ⟨leastFresh C s, leastFresh_mem_fresh_of_nonempty hne, hle⟩⟩

/-- Under `PermitsViaFrom C A f s₀`, every active stage `s ≥ s₀` with `(fresh A s).Nonempty` has
`(fresh C s).Nonempty` and `leastFresh C s ≤ f (leastFresh A s)` (without monotonicity). -/
theorem PermitsViaFrom.nonempty_and_leastFresh_le {s : ℕ} (h : PermitsViaFrom C A f s₀)
    (hs : s₀ ≤ s) (hne : (fresh A s).Nonempty) :
    (fresh C s).Nonempty ∧ leastFresh C s ≤ f (leastFresh A s) :=
  exists_mem_fresh_le_iff_leastFresh_le.mp
    (permitsViaFrom_iff.mp h s hs (leastFresh A s) (leastFresh_mem_fresh_of_nonempty hne))

/-- When `f` is monotone, `PermitsViaFrom C A f s₀` holds iff every active stage `s ≥ s₀` satisfies
`(fresh C s).Nonempty` and `leastFresh C s ≤ f (leastFresh A s)` (without monotonicity of `C` or
`A`). -/
theorem permitsViaFrom_iff_leastFresh (hf : Monotone f) :
    PermitsViaFrom C A f s₀ ↔
      ∀ s ≥ s₀, (fresh A s).Nonempty →
        (fresh C s).Nonempty ∧ leastFresh C s ≤ f (leastFresh A s) := by
  refine ⟨fun h s hs hne ↦ h.nonempty_and_leastFresh_le hs hne,
    fun h ↦ permitsViaFrom_iff.mpr fun s hs x hx ↦ ?_⟩
  obtain ⟨hCne, hle⟩ := h s hs ⟨x, hx⟩
  exact ⟨leastFresh C s, leastFresh_mem_fresh_of_nonempty hCne,
    hle.trans (hf (leastFresh_le_of_mem_fresh hx))⟩

/-- When `f` is monotone, `PermitsVia C A f` holds iff every active stage `s` satisfies
`(fresh C s).Nonempty` and `leastFresh C s ≤ f (leastFresh A s)` (without monotonicity of `C` or
`A`). -/
theorem permitsVia_iff_leastFresh (hf : Monotone f) :
    PermitsVia C A f ↔
      ∀ s, (fresh A s).Nonempty → (fresh C s).Nonempty ∧ leastFresh C s ≤ f (leastFresh A s) := by
  rw [permitsVia_iff_permitsViaFrom_zero, permitsViaFrom_iff_leastFresh hf]
  simp only [zero_le, forall_const]

/-- Direct permitting `Permits C A` holds iff at every active stage `s` where `fresh A s` is
nonempty, `fresh C s` is nonempty and `leastFresh C s ≤ leastFresh A s` (without monotonicity). -/
theorem permits_iff_leastFresh :
    Permits C A ↔
      ∀ s, (fresh A s).Nonempty → (fresh C s).Nonempty ∧ leastFresh C s ≤ leastFresh A s := by
  rw [permits_iff_permitsVia_id, permitsVia_iff_leastFresh monotone_id]; rfl

/-- **Composition of stagewise bounded permitting.** If `C` permits `B` via `g` from `s₁`, `B`
permits `A` via `f` from `s₀`, and `g` is monotone, then `C` permits `A` via `g ∘ f` from
`max s₀ s₁` (without assuming monotonicity of `A`, `B`, or `C`). -/
theorem PermitsViaFrom.trans (hCB : PermitsViaFrom C B g s₁) (hBA : PermitsViaFrom B A f s₀)
    (hg : Monotone g) : PermitsViaFrom C A (g ∘ f) (max s₀ s₁) := by
  rw [permitsViaFrom_iff] at hCB hBA ⊢; intro s hs x hx
  obtain ⟨z, hz, hzf⟩ := hBA s ((le_max_left s₀ s₁).trans hs) x hx
  obtain ⟨y, hy, hyg⟩ := hCB s ((le_max_right s₀ s₁).trans hs) z hz
  exact ⟨y, hy, hyg.trans (hg hzf)⟩

/-- **Composition of global bounded permitting.** If `C` permits `B` via `g`, `B` permits `A` via
`f`, and `g` is monotone, then `C` permits `A` via `g ∘ f`. -/
theorem PermitsVia.trans (hCB : PermitsVia C B g) (hBA : PermitsVia B A f) (hg : Monotone g) :
    PermitsVia C A (g ∘ f) := by
  rw [permitsVia_iff_permitsViaFrom_zero] at hCB hBA ⊢; simpa using hCB.trans hBA hg

/-- **Transitivity of direct permitting.** If `C` directly permits `B` and `B` directly permits
`A`, then `C` directly permits `A`. -/
theorem Permits.trans (hCB : Permits C B) (hBA : Permits B A) : Permits C A := by
  rw [permits_iff_permitsVia_id] at hCB hBA ⊢; exact hCB.trans hBA monotone_id

private theorem exists_mem_fresh_Ico_of_notMem_of_mem {s t x : ℕ} (hst : s ≤ t)
    (hxs : x ∉ A s) (hxt : x ∈ A t) : ∃ u, s ≤ u ∧ u < t ∧ x ∈ fresh A u := by
  induction t, hst using Nat.le_induction with
  | base => exact absurd hxt hxs
  | succ u hsu ih =>
    by_cases hxu : x ∈ A u
    · obtain ⟨v, hsv, hvu, hxv⟩ := ih hxu
      exact ⟨v, hsv, hvu.trans (Nat.lt_succ_self u), hxv⟩
    · exact ⟨u, hsu, Nat.lt_succ_self u, mem_fresh.mpr ⟨hxt, hxu⟩⟩

/-- **Stage-to-stage prefix settlement transfer.** Under monotone stages `A` and `C` with
`PermitsViaFrom C A f s₀`, if `s₀ ≤ s ≤ t` and `C s` agrees with `C t` on `[0, f x]`, then
`x ∈ A s ↔ x ∈ A t`. -/
theorem PermitsViaFrom.mem_iff_mem_of_le (h : PermitsViaFrom C A f s₀)
    (hA : Monotone A) (hC : Monotone C) {s t x : ℕ} (hs : s₀ ≤ s) (hst : s ≤ t)
    (hprefix : ∀ y ≤ f x, y ∈ C s ↔ y ∈ C t) : x ∈ A s ↔ x ∈ A t := by
  refine ⟨fun hx ↦ hA hst hx, fun hxt ↦ ?_⟩
  by_contra hxs
  obtain ⟨u, hsu, hut, hxu⟩ := exists_mem_fresh_Ico_of_notMem_of_mem hst hxs hxt
  obtain ⟨y, hyu, hyf⟩ := permitsViaFrom_iff.mp h u (hs.trans hsu) x hxu
  obtain ⟨hy_succ, hy_not_u⟩ := mem_fresh.mp hyu
  exact hy_not_u (hC hsu ((hprefix y hyf).mpr (hC (Nat.succ_le_of_lt hut) hy_succ)))

/-- **Limit prefix settlement transfer.** Under monotone stages `A` and `C` with
`PermitsViaFrom C A f s₀`, if `s₀ ≤ s` and `C s` agrees with `stageLimit C` on `[0, f x]`, then
`x ∈ A s ↔ x ∈ stageLimit A`. -/
theorem PermitsViaFrom.mem_iff_mem_stageLimit (h : PermitsViaFrom C A f s₀)
    (hA : Monotone A) (hC : Monotone C) {s x : ℕ} (hs : s₀ ≤ s)
    (hprefix : ∀ y ≤ f x, y ∈ C s ↔ y ∈ stageLimit C) : x ∈ A s ↔ x ∈ stageLimit A := by
  refine ⟨fun hx ↦ subset_stageLimit A s hx, fun hx ↦ ?_⟩
  obtain ⟨t₀, hxt₀⟩ := mem_stageLimit.mp hx
  refine (h.mem_iff_mem_of_le hA hC hs (le_max_left s t₀) fun y hy ↦ ?_).mpr
    (hA (le_max_right s t₀) hxt₀)
  exact ⟨fun hys ↦ hC (le_max_left s t₀) hys,
    fun hyt ↦ (hprefix y hy).mpr (subset_stageLimit C _ hyt)⟩

/-- Stage-to-stage prefix settlement transfer under `PermitsVia C A f`. -/
theorem PermitsVia.mem_iff_mem_of_le (h : PermitsVia C A f) (hA : Monotone A) (hC : Monotone C)
    {s t x : ℕ} (hst : s ≤ t) (hprefix : ∀ y ≤ f x, y ∈ C s ↔ y ∈ C t) : x ∈ A s ↔ x ∈ A t :=
  (h.permitsViaFrom 0).mem_iff_mem_of_le hA hC (Nat.zero_le s) hst hprefix

/-- Limit prefix settlement transfer under `PermitsVia C A f`. -/
theorem PermitsVia.mem_iff_mem_stageLimit (h : PermitsVia C A f) (hA : Monotone A)
    (hC : Monotone C) {s x : ℕ} (hprefix : ∀ y ≤ f x, y ∈ C s ↔ y ∈ stageLimit C) :
    x ∈ A s ↔ x ∈ stageLimit A :=
  (h.permitsViaFrom 0).mem_iff_mem_stageLimit hA hC (Nat.zero_le s) hprefix

/-- Stage-to-stage prefix settlement transfer under direct permitting `Permits C A`. -/
theorem Permits.mem_iff_mem_of_le (h : Permits C A) (hA : Monotone A) (hC : Monotone C)
    {s t x : ℕ} (hst : s ≤ t) (hprefix : ∀ y ≤ x, y ∈ C s ↔ y ∈ C t) : x ∈ A s ↔ x ∈ A t :=
  h.permitsVia_id.mem_iff_mem_of_le hA hC hst hprefix

/-- Limit prefix settlement transfer under direct permitting `Permits C A`. -/
theorem Permits.mem_iff_mem_stageLimit (h : Permits C A) (hA : Monotone A) (hC : Monotone C)
    {s x : ℕ} (hprefix : ∀ y ≤ x, y ∈ C s ↔ y ∈ stageLimit C) : x ∈ A s ↔ x ∈ stageLimit A :=
  h.permitsVia_id.mem_iff_mem_stageLimit hA hC hprefix

/-- **Injury-free stage blocks permitting entry.** Under `PermitsViaFrom C A f s₀`, if at stage
`s ≥ s₀` requirement `e` has active restraint `r e s = some b` covering `f x` (`f x ≤ b`) and
suffers no injury (`injuriesAt C r e s = ∅`), then `x ∉ fresh A s`. -/
theorem PermitsViaFrom.notMem_fresh_of_injuriesAt_eq_empty {r : ℕ → ℕ → Option ℕ}
    {e s b x : ℕ} (h : PermitsViaFrom C A f s₀) (hs : s₀ ≤ s)
    (hI : injuriesAt C r e s = ∅) (hr : r e s = some b) (hfx : f x ≤ b) : x ∉ fresh A s := by
  intro hx
  obtain ⟨y, hy, hyf⟩ := permitsViaFrom_iff.mp h s hs x hx
  exact TauCeti.Priority.notMem_fresh_of_injuriesAt_eq_empty hI hr (hyf.trans hfx) hy

/-- **Injury-free tail settles permitted membership in the limit.** Under monotone stages `A` and
`C` with `PermitsViaFrom C A f s₀`, if from stage `s ≥ s₀` onward requirement `e` suffers no
injury (`injuriesAt C r e t = ∅`) and maintains an active restraint `r e t = some b` with
`f x ≤ b`, then `x ∈ A s ↔ x ∈ stageLimit A`. -/
theorem PermitsViaFrom.mem_iff_mem_stageLimit_of_forall_injuriesAt_eq_empty
    {r : ℕ → ℕ → Option ℕ} {e s x : ℕ} (h : PermitsViaFrom C A f s₀)
    (hA : Monotone A) (hC : Monotone C) (hs : s₀ ≤ s)
    (hr : ∀ t ≥ s, ∃ b, r e t = some b ∧ f x ≤ b)
    (hI : ∀ t ≥ s, injuriesAt C r e t = ∅) : x ∈ A s ↔ x ∈ stageLimit A := by
  refine h.mem_iff_mem_stageLimit hA hC hs fun y hy ↦ ?_
  exact limit_agrees_of_no_fresh_below hC (u := f x + 1)
    (fun t ht z hz ↦
      have ⟨_, hb, hzb⟩ := hr t ht
      TauCeti.Priority.notMem_fresh_of_injuriesAt_eq_empty
        (hI t ht) hb ((Nat.lt_succ_iff.mp hz).trans hzb))
    y (Nat.lt_succ_of_le hy)

/-- Under monotone stages `A` and `C`, if `C` permits `A` via any function `f` from stage `s₀` and
`stageLimit C` is finite, then `stageLimit A` is also finite (with no computability hypothesis). -/
theorem PermitsViaFrom.finite_stageLimit (h : PermitsViaFrom C A f s₀)
    (hA : Monotone A) (hC : Monotone C) (hfin : (stageLimit C).Finite) :
    (stageLimit A).Finite := by
  classical
  have hC' : Monotone fun s ↦ (C s : Set ℕ) := fun _ _ hst ↦ Finset.coe_subset.mpr (hC hst)
  obtain ⟨s₁, hs₁⟩ := hC'.directed_le.exists_mem_subset_of_finset_subset_biUnion
    (s := hfin.toFinset) fun x hx ↦ by
      rw [← stageLimit_eq_iUnion]; exact hfin.mem_toFinset.mp hx
  let N := max s₀ s₁
  refine (A N).finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨t, hxt⟩ := mem_stageLimit.mp hx
  by_cases hNt : N ≤ t
  · by_contra hxN
    obtain ⟨u, hNu, -, hxu⟩ := exists_mem_fresh_Ico_of_notMem_of_mem hNt hxN hxt
    obtain ⟨y, hyu, -⟩ := permitsViaFrom_iff.mp h u ((le_max_left s₀ s₁).trans hNu) x hxu
    have hy_s₁ : y ∈ C s₁ := hs₁ (hfin.mem_toFinset.mpr (mem_stageLimit_of_mem_fresh hyu))
    exact (mem_fresh.mp hyu).2 (hC ((le_max_right s₀ s₁).trans hNu) hy_s₁)
  · exact hA (Nat.le_of_not_ge hNt) hxt

/-- Contrapositive infinitude transfer: under monotone stages `A` and `C`, if
`PermitsViaFrom C A f s₀` holds and `stageLimit A` is infinite, then `stageLimit C` is infinite. -/
theorem PermitsViaFrom.infinite_stageLimit (h : PermitsViaFrom C A f s₀)
    (hA : Monotone A) (hC : Monotone C) (hinf : (stageLimit A).Infinite) :
    (stageLimit C).Infinite :=
  fun hfin ↦ hinf (h.finite_stageLimit hA hC hfin)

end StructuralTheory

/-! ### Yates's permitting theorem and noncomputable permitting liveness -/

section YatesPermitting

variable {C A : ℕ → Finset ℕ} {f g : ℕ → ℕ} {s₀ : ℕ}

/-- **Yates's Permitting Modulus Construction.** Suppose `A` and `C` are monotone finite-stage
enumerations, the binary finite-set codes of `C` are computable, `f : ℕ → ℕ` is computable, and `C`
permits `A` via `f` from stage `s₀`. Then `(s, x) ↦ (A s : Set ℕ).indicator 1 x` admits a modulus
`m : ℕ → ℕ` for `(stageLimit A).indicator 1` that is computable in `(stageLimit C).oracle`. -/
theorem exists_computableIn_isModulus_indicator_of_permitsViaFrom (hA : Monotone A)
    (hC : Monotone C) (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsViaFrom C A f s₀) :
    ∃ m : ℕ → ℕ, ComputableIn {(stageLimit C).oracle} m ∧
      IsModulus (fun s x ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ) x)
        ((stageLimit A).indicator (1 : ℕ → ℕ)) m := by
  classical
  let indC : ℕ → ℕ → ℕ := fun s y ↦ (C s : Set ℕ).indicator (1 : ℕ → ℕ) y
  let indLimC : ℕ → ℕ := (stageLimit C).indicator (1 : ℕ → ℕ)
  have hex : ∀ x : ℕ, ∃ s, s₀ ≤ s ∧
      (List.range (f x + 1)).map (indC s) = (List.range (f x + 1)).map indLimC := fun x ↦ by
    obtain ⟨s₁, hs₁⟩ := finite_prefix_stabilizes hC (f x + 1)
    refine ⟨max s₀ s₁, le_max_left s₀ s₁, List.map_inj_left.mpr fun y hy ↦ ?_⟩
    have hmem := hs₁ (max s₀ s₁) (le_max_right s₀ s₁) y (List.mem_range.mp hy)
    by_cases hy1 : y ∈ C (max s₀ s₁)
    · simp [indC, indLimC, hy1, hmem.mp hy1]
    · simp [indC, indLimC, hy1, mt hmem.mpr hy1]
  let m : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hu : Computable fun x ↦ f x + 1 := Computable.succ.comp hf
  have hb : ComputableIn₂ {(stageLimit C).oracle} indC :=
    (computable₂_indicator_stages hCc).computableIn
  have hleft : ComputableIn {(stageLimit C).oracle}
      fun p : ℕ × ℕ ↦ (List.range (f p.1 + 1)).map (indC p.2) :=
    (ComputableIn₂.list_range_map hb).comp
      (ComputableIn.snd.pair (hu.comp Computable.fst).computableIn)
  have ho : ComputableIn₂ {(stageLimit C).oracle} fun (_ : ℕ) y ↦ indLimC y :=
    (stageLimit C).computableIn_indicator.comp ComputableIn.snd
  have hright : ComputableIn {(stageLimit C).oracle}
      fun p : ℕ × ℕ ↦ (List.range (f p.1 + 1)).map indLimC :=
    (ComputableIn₂.list_range_map ho).comp
      ((ComputableIn.const 0).pair (hu.comp Computable.fst).computableIn)
  have heq := (Primrec.eq.decide.computableIn).comp (hleft.pair hright)
  have hle : Computable fun p : ℕ × ℕ ↦ decide (s₀ ≤ p.2) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.const s₀) Computable.snd
  have hzero : ComputableIn₂ {(stageLimit C).oracle} fun x s ↦
      bif (decide (s₀ ≤ s) &&
        decide ((List.range (f x + 1)).map (indC s) = (List.range (f x + 1)).map indLimC))
      then 0 else 1 :=
    RecursiveIn.of_eq
      ((Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
        (Primrec.and.computableIn.comp (hle.computableIn.pair heq))) fun _ ↦ rfl
  have hm : ComputableIn {(stageLimit C).oracle} m := by
    apply RecursiveIn.iff_nat.mpr
    refine (ComputableIn₂.iff_nat.mp hzero).rfind.of_eq_tot fun x ↦ Nat.mem_rfind.mpr ?_
    constructor
    · rcases Nat.find_spec (hex x) with ⟨h1, h2⟩
      simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, Part.mem_some_iff, m, h1, h2,
        decide_true, Bool.and_self, Bool.cond_true]
    · intro s hs
      have hnot := Nat.find_min (hex x) hs
      by_cases h1 : s₀ ≤ s <;> simp_all
  refine ⟨m, hm, isModulus_iff.mpr fun x t hmt ↦ ?_⟩
  rcases Nat.find_spec (hex x) with ⟨hs₀, hlist⟩
  have hagree_m : ∀ y ≤ f x, y ∈ C (m x) ↔ y ∈ stageLimit C := fun y hy ↦ by
    have hy_ind : indC (m x) y = indLimC y :=
      List.map_inj_left.mp hlist y (List.mem_range.mpr (Nat.lt_succ_of_le hy))
    by_cases h1 : y ∈ C (m x) <;> by_cases h2 : y ∈ stageLimit C
    · simp [h1, h2]
    · exfalso; simp [indC, indLimC, h1, h2] at hy_ind
    · exfalso; simp [indC, indLimC, h1, h2] at hy_ind
    · simp [h1, h2]
  have hagree_t : ∀ y ≤ f x, y ∈ C t ↔ y ∈ stageLimit C := fun y hy ↦
    ⟨fun hyt ↦ subset_stageLimit C t hyt, fun hylim ↦ hC hmt ((hagree_m y hy).mpr hylim)⟩
  have hx_iff := hperm.mem_iff_mem_stageLimit hA hC (hs₀.trans hmt) hagree_t
  by_cases hxt : x ∈ A t
  · simp [hxt, hx_iff.mp hxt]
  · simp [hxt, mt hx_iff.mpr hxt]

/-- Modulus construction for global bounded permitting `PermitsVia C A f`. -/
theorem exists_computableIn_isModulus_indicator_of_permitsVia (hA : Monotone A) (hC : Monotone C)
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s)) (hf : Computable f)
    (hperm : PermitsVia C A f) :
    ∃ m : ℕ → ℕ, ComputableIn {(stageLimit C).oracle} m ∧
      IsModulus (fun s x ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ) x)
        ((stageLimit A).indicator (1 : ℕ → ℕ)) m :=
  exists_computableIn_isModulus_indicator_of_permitsViaFrom hA hC hCc hf (hperm.permitsViaFrom 0)

/-- Modulus construction for direct permitting `Permits C A`. -/
theorem exists_computableIn_isModulus_indicator_of_permits (hA : Monotone A) (hC : Monotone C)
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s)) (hperm : Permits C A) :
    ∃ m : ℕ → ℕ, ComputableIn {(stageLimit C).oracle} m ∧
      IsModulus (fun s x ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ) x)
        ((stageLimit A).indicator (1 : ℕ → ℕ)) m :=
  exists_computableIn_isModulus_indicator_of_permitsVia hA hC hCc Computable.id hperm.permitsVia_id

/-- **Yates's Permitting Theorem (bounded from stage `s₀`).** If `A` and `C` are monotone
finite-stage enumerations with computable binary finite-set codes, `f : ℕ → ℕ` is computable, and
`C` permits `A` via `f` from `s₀`, then `stageLimit A` is Turing reducible to `stageLimit C`. -/
theorem turingReducible_stageLimit_of_permitsViaFrom (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsViaFrom C A f s₀) :
    TuringReducible (stageLimit A).oracle (stageLimit C).oracle := by
  rw [(stageLimit A).turingReducible_iff_computableIn_indicator]
  obtain ⟨m, hm_comp, hm_mod⟩ :=
    exists_computableIn_isModulus_indicator_of_permitsViaFrom hA hC hCc hf hperm
  exact hm_mod.computableIn (computable₂_indicator_stages hAc).computableIn hm_comp

/-- Turing degree inequality induced by `PermitsViaFrom C A f s₀`. -/
theorem toAntisymmetrization_stageLimit_le_of_permitsViaFrom (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsViaFrom C A f s₀) :
    toAntisymmetrization TuringReducible (stageLimit A).oracle ≤
      toAntisymmetrization TuringReducible (stageLimit C).oracle :=
  TauCeti.turingDegree_le_iff.mpr
    (turingReducible_stageLimit_of_permitsViaFrom hA hC hAc hCc hf hperm)

/-- **Yates's Permitting Theorem (global bounded form).** If `A` and `C` are monotone finite-stage
enumerations with computable binary finite-set codes, `f` is computable, and `PermitsVia C A f`,
then `stageLimit A` is Turing reducible to `stageLimit C`. -/
theorem turingReducible_stageLimit_of_permitsVia (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsVia C A f) :
    TuringReducible (stageLimit A).oracle (stageLimit C).oracle :=
  turingReducible_stageLimit_of_permitsViaFrom hA hC hAc hCc hf (hperm.permitsViaFrom 0)

/-- Turing degree inequality induced by global bounded permitting `PermitsVia C A f`. -/
theorem toAntisymmetrization_stageLimit_le_of_permitsVia (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsVia C A f) :
    toAntisymmetrization TuringReducible (stageLimit A).oracle ≤
      toAntisymmetrization TuringReducible (stageLimit C).oracle :=
  TauCeti.turingDegree_le_iff.mpr
    (turingReducible_stageLimit_of_permitsVia hA hC hAc hCc hf hperm)

/-- **Yates's Permitting Theorem (direct permitting).** If `A` and `C` are monotone finite-stage
enumerations with computable binary finite-set codes and `C` directly permits `A`, then
`stageLimit A` is Turing reducible to `stageLimit C`. -/
theorem turingReducible_stageLimit_of_permits (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s)) (hperm : Permits C A) :
    TuringReducible (stageLimit A).oracle (stageLimit C).oracle :=
  turingReducible_stageLimit_of_permitsVia hA hC hAc hCc Computable.id hperm.permitsVia_id

/-- Turing degree inequality induced by direct permitting `Permits C A`. -/
theorem toAntisymmetrization_stageLimit_le_of_permits (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s)) (hperm : Permits C A) :
    toAntisymmetrization TuringReducible (stageLimit A).oracle ≤
      toAntisymmetrization TuringReducible (stageLimit C).oracle :=
  TauCeti.turingDegree_le_iff.mpr (turingReducible_stageLimit_of_permits hA hC hAc hCc hperm)

/-- Computability transfer under `PermitsViaFrom`: if `stageLimit C` has computable membership,
then so does `stageLimit A`. -/
theorem computablePred_mem_stageLimit_of_permitsViaFrom (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsViaFrom C A f s₀)
    (hCcomp : ComputablePred (· ∈ stageLimit C)) : ComputablePred (· ∈ stageLimit A) := by
  rw [← Set.turingReducible_empty_iff] at hCcomp ⊢
  exact (turingReducible_stageLimit_of_permitsViaFrom hA hC hAc hCc hf hperm).trans hCcomp

/-- Computability transfer under `PermitsVia`: if `stageLimit C` has computable membership, then so
does `stageLimit A`. -/
theorem computablePred_mem_stageLimit_of_permitsVia (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hf : Computable f) (hperm : PermitsVia C A f)
    (hCcomp : ComputablePred (· ∈ stageLimit C)) : ComputablePred (· ∈ stageLimit A) :=
  computablePred_mem_stageLimit_of_permitsViaFrom hA hC hAc hCc hf (hperm.permitsViaFrom 0) hCcomp

/-- Computability transfer under direct permitting `Permits C A`: if `stageLimit C` has computable
membership, then so does `stageLimit A`. -/
theorem computablePred_mem_stageLimit_of_permits (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hperm : Permits C A) (hCcomp : ComputablePred (· ∈ stageLimit C)) :
    ComputablePred (· ∈ stageLimit A) :=
  computablePred_mem_stageLimit_of_permitsVia hA hC hAc hCc Computable.id hperm.permitsVia_id
    hCcomp

/-- **Computability criterion from computable fresh-entry clearance.** If `C` is a monotone
enumeration with computable binary finite-set codes, `g : ℕ → ℕ` is computable, and for every `n`
all fresh entries at stages `t ≥ g n` satisfy `n < y`, then `stageLimit C` is computable. -/
theorem computablePred_mem_stageLimit_of_forall_fresh_gt (hC : Monotone C)
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s)) (hg : Computable g)
    (hgt : ∀ n, ∀ t ≥ g n, ∀ y ∈ fresh C t, n < y) : ComputablePred (· ∈ stageLimit C) := by
  have hmem : ComputablePred fun n ↦ n ∈ C (g n) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun n ↦ (g n, n), hg.pair Computable.id, fun _ ↦ Iff.rfl⟩
      (computablePred_mem_of_computable_equivBitIndices hCc)
  refine hmem.of_eq fun n ↦ limit_agrees_of_no_fresh_below hC (u := n + 1) ?_ n (Nat.lt_succ_self n)
  exact fun t ht y hy hyf ↦ absurd (hgt n t ht y hyf) (by omega)

/-- **Permitting liveness of noncomputable enumerations.** If `C` is a monotone finite-stage
enumeration with computable binary finite-set codes whose limit `stageLimit C` is not computable,
then for every computable stage schedule `g : ℕ → ℕ`, there exist `n`, a stage `t ≥ g n`, and a
fresh entry `y ∈ fresh C t` satisfying `y ≤ n`. -/
theorem exists_mem_fresh_le_of_not_computablePred (hC : Monotone C)
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hnc : ¬ ComputablePred (· ∈ stageLimit C)) (hg : Computable g) :
    ∃ n, ∃ t ≥ g n, ∃ y ∈ fresh C t, y ≤ n := by
  by_contra! hgt; exact hnc (computablePred_mem_stageLimit_of_forall_fresh_gt hC hCc hg hgt)

/-- Active-stage `leastFresh` form of permitting liveness for noncomputable enumerations: for every
computable schedule `g : ℕ → ℕ`, there exist `n` and `t ≥ g n` such that `fresh C t` is nonempty
and `leastFresh C t ≤ n`. -/
theorem exists_fresh_nonempty_and_leastFresh_le_of_not_computablePred (hC : Monotone C)
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hnc : ¬ ComputablePred (· ∈ stageLimit C)) (hg : Computable g) :
    ∃ n, ∃ t ≥ g n, (fresh C t).Nonempty ∧ leastFresh C t ≤ n := by
  obtain ⟨n, t, ht, y, hy, hyn⟩ := exists_mem_fresh_le_of_not_computablePred hC hCc hnc hg
  exact ⟨n, t, ht, exists_mem_fresh_le_iff_leastFresh_le.mp ⟨y, hy, hyn⟩⟩

end YatesPermitting

/-! ### Oracle computation preservation and completeness along true stages -/

section TrueStageOracle

variable {A : ℕ → Finset ℕ} {c : Code} {d : Code.Halt} {s t k k' x v : ℕ}

namespace IsTrueStage

/-- **True-stage oracle persistence to the limit.** At a true stage `s` of a monotone enumeration
`A`, any successful bounded oracle run against `A (s + 1)` with use at most `leastFresh A s + 1`
succeeds with the exact same output and use against `stageLimit A`. -/
theorem evaln_setAnswers_stageLimit_eq_some (hA : Monotone A)
    (hs : IsTrueStage A s)
    (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) :
    Code.evaln (Code.setAnswers (stageLimit A)) k c x = some d :=
  Code.evaln_eq_some_of_eqOn hd <| Code.eqOn_setAnswers_iff.mpr fun _ hz ↦
    hs.mem_succ_iff_mem_stageLimit hA (Nat.lt_succ_iff.mp ((Set.mem_Iio.mp hz).trans_le hu))

/-- **True-stage oracle persistence across all later stages and larger fuels.** At a true stage `s`
of a monotone enumeration `A`, any successful bounded oracle run against `A (s + 1)` with fuel `k`
and use at most `leastFresh A s + 1` succeeds with the same halting record against `A t` at fuel
`k'` for all `t ≥ s + 1` and `k' ≥ k`. -/
theorem evaln_setAnswers_eq_some_of_ge (hA : Monotone A) (hs : IsTrueStage A s)
    (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) (ht : s + 1 ≤ t) (hk : k ≤ k') :
    Code.evaln (Code.setAnswers (A t)) k' c x = some d :=
  Code.evaln_mono hk <| Code.evaln_eq_some_of_eqOn hd <| Code.eqOn_setAnswers_iff.mpr fun _ hz ↦
    hs.mem_succ_iff_mem_of_ge hA ht (Nat.lt_succ_iff.mp ((Set.mem_Iio.mp hz).trans_le hu))

/-- **True-stage oracle soundness without false positives.** At a true stage `s` of a monotone
enumeration `A`, the output of any successful bounded oracle run against `A (s + 1)` with use at
most `leastFresh A s + 1` belongs to `Code.eval (stageLimit A).oracle c x`. -/
theorem output_mem_eval_stageLimit (hA : Monotone A) (hs : IsTrueStage A s)
    (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) : d.output ∈ Code.eval (stageLimit A).oracle c x :=
  Code.evaln_sound (IsTrueStage.evaln_setAnswers_stageLimit_eq_some hA hs hd hu) (by simp)

end IsTrueStage

/-- Membership-in-`trueStages` form of `IsTrueStage.evaln_setAnswers_stageLimit_eq_some`. -/
theorem evaln_setAnswers_stageLimit_eq_some_of_mem_trueStages (hA : Monotone A)
    (hs : s ∈ trueStages A) (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) :
    Code.evaln (Code.setAnswers (stageLimit A)) k c x = some d :=
  IsTrueStage.evaln_setAnswers_stageLimit_eq_some hA (mem_trueStages_iff.mp hs) hd hu

/-- Membership-in-`trueStages` form of `IsTrueStage.evaln_setAnswers_eq_some_of_ge`. -/
theorem evaln_setAnswers_eq_some_of_mem_trueStages_of_ge (hA : Monotone A)
    (hs : s ∈ trueStages A) (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) (ht : s + 1 ≤ t) (hk : k ≤ k') :
    Code.evaln (Code.setAnswers (A t)) k' c x = some d :=
  IsTrueStage.evaln_setAnswers_eq_some_of_ge hA (mem_trueStages_iff.mp hs) hd hu ht hk

/-- Membership-in-`trueStages` form of `IsTrueStage.output_mem_eval_stageLimit`. -/
theorem output_mem_eval_stageLimit_of_mem_trueStages (hA : Monotone A)
    (hs : s ∈ trueStages A) (hd : Code.evaln (Code.setAnswers (A (s + 1))) k c x = some d)
    (hu : d.use ≤ leastFresh A s + 1) : d.output ∈ Code.eval (stageLimit A).oracle c x :=
  IsTrueStage.output_mem_eval_stageLimit hA (mem_trueStages_iff.mp hs) hd hu

/-- **Uniform tail completeness along true stages.** Under monotone stages `A` (without assuming
`stageLimit A` is infinite), if `v ∈ Code.eval (stageLimit A).oracle c x`, then there exist a
halting record `d` with `d.output = v` and a stage `s₀` such that every `s ∈ trueStages A` with
`s₀ ≤ s` satisfies `d.use ≤ leastFresh A s + 1` and
`Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) c x = some d`. -/
theorem exists_halt_forall_trueStages_evaln_eq_some_of_mem_eval (hA : Monotone A)
    (hv : v ∈ Code.eval (stageLimit A).oracle c x) :
    ∃ (d : Code.Halt) (s₀ : ℕ), d.output = v ∧
      ∀ s ∈ trueStages A, s₀ ≤ s →
        d.use ≤ leastFresh A s + 1 ∧
          Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) c x = some d := by
  obtain ⟨d, rfl, hev⟩ := Code.exists_eventually_evaln_setAnswers_eq_some_of_mem_eval hA
    tendsto_id hv
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨s₁, hs₁⟩ := exists_stage_forall_trueStages_leastFresh_ge hA d.use
  refine ⟨d, max t₀ s₁, rfl, fun s hs hle ↦ ⟨?_, ht₀ (s + 1) ?_⟩⟩
  · exact (hs₁ s hs ((le_max_right t₀ s₁).trans hle)).trans (Nat.le_succ _)
  · have ht₀_le : t₀ ≤ s := (le_max_left t₀ s₁).trans hle; omega

/-- **Non-vacuous uniform tail completeness for infinite enumerations.** When `A` is monotone and
`stageLimit A` is infinite, every `v ∈ Code.eval (stageLimit A).oracle c x` admits a halting record
`d` (`d.output = v`) and a threshold `s₀` realized by at least one true stage `s ≥ s₀` above which
every `s ∈ trueStages A` certifies `d` with `d.use ≤ leastFresh A s + 1`. -/
theorem exists_halt_and_trueStage_forall_evaln_eq_some_of_mem_eval (hA : Monotone A)
    (hinf : (stageLimit A).Infinite) (hv : v ∈ Code.eval (stageLimit A).oracle c x) :
    ∃ (d : Code.Halt) (s₀ : ℕ), d.output = v ∧ (∃ s ∈ trueStages A, s₀ ≤ s) ∧
      ∀ s ∈ trueStages A, s₀ ≤ s →
        d.use ≤ leastFresh A s + 1 ∧
          Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) c x = some d := by
  obtain ⟨d, s₀, hd_out, htail⟩ := exists_halt_forall_trueStages_evaln_eq_some_of_mem_eval hA hv
  exact ⟨d, s₀, hd_out, exists_mem_trueStages_ge_of_infinite_stageLimit hA hinf s₀, htail⟩

/-- **True-stage completeness and soundness characterization.** When `A` is monotone and
`stageLimit A` is infinite, `v ∈ Code.eval (stageLimit A).oracle c x` holds iff there exist
`s ∈ trueStages A` and `d : Code.Halt` with `d.output = v`, `d.use ≤ leastFresh A s + 1`, and
`Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) c x = some d`. -/
theorem mem_eval_stageLimit_iff_exists_trueStage (hA : Monotone A)
    (hinf : (stageLimit A).Infinite) :
    v ∈ Code.eval (stageLimit A).oracle c x ↔
      ∃ s ∈ trueStages A, ∃ d : Code.Halt,
        d.output = v ∧ d.use ≤ leastFresh A s + 1 ∧
          Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) c x = some d := by
  refine ⟨fun hv ↦ ?_, fun ⟨s, hs, d, hdv, hu, hd⟩ ↦
    hdv ▸ output_mem_eval_stageLimit_of_mem_trueStages hA hs hd hu⟩
  obtain ⟨d, s₀, rfl, ⟨s, hs, hs₀⟩, htail⟩ :=
    exists_halt_and_trueStage_forall_evaln_eq_some_of_mem_eval hA hinf hv
  obtain ⟨hu, hd⟩ := htail s hs hs₀
  exact ⟨s, hs, d, rfl, hu, hd⟩

/-- Concrete true-stage evaluation on `Finset.range`: querying `Code.oracle` at input `s` against
`Finset.range (s + 1)` with fuel `s + 1` halts with output `1` and sharp use
`s + 1 = leastFresh Finset.range s + 1`. -/
theorem evaln_oracle_range_succ (s : ℕ) :
    Code.evaln (Code.setAnswers (Finset.range (s + 1))) (s + 1) Code.oracle s =
      some ⟨1, s + 1⟩ := by
  rw [Code.evaln_succ_oracle_eq_some]; exact ⟨le_rfl, 1, by simp, rfl⟩

/-- Example of true-stage certification: a genuine oracle-querying computation (`Code.oracle` on
input `2`) is certified at true stage `2 ∈ trueStages Finset.range` with positive sharp use
`3 = leastFresh Finset.range 2 + 1` and output
`1 ∈ Code.eval (stageLimit Finset.range).oracle Code.oracle 2`. -/
theorem exists_trueStage_certified_oracle_range :
    ∃ (s : ℕ) (d : Code.Halt),
      s ∈ trueStages Finset.range ∧ 0 < d.use ∧ d.use = leastFresh Finset.range s + 1 ∧
        Code.evaln (Code.setAnswers (Finset.range (s + 1))) (s + 1) Code.oracle 2 = some d ∧
          d.output ∈ Code.eval (stageLimit Finset.range).oracle Code.oracle 2 := by
  refine ⟨2, ⟨1, 3⟩, mem_trueStages_iff.mpr (isTrueStage_range 2), by simp, ?_,
    evaln_oracle_range_succ 2, ?_⟩
  · simp [leastFresh_range]
  · exact IsTrueStage.output_mem_eval_stageLimit Finset.range_mono (isTrueStage_range 2)
      (evaln_oracle_range_succ 2) (by simp [leastFresh_range])

/-- Necessity of the true-stage hypothesis for soundness: at an active stage `s` that is *not* a
true stage, a bounded oracle run against `A (s + 1)` with `d.use ≤ leastFresh A s + 1` can return a
spurious output not belonging to `Code.eval (stageLimit A).oracle c x`. -/
theorem exists_false_positive_not_isTrueStage :
    ∃ (A : ℕ → Finset ℕ) (s : ℕ) (d : Code.Halt),
      Monotone A ∧ (fresh A s).Nonempty ∧ ¬ IsTrueStage A s ∧
        d.use ≤ leastFresh A s + 1 ∧
          Code.evaln (Code.setAnswers (A (s + 1))) (s + 1) Code.oracle 0 = some d ∧
            d.output ∉ Code.eval (stageLimit A).oracle Code.oracle 0 := by
  let A : ℕ → Finset ℕ := fun s ↦ if s = 0 then ∅ else if s = 1 then {1} else {0, 1}
  have hA : Monotone A := by
    intro s t hst z hz; dsimp only [A] at hz ⊢; (split_ifs at hz ⊢ <;> simp_all); omega
  have hfresh0 : fresh A 0 = {1} := by ext z; simp [mem_fresh, A]
  have hleast : leastFresh A 0 = 1 := by
    apply leastFresh_eq_of_leastFresh?_eq_some; rw [leastFresh?_eq_some_iff, hfresh0]; simp
  have hnot_true : ¬ IsTrueStage A 0 := by
    rw [not_isTrueStage_iff]
    exact Or.inr ⟨1, Nat.zero_lt_one, 0, hleast ▸ Nat.zero_lt_one, by simp [mem_fresh, A]⟩
  have hd : Code.evaln (Code.setAnswers (A 1)) 1 Code.oracle 0 = some ⟨0, 1⟩ := by
    rw [Code.evaln_succ_oracle_eq_some]; exact ⟨le_rfl, 0, by simp [A], rfl⟩
  have hmem_lim : 0 ∈ stageLimit A := mem_stageLimit.mpr ⟨2, by simp [A]⟩
  refine ⟨A, 0, ⟨0, 1⟩, hA, hfresh0 ▸ Finset.singleton_nonempty 1, hnot_true,
    by simp [hleast], hd, ?_⟩
  simp [hmem_lim]

end TrueStageOracle

end PaperLib.Priority
