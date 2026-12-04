/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Combinatorics.HajnalAronszajnWalk

import Mathlib.Data.Set.Finite.List
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Todorčević Minimal Walks, $\rho_0$ and $\rho_1$ Coherence, and the Tree $T(\rho_1)$

Constructs Todorčević's upper trace `walkUpperTrace`, minimal-walk step weight `walkStepWeight`,
full step-weight code $\rho_0$ (`walkRho0`), maximum step-weight invariant $\rho_1$ (`walkRho1`),
exact modulo-finite coherence for $\rho_1$ and bounded finite-error coherence for $\rho_2$, and
the canonical Aronszajn tree $T(\rho_1)$ (`todorcevicRho1Tree`) under standard Lean axioms
(universe-polymorphic in `u`), building directly on `PaperLib.SetTheory.MinimalWalk` and
`Order.EndExtensionTree`:

## Main definitions

- `PaperLib.SetTheory.MinimalWalk.walkUpperTrace`: the upper trace set
  `{γ | γ ∈ walkTrace C hC α β}`.
- `PaperLib.SetTheory.MinimalWalk.walkStepWeight`: the step weight `|C β ∩ Set.Iio α|` of the
  minimal walk step from `β` toward `α < β`.
- `PaperLib.SetTheory.MinimalWalk.walkRho0`: Todorčević's full step-weight code
  `ρ₀(α, β) : List ℕ`.
- `PaperLib.SetTheory.MinimalWalk.walkRho1`: Todorčević's maximum step-weight invariant
  `ρ₁(α, β) : ℕ`.
- `PaperLib.SetTheory.MinimalWalk.todorcevicRho1Tree`: Todorčević's canonical Aronszajn tree
  $T(\rho_1) \subseteq \mathbb{N}^{<\omega_1}$.

## Main results

- `PaperLib.SetTheory.MinimalWalk.todorcevicCSequence_minimalWalk_traceFinite`: finiteness and
  structural invariants of `walkUpperTrace` and `walkTrace`.
- `PaperLib.SetTheory.MinimalWalk.walkStepWeight_lt_iff_walkStep_lt`,
  `PaperLib.SetTheory.MinimalWalk.walkRho0_injOn_Iic`: step determination and injectivity of
  `walkRho0 C hC · β` on `Set.Iic β`.
- `PaperLib.SetTheory.MinimalWalk.finite_setOf_walkRho1_le`: the finite-to-one property
  `{α < β | walkRho1 C hC α β ≤ n}.Finite`.
- `PaperLib.SetTheory.MinimalWalk.finite_setOf_walkRho1_ne`,
  `PaperLib.SetTheory.MinimalWalk.todorcevicRhoTwo_subadditive_coherentModFin`: exact
  modulo-finite coherence of `ρ₁`, bounded finite-error coherence of `ρ₁` and `ρ₂`, and trace
  (sub)additivity of `ρ₁` and `ρ₂`.
- `PaperLib.SetTheory.MinimalWalk.todorcevicAronszajn_fromRhoOne_noUncountBranch`:
  `todorcevicRho1Tree C hC` is an `Order.IsAronszajnTree` for every ladder system `(C, hC)`.

## References

* S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Mathematica **159** (1987),
  261–294.
* S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics **263**,
  Birkhäuser, Basel, 2007, Ch. 2 & Ch. 6, ISBN 978-3-7643-8528-6.

## Tags

minimal walks, ladder system, Aronszajn tree, rho0, rho1, rho2, set theory
-/

public section

universe u

open Cardinal Order

namespace PaperLib.SetTheory.MinimalWalk

private abbrev Omega1 : Type u := (Cardinal.aleph.{u} 1).ord.ToType

private lemma countable_Iio_omega1 (α : Omega1.{u}) : Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff]
  have htype : (Ordinal.type (α := Set.Iio α) LT.lt).card = #(Set.Iio α) :=
    Ordinal.card_type (α := Set.Iio α) LT.lt
  rw [Ordinal.type_Iio_lt α] at htype
  rw [← htype, ← Cardinal.lt_ord]
  exact Ordinal.typein_lt_self α

private lemma noMaxOrder_omega1 : NoMaxOrder Omega1.{u} :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

private lemma walkStep_eq_of_le_walkStep
    {C : Omega1.{u} → Set Omega1.{u}} {hC : IsLadderSystem C}
    {ξ α β : Omega1.{u}} (hξα : ξ ≤ α) (hαβ : α < β)
    (hαγ : α ≤ walkStep C hC ξ β (hξα.trans_lt hαβ)) :
    walkStep C hC ξ β (hξα.trans_lt hαβ) = walkStep C hC α β hαβ :=
  le_antisymm
    (walkStep_le_of_mem C hC (hξα.trans_lt hαβ) (walkStep_mem C hC hαβ)
      (hξα.trans (le_walkStep C hC hαβ)))
    (walkStep_le_of_mem C hC hαβ (walkStep_mem C hC (hξα.trans_lt hαβ)) hαγ)

/-! ### 1. Minimal Walk Finiteness & Upper Traces -/

section UpperTrace

variable (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
  (hC : IsLadderSystem C)

/-- The upper trace set `{γ | γ ∈ walkTrace C hC α β}` of Todorčević's minimal walk from `β` down
to `α`. -/
noncomputable def walkUpperTrace (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    Set (Cardinal.aleph.{u} 1).ord.ToType :=
  {γ | γ ∈ walkTrace C hC α β}

/-- Membership characterization for `walkUpperTrace`. -/
@[simp] theorem mem_walkUpperTrace_iff {α β γ : (Cardinal.aleph.{u} 1).ord.ToType} :
    γ ∈ walkUpperTrace C hC α β ↔ γ ∈ walkTrace C hC α β :=
  Iff.rfl

/-- Step-transition formula for `walkUpperTrace` when `α < β`. -/
theorem walkUpperTrace_of_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    walkUpperTrace C hC α β =
      insert β (walkUpperTrace C hC α (walkStep C hC α β h)) := by
  ext γ
  simp only [mem_walkUpperTrace_iff, Set.mem_insert_iff]
  rw [walkTrace_of_lt C hC h, List.mem_cons]

/-- Base formula for `walkUpperTrace` when `¬ α < β`. -/
theorem walkUpperTrace_of_not_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : ¬ α < β) :
    walkUpperTrace C hC α β = {β} := by
  ext γ
  simp only [mem_walkUpperTrace_iff, Set.mem_singleton_iff]
  rw [walkTrace_of_not_lt C hC h, List.mem_singleton]

/-- On the diagonal, `walkUpperTrace C hC α α = {α}`. -/
@[simp] theorem walkUpperTrace_self (α : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkUpperTrace C hC α α = {α} :=
  walkUpperTrace_of_not_lt C hC (lt_irrefl α)

/-- The upper trace `walkUpperTrace C hC α β` is always finite. -/
theorem finite_walkUpperTrace (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    (walkUpperTrace C hC α β).Finite :=
  (walkTrace C hC α β).finite_toSet

/-- **Minimal Walk Trace Finiteness & Structure**: for any ladder system `(C, hC)` on `ω₁` and
`α ≤ β`, `walkUpperTrace C hC α β` is finite, `walkTrace C hC α β` is strictly decreasing, starts
at `β`, ends at `α`, lies in `Set.Icc α β`, has length `walkRho2 C hC α β + 1`, and satisfies
exact step transition. -/
theorem todorcevicCSequence_minimalWalk_traceFinite
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (hαβ : α ≤ β) :
    (walkUpperTrace C hC α β).Finite ∧
      (walkTrace C hC α β).Pairwise (· > ·) ∧
      (walkTrace C hC α β).head (walkTrace_ne_nil C hC α β) = β ∧
      (walkTrace C hC α β).getLast (walkTrace_ne_nil C hC α β) = α ∧
      (∀ γ ∈ walkUpperTrace C hC α β, γ ∈ Set.Icc α β) ∧
      (walkTrace C hC α β).length = walkRho2 C hC α β + 1 ∧
      (∀ hlt : α < β,
        walkTrace C hC α β = β :: walkTrace C hC α (walkStep C hC α β hlt)) :=
  ⟨finite_walkUpperTrace C hC α β,
   walkTrace_pairwise_gt C hC α β,
   walkTrace_head C hC α β,
   walkTrace_getLast C hC hαβ,
   fun _ hγ ↦ walkTrace_mem_Icc C hC hαβ hγ,
   walkTrace_length_eq_walkRho2_succ C hC α β,
   fun hlt ↦ walkTrace_of_lt C hC hlt⟩

end UpperTrace

/-! ### 2. Step Weight, Full Code `ρ₀`, and Maximum Weight `ρ₁` -/

section RhoZeroOne

variable (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
  (hC : IsLadderSystem C)

/-- The step weight `|C β ∩ Set.Iio α|` of the minimal walk step from `β` toward `α < β`. -/
noncomputable def walkStepWeight (α β : (Cardinal.aleph.{u} 1).ord.ToType) (h : α < β) : ℕ :=
  ((isLadderSystem_iff.mp hC).2.2 β α h).toFinset.card

/-- Cardinality characterization of `walkStepWeight` via `Set.ncard`. -/
theorem walkStepWeight_eq_ncard (α β : (Cardinal.aleph.{u} 1).ord.ToType) (h : α < β) :
    walkStepWeight C hC α β h = (C β ∩ Set.Iio α).ncard := by
  dsimp only [walkStepWeight]
  rw [Set.ncard_eq_toFinset_card _ ((isLadderSystem_iff.mp hC).2.2 β α h)]

/-- `C β ∩ Set.Iio α` coincides with `C β ∩ Set.Iio (walkStep C hC α β h)`. -/
theorem inter_Iio_eq_inter_Iio_walkStep
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    C β ∩ Set.Iio α = C β ∩ Set.Iio (walkStep C hC α β h) := by
  ext δ
  simp only [Set.mem_inter_iff, Set.mem_Iio]
  refine ⟨fun ⟨hδC, hδα⟩ ↦ ⟨hδC, hδα.trans_le (le_walkStep C hC h)⟩,
    fun ⟨hδC, hδstep⟩ ↦ ⟨hδC, ?_⟩⟩
  by_contra hnot
  exact hδstep.not_ge (walkStep_le_of_mem C hC h hδC (not_lt.mp hnot))

/-- Monotonicity of `walkStepWeight C hC · β ·` in `α`. -/
@[gcongr]
theorem walkStepWeight_mono
    {α₁ α₂ β : (Cardinal.aleph.{u} 1).ord.ToType}
    (h₁ : α₁ < β) (h₂ : α₂ < β) (hle : α₁ ≤ α₂) :
    walkStepWeight C hC α₁ β h₁ ≤ walkStepWeight C hC α₂ β h₂ := by
  dsimp only [walkStepWeight]
  refine Finset.card_le_card fun δ hδ ↦ ?_
  rw [Set.Finite.mem_toFinset] at hδ ⊢
  exact ⟨hδ.1, hδ.2.trans_le hle⟩

/-- `walkStepWeight` strictly preserves `<` between `walkStep` values. -/
theorem walkStepWeight_lt_iff_walkStep_lt
    {α₁ α₂ β : (Cardinal.aleph.{u} 1).ord.ToType} (h₁ : α₁ < β) (h₂ : α₂ < β) :
    walkStepWeight C hC α₁ β h₁ < walkStepWeight C hC α₂ β h₂ ↔
      walkStep C hC α₁ β h₁ < walkStep C hC α₂ β h₂ := by
  have hsub : ∀ {x y : Omega1.{u}} (hx : x < β) (hy : y < β),
      walkStep C hC x β hx < walkStep C hC y β hy →
      walkStepWeight C hC x β hx < walkStepWeight C hC y β hy := by
    intro x y hx hy hlt
    dsimp only [walkStepWeight]
    refine Finset.card_lt_card ⟨fun δ hδ ↦ ?_, fun hsub_rev ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset] at hδ ⊢
      rw [inter_Iio_eq_inter_Iio_walkStep C hC hx] at hδ
      rw [inter_Iio_eq_inter_Iio_walkStep C hC hy]
      exact ⟨hδ.1, hδ.2.trans hlt⟩
    · have hmem : walkStep C hC x β hx ∈ ((isLadderSystem_iff.mp hC).2.2 β y hy).toFinset := by
        rw [Set.Finite.mem_toFinset, inter_Iio_eq_inter_Iio_walkStep C hC hy]
        exact ⟨walkStep_mem C hC hx, hlt⟩
      have hbad := hsub_rev hmem
      rw [Set.Finite.mem_toFinset, inter_Iio_eq_inter_Iio_walkStep C hC hx] at hbad
      exact (lt_irrefl _ (Set.mem_Iio.mp hbad.2)).elim
  refine ⟨fun hlt ↦ ?_, hsub h₁ h₂⟩
  rcases lt_trichotomy (walkStep C hC α₁ β h₁) (walkStep C hC α₂ β h₂) with h | heq | h
  · exact h
  · exfalso
    have heq_set : C β ∩ Set.Iio α₁ = C β ∩ Set.Iio α₂ := by
      rw [inter_Iio_eq_inter_Iio_walkStep C hC h₁, heq,
        ← inter_Iio_eq_inter_Iio_walkStep C hC h₂]
    have hcard : walkStepWeight C hC α₁ β h₁ = walkStepWeight C hC α₂ β h₂ := by
      dsimp only [walkStepWeight]
      congr 1
      ext δ
      simp only [Set.Finite.mem_toFinset, heq_set]
    exact hlt.ne hcard
  · exact (hlt.trans (hsub h₂ h₁ h)).false.elim

/-- `walkStep` values agree if and only if their `walkStepWeight` values agree. -/
theorem walkStepWeight_eq_iff_walkStep_eq
    {α₁ α₂ β : (Cardinal.aleph.{u} 1).ord.ToType} (h₁ : α₁ < β) (h₂ : α₂ < β) :
    walkStepWeight C hC α₁ β h₁ = walkStepWeight C hC α₂ β h₂ ↔
      walkStep C hC α₁ β h₁ = walkStep C hC α₂ β h₂ := by
  rw [← not_ne_iff, ← not_ne_iff (a := walkStep C hC α₁ β h₁), ne_iff_lt_or_gt,
    ne_iff_lt_or_gt, walkStepWeight_lt_iff_walkStep_lt C hC h₁ h₂,
    walkStepWeight_lt_iff_walkStep_lt C hC h₂ h₁]

/-- Equal step weights at `β` yield equal minimal walk steps. -/
theorem walkStep_eq_of_walkStepWeight_eq
    {α₁ α₂ β : (Cardinal.aleph.{u} 1).ord.ToType} (h₁ : α₁ < β) (h₂ : α₂ < β)
    (heq : walkStepWeight C hC α₁ β h₁ = walkStepWeight C hC α₂ β h₂) :
    walkStep C hC α₁ β h₁ = walkStep C hC α₂ β h₂ :=
  (walkStepWeight_eq_iff_walkStep_eq C hC h₁ h₂).mp heq

/-- Todorčević's full step-weight code `ρ₀(α, β) : List ℕ` along the minimal walk from `β` down
to `α`. -/
noncomputable def walkRho0 (α β : (Cardinal.aleph.{u} 1).ord.ToType) : List ℕ :=
  WellFounded.fix wellFounded_lt
    (fun b rec ↦ if h : α < b then
      walkStepWeight C hC α b h :: rec (walkStep C hC α b h) (walkStep_lt C hC h)
    else []) β

/-- Recursive unfolding of `walkRho0` when `α < β`. -/
theorem walkRho0_of_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    walkRho0 C hC α β =
      walkStepWeight C hC α β h :: walkRho0 C hC α (walkStep C hC α β h) := by
  dsimp only [walkRho0]; rw [WellFounded.fix_eq, dite_eq_left h]

/-- Base unfolding of `walkRho0` when `¬ α < β`. -/
theorem walkRho0_of_not_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : ¬ α < β) :
    walkRho0 C hC α β = [] := by
  dsimp only [walkRho0]; rw [WellFounded.fix_eq, dite_eq_right h]

/-- On the diagonal, `walkRho0 C hC α α = []`. -/
@[simp] theorem walkRho0_self (α : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkRho0 C hC α α = [] :=
  walkRho0_of_not_lt C hC (lt_irrefl α)

/-- The length of `walkRho0 C hC α β` equals `walkRho2 C hC α β`. -/
@[simp] theorem walkRho0_length_eq_walkRho2
    (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    (walkRho0 C hC α β).length = walkRho2 C hC α β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [walkRho0_of_lt C hC h, walkRho2_of_lt C hC h, List.length_cons,
        ih _ (walkStep_lt C hC h)]
      omega
    · rw [walkRho0_of_not_lt C hC h, walkRho2_of_not_lt C hC h]; rfl

/-- For `α ≤ β`, `walkRho0 C hC α β = []` if and only if `α = β`. -/
theorem walkRho0_eq_nil_iff {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α ≤ β) :
    walkRho0 C hC α β = [] ↔ α = β := by
  refine ⟨fun hnil ↦ ?_, fun heq ↦ heq ▸ walkRho0_self C hC α⟩
  have hlen : walkRho2 C hC α β = 0 := by
    rw [← walkRho0_length_eq_walkRho2 C hC α β, hnil, List.length_nil]
  exact (walkRho2_eq_zero_iff C hC h).mp hlen

/-- **Injectivity of `ρ₀` on `Set.Iic β`**: if `α₁, α₂ ≤ β` and `walkRho0 C hC α₁ β =
walkRho0 C hC α₂ β`, then `α₁ = α₂`. -/
theorem walkRho0_injOn_Iic (β : (Cardinal.aleph.{u} 1).ord.ToType) :
    Set.InjOn (fun α ↦ walkRho0 C hC α β) (Set.Iic β) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro α₁ h₁ α₂ h₂ heq
    dsimp only at heq
    rw [Set.mem_Iic] at h₁ h₂
    rcases eq_or_lt_of_le h₁ with rfl | h₁lt
    · rw [walkRho0_self] at heq
      exact ((walkRho0_eq_nil_iff C hC h₂).mp heq.symm).symm
    · rcases eq_or_lt_of_le h₂ with rfl | h₂lt
      · rw [walkRho0_self] at heq
        exact (walkRho0_eq_nil_iff C hC h₁).mp heq
      · rw [walkRho0_of_lt C hC h₁lt, walkRho0_of_lt C hC h₂lt, List.cons.injEq] at heq
        have hstep := walkStep_eq_of_walkStepWeight_eq C hC h₁lt h₂lt heq.1
        have htail : walkRho0 C hC α₁ (walkStep C hC α₁ β h₁lt) =
            walkRho0 C hC α₂ (walkStep C hC α₁ β h₁lt) := by
          rw [heq.2, hstep]
        exact ih _ (walkStep_lt C hC h₁lt) (le_walkStep C hC h₁lt)
          (hstep ▸ le_walkStep C hC h₂lt) htail

/-- **Injectivity of `ρ₀` on `Set.Iio β`**: `walkRho0 C hC · β` is injective below `β`. -/
theorem walkRho0_injOn_Iio (β : (Cardinal.aleph.{u} 1).ord.ToType) :
    Set.InjOn (fun α ↦ walkRho0 C hC α β) (Set.Iio β) :=
  (walkRho0_injOn_Iic C hC β).mono fun _ h ↦ Set.mem_Iic.mpr (Set.mem_Iio.mp h).le

/-- Todorčević's maximum step-weight function `ρ₁(α, β) : ℕ`, defined as the maximum entry of
`walkRho0 C hC α β`. -/
noncomputable def walkRho1 (α β : (Cardinal.aleph.{u} 1).ord.ToType) : ℕ :=
  (walkRho0 C hC α β).foldr max 0

/-- Formula expressing `walkRho1` as the list maximum of `walkRho0`. -/
theorem walkRho1_eq_foldr_max (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkRho1 C hC α β = (walkRho0 C hC α β).foldr max 0 := by
  dsimp only [walkRho1]

/-- Base unfolding of `walkRho1` when `¬ α < β`. -/
theorem walkRho1_of_not_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : ¬ α < β) :
    walkRho1 C hC α β = 0 := by
  dsimp only [walkRho1]; rw [walkRho0_of_not_lt C hC h]; rfl

/-- Recursive unfolding of `walkRho1` when `α < β`. -/
theorem walkRho1_of_lt {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    walkRho1 C hC α β =
      max (walkStepWeight C hC α β h) (walkRho1 C hC α (walkStep C hC α β h)) := by
  dsimp only [walkRho1]; rw [walkRho0_of_lt C hC h, List.foldr_cons]

/-- On the diagonal, `walkRho1 C hC α α = 0`. -/
@[simp] theorem walkRho1_self (α : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkRho1 C hC α α = 0 :=
  walkRho1_of_not_lt C hC (lt_irrefl α)

/-- The initial step weight bounds `walkRho1` from below. -/
theorem walkStepWeight_le_walkRho1
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    walkStepWeight C hC α β h ≤ walkRho1 C hC α β := by
  rw [walkRho1_of_lt C hC h]; exact le_max_left _ _

/-- The tail value `walkRho1 C hC α (walkStep C hC α β h)` is at most `walkRho1 C hC α β`. -/
theorem walkRho1_step_le_walkRho1
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    walkRho1 C hC α (walkStep C hC α β h) ≤ walkRho1 C hC α β := by
  rw [walkRho1_of_lt C hC h]; exact le_max_right _ _

/-- Upper-bound characterization of `walkRho1` when `α < β`. -/
theorem walkRho1_le_iff_of_lt
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) (n : ℕ) :
    walkRho1 C hC α β ≤ n ↔
      walkStepWeight C hC α β h ≤ n ∧ walkRho1 C hC α (walkStep C hC α β h) ≤ n := by
  rw [walkRho1_of_lt C hC h, max_le_iff]

/-- Every entry appearing in `walkRho0 C hC α β` is bounded above by `walkRho1 C hC α β`. -/
theorem le_walkRho1_of_mem_walkRho0
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} {w : ℕ}
    (hw : w ∈ walkRho0 C hC α β) :
    w ≤ walkRho1 C hC α β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [walkRho0_of_lt C hC h, List.mem_cons] at hw
      rcases hw with rfl | htail
      · exact walkStepWeight_le_walkRho1 C hC h
      · exact (ih _ (walkStep_lt C hC h) htail).trans (walkRho1_step_le_walkRho1 C hC h)
    · rw [walkRho0_of_not_lt C hC h, List.mem_nil_iff] at hw
      exact hw.elim

/-- `walkRho1 C hC α β ≤ n` if and only if every weight in `walkRho0 C hC α β` is at most `n`. -/
theorem walkRho1_le_iff_forall_mem
    (α β : (Cardinal.aleph.{u} 1).ord.ToType) (n : ℕ) :
    walkRho1 C hC α β ≤ n ↔ ∀ w ∈ walkRho0 C hC α β, w ≤ n := by
  refine ⟨fun hle _ hw ↦ (le_walkRho1_of_mem_walkRho0 C hC hw).trans hle, fun hall ↦ ?_⟩
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [walkRho1_le_iff_of_lt C hC h]
      refine ⟨hall _ ?_, ih _ (walkStep_lt C hC h) fun w hw ↦ hall w ?_⟩
      · rw [walkRho0_of_lt C hC h]; exact List.mem_cons_self
      · rw [walkRho0_of_lt C hC h]; exact List.mem_cons_of_mem _ hw
    · rw [walkRho1_of_not_lt C hC h]; exact Nat.zero_le n

private lemma finite_image_walkStep_of_walkRho1_le
    (β : Omega1.{u}) (n : ℕ) :
    {γ : Omega1.{u} | ∃ (α : Omega1.{u}) (h : α < β),
      walkRho1 C hC α β ≤ n ∧ γ = walkStep C hC α β h}.Finite := by
  by_contra hinf
  obtain ⟨F, hFG, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let γ := F.max' hFne
  obtain ⟨α, hαβ, hρle, hγα⟩ := hFG (F.max'_mem hFne)
  have hγ_eq : γ = walkStep C hC α β hαβ := hγα
  have hwt : walkStepWeight C hC α β hαβ ≤ n :=
    (walkStepWeight_le_walkRho1 C hC hαβ).trans hρle
  have hγlt : γ < β := hγ_eq ▸ walkStep_lt C hC hαβ
  have hsub_fin : F.erase γ ⊆ ((isLadderSystem_iff.mp hC).2.2 β γ hγlt).toFinset := by
    intro δ hδ
    rw [Finset.mem_erase] at hδ
    obtain ⟨α', hα'β, _, hδα'⟩ := hFG hδ.2
    have hδlt : δ < γ := lt_of_le_of_ne (F.le_max' δ hδ.2) hδ.1
    exact (Set.Finite.mem_toFinset ((isLadderSystem_iff.mp hC).2.2 β γ hγlt)).mpr
      ⟨hδα' ▸ walkStep_mem C hC hα'β, hδlt⟩
  have hcard_er : (F.erase γ).card = n + 1 := by
    rw [Finset.card_erase_of_mem (F.max'_mem hFne), hFcard]; omega
  have hcard_le :
      (F.erase γ).card ≤ ((isLadderSystem_iff.mp hC).2.2 β γ hγlt).toFinset.card :=
    Finset.card_le_card hsub_fin
  have hcard_eq :
      ((isLadderSystem_iff.mp hC).2.2 β γ hγlt).toFinset.card = walkStepWeight C hC α β hαβ := by
    dsimp only [walkStepWeight]
    congr 1
    ext δ
    simp only [Set.Finite.mem_toFinset]
    rw [hγ_eq, ← inter_Iio_eq_inter_Iio_walkStep C hC hαβ]
  omega

/-- **Finite-to-One Property of `ρ₁`**: for every `β < ω₁` and `n : ℕ`, the sublevel set
`{α < β | walkRho1 C hC α β ≤ n}` is finite. -/
theorem finite_setOf_walkRho1_le
    (β : (Cardinal.aleph.{u} 1).ord.ToType) (n : ℕ) :
    {α : (Cardinal.aleph.{u} 1).ord.ToType | α < β ∧ walkRho1 C hC α β ≤ n}.Finite := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    -- Step 1: Collect the finitely many first steps `γ = walkStep C hC α β` with `ρ₁(α, β) ≤ n`.
    let G : Set Omega1.{u} :=
      {γ | ∃ (α : Omega1.{u}) (h : α < β),
        walkRho1 C hC α β ≤ n ∧ γ = walkStep C hC α β h}
    have hG_fin : G.Finite := finite_image_walkStep_of_walkRho1_le C hC β n
    -- Step 2: Every `α < β` either hits `walkStep = α ∈ G` or recurses strictly below `γ ∈ G`.
    have hsub : {α : Omega1.{u} | α < β ∧ walkRho1 C hC α β ≤ n} ⊆
        G ∪ ⋃ γ ∈ G, {α : Omega1.{u} | α < γ ∧ walkRho1 C hC α γ ≤ n} := by
      intro α ⟨hαβ, hρle⟩
      rcases eq_or_lt_of_le (le_walkStep C hC hαβ) with heq | hlt
      · exact Or.inl ⟨α, hαβ, hρle, heq⟩
      · refine Or.inr (Set.mem_biUnion ⟨α, hαβ, hρle, rfl⟩ ⟨hlt, ?_⟩)
        exact (walkRho1_step_le_walkRho1 C hC hαβ).trans hρle
    refine (hG_fin.union (hG_fin.biUnion fun γ hγ ↦ ?_)).subset hsub
    obtain ⟨α, hαβ, _, rfl⟩ := hγ
    exact ih _ (walkStep_lt C hC hαβ)

end RhoZeroOne

/-! ### 3. Coherence & Subadditivity of `ρ₁` and `ρ₂` -/

section Coherence

variable (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
  (hC : IsLadderSystem C)

/-- **Exact Mod-Finite Coherence of `ρ₁`**: for all `α ≤ β < ω₁`, `walkRho1 C hC ξ α` and
`walkRho1 C hC ξ β` agree for all but finitely many `ξ < α`. -/
theorem finite_setOf_walkRho1_ne
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (hαβ : α ≤ β) :
    {ξ : (Cardinal.aleph.{u} 1).ord.ToType |
      ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ β}.Finite := by
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · simp only [ne_eq, not_true_eq_false, and_false, Set.ofPred_false, Set.finite_empty]
    · let η := walkStep C hC α β hlt
      let F := C β ∩ Set.Iio α
      have hF : F.Finite := (isLadderSystem_iff.mp hC).2.2 β α hlt
      let k := walkStepWeight C hC α β hlt
      -- Step 1: Apply the induction hypothesis at `η < β` and at `α < β` over `γ ∈ F`.
      have hS1 : {ξ : Omega1.{u} | ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ η}.Finite :=
        ih η (walkStep_lt C hC hlt) (le_walkStep C hC hlt)
      have hS2 : {ξ : Omega1.{u} | ξ < α ∧ walkRho1 C hC ξ α ≤ k}.Finite :=
        finite_setOf_walkRho1_le C hC α k
      have hS4 : (⋃ γ ∈ F,
          {ξ : Omega1.{u} | ξ < γ ∧ walkRho1 C hC ξ γ ≠ walkRho1 C hC ξ α}).Finite :=
        hF.biUnion fun γ hγ ↦ ih α hlt (le_of_lt hγ.2)
      have hS5 : (⋃ γ ∈ F, {ξ : Omega1.{u} | ξ < γ ∧ walkRho1 C hC ξ γ ≤ k}).Finite :=
        hF.biUnion fun γ _ ↦ finite_setOf_walkRho1_le C hC γ k
      -- Step 2: Cover all discrepancies `ξ < α` according to whether `α ≤ walkStep C hC ξ β`.
      have hsub : {ξ : Omega1.{u} | ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ β} ⊆
          ({ξ | ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ η} ∪
            {ξ | ξ < α ∧ walkRho1 C hC ξ α ≤ k}) ∪
          (F ∪ ((⋃ γ ∈ F, {ξ | ξ < γ ∧ walkRho1 C hC ξ γ ≠ walkRho1 C hC ξ α}) ∪
            (⋃ γ ∈ F, {ξ | ξ < γ ∧ walkRho1 C hC ξ γ ≤ k}))) := by
        intro ξ ⟨hξα, hne⟩
        have hξβ : ξ < β := hξα.trans hlt
        let γ := walkStep C hC ξ β hξβ
        by_cases hαγ : α ≤ γ
        · left
          have hγη : γ = η := walkStep_eq_of_le_walkStep hξα.le hlt hαγ
          have hwk : walkStepWeight C hC ξ β hξβ = k :=
            (walkStepWeight_eq_iff_walkStep_eq C hC hξβ hlt).mpr hγη
          have hρξβ : walkRho1 C hC ξ β = max k (walkRho1 C hC ξ η) := by
            rw [walkRho1_of_lt C hC hξβ, hwk, show walkStep C hC ξ β hξβ = η from hγη]
          by_cases hEq : walkRho1 C hC ξ α = walkRho1 C hC ξ η
          · right
            refine ⟨hξα, ?_⟩
            rw [hρξβ, ← hEq] at hne
            by_contra hgt
            push Not at hgt
            exact hne (max_eq_right hgt.le).symm
          · exact Or.inl ⟨hξα, hEq⟩
        · right
          push Not at hαγ
          have hγF : γ ∈ F := ⟨walkStep_mem C hC hξβ, hαγ⟩
          rcases eq_or_lt_of_le (le_walkStep C hC hξβ) with heq | hξγ
          · exact Or.inl (heq ▸ hγF)
          · right
            have hw_le : walkStepWeight C hC ξ β hξβ ≤ k :=
              walkStepWeight_mono C hC hξβ hlt hξα.le
            have hρξβ : walkRho1 C hC ξ β =
                max (walkStepWeight C hC ξ β hξβ) (walkRho1 C hC ξ γ) :=
              walkRho1_of_lt C hC hξβ
            by_cases hEq : walkRho1 C hC ξ γ = walkRho1 C hC ξ α
            · right
              refine Set.mem_biUnion hγF ⟨hξγ, ?_⟩
              rw [hρξβ, hEq] at hne
              by_contra hgt
              push Not at hgt
              rw [hEq] at hgt
              exact hne (max_eq_right (hw_le.trans hgt.le)).symm
            · exact Or.inl (Set.mem_biUnion hγF ⟨hξγ, hEq⟩)
      exact ((hS1.union hS2).union (hF.union (hS4.union hS5))).subset hsub

/-- **Bounded Finite-Error Coherence of `ρ₁`**: for all `α ≤ β < ω₁`,
`|ρ₁(ξ, α) - ρ₁(ξ, β)|` is uniformly bounded for `ξ < α`. -/
theorem exists_bound_natAbs_sub_walkRho1
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (hαβ : α ≤ β) :
    ∃ M : ℕ, ∀ ξ < α,
      Int.natAbs ((walkRho1 C hC ξ α : ℤ) - (walkRho1 C hC ξ β : ℤ)) ≤ M := by
  classical
  let E : Set Omega1.{u} := {ξ | ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ β}
  have hE : E.Finite := finite_setOf_walkRho1_ne C hC hαβ
  let M : ℕ :=
    hE.toFinset.sup fun ξ ↦ Int.natAbs ((walkRho1 C hC ξ α : ℤ) - (walkRho1 C hC ξ β : ℤ))
  refine ⟨M, fun ξ hξ ↦ ?_⟩
  by_cases hEq : walkRho1 C hC ξ α = walkRho1 C hC ξ β
  · simp [hEq]
  · exact Finset.le_sup (f := fun ξ ↦
        Int.natAbs ((walkRho1 C hC ξ α : ℤ) - (walkRho1 C hC ξ β : ℤ)))
      ((Set.Finite.mem_toFinset hE).mpr ⟨hξ, hEq⟩)

/-- **Trace Subadditivity of `ρ₁`**: whenever `α ≤ β` and `β ∈ walkTrace C hC α γ`,
`walkRho1 C hC α γ ≤ max (walkRho1 C hC α β) (walkRho1 C hC β γ)`. -/
theorem walkRho1_le_max_of_mem_walkTrace
    {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}
    (hαβ : α ≤ β) (hβ_tr : β ∈ walkTrace C hC α γ) :
    walkRho1 C hC α γ ≤ max (walkRho1 C hC α β) (walkRho1 C hC β γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    by_cases hβγ : β = γ
    · subst hβγ; simp
    · have hαγ : α < γ := by
        by_contra hnot
        rw [walkTrace_of_not_lt C hC hnot, List.mem_singleton] at hβ_tr
        exact hβγ hβ_tr
      rw [walkTrace_of_lt C hC hαγ, List.mem_cons] at hβ_tr
      have hβ_tail : β ∈ walkTrace C hC α (walkStep C hC α γ hαγ) := hβ_tr.resolve_left hβγ
      have hβ_icc := walkTrace_mem_Icc C hC (le_walkStep C hC hαγ) hβ_tail
      have hβlt : β < γ := hβ_icc.2.trans_lt (walkStep_lt C hC hαγ)
      have hstep_eq : walkStep C hC β γ hβlt = walkStep C hC α γ hαγ :=
        (walkStep_eq_of_le_walkStep hαβ hβlt hβ_icc.2).symm
      have hw_le : walkStepWeight C hC α γ hαγ ≤ walkStepWeight C hC β γ hβlt :=
        walkStepWeight_mono C hC hαγ hβlt hαβ
      have hih := ih _ (walkStep_lt C hC hαγ) hβ_tail
      rw [walkRho1_of_lt C hC hαγ, walkRho1_of_lt C hC hβlt]
      have hih' : walkRho1 C hC α (walkStep C hC α γ hαγ) ≤
          max (walkRho1 C hC α β) (walkRho1 C hC β (walkStep C hC β γ hβlt)) := by
        rwa [hstep_eq]
      exact max_le (hw_le.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (hih'.trans (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))))

/-- **Bounded Finite-Error Coherence of `ρ₂`**: for all `α ≤ β < ω₁`,
`|ρ₂(ξ, α) - ρ₂(ξ, β)|` is uniformly bounded for `ξ < α`. -/
theorem exists_bound_natAbs_sub_walkRho2
    {α β : (Cardinal.aleph.{u} 1).ord.ToType} (hαβ : α ≤ β) :
    ∃ M : ℕ, ∀ ξ < α,
      Int.natAbs ((walkRho2 C hC ξ α : ℤ) - (walkRho2 C hC ξ β : ℤ)) ≤ M := by
  classical
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact ⟨0, fun _ _ ↦ by simp⟩
    · let η := walkStep C hC α β hlt
      let F := C β ∩ Set.Iio α
      have hF : F.Finite := (isLadderSystem_iff.mp hC).2.2 β α hlt
      -- Step 1: Collect uniform error bounds from `η < β` and from each `γ ∈ F` below `α < β`.
      obtain ⟨M₀, hM₀⟩ := ih η (walkStep_lt C hC hlt) (le_walkStep C hC hlt)
      have hM_γ : ∀ γ : Omega1.{u}, γ ∈ F →
          ∃ Mγ : ℕ, ∀ ξ < γ,
            Int.natAbs ((walkRho2 C hC ξ γ : ℤ) - (walkRho2 C hC ξ α : ℤ)) ≤ Mγ :=
        fun γ hγ ↦ ih α hlt (le_of_lt hγ.2)
      let M₁ : ℕ := hF.toFinset.sup fun γ ↦ walkRho2 C hC γ α + 1
      let M₂ : ℕ := hF.toFinset.sup fun γ ↦
        if h : γ ∈ F then Classical.choose (hM_γ γ h) else 0
      -- Step 2: Combine bounds across `α ≤ walkStep C hC ξ β`, `ξ = γ`, and `ξ < γ`.
      refine ⟨max (M₀ + 1) (max M₁ (M₂ + 1)), fun ξ hξα ↦ ?_⟩
      have hξβ : ξ < β := hξα.trans hlt
      let γ := walkStep C hC ξ β hξβ
      by_cases hαγ : α ≤ γ
      · have hγη : γ = η := walkStep_eq_of_le_walkStep hξα.le hlt hαγ
        have hρξβ : walkRho2 C hC ξ β = 1 + walkRho2 C hC ξ η := by
          rw [walkRho2_of_lt C hC hξβ, show walkStep C hC ξ β hξβ = η from hγη]
        have hbound0 := hM₀ ξ hξα
        rw [hρξβ]
        refine le_trans ?_ (le_max_left _ _)
        omega
      · push Not at hαγ
        have hγF : γ ∈ F := ⟨walkStep_mem C hC hξβ, hαγ⟩
        rcases eq_or_lt_of_le (le_walkStep C hC hξβ) with heq | hξγ
        · have hρξγ : walkRho2 C hC ξ γ = 0 := by rw [heq, walkRho2_self]
          have hρξβ : walkRho2 C hC ξ β = 1 := by
            rw [walkRho2_of_lt C hC hξβ]; change 1 + walkRho2 C hC ξ γ = 1; rw [hρξγ]
          have hle1 : walkRho2 C hC ξ α + 1 ≤ M₁ := by
            have hsup := Finset.le_sup (f := fun δ ↦ walkRho2 C hC δ α + 1)
              ((Set.Finite.mem_toFinset hF).mpr hγF)
            dsimp only [γ] at hsup
            rwa [← heq] at hsup
          rw [hρξβ]
          refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
          omega
        · have hρξβ : walkRho2 C hC ξ β = 1 + walkRho2 C hC ξ γ := walkRho2_of_lt C hC hξβ
          have hboundγ := Classical.choose_spec (hM_γ γ hγF) ξ hξγ
          have hle2 : Classical.choose (hM_γ γ hγF) ≤ M₂ := by
            have hsup := Finset.le_sup
              (f := fun δ ↦ if h : δ ∈ F then Classical.choose (hM_γ δ h) else 0)
              ((Set.Finite.mem_toFinset hF).mpr hγF)
            simpa [hγF] using hsup
          rw [hρξβ]
          refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
          omega

/-- Trace subadditivity of `ρ₂`: whenever `α ≤ γ` and `β ∈ walkTrace C hC α γ`,
`walkRho2 C hC α γ ≤ walkRho2 C hC β γ + walkRho2 C hC α β`. -/
theorem walkRho2_le_add_of_mem_walkTrace
    {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}
    (hαγ : α ≤ γ) (hβ_tr : β ∈ walkTrace C hC α γ) :
    walkRho2 C hC α γ ≤ walkRho2 C hC β γ + walkRho2 C hC α β :=
  (walkRho2_add_of_mem_walkTrace C hC hαγ hβ_tr).le

/-- **Todorčević Coherence and Subadditivity Package for `ρ₁` and `ρ₂`**:
combines (i) exact mod-finite coherence of `ρ₁`, (ii) bounded finite-error coherence of `ρ₁`,
(iii) trace subadditivity of `ρ₁`, (iv) bounded finite-error coherence of `ρ₂`, (v) exact trace
additivity of `ρ₂`, and (vi) eventual threshold additivity of `ρ₂`. -/
theorem todorcevicRhoTwo_subadditive_coherentModFin :
    (∀ {α β : (Cardinal.aleph.{u} 1).ord.ToType}, α ≤ β →
      {ξ : (Cardinal.aleph.{u} 1).ord.ToType |
        ξ < α ∧ walkRho1 C hC ξ α ≠ walkRho1 C hC ξ β}.Finite) ∧
    (∀ {α β : (Cardinal.aleph.{u} 1).ord.ToType}, α ≤ β →
      ∃ M : ℕ, ∀ ξ < α,
        Int.natAbs ((walkRho1 C hC ξ α : ℤ) - (walkRho1 C hC ξ β : ℤ)) ≤ M) ∧
    (∀ {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}, α ≤ β → β ∈ walkTrace C hC α γ →
      walkRho1 C hC α γ ≤ max (walkRho1 C hC α β) (walkRho1 C hC β γ)) ∧
    (∀ {α β : (Cardinal.aleph.{u} 1).ord.ToType}, α ≤ β →
      ∃ M : ℕ, ∀ ξ < α,
        Int.natAbs ((walkRho2 C hC ξ α : ℤ) - (walkRho2 C hC ξ β : ℤ)) ≤ M) ∧
    (∀ {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}, α ≤ γ → β ∈ walkTrace C hC α γ →
      walkRho2 C hC α γ = walkRho2 C hC β γ + walkRho2 C hC α β) ∧
    (∀ {β γ : (Cardinal.aleph.{u} 1).ord.ToType}, ¬ IsMin β → β < γ →
      ∃ Δ : (Cardinal.aleph.{u} 1).ord.ToType, Δ < β ∧
        ∀ α : (Cardinal.aleph.{u} 1).ord.ToType, Δ < α → α ≤ β →
          walkRho2 C hC α γ = walkRho2 C hC β γ + walkRho2 C hC α β) :=
  ⟨fun h ↦ finite_setOf_walkRho1_ne C hC h,
   fun h ↦ exists_bound_natAbs_sub_walkRho1 C hC h,
   fun hαβ htr ↦ walkRho1_le_max_of_mem_walkTrace C hC hαβ htr,
   fun h ↦ exists_bound_natAbs_sub_walkRho2 C hC h,
   fun hαγ htr ↦ walkRho2_add_of_mem_walkTrace C hC hαγ htr,
   fun hβ hβγ ↦ exists_threshold_walkRho2_add C hC hβ hβγ⟩

end Coherence

/-! ### 4. Todorčević's Canonical Aronszajn Tree $T(\rho_1)$ and Concrete Witnesses -/

section Tree

variable (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
  (hC : IsLadderSystem C)

/-- Todorčević's canonical Aronszajn tree $T(\rho_1)$: initial segments of the fibres
`fun i ↦ walkRho1 C hC i α` inside `EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ`. -/
noncomputable def todorcevicRho1Tree :
    Set (Order.EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) :=
  {s | ∃ α : (Cardinal.aleph.{u} 1).ord.ToType,
    s.len ≤ α ∧ ∀ i : Set.Iio s.len, s.val i = walkRho1 C hC i.1 α}

/-- Membership characterization for `todorcevicRho1Tree`. -/
theorem mem_todorcevicRho1Tree_iff
    {s : Order.EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ} :
    s ∈ todorcevicRho1Tree C hC ↔
      ∃ α : (Cardinal.aleph.{u} 1).ord.ToType,
        s.len ≤ α ∧ ∀ i : Set.Iio s.len, s.val i = walkRho1 C hC i.1 α :=
  Iff.rfl

/-- `todorcevicRho1Tree C hC` is downward closed under initial-segment restrictions. -/
theorem restrict_mem_todorcevicRho1Tree
    {s : Order.EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ}
    (hs : s ∈ todorcevicRho1Tree C hC)
    {γ : (Cardinal.aleph.{u} 1).ord.ToType} (hγ : γ ≤ s.len) :
    s.restrict γ hγ ∈ todorcevicRho1Tree C hC := by
  obtain ⟨α, hlen, hval⟩ := (mem_todorcevicRho1Tree_iff C hC).mp hs
  refine (mem_todorcevicRho1Tree_iff C hC).mpr ⟨α, hγ.trans hlen, fun i ↦ ?_⟩
  exact hval ⟨i.1, i.2.trans_le hγ⟩

/-- Every fiber restriction `⟨β, fun i ↦ walkRho1 C hC i.1 α⟩` (`β ≤ α`) belongs to
`todorcevicRho1Tree C hC`. -/
theorem prefix_mem_todorcevicRho1Tree
    {β α : (Cardinal.aleph.{u} 1).ord.ToType} (hβα : β ≤ α) :
    (⟨β, fun i ↦ walkRho1 C hC i.1 α⟩ :
        Order.EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) ∈
      todorcevicRho1Tree C hC :=
  (mem_todorcevicRho1Tree_iff C hC).mpr ⟨α, hβα, fun _ ↦ rfl⟩

/-- `todorcevicRho1Tree C hC` is a set-theoretic tree. -/
theorem isSetTheoreticTree_todorcevicRho1Tree :
    Order.IsSetTheoreticTree (todorcevicRho1Tree C hC) :=
  (Order.isSetTheoreticTree_endExtensionTree _ ℕ).subtype _

private noncomputable def predOrderIsoIioRho1
    (s : todorcevicRho1Tree C hC) :
    Set.Iio s ≃o Set.Iio s.1.len where
  toFun t := ⟨t.1.1.len, Order.EndExtensionTree.len_lt_of_lt t.2⟩
  invFun γ := ⟨⟨s.1.restrict γ.1 γ.2.le, restrict_mem_todorcevicRho1Tree C hC s.2 γ.2.le⟩,
    Order.EndExtensionTree.restrict_lt s.1 γ.2⟩
  left_inv t := Subtype.ext (Subtype.ext (Order.EndExtensionTree.eq_restrict_of_le t.2.le))
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {t₁ t₂} ↦
    ⟨fun h ↦ by
      change t₁.1.1 ≤ t₂.1.1
      rw [← Order.EndExtensionTree.eq_restrict_of_le t₁.2.le,
        ← Order.EndExtensionTree.eq_restrict_of_le t₂.2.le]
      exact (Order.EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr h,
    fun h ↦ Order.EndExtensionTree.len_le_of_le h⟩

/-- The tree height of any node `s` in `todorcevicRho1Tree C hC` equals `Ordinal.typein LT.lt
s.1.len`. -/
theorem treeHeight_todorcevicRho1Tree
    (hT : Order.IsSetTheoreticTree (todorcevicRho1Tree C hC))
    (s : todorcevicRho1Tree C hC) :
    Order.treeHeight hT s = Ordinal.typein LT.lt s.1.len := by
  rw [Order.treeHeight_eq_type]
  have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hT s
  have hwt : IsWellOrder (Set.Iio s.1.len) LT.lt := inferInstance
  let e := predOrderIsoIioRho1 C hC s
  let hri : @RelIso (Set.Iio s) (Set.Iio s.1.len) (fun x y ↦ x.1 < y.1) LT.lt :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
  exact ((@Ordinal.type_eq (Set.Iio s) (Set.Iio s.1.len) _ _ hws hwt).mpr ⟨hri⟩).trans
    (Ordinal.type_Iio_lt s.1.len)

/-- Level membership in `todorcevicRho1Tree C hC` is characterized by `Ordinal.typein LT.lt
s.1.len = α`. -/
theorem mem_treeLevel_todorcevicRho1Tree_iff
    (hT : Order.IsSetTheoreticTree (todorcevicRho1Tree C hC))
    {α : Ordinal.{u}} {s : todorcevicRho1Tree C hC} :
    s ∈ Order.treeLevel hT α ↔ Ordinal.typein LT.lt s.1.len = α := by
  rw [Order.mem_treeLevel_iff, treeHeight_todorcevicRho1Tree C hC hT s]

/-- For `α < (Cardinal.aleph.{u} 1).ord`, the image of `treeLevel hT α` in the ambient sequence
tree consists of all nodes of `todorcevicRho1Tree C hC` of length `Ordinal.enum LT.lt ...`. -/
theorem treeLevel_todorcevicRho1Tree_eq
    (hT : Order.IsSetTheoreticTree (todorcevicRho1Tree C hC))
    {α : Ordinal.{u}} (hα : α < (Cardinal.aleph.{u} 1).ord) :
    Subtype.val '' Order.treeLevel hT α =
      {s ∈ todorcevicRho1Tree C hC |
        s.len = Ordinal.enum LT.lt ⟨α, (Ordinal.type_toType _).symm ▸ hα⟩} := by
  ext s
  simp only [Set.mem_image, mem_treeLevel_todorcevicRho1Tree_iff C hC hT, Set.mem_sep_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.2, Ordinal.typein_injective LT.lt ?_⟩
    rw [ht, Ordinal.typein_enum]
  · rintro ⟨hs, hslen⟩
    refine ⟨⟨s, hs⟩, ?_, rfl⟩
    rw [hslen, Ordinal.typein_enum]

/-- Every countable ordinal level `α < ω₁` of `todorcevicRho1Tree C hC` is countable, by exact
mod-finite coherence of `ρ₁`. -/
theorem countable_treeLevel_todorcevicRho1Tree
    (hT : Order.IsSetTheoreticTree (todorcevicRho1Tree C hC))
    {α : Ordinal.{u}} (hα : α < Cardinal.ord (Cardinal.aleph.{u} 1)) :
    (Order.treeLevel hT α).Countable := by
  classical
  have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
    rwa [Ordinal.type_toType]
  let γ : Omega1.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
  -- Step 1: Nodes on level `α` all have length `γ` and differ finitely from `walkRho1 C hC · γ`.
  have hlen : ∀ s : Order.treeLevel hT α, s.1.1.len = γ := fun s ↦ by
    have hs := (mem_treeLevel_todorcevicRho1Tree_iff C hC hT).mp s.2
    exact Ordinal.typein_injective LT.lt (hs.trans (Ordinal.typein_enum LT.lt hα').symm)
  have hfin : ∀ s : Order.treeLevel hT α,
      {i : Set.Iio γ | s.1.1.val ⟨i.1, (hlen s).symm ▸ i.2⟩ ≠ walkRho1 C hC i.1 γ}.Finite := by
    intro s
    obtain ⟨δ, hδ_le, hδ_val⟩ := (mem_todorcevicRho1Tree_iff C hC).mp s.1.2
    have hγδ : γ ≤ δ := (hlen s) ▸ hδ_le
    have hcoh := finite_setOf_walkRho1_ne C hC hγδ
    have hinj : Set.InjOn (Subtype.val : Set.Iio γ → Omega1.{u})
        {i : Set.Iio γ | s.1.1.val ⟨i.1, (hlen s).symm ▸ i.2⟩ ≠ walkRho1 C hC i.1 γ} :=
      Subtype.val_injective.injOn
    refine Set.Finite.of_finite_image ?_ hinj
    refine hcoh.subset ?_
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨i.2, ?_⟩
    have hval := hδ_val ⟨i.1, (hlen s).symm ▸ i.2⟩
    intro heq
    apply hi
    rw [hval]
    exact heq.symm
  -- Step 2: Encode each level-`α` node by the finite graph of its differences from `walkRho1 · γ`.
  let φ : Order.treeLevel hT α → Finset (Set.Iio γ × ℕ) := fun s ↦
    (hfin s).toFinset.image fun i ↦ (i, s.1.1.val ⟨i.1, (hlen s).symm ▸ i.2⟩)
  have hφ_inj : Function.Injective φ := fun s₁ s₂ heq ↦ by
    apply Subtype.ext; apply Subtype.ext
    refine Order.EndExtensionTree.ext ((hlen s₁).trans (hlen s₂).symm) fun i hi ↦ ?_
    have hiγ : i < γ := (hlen s₁) ▸ hi
    let idx : Set.Iio γ := ⟨i, hiγ⟩
    have hpair1 : ∀ (s : Order.treeLevel hT α) (j : Set.Iio γ) (v : ℕ),
        (j, v) ∈ φ s → s.1.1.val ⟨j.1, (hlen s).symm ▸ j.2⟩ = v := by
      intro s j v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rfl
    have hval_eq : s₁.1.1.val ⟨i, hi⟩ = s₂.1.1.val ⟨i, (hlen s₂).symm ▸ hiγ⟩ := by
      by_cases h1 : idx ∈ (hfin s₁).toFinset
      · have hm1 : (idx, s₁.1.1.val ⟨i, hi⟩) ∈ φ s₁ :=
          Finset.mem_image.mpr ⟨idx, h1, rfl⟩
        rw [heq] at hm1
        exact (hpair1 s₂ idx _ hm1).symm
      · by_cases h2 : idx ∈ (hfin s₂).toFinset
        · have hm2 : (idx, s₂.1.1.val ⟨i, (hlen s₂).symm ▸ hiγ⟩) ∈ φ s₂ :=
            Finset.mem_image.mpr ⟨idx, h2, rfl⟩
          rw [← heq] at hm2
          exact hpair1 s₁ idx _ hm2
        · rw [Set.Finite.mem_toFinset] at h1 h2
          simp only [Set.mem_ofPred_eq, not_not] at h1 h2
          exact h1.trans h2.symm
    exact hval_eq
  have : Countable (Set.Iio γ) := countable_Iio_omega1 γ
  exact Set.countable_coe_iff.mp (Function.Injective.countable hφ_inj)

/-- `todorcevicRho1Tree C hC` is an `ω₁`-tree. -/
theorem isOmega1Tree_todorcevicRho1Tree :
    Order.IsOmega1Tree (todorcevicRho1Tree C hC) := by
  let hT := isSetTheoreticTree_todorcevicRho1Tree C hC
  refine Order.isOmega1Tree_iff.mpr ⟨hT, fun α hα ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
  · have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
      rwa [Ordinal.type_toType, Cardinal.ord_aleph]
    let γ : Omega1.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
    refine ⟨⟨⟨γ, fun i ↦ walkRho1 C hC i.1 γ⟩, prefix_mem_todorcevicRho1Tree C hC le_rfl⟩, ?_⟩
    rw [Order.mem_treeLevel_iff, treeHeight_todorcevicRho1Tree C hC hT]
    exact Ordinal.typein_enum LT.lt hα'
  · rw [Order.mem_treeLevel_iff, treeHeight_todorcevicRho1Tree C hC hT] at hs
    exact (Ordinal.typein_lt_self s.1.len).ne (hs.trans (Cardinal.ord_aleph 1).symm)

/-- **Todorčević's Aronszajn Tree $T(\rho_1)$**: for every ladder system `(C, hC)` on `ω₁`,
`todorcevicRho1Tree C hC` is an Aronszajn tree (every level `< ω₁` is countable by mod-finite
coherence of `ρ₁`, and every chain is countable by pigeonhole and `finite_setOf_walkRho1_le`). -/
theorem todorcevicAronszajn_fromRhoOne_noUncountBranch :
    Order.IsAronszajnTree (todorcevicRho1Tree C hC) := by
  classical
  have hOm1 : Order.IsOmega1Tree (todorcevicRho1Tree C hC) :=
    isOmega1Tree_todorcevicRho1Tree C hC
  have hlev : ∀ α < (Cardinal.aleph.{u} 1).ord,
      (Order.treeLevel hOm1.isSetTheoreticTree α).Countable :=
    fun α hα ↦ countable_treeLevel_todorcevicRho1Tree C hC hOm1.isSetTheoreticTree hα
  refine Order.isAronszajnTree_of_isOmega1Tree hOm1
    (fun α hα ↦ hlev α (by simpa [Cardinal.ord_aleph] using hα)) fun K hK ↦ ?_
  by_contra hunc
  -- Step 1: Since levels are countable, an uncountable chain `K` is unbounded in height.
  have hbound_not : ¬ ∃ β < (Cardinal.aleph.{u} 1).ord,
      ∀ x ∈ K, Order.treeHeight hOm1.isSetTheoreticTree x < β := by
    intro ⟨β, hβ, hxb⟩
    have hcnt_iff := TauCeti.countable_iff_exists_lt_omega_one_forall_lt (s := K)
      (fun x _ ↦ hOm1.treeHeight_lt_omega_one x)
      (fun o ho ↦ hlev o (by simpa [Cardinal.ord_aleph] using ho))
    exact hunc (hcnt_iff.mpr ⟨β, by simpa [Cardinal.ord_aleph] using hβ, hxb⟩)
  push Not at hbound_not
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hex : ∀ γ : Omega1.{u}, ∃ t ∈ K, γ < t.1.len := fun γ ↦ by
    have hlt : Ordinal.typein LT.lt (Order.succ γ) < (Cardinal.aleph.{u} 1).ord :=
      Ordinal.typein_lt_self (Order.succ γ)
    obtain ⟨t, htK, hle⟩ := hbound_not (Ordinal.typein LT.lt (Order.succ γ)) hlt
    rw [treeHeight_todorcevicRho1Tree C hC hOm1.isSetTheoreticTree,
      (Ordinal.typein (α := Omega1.{u}) LT.lt).le_iff_le] at hle
    exact ⟨t, htK, (Order.lt_succ γ).trans_le hle⟩
  choose tK htK_mem htK_len using hex
  -- Step 2: By countable pigeonhole on `γ ↦ (tK γ).val γ`, extract an infinite constant fibre.
  let g : Omega1.{u} → ℕ := fun γ ↦ (tK γ).1.val ⟨γ, htK_len γ⟩
  have huniv : (Set.univ : Set Omega1.{u}) = ⋃ n : ℕ, g ⁻¹' {n} := by
    ext γ; simp
  have hex_n : ∃ n : ℕ, ¬ (g ⁻¹' {n}).Countable := by
    by_contra! hall
    have hcnt_univ : (Set.univ : Set Omega1.{u}).Countable := by
      rw [huniv]; exact Set.countable_iUnion hall
    exact (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable)
      (Set.countable_univ_iff.mp hcnt_univ)
  obtain ⟨n, hn_unc⟩ := hex_n
  have hn_inf : (g ⁻¹' {n}).Infinite := fun hfin ↦ hn_unc hfin.countable
  let emb0 : ℕ ↪ ↥(g ⁻¹' {n}) := hn_inf.natEmbedding
  let f : ℕ ↪ Omega1.{u} := emb0.trans (Function.Embedding.subtype _)
  have hf_mem : ∀ k : ℕ, f k ∈ g ⁻¹' {n} := fun k ↦ (emb0 k).2
  -- Step 3: Bound `f` below `tK δ` and witness infinitely many `f k < α` with `ρ₁(f k, α) ≤ n`.
  have hrange_cnt : (Set.range (fun k : ℕ ↦ Ordinal.typein LT.lt (f k))).Countable :=
    Set.countable_range _
  obtain ⟨β, hβ, hβ_bound⟩ := hrange_cnt.exists_lt_omega_one_forall_lt (r := id) (by
    rintro o ⟨k, rfl⟩
    simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (f k))
  have hβ' : β < Ordinal.type (α := Omega1.{u}) LT.lt := by
    rwa [Ordinal.type_toType, Cardinal.ord_aleph]
  let δ : Omega1.{u} := Ordinal.enum LT.lt ⟨β, hβ'⟩
  have hf_lt_δ : ∀ k : ℕ, f k < δ := fun k ↦ by
    rw [← (Ordinal.typein (α := Omega1.{u}) LT.lt).lt_iff_lt, Ordinal.typein_enum LT.lt hβ']
    exact hβ_bound _ ⟨k, rfl⟩
  let u := tK δ
  have huK : u ∈ K := htK_mem δ
  have hfk_lt_u : ∀ k : ℕ, f k < u.1.len := fun k ↦ (hf_lt_δ k).trans (htK_len δ)
  have hval_n : ∀ k : ℕ, u.1.val ⟨f k, hfk_lt_u k⟩ = n := fun k ↦ by
    have hmem_k : tK (f k) ∈ K := htK_mem (f k)
    have hcomp : tK (f k) ≤ u ∨ u ≤ tK (f k) := by
      by_cases hEq : tK (f k) = u
      · exact .inl hEq.le
      · exact Order.isTreeChain_iff.mp hK hmem_k huK hEq
    have hval_eq : u.1.val ⟨f k, hfk_lt_u k⟩ = (tK (f k)).1.val ⟨f k, htK_len (f k)⟩ := by
      rcases hcomp with hle | hle
      · exact (Order.EndExtensionTree.val_eq_of_le hle (htK_len (f k))).symm
      · exact Order.EndExtensionTree.val_eq_of_le hle (hfk_lt_u k)
    exact hval_eq.trans (hf_mem k)
  obtain ⟨α, hulen_le, hα_val⟩ := (mem_todorcevicRho1Tree_iff C hC).mp u.2
  have hfk_lt_α : ∀ k : ℕ, f k < α := fun k ↦ (hfk_lt_u k).trans_le hulen_le
  have hρ_le : ∀ k : ℕ, walkRho1 C hC (f k) α ≤ n := fun k ↦ by
    rw [← hα_val ⟨f k, hfk_lt_u k⟩, hval_n k]
  have hinf_le : {ξ : Omega1.{u} | ξ < α ∧ walkRho1 C hC ξ α ≤ n}.Infinite :=
    Set.infinite_of_injective_forall_mem f.injective fun k ↦ ⟨hfk_lt_α k, hρ_le k⟩
  exact hinf_le (finite_setOf_walkRho1_le C hC α n)

end Tree

section Witnesses

/-- Positive lower bound on `walkRho2` for strictly increasing pairs. -/
theorem walkRho2_pos_of_lt
    (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
    (hC : IsLadderSystem C) {α β : (Cardinal.aleph.{u} 1).ord.ToType} (h : α < β) :
    0 < walkRho2 C hC α β := by
  rw [walkRho2_of_lt C hC h]; omega

/-- Negative sharpness theorem: the constantly empty family is not a ladder system on `ω₁`. -/
theorem not_isLadderSystem_empty :
    ¬ IsLadderSystem (fun _ : (Cardinal.aleph.{u} 1).ord.ToType ↦ ∅) := by
  intro h
  have hne : Nonempty Omega1.{u} := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]; exact (Cardinal.aleph_pos 1).ne')
  obtain ⟨α⟩ := hne
  obtain ⟨β, hβ⟩ := noMaxOrder_omega1.exists_gt α
  obtain ⟨_, hmem, _⟩ := (isLadderSystem_iff.mp h).2.1 β α hβ
  exact hmem

/-- Negative sharpness theorem: the full initial-segment map `α ↦ Set.Iio α` is not a ladder
system on `ω₁` (since initial segments above `ω` fail finiteness). -/
theorem not_isLadderSystem_Iio :
    ¬ IsLadderSystem (fun α : (Cardinal.aleph.{u} 1).ord.ToType ↦ Set.Iio α) := by
  intro h
  have hω_lt : (Ordinal.omega0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  have hω_type : (Ordinal.omega0 : Ordinal.{u}) < Ordinal.type (α := Omega1.{u}) LT.lt := by
    rwa [Ordinal.type_toType]
  let β : Omega1.{u} := Ordinal.enum LT.lt ⟨Ordinal.omega0, hω_type⟩
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hfin : (Set.Iio β).Finite :=
    ((isLadderSystem_iff.mp h).2.2 (Order.succ β) β (Order.lt_succ β)).subset
      fun _ hx ↦ ⟨hx.trans (Order.lt_succ β), hx⟩
  have hcard : #(Set.Iio β) = ℵ₀ := by
    have htype : (Ordinal.type (α := Set.Iio β) LT.lt).card = #(Set.Iio β) :=
      Ordinal.card_type (α := Set.Iio β) LT.lt
    rw [Ordinal.type_Iio_lt β] at htype
    rw [← htype, Ordinal.typein_enum]
    exact Ordinal.card_omega0
  have hlt : #(Set.Iio β) < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hfin
  rw [hcard] at hlt
  exact lt_irrefl _ hlt

-- Non-vacuity witness under standard Lean axioms: existence of a ladder system on `ω₁` yields an
-- uncountable Aronszajn tree `todorcevicRho1Tree C hC` with strictly positive `walkRho2`.
private theorem exists_todorcevicRho1Tree_witness :
    ∃ (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
      (hC : IsLadderSystem C),
      Order.IsAronszajnTree (todorcevicRho1Tree C hC) ∧
        Uncountable (todorcevicRho1Tree C hC) ∧
        (∀ α β, α < β → 0 < walkRho2 C hC α β) := by
  obtain ⟨C, hC⟩ := exists_ladderSystem_omega1.{u}
  have haron := todorcevicAronszajn_fromRhoOne_noUncountBranch C hC
  exact ⟨C, hC, haron, haron.uncountable, fun _ _ h ↦ walkRho2_pos_of_lt C hC h⟩

example :
    ∃ (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
      (hC : IsLadderSystem C),
      Order.IsAronszajnTree (todorcevicRho1Tree C hC) ∧
        Uncountable (todorcevicRho1Tree C hC) ∧
        (∀ α β, α < β → 0 < walkRho2 C hC α β) :=
  exists_todorcevicRho1Tree_witness.{u}

end Witnesses

end PaperLib.SetTheory.MinimalWalk

end
