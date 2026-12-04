module

public import PaperLib.Dynamics.Topological.Transfinite.Iteration
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Extended Transfinite Iterations and Ordinal Degrees

This module defines the full composition closure of basic transfinite iterations `{f}^β(x)` for a
finitely convergent sequence of self-maps `(f_n) → f`, establishes uniqueness, prefix-orbit
equivalence with basic iterations, and periodic vanishing, and develops the ordinal degree `D(x)`
together with domain and image/preimage operators.

1. **Composition closure and functionality** (`Dynamics.HasTransfiniteIterate`,
   `Dynamics.transfiniteIterate`): `{f}^0(x) = x`, `{f}^β(x) = [f]^β(x)` when defined, and
   `{f}^{β+η}(x) = {f}^η({f}^β(x))`. Under `IsFinitelyConvergent`, every `{f}^β(x)` is
   single-valued, defined on a downward-closed ordinal interval `[0, D(x))`, and agrees with
   `[f]^β(x)` whenever `[f]^β(x)` is defined.
2. **Orbit equivalence and finite/periodic orbits**: `O_{β}(x) = O_{[β]}(x)`, `{O}(x) = [O](x)`,
   and every point with finite `f`-orbit has no defined transfinite iterates of order `≥ ω`.
3. **Ordinal degree and domain sets** (`Dynamics.pointDegree`, `Dynamics.transfiniteDomain`,
   `Dynamics.transfiniteImage`, `Dynamics.transfinitePreimage`): `D(x)` satisfies `ω ≤ D(x) < ω₁`
   and is always a limit ordinal.
4. **Concrete witnesses on `[0, 1]`**: positive reachability to level `ω` and exact computation
   `D(x) = ω` for a constant map.

## Main declarations

- `Dynamics.HasTransfiniteIterate`, `Dynamics.transfiniteIterate`: extended transfinite iterates.
- `Dynamics.transfiniteOrbitPrefix`, `Dynamics.transfiniteOrbit`, `Dynamics.transfiniteDomain`,
  `Dynamics.transfiniteImage`, `Dynamics.transfinitePreimage`, `Dynamics.IsBetaSaturated`:
  transfinite orbits, domain sets `X^μ`, image/preimage operators, and saturation.
- `Dynamics.transfiniteOrbitPrefix_eq_basicOrbitPrefix`, `Dynamics.transfiniteOrbit_eq_basicOrbit`,
  `Dynamics.transfiniteIterate_eq_none_of_finite_mapOrbit`: orbit and periodic characterizations.
- `Dynamics.pointDegree`, `Dynamics.omega0_le_pointDegree`, `Dynamics.pointDegree_lt_omega_one`,
  `Dynamics.isSuccLimit_pointDegree`: ordinal degree properties.
-/

public section

open Filter Function Order Set Topology
open scoped Ordinal

namespace Dynamics

section ExtendedIteration

variable {X : Type*}

/-- Derivation relation for extended transfinite iterates `{f}^β(x) = y`: generated from
`{f}^0(x) = x`, defined basic iterates `[f]^β(x) = some y`, and ordinal addition composition. -/
inductive HasTransfiniteIterate (seq : ℕ → X → X) (f : X → X) :
    X → Ordinal.{0} → X → Prop where
  | zero (x : X) : HasTransfiniteIterate seq f x 0 x
  | basic {x y : X} {β : Ordinal.{0}} :
      basicIterate seq f β x = some y → HasTransfiniteIterate seq f x β y
  | comp {x y z : X} {β η : Ordinal.{0}} :
      HasTransfiniteIterate seq f x β y →
      HasTransfiniteIterate seq f y η z →
      HasTransfiniteIterate seq f x (β + η) z

private inductive HasBasicChain (seq : ℕ → X → X) (f : X → X) :
    X → List Ordinal.{0} → X → Prop where
  | nil (x : X) : HasBasicChain seq f x [] x
  | cons {x y z : X} {α : Ordinal.{0}} {l : List Ordinal.{0}} :
      basicIterate seq f α x = some y →
      HasBasicChain seq f y l z →
      HasBasicChain seq f x (α :: l) z

private lemma hasBasicChain_append {seq : ℕ → X → X} {f : X → X} {x y z : X}
    {l₁ l₂ : List Ordinal.{0}} (h₁ : HasBasicChain seq f x l₁ y)
    (h₂ : HasBasicChain seq f y l₂ z) : HasBasicChain seq f x (l₁ ++ l₂) z := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hα _ ih => exact HasBasicChain.cons hα (ih h₂)

private lemma hasBasicChain_to_hasTransfiniteIterate {seq : ℕ → X → X} {f : X → X}
    {x z : X} {l : List Ordinal.{0}} (hc : HasBasicChain seq f x l z) :
    HasTransfiniteIterate seq f x l.sum z := by
  induction hc with
  | nil u => exact HasTransfiniteIterate.zero u
  | cons hα _ ih =>
    simpa [List.sum_cons] using HasTransfiniteIterate.comp (HasTransfiniteIterate.basic hα) ih

private lemma hasTransfiniteIterate_to_hasBasicChain {seq : ℕ → X → X} {f : X → X}
    {x z : X} {β : Ordinal.{0}} (h : HasTransfiniteIterate seq f x β z) :
    ∃ l : List Ordinal.{0}, HasBasicChain seq f x l z ∧ l.sum = β := by
  induction h with
  | zero u => exact ⟨[], HasBasicChain.nil u, rfl⟩
  | basic hα => exact ⟨[_], HasBasicChain.cons hα (HasBasicChain.nil _), add_zero _⟩
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hc₁, rfl⟩
    rcases ih₂ with ⟨l₂, hc₂, rfl⟩
    exact ⟨l₁ ++ l₂, hasBasicChain_append hc₁ hc₂, List.sum_append⟩

private lemma ordinal_add_left_cancel {a b c : Ordinal.{0}} (h : a + b = a + c) : b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact absurd h (add_lt_add_right hlt a).ne
  · rfl
  · exact absurd h.symm (add_lt_add_right hgt a).ne

private lemma hasBasicChain_unique_aux {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) :
    ∀ (n : ℕ) (x z₁ z₂ : X) (l₁ l₂ : List Ordinal.{0}),
      l₁.length + l₂.length = n →
      HasBasicChain seq f x l₁ z₁ →
      HasBasicChain seq f x l₂ z₂ →
      l₁.sum = l₂.sum → z₁ = z₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x z₁ z₂ l₁ l₂ hn hc₁ hc₂ hsum
    cases hc₁ with
    | nil _ =>
      cases hc₂ with
      | nil _ => rfl
      | cons hβ _ =>
        have h1β := (basicIterate_lt_omega_one hβ).1
        rw [List.sum_nil, List.sum_cons] at hsum
        have hle : (1 : Ordinal.{0}) ≤ 0 := h1β.trans (le_self_add.trans hsum.symm.le)
        exact absurd hle (by norm_num)
    | cons hα hc₁' =>
      cases hc₂ with
      | nil _ =>
        have h1α := (basicIterate_lt_omega_one hα).1
        rw [List.sum_cons, List.sum_nil] at hsum
        have hle : (1 : Ordinal.{0}) ≤ 0 := h1α.trans (le_self_add.trans hsum.le)
        exact absurd hle (by norm_num)
      | cons hβ hc₂' =>
        rename_i y₁ α l₁' y₂ β l₂'
        rw [List.sum_cons, List.sum_cons] at hsum
        rcases lt_trichotomy α β with hlt | rfl | hgt
        · have h1α := (basicIterate_lt_omega_one hα).1
          have hpos : 0 < β - α := by
            by_contra! hle0
            exact hlt.not_ge (Ordinal.sub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le))
          have h1δ : 1 ≤ β - α := Order.one_le_iff_pos.mpr hpos
          have hadd : α + (β - α) = β := Ordinal.add_sub_cancel_of_le hlt.le
          obtain ⟨y₁', hα', hδ⟩ := basicIterate_split hf h1α h1δ (hadd.symm ▸ hβ)
          rw [hα] at hα'
          injection hα' with heqy
          subst heqy
          have hsum' : α + l₁'.sum = α + ((β - α) :: l₂').sum := by
            rw [List.sum_cons, ← add_assoc, hadd]; exact hsum
          have hlen : l₁'.length + ((β - α) :: l₂').length < n := by
            subst hn; simp
          exact ih _ hlen _ z₁ z₂ l₁' ((β - α) :: l₂') rfl hc₁'
            (HasBasicChain.cons hδ hc₂') (ordinal_add_left_cancel hsum')
        · rw [hα] at hβ
          injection hβ with heqy
          subst heqy
          have hlen : l₁'.length + l₂'.length < n := by
            subst hn; simp; omega
          exact ih _ hlen _ z₁ z₂ l₁' l₂' rfl hc₁' hc₂' (ordinal_add_left_cancel hsum)
        · have h1β := (basicIterate_lt_omega_one hβ).1
          have hpos : 0 < α - β := by
            by_contra! hle0
            exact hgt.not_ge (Ordinal.sub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le))
          have h1δ : 1 ≤ α - β := Order.one_le_iff_pos.mpr hpos
          have hadd : β + (α - β) = α := Ordinal.add_sub_cancel_of_le hgt.le
          obtain ⟨y₂', hβ', hδ⟩ := basicIterate_split hf h1β h1δ (hadd.symm ▸ hα)
          rw [hβ] at hβ'
          injection hβ' with heqy
          subst heqy
          have hsum' : β + ((α - β) :: l₁').sum = β + l₂'.sum := by
            rw [List.sum_cons, ← add_assoc, hadd]; exact hsum
          have hlen : ((α - β) :: l₁').length + l₂'.length < n := by
            subst hn; simp
          exact ih _ hlen _ z₁ z₂ ((α - β) :: l₁') l₂' rfl
            (HasBasicChain.cons hδ hc₁') hc₂' (ordinal_add_left_cancel hsum')

/-- Under finite convergence, extended transfinite iterates are functional (at most one value). -/
theorem HasTransfiniteIterate.unique {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} {β : Ordinal.{0}} {y z : X}
    (hy : HasTransfiniteIterate seq f x β y) (hz : HasTransfiniteIterate seq f x β z) :
    y = z := by
  obtain ⟨l₁, hc₁, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain hy
  obtain ⟨l₂, hc₂, hsum⟩ := hasTransfiniteIterate_to_hasBasicChain hz
  exact hasBasicChain_unique_aux hf (l₁.length + l₂.length) x y z l₁ l₂ rfl hc₁ hc₂ hsum.symm

/-- Every extended transfinite iterate has countable ordinal index `< ω₁`. -/
theorem HasTransfiniteIterate.lt_omega_one {seq : ℕ → X → X} {f : X → X}
    {x y : X} {β : Ordinal.{0}} (h : HasTransfiniteIterate seq f x β y) : β < ω₁ := by
  induction h with
  | zero _ => exact Ordinal.omega_pos 1
  | basic hb => exact (basicIterate_lt_omega_one hb).2
  | comp _ _ ih₁ ih₂ => exact (Ordinal.isPrincipal_add_omega 1) ih₁ ih₂

/-- Zero-order extended transfinite iteration is the identity relation. -/
lemma hasTransfiniteIterate_zero_iff {seq : ℕ → X → X} {f : X → X} {x y : X} :
    HasTransfiniteIterate seq f x 0 y ↔ y = x := by
  constructor
  · intro h
    obtain ⟨l, hc, hsum⟩ := hasTransfiniteIterate_to_hasBasicChain h
    cases hc with
    | nil _ => rfl
    | cons hα _ =>
      have h1α := (basicIterate_lt_omega_one hα).1
      rw [List.sum_cons] at hsum
      exact absurd (h1α.trans (le_self_add.trans hsum.le)) (by norm_num)
  · rintro rfl
    exact HasTransfiniteIterate.zero _

/-- Every finite iterate `f^[n] x` is an extended transfinite iterate of order `n`. -/
theorem HasTransfiniteIterate.natCast {seq : ℕ → X → X} {f : X → X}
    (x : X) (n : ℕ) : HasTransfiniteIterate seq f x n (f^[n] x) := by
  induction n with
  | zero => simpa using HasTransfiniteIterate.zero x
  | succ n ih =>
    simpa [Nat.cast_succ, Function.iterate_succ_apply'] using
      HasTransfiniteIterate.comp ih (HasTransfiniteIterate.basic (basicIterate_one seq f (f^[n] x)))

/-- If `y` is an extended transfinite iterate of `x` at order `β`, then `f y` is an extended
transfinite iterate at order `β + 1`. -/
theorem HasTransfiniteIterate.succ {seq : ℕ → X → X} {f : X → X}
    {x y : X} {β : Ordinal.{0}} (h : HasTransfiniteIterate seq f x β y) :
    HasTransfiniteIterate seq f x (β + 1) (f y) :=
  HasTransfiniteIterate.comp h (HasTransfiniteIterate.basic (basicIterate_one seq f y))

/-- Under finite convergence, every positive-order extended transfinite iterate lies in
`Dynamics.asymptoticOrbit seq x`. -/
theorem HasTransfiniteIterate.mem_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x y : X} {β : Ordinal.{0}}
    (h1 : 1 ≤ β) (h : HasTransfiniteIterate seq f x β y) :
    y ∈ asymptoticOrbit seq x := by
  obtain ⟨l, hc, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain h
  have haux : ∀ (u v : X) (l : List Ordinal.{0}),
      HasBasicChain seq f u l v → l ≠ [] → v ∈ asymptoticOrbit seq u := by
    intro u v l hc hne
    induction hc with
    | nil _ => exact absurd rfl hne
    | cons hα hc' ih =>
      rename_i a b c α l'
      rcases eq_or_ne l' [] with rfl | hne'
      · cases hc'
        exact basicIterate_mem_asymptoticOrbit hf hα
      · exact asymptoticOrbit_subset_of_basicIterate hf hα (ih hne')
  have hl : l ≠ [] := by
    rintro rfl
    exact absurd h1 (by simp)
  exact haux x y l hc hl

private lemma hasBasicChain_eq_basicIterate_or_mem_prefix {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) :
    ∀ (x z : X) (l : List Ordinal.{0}),
      HasBasicChain seq f x l z → l ≠ [] →
      basicIterate seq f l.sum x = some z ∨ z ∈ basicOrbitPrefix seq f l.sum x := by
  intro x z l hc hne
  induction hc with
  | nil _ => exact absurd rfl hne
  | cons hα hc' ih =>
    rename_i a b c α l'
    rcases eq_or_ne l' [] with rfl | hne'
    · cases hc'
      left; simpa using hα
    · have h1α := (basicIterate_lt_omega_one hα).1
      rw [List.sum_cons]
      rcases ih hne' with hγ | hpre
      · by_cases hsome : (basicIterate seq f (α + l'.sum) a).isSome
        · left
          exact basicIterate_add_eq hf hα hγ fun hs ↦
            ((basicIterate_add_isSome_iff hf hα hγ).mp hsome) hs
        · right
          by_contra hnot
          exact hsome ((basicIterate_add_isSome_iff hf hα hγ).mpr hnot)
      · right
        obtain ⟨ι, h1ι, hltι, hι⟩ := mem_basicOrbitPrefix_iff.mp hpre
        have hlt_add : α + ι < α + l'.sum := add_lt_add_right hltι α
        by_cases hsome : (basicIterate seq f (α + ι) a).isSome
        · have heq := basicIterate_add_eq hf hα hι fun hs ↦
            ((basicIterate_add_isSome_iff hf hα hι).mp hsome) hs
          exact mem_basicOrbitPrefix_iff.mpr ⟨α + ι, h1α.trans le_self_add, hlt_add, heq⟩
        · have hpre' : c ∈ basicOrbitPrefix seq f (α + ι) a := by
            by_contra hnot
            exact hsome ((basicIterate_add_isSome_iff hf hα hι).mpr hnot)
          exact basicOrbitPrefix_mono hlt_add.le a hpre'

private lemma hasTransfiniteIterate_of_lt {seq : ℕ → X → X} {f : X → X}
    {x z : X} {α β : Ordinal.{0}} (hle : α ≤ β)
    (h : HasTransfiniteIterate seq f x β z) :
    ∃ y : X, HasTransfiniteIterate seq f x α y := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨z, h⟩
  obtain ⟨l, hc, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain h
  have haux : ∀ (u v : X) (l : List Ordinal.{0}) (γ : Ordinal.{0}),
      HasBasicChain seq f u l v → γ < l.sum → ∃ y : X, HasTransfiniteIterate seq f u γ y := by
    intro u v l γ hc hlt
    induction hc generalizing γ with
    | nil _ => simp at hlt
    | cons hα₁ hc' ih =>
      rename_i a b c α₁ l'
      rw [List.sum_cons] at hlt
      by_cases hγα : γ < α₁
      · rcases eq_zero_or_pos γ with rfl | hpos
        · exact ⟨a, HasTransfiniteIterate.zero a⟩
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
            (basicIterate_isSome_of_le (Order.one_le_iff_pos.mpr hpos) hγα.le
              (Option.isSome_iff_exists.mpr ⟨b, hα₁⟩))
          exact ⟨w, HasTransfiniteIterate.basic hw⟩
      · have hleα : α₁ ≤ γ := le_of_not_gt hγα
        have hpos_l : 0 < l'.sum := by
          by_contra! hle0
          have hl0 : l'.sum = 0 := le_antisymm hle0 bot_le
          rw [hl0, add_zero] at hlt
          exact hγα hlt
        have hsub : γ - α₁ < l'.sum := Ordinal.sub_lt_of_lt_add hlt hpos_l
        obtain ⟨w, hw⟩ := ih (γ - α₁) hsub
        exact ⟨w, by simpa [Ordinal.add_sub_cancel_of_le hleα] using
          HasTransfiniteIterate.comp (HasTransfiniteIterate.basic hα₁) hw⟩
  exact haux x z l α hc hlt

/-- The extended transfinite iterate `{f}^β(x)` defined via basic transfinite iterates and
ordinal-addition composition (`none` when undefined). -/
noncomputable def transfiniteIterate (seq : ℕ → X → X) (f : X → X)
    (β : Ordinal.{0}) (x : X) : Option X := by
  classical
  exact if h : ∃ y : X, HasTransfiniteIterate seq f x β y then some (Classical.choose h) else none

/-- Definitional unfolding of `Dynamics.transfiniteIterate`. -/
lemma transfiniteIterate_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    transfiniteIterate seq f β x = by
      classical
      exact if h : ∃ y : X, HasTransfiniteIterate seq f x β y then
        some (Classical.choose h) else none := by
  rfl

/-- Characterization of `Dynamics.transfiniteIterate seq f β x = some y` under finite
convergence. -/
theorem transfiniteIterate_eq_some_iff {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X} :
    transfiniteIterate seq f β x = some y ↔ HasTransfiniteIterate seq f x β y := by
  classical
  rw [transfiniteIterate]
  split_ifs with h
  · constructor
    · intro heq
      injection heq with hcy
      rw [← hcy]
      exact Classical.choose_spec h
    · intro hy
      exact congrArg some (HasTransfiniteIterate.unique hf (Classical.choose_spec h) hy)
  · constructor
    · intro heq; cases heq
    · intro hy; exact absurd ⟨y, hy⟩ h

/-- At ordinal `0`, `Dynamics.transfiniteIterate` returns `some x`. -/
@[simp]
lemma transfiniteIterate_zero (seq : ℕ → X → X) (f : X → X) (x : X) :
    transfiniteIterate seq f 0 x = some x := by
  classical
  rw [transfiniteIterate]
  split_ifs with h
  · congr 1
    exact hasTransfiniteIterate_zero_iff.mp (Classical.choose_spec h)
  · exact absurd ⟨x, HasTransfiniteIterate.zero x⟩ h

/-- At ordinal `1`, `Dynamics.transfiniteIterate` returns `some (f x)` under finite
convergence. -/
lemma transfiniteIterate_one {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    transfiniteIterate seq f 1 x = some (f x) :=
  (transfiniteIterate_eq_some_iff hf).mpr (HasTransfiniteIterate.basic (basicIterate_one seq f x))

/-- For finite ordinals `n : ℕ`, `Dynamics.transfiniteIterate` agrees with `f^[n]`. -/
theorem transfiniteIterate_natCast {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (n : ℕ) (x : X) :
    transfiniteIterate seq f n x = some (f^[n] x) :=
  (transfiniteIterate_eq_some_iff hf).mpr (HasTransfiniteIterate.natCast x n)

/-- For `ω₁ ≤ β`, `Dynamics.transfiniteIterate` is `none`. -/
lemma transfiniteIterate_of_omega_one_le (seq : ℕ → X → X) (f : X → X)
    {β : Ordinal.{0}} (h : ω₁ ≤ β) (x : X) :
    transfiniteIterate seq f β x = none := by
  classical
  rw [transfiniteIterate]
  split_ifs with hex
  · obtain ⟨_, hy⟩ := hex
    exact absurd hy.lt_omega_one (not_lt_of_ge h)
  · rfl

/-- Every defined `Dynamics.transfiniteIterate` has countable index `β < ω₁`. -/
lemma transfiniteIterate_lt_omega_one {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} {x y : X} (h : transfiniteIterate seq f β x = some y) :
    β < ω₁ := by
  by_contra! hle
  rw [transfiniteIterate_of_omega_one_le seq f hle x] at h
  cases h

/-- Every defined basic transfinite iterate agrees with `Dynamics.transfiniteIterate`. -/
theorem transfiniteIterate_of_basicIterate {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (h : basicIterate seq f β x = some y) :
    transfiniteIterate seq f β x = some y :=
  (transfiniteIterate_eq_some_iff hf).mpr (HasTransfiniteIterate.basic h)

/-- Ordinal-addition composition law for `Dynamics.transfiniteIterate`. -/
theorem transfiniteIterate_add {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β η : Ordinal.{0}} {x y z : X}
    (hy : transfiniteIterate seq f β x = some y)
    (hz : transfiniteIterate seq f η y = some z) :
    transfiniteIterate seq f (β + η) x = some z :=
  (transfiniteIterate_eq_some_iff hf).mpr
    (HasTransfiniteIterate.comp
      ((transfiniteIterate_eq_some_iff hf).mp hy)
      ((transfiniteIterate_eq_some_iff hf).mp hz))

/-- Successor formula for `Dynamics.transfiniteIterate`. -/
theorem transfiniteIterate_succ {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (hy : transfiniteIterate seq f β x = some y) :
    transfiniteIterate seq f (β + 1) x = some (f y) :=
  (transfiniteIterate_eq_some_iff hf).mpr ((transfiniteIterate_eq_some_iff hf).mp hy).succ

/-- Extended transfinite iteration domains are downward closed on ordinals. -/
theorem transfiniteIterate_isSome_of_le {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {α β : Ordinal.{0}} {x : X} (hle : α ≤ β)
    (h : (transfiniteIterate seq f β x).isSome) :
    (transfiniteIterate seq f α x).isSome := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨y, hy⟩ := hasTransfiniteIterate_of_lt hle ((transfiniteIterate_eq_some_iff hf).mp hz)
  exact Option.isSome_iff_exists.mpr ⟨y, (transfiniteIterate_eq_some_iff hf).mpr hy⟩

/-- Undefined extended transfinite iterates propagate upward along `α ≤ β`. -/
lemma transfiniteIterate_eq_none_of_le {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {α β : Ordinal.{0}} {x : X} (hle : α ≤ β)
    (hnone : transfiniteIterate seq f α x = none) :
    transfiniteIterate seq f β x = none := by
  by_contra hne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
  have hsome := transfiniteIterate_isSome_of_le hf hle (Option.isSome_iff_exists.mpr ⟨z, hz⟩)
  rw [hnone] at hsome
  cases hsome

/-- Under finite convergence, positive-order extended transfinite iterates lie in
`Dynamics.asymptoticOrbit seq x`. -/
theorem transfiniteIterate_mem_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X} (h1 : 1 ≤ β)
    (hy : transfiniteIterate seq f β x = some y) : y ∈ asymptoticOrbit seq x :=
  ((transfiniteIterate_eq_some_iff hf).mp hy).mem_asymptoticOrbit hf h1

/-- If `[f]^β(x)` is undefined while `{f}^β(x) = some y` with `1 ≤ β`, then
`y ∈ O_[β](x)`. -/
theorem transfiniteIterate_mem_basicOrbitPrefix_of_none {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X} (h1 : 1 ≤ β)
    (hnone : basicIterate seq f β x = none) (hy : transfiniteIterate seq f β x = some y) :
    y ∈ basicOrbitPrefix seq f β x := by
  obtain ⟨l, hc, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain
    ((transfiniteIterate_eq_some_iff hf).mp hy)
  have hl : l ≠ [] := by
    rintro rfl
    exact absurd h1 (by simp)
  rcases hasBasicChain_eq_basicIterate_or_mem_prefix hf x y l hc hl with hsome | hpre
  · rw [hnone] at hsome; cases hsome
  · exact hpre

/-- The extended prefix orbit `O_{β}(x) = {{f}^α(x) | 1 ≤ α < β}`. -/
def transfiniteOrbitPrefix (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) : Set X :=
  {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ transfiniteIterate seq f α x = some y}

/-- Definitional unfolding of `Dynamics.transfiniteOrbitPrefix`. -/
lemma transfiniteOrbitPrefix_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    transfiniteOrbitPrefix seq f β x =
      {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ transfiniteIterate seq f α x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.transfiniteOrbitPrefix`. -/
@[simp]
lemma mem_transfiniteOrbitPrefix_iff {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}} {x y : X} :
    y ∈ transfiniteOrbitPrefix seq f β x ↔
      ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ transfiniteIterate seq f α x = some y := by
  rfl

/-- Monotonicity of `Dynamics.transfiniteOrbitPrefix` in the ordinal cutoff. -/
lemma transfiniteOrbitPrefix_mono {seq : ℕ → X → X} {f : X → X} {α β : Ordinal.{0}}
    (hle : α ≤ β) (x : X) :
    transfiniteOrbitPrefix seq f α x ⊆ transfiniteOrbitPrefix seq f β x := by
  rintro y ⟨γ, h1γ, hltγ, hy⟩
  exact ⟨γ, h1γ, hltγ.trans_le hle, hy⟩

/-- The full transfinite orbit `{O}(x) = {{f}^α(x) | 1 ≤ α < ω₁}`. -/
def transfiniteOrbit (seq : ℕ → X → X) (f : X → X) (x : X) : Set X :=
  {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ transfiniteIterate seq f α x = some y}

/-- Definitional unfolding of `Dynamics.transfiniteOrbit`. -/
lemma transfiniteOrbit_def (seq : ℕ → X → X) (f : X → X) (x : X) :
    transfiniteOrbit seq f x =
      {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ transfiniteIterate seq f α x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.transfiniteOrbit`. -/
@[simp]
lemma mem_transfiniteOrbit_iff {seq : ℕ → X → X} {f : X → X} {x y : X} :
    y ∈ transfiniteOrbit seq f x ↔
      ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ transfiniteIterate seq f α x = some y := by
  rfl

/-- Domain subset `X^μ = {x ∈ X | ∀ β < μ, ({f}^β(x)).isSome}`. -/
def transfiniteDomain (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) : Set X :=
  {x : X | ∀ β : Ordinal.{0}, β < μ → (transfiniteIterate seq f β x).isSome}

/-- Definitional unfolding of `Dynamics.transfiniteDomain`. -/
lemma transfiniteDomain_def (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    transfiniteDomain seq f μ =
      {x : X | ∀ β : Ordinal.{0}, β < μ → (transfiniteIterate seq f β x).isSome} := by
  rfl

/-- Membership criterion for `Dynamics.transfiniteDomain`. -/
@[simp]
lemma mem_transfiniteDomain_iff {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {x : X} :
    x ∈ transfiniteDomain seq f μ ↔
      ∀ β : Ordinal.{0}, β < μ → (transfiniteIterate seq f β x).isSome := by
  rfl

/-- `Dynamics.transfiniteDomain` is antitone in the ordinal `μ`. -/
lemma transfiniteDomain_antitone {seq : ℕ → X → X} {f : X → X} {α β : Ordinal.{0}}
    (hle : α ≤ β) : transfiniteDomain seq f β ⊆ transfiniteDomain seq f α := by
  intro x hx γ hlt
  exact hx γ (hlt.trans_le hle)

/-- Under finite convergence, `X^ω = X`. -/
theorem transfiniteDomain_omega0 {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) :
    transfiniteDomain seq f ω = Set.univ := by
  ext x
  simp only [mem_transfiniteDomain_iff, mem_univ, iff_true]
  intro β hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  rw [transfiniteIterate_natCast hf n x]
  simp

/-- Domain stability under adding `ω`: `X^(β + ω) = X^(β + 1)`. -/
theorem transfiniteDomain_add_omega0 {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (β : Ordinal.{0}) :
    transfiniteDomain seq f (β + ω) = transfiniteDomain seq f (β + 1) := by
  apply Subset.antisymm
  · exact transfiniteDomain_antitone (add_le_add_right (Order.one_le_iff_pos.mpr
      Ordinal.omega0_pos) β)
  · intro x hx γ hlt
    by_cases hle : γ ≤ β
    · exact hx γ (Order.lt_succ_of_le hle)
    · have hβ : β < γ := lt_of_not_ge hle
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hx β (Order.lt_succ β))
      have hsub : γ - β < ω := Ordinal.sub_lt_of_lt_add hlt Ordinal.omega0_pos
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
      have heq : γ = β + n := by rw [← hn, Ordinal.add_sub_cancel_of_le hβ.le]
      rw [heq, transfiniteIterate_add hf hy (transfiniteIterate_natCast hf n y)]
      simp

/-- Saturation predicate from Definition `Xbeta`: `S` is `μ`-saturated if `S ⊆ X^η` for every
`η < μ`. -/
def IsBetaSaturated (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) (S : Set X) : Prop :=
  ∀ η : Ordinal.{0}, η < μ → S ⊆ transfiniteDomain seq f η

/-- Definitional unfolding of `Dynamics.IsBetaSaturated`. -/
lemma isBetaSaturated_def (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) (S : Set X) :
    IsBetaSaturated seq f μ S = ∀ η : Ordinal.{0}, η < μ → S ⊆ transfiniteDomain seq f η := by
  rfl

/-- Characterization of `Dynamics.IsBetaSaturated`. -/
@[simp]
lemma isBetaSaturated_iff {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {S : Set X} :
    IsBetaSaturated seq f μ S ↔ ∀ η : Ordinal.{0}, η < μ → S ⊆ transfiniteDomain seq f η := by
  rfl

/-- Forward image `{f}^β(A) = {y | ∃ x ∈ A, {f}^β(x) = some y}`. -/
def transfiniteImage (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (A : Set X) : Set X :=
  {y : X | ∃ x ∈ A, transfiniteIterate seq f β x = some y}

/-- Definitional unfolding of `Dynamics.transfiniteImage`. -/
lemma transfiniteImage_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (A : Set X) :
    transfiniteImage seq f β A = {y : X | ∃ x ∈ A, transfiniteIterate seq f β x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.transfiniteImage`. -/
@[simp]
lemma mem_transfiniteImage_iff {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} {A : Set X} {y : X} :
    y ∈ transfiniteImage seq f β A ↔ ∃ x ∈ A, transfiniteIterate seq f β x = some y := by
  rfl

/-- Monotonicity of `Dynamics.transfiniteImage`. -/
lemma transfiniteImage_mono {seq : ℕ → X → X} {f : X → X} (β : Ordinal.{0}) {A B : Set X}
    (hAB : A ⊆ B) : transfiniteImage seq f β A ⊆ transfiniteImage seq f β B := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, hAB hx, hxy⟩

/-- Forward transfinite image of the empty set is empty. -/
@[simp]
lemma transfiniteImage_empty (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) :
    transfiniteImage seq f β ∅ = ∅ := by
  ext y; simp

/-- Composition inclusion for forward transfinite images: `{f}^η({f}^β(A)) ⊆ {f}^(β+η)(A)`. -/
theorem transfiniteImage_add_subset {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (β η : Ordinal.{0}) (A : Set X) :
    transfiniteImage seq f η (transfiniteImage seq f β A) ⊆
      transfiniteImage seq f (β + η) A := by
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  exact ⟨x, hx, transfiniteIterate_add hf hxy hyz⟩

/-- Backward preimage `{f}^(-β)(A) = {x | ∃ y ∈ A, {f}^β(x) = some y}`. -/
def transfinitePreimage (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (A : Set X) : Set X :=
  {x : X | ∃ y ∈ A, transfiniteIterate seq f β x = some y}

/-- Definitional unfolding of `Dynamics.transfinitePreimage`. -/
lemma transfinitePreimage_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (A : Set X) :
    transfinitePreimage seq f β A = {x : X | ∃ y ∈ A, transfiniteIterate seq f β x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.transfinitePreimage`. -/
@[simp]
lemma mem_transfinitePreimage_iff {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} {A : Set X} {x : X} :
    x ∈ transfinitePreimage seq f β A ↔ ∃ y ∈ A, transfiniteIterate seq f β x = some y := by
  rfl

/-- Monotonicity of `Dynamics.transfinitePreimage`. -/
lemma transfinitePreimage_mono {seq : ℕ → X → X} {f : X → X} (β : Ordinal.{0}) {A B : Set X}
    (hAB : A ⊆ B) : transfinitePreimage seq f β A ⊆ transfinitePreimage seq f β B := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hAB hy, hxy⟩

/-- Extended and basic prefix orbits agree at every ordinal cutoff. -/
theorem transfiniteOrbitPrefix_eq_basicOrbitPrefix {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (β : Ordinal.{0}) (x : X) :
    transfiniteOrbitPrefix seq f β x = basicOrbitPrefix seq f β x := by
  ext y
  constructor
  · rintro ⟨α, h1α, hltα, hα⟩
    by_cases hsome : (basicIterate seq f α x).isSome
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
      have hz' := transfiniteIterate_of_basicIterate hf hz
      rw [hα] at hz'
      injection hz' with heq
      exact mem_basicOrbitPrefix_iff.mpr ⟨α, h1α, hltα, heq ▸ hz⟩
    · have hnone : basicIterate seq f α x = none := Option.not_isSome_iff_eq_none.mp hsome
      exact basicOrbitPrefix_mono hltα.le x
        (transfiniteIterate_mem_basicOrbitPrefix_of_none hf h1α hnone hα)
  · intro hy
    obtain ⟨α, h1α, hltα, hα⟩ := mem_basicOrbitPrefix_iff.mp hy
    exact ⟨α, h1α, hltα, transfiniteIterate_of_basicIterate hf hα⟩

/-- Full extended and basic transfinite orbits agree. -/
theorem transfiniteOrbit_eq_basicOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    transfiniteOrbit seq f x = basicOrbit seq f x := by
  ext y
  constructor
  · rintro ⟨α, h1α, hltα, hα⟩
    exact basicOrbitPrefix_subset_basicOrbit (α + 1) x
      ((transfiniteOrbitPrefix_eq_basicOrbitPrefix hf (α + 1) x) ▸
        ⟨α, h1α, Order.lt_succ α, hα⟩)
  · intro hy
    obtain ⟨α, h1α, hltα, hα⟩ := mem_basicOrbit_iff.mp hy
    exact ⟨α, h1α, hltα, transfiniteIterate_of_basicIterate hf hα⟩

/-- Every extended transfinite orbit is contained in `Dynamics.asymptoticOrbit seq x`. -/
theorem transfiniteOrbit_subset_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    transfiniteOrbit seq f x ⊆ asymptoticOrbit seq x := by
  rintro y ⟨α, h1α, _, hα⟩
  exact transfiniteIterate_mem_asymptoticOrbit hf h1α hα

/-- Under finite convergence, the classical `f`-orbit is contained in
`Dynamics.transfiniteOrbit`. -/
theorem mapOrbit_subset_transfiniteOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    mapOrbit f x ⊆ transfiniteOrbit seq f x := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_mapOrbit_iff.mp hy
  exact ⟨k, by exact_mod_cast hk, Ordinal.natCast_lt_omega0 k |>.trans Ordinal.omega0_lt_omega_one,
    transfiniteIterate_natCast hf k x⟩

private lemma finite_asymptoticOrbit_of_finite_mapOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} (hfin : (mapOrbit f x).Finite) :
    asymptoticOrbit seq x ⊆ mapOrbit f x := by
  have hS : (insert x (mapOrbit f x)).Finite := hfin.insert x
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ insert x (mapOrbit f x), seq n y = f y := by
    rw [Filter.eventually_all_finite hS]
    intro y _
    exact isFinitelyConvergent_iff_eventually.mp hf y
  intro z hz
  obtain ⟨n, htail, hzn⟩ := (hev.and (mem_asymptoticOrbit_iff.mp hz)).exists
  rcases mem_mapOrbit_iff.mp hzn with ⟨k, hk, rfl⟩
  have hiter : ∀ m : ℕ, (seq n)^[m] x = f^[m] x ∧ f^[m] x ∈ insert x (mapOrbit f x) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, mem_insert x _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, htail _ ih.2]
      refine ⟨rfl, mem_insert_of_mem x ?_⟩
      simpa [Function.iterate_succ_apply'] using
        iterate_mem_mapOrbit (f := f) (x := x) (Nat.succ_pos m)
  rw [(hiter k).1]
  exact iterate_mem_mapOrbit hk

private lemma basicIterate_lt_omega0_of_finite_mapOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x y : X} (hfin : (mapOrbit f x).Finite)
    {β : Ordinal.{0}} (h : basicIterate seq f β x = some y) : β < ω := by
  by_contra! hle
  have hinj : InjOn (fun γ : ↥(Set.Iio ω) ↦
      (basicIterate seq f γ.1 x).getD x) {γ : ↥(Set.Iio ω) | 1 ≤ γ.1} := by
    rintro ⟨a, ha⟩ ha1 ⟨b, hb⟩ hb1 hab
    have hsa : (basicIterate seq f a x).isSome :=
      basicIterate_isSome_of_le ha1 (ha.le.trans hle) (Option.isSome_iff_exists.mpr ⟨y, h⟩)
    have hsb : (basicIterate seq f b x).isSome :=
      basicIterate_isSome_of_le hb1 (hb.le.trans hle) (Option.isSome_iff_exists.mpr ⟨y, h⟩)
    obtain ⟨ua, hua⟩ := Option.isSome_iff_exists.mp hsa
    obtain ⟨ub, hub⟩ := Option.isSome_iff_exists.mp hsb
    simp only [hua, hub, Option.getD_some] at hab
    ext1
    exact basicIterate_injective hua (hab ▸ hub)
  have himg_sub : (fun γ : ↥(Set.Iio ω) ↦ (basicIterate seq f γ.1 x).getD x) ''
      {γ : ↥(Set.Iio ω) | 1 ≤ γ.1} ⊆ mapOrbit f x := by
    rintro u ⟨⟨γ, hγ⟩, h1γ, rfl⟩
    have hsu : (basicIterate seq f γ x).isSome :=
      basicIterate_isSome_of_le h1γ (hγ.le.trans hle) (Option.isSome_iff_exists.mpr ⟨y, h⟩)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsu
    simp only [hv, Option.getD_some]
    exact finite_asymptoticOrbit_of_finite_mapOrbit hf hfin
      (basicIterate_mem_asymptoticOrbit hf hv)
  have hfin_dom : ({γ : ↥(Set.Iio ω) | 1 ≤ γ.1}).Finite :=
    Finite.of_finite_image (hfin.subset himg_sub) hinj
  have hnat_sub : (fun n : ℕ ↦ (⟨(n + 1 : ℕ), Ordinal.natCast_lt_omega0 (n + 1)⟩ :
      ↥(Set.Iio ω))) '' Set.univ ⊆ {γ : ↥(Set.Iio ω) | 1 ≤ γ.1} := by
    rintro _ ⟨n, _, rfl⟩
    change (1 : Ordinal.{0}) ≤ ((n + 1 : ℕ) : Ordinal.{0})
    exact_mod_cast Nat.succ_pos n
  have hinj_nat : Injective (fun n : ℕ ↦
      (⟨(n + 1 : ℕ), Ordinal.natCast_lt_omega0 (n + 1)⟩ : ↥(Set.Iio ω))) := by
    intro a b hab
    have hval : ((a + 1 : ℕ) : Ordinal.{0}) = ((b + 1 : ℕ) : Ordinal.{0}) :=
      congrArg Subtype.val hab
    have hnat : a + 1 = b + 1 := Nat.cast_injective hval
    omega
  exact Set.infinite_univ.not_finite (Finite.of_finite_image (hfin_dom.subset hnat_sub)
    hinj_nat.injOn)

/-- If `x` has finite `f`-orbit, then every defined extended transfinite iterate has finite
index `< ω`, and `{f}^β(x) = none` for all `ω ≤ β`. -/
theorem transfiniteIterate_eq_none_of_finite_mapOrbit {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} (hfin : (mapOrbit f x).Finite)
    {β : Ordinal.{0}} (hω : ω ≤ β) : transfiniteIterate seq f β x = none := by
  by_contra hne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨l, hc, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain
    ((transfiniteIterate_eq_some_iff hf).mp hz)
  have hlt : ∀ u v : X, ∀ l : List Ordinal.{0}, (mapOrbit f u).Finite →
      HasBasicChain seq f u l v → l.sum < ω := by
    intro u v l hufin hcu
    induction hcu with
    | nil _ => exact Ordinal.omega0_pos
    | cons hα hc' ih =>
      rename_i a b c α l'
      have hα_lt : α < ω := basicIterate_lt_omega0_of_finite_mapOrbit hf hufin hα
      have hb_mem : b ∈ mapOrbit f a :=
        finite_asymptoticOrbit_of_finite_mapOrbit hf hufin (basicIterate_mem_asymptoticOrbit hf hα)
      have hbfin : (mapOrbit f b).Finite := hufin.subset (mapOrbit_subset_of_mem hb_mem)
      rw [List.sum_cons]
      exact Ordinal.isPrincipal_add_omega0 hα_lt (ih hbfin)
  exact hω.not_gt (hlt x z l hfin hc)

/-- The ordinal degree `D(x)` of `x` (`sSup` of `β ≤ ω₁` such that `{f}^η(x)` is defined for all
`η < β`). -/
noncomputable def pointDegree (seq : ℕ → X → X) (f : X → X) (x : X) : Ordinal.{0} :=
  sSup {β : Ordinal.{0} | β ≤ ω₁ ∧ ∀ η : Ordinal.{0}, η < β → (transfiniteIterate seq f η x).isSome}

/-- Definitional unfolding of `Dynamics.pointDegree`. -/
lemma pointDegree_def (seq : ℕ → X → X) (f : X → X) (x : X) :
    pointDegree seq f x =
      sSup {β : Ordinal.{0} |
        β ≤ ω₁ ∧ ∀ η : Ordinal.{0}, η < β → (transfiniteIterate seq f η x).isSome} := by
  rfl

/-- `Dynamics.pointDegree` is always `≤ ω₁`. -/
lemma pointDegree_le_omega_one (seq : ℕ → X → X) (f : X → X) (x : X) :
    pointDegree seq f x ≤ ω₁ := by
  apply csSup_le
  · exact ⟨0, bot_le, fun _ hlt ↦ absurd hlt not_lt_bot⟩
  · rintro β ⟨hβ, _⟩; exact hβ

/-- Characterization of `β < D(x)` under finite convergence: `β < D(x)` iff `{f}^β(x)` is
defined. -/
theorem lt_pointDegree_iff {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} {β : Ordinal.{0}} :
    β < pointDegree seq f x ↔ (transfiniteIterate seq f β x).isSome := by
  let S : Set Ordinal.{0} :=
    {γ : Ordinal.{0} | γ ≤ ω₁ ∧ ∀ η : Ordinal.{0}, η < γ → (transfiniteIterate seq f η x).isSome}
  have hS_bdd : BddAbove S := ⟨ω₁, fun _ hγ ↦ hγ.1⟩
  have hS_ne : S.Nonempty := ⟨0, bot_le, fun _ hlt ↦ absurd hlt not_lt_bot⟩
  constructor
  · intro hlt
    obtain ⟨γ, hγ, hβγ⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact hγ.2 β hβγ
  · intro hsome
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hltω₁ : β < ω₁ := transfiniteIterate_lt_omega_one hy
    have hsucc_lt : β + 1 ≤ ω₁ := Order.succ_le_of_lt hltω₁
    have hmem : β + 1 ∈ S := by
      refine ⟨hsucc_lt, fun η hlt ↦ ?_⟩
      exact transfiniteIterate_isSome_of_le hf (Order.lt_succ_iff.mp hlt) hsome
    exact (Order.lt_succ β).trans_le (le_csSup hS_bdd hmem)

/-- Characterization of `μ ≤ D(x)` under finite convergence. -/
theorem le_pointDegree_iff {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} {μ : Ordinal.{0}} :
    μ ≤ pointDegree seq f x ↔
      ∀ β : Ordinal.{0}, β < μ → (transfiniteIterate seq f β x).isSome := by
  constructor
  · intro hle β hlt
    exact (lt_pointDegree_iff hf).mp (hlt.trans_le hle)
  · intro h
    by_contra! hlt
    exact absurd ((lt_pointDegree_iff hf).mpr (h _ hlt)) (lt_irrefl _)

/-- Membership in `X^μ` is equivalent to `μ ≤ D(x)`. -/
theorem mem_transfiniteDomain_iff_le_pointDegree {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} {μ : Ordinal.{0}} :
    x ∈ transfiniteDomain seq f μ ↔ μ ≤ pointDegree seq f x :=
  (le_pointDegree_iff hf).symm

/-- Membership in `X^(β + 1)` is equivalent to `β < D(x)`. -/
theorem mem_transfiniteDomain_succ_iff {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x : X} {β : Ordinal.{0}} :
    x ∈ transfiniteDomain seq f (β + 1) ↔ β < pointDegree seq f x := by
  rw [mem_transfiniteDomain_iff_le_pointDegree hf]
  exact Order.succ_le_iff

/-- At the ordinal degree `D(x)` itself, `transfiniteIterate` is `none`. -/
theorem transfiniteIterate_pointDegree_eq_none {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    transfiniteIterate seq f (pointDegree seq f x) x = none := by
  by_contra hne
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  have hlt := (lt_pointDegree_iff hf).mpr (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
  exact hlt.false

/-- Every point satisfies `ω ≤ D(x)`. -/
theorem omega0_le_pointDegree {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    ω ≤ pointDegree seq f x := by
  rw [le_pointDegree_iff hf]
  intro β hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  rw [transfiniteIterate_natCast hf n x]
  simp

private lemma asymptoticOrbit_subset_of_mem {seq : ℕ → X → X} {x a : X}
    (ha : a ∈ asymptoticOrbit seq x) : asymptoticOrbit seq a ⊆ asymptoticOrbit seq x := by
  intro b hb
  rw [mem_asymptoticOrbit_iff] at ha hb ⊢
  filter_upwards [ha, hb] with n han hbn
  exact mapOrbit_subset_of_mem han hbn

/-- Under finite convergence, the ordinal degree `D(x)` is strictly below `ω₁`. -/
theorem pointDegree_lt_omega_one {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    pointDegree seq f x < ω₁ := by
  let U : Set X := insert x (asymptoticOrbit seq x)
  have hU : U.Countable := (countable_asymptoticOrbit seq x).insert x
  let Γ : Set Ordinal.{0} :=
    ⋃ u ∈ U, {γ : Ordinal.{0} | (basicIterate seq f γ u).isSome}
  have hΓ : Γ.Countable := by
    refine hU.biUnion fun u _ ↦ ?_
    let g : ↑{γ : Ordinal.{0} | (basicIterate seq f γ u).isSome} →
        ↑(asymptoticOrbit seq u) := fun γ ↦
      ⟨(basicIterate seq f γ.1 u).getD u, by
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp γ.2
        simpa [hz] using basicIterate_mem_asymptoticOrbit hf hz⟩
    have hg : Injective g := by
      rintro ⟨α, hα⟩ ⟨β, hβ⟩ hab
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hα
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hβ
      have hval := congrArg Subtype.val hab
      dsimp [g] at hval
      simp only [hy₁, hy₂, Option.getD_some] at hval
      ext1
      exact basicIterate_injective hy₁ (hval ▸ hy₂)
    have : Countable ↑(asymptoticOrbit seq u) := (countable_asymptoticOrbit seq u).to_subtype
    exact Set.countable_coe_iff.mp hg.countable
  have : Countable ↑Γ := hΓ.to_subtype
  have hdom_sub : Set.Iio (pointDegree seq f x) ⊆
      Set.range (fun l : List ↑Γ ↦ (l.map Subtype.val).sum) := by
    intro α hα
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((lt_pointDegree_iff hf).mp hα)
    obtain ⟨l, hc, rfl⟩ := hasTransfiniteIterate_to_hasBasicChain
      ((transfiniteIterate_eq_some_iff hf).mp hz)
    have hmem : ∀ (u v : X) (l : List Ordinal.{0}), u ∈ U →
        HasBasicChain seq f u l v → ∃ l' : List ↑Γ, l'.map Subtype.val = l := by
      intro u v l hu hcu
      induction hcu with
      | nil _ => exact ⟨[], rfl⟩
      | cons hα₁ hc' ih =>
        rename_i a b c α₁ l'
        have ha₁ : α₁ ∈ Γ := Set.mem_biUnion hu (Option.isSome_iff_exists.mpr ⟨b, hα₁⟩)
        have hbU : b ∈ U := by
          refine mem_insert_of_mem x ?_
          rcases hu with rfl | ha_orb
          · exact basicIterate_mem_asymptoticOrbit hf hα₁
          · exact asymptoticOrbit_subset_of_mem ha_orb (basicIterate_mem_asymptoticOrbit hf hα₁)
        obtain ⟨l'', hl''⟩ := ih hbU
        exact ⟨⟨α₁, ha₁⟩ :: l'', by simp [hl'']⟩
    obtain ⟨l', hl'⟩ := hmem x z l (mem_insert x _) hc
    exact ⟨l', by dsimp; rw [hl']⟩
  have hcnt : (Set.Iio (pointDegree seq f x)).Countable :=
    (Set.countable_range _).mono hdom_sub
  have hcard : (pointDegree seq f x).card < Cardinal.aleph 1 := by
    have hcard_le : Cardinal.mk (Set.Iio (pointDegree seq f x)) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt.to_subtype
    rw [Ordinal.cardinalMk_Iio] at hcard_le
    have hlift : Cardinal.lift.{1, 0} (pointDegree seq f x).card ≤
        Cardinal.lift.{1, 0} Cardinal.aleph0 := by
      simpa using hcard_le
    rw [Cardinal.lift_le] at hlift
    exact hlift.trans_lt Cardinal.aleph0_lt_aleph_one
  exact (Cardinal.ord_aleph 1 ▸ Cardinal.lt_ord).mpr hcard

/-- Under finite convergence, the ordinal degree `D(x)` is always a limit ordinal
(`IsSuccLimit`). -/
theorem isSuccLimit_pointDegree {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (x : X) :
    Order.IsSuccLimit (pointDegree seq f x) := by
  have hpos : 0 < pointDegree seq f x :=
    Ordinal.omega0_pos.trans_le (omega0_le_pointDegree hf x)
  rw [Order.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨not_isMin_iff.mpr ⟨0, hpos⟩, fun a ha ↦ ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((lt_pointDegree_iff hf).mp ha)
  have hsucc_some : (transfiniteIterate seq f (a + 1) x).isSome :=
    Option.isSome_iff_exists.mpr ⟨f y, transfiniteIterate_succ hf hy⟩
  simpa only [Order.succ_eq_add_one] using (lt_pointDegree_iff hf).mpr hsucc_some

/-- On `[0, 1]`, there exists a finitely convergent system reaching ordinal iterate `ω` at `1`
with `ω < D(1)`. -/
theorem exists_transfiniteIterate_omega0_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      Continuous f ∧ IsFinitelyConvergent seq f ∧
        transfiniteIterate seq f ω (1 : Set.Icc (0 : ℝ) 1) = some 1 ∧
        ω < pointDegree seq f (1 : Set.Icc (0 : ℝ) 1) := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun n x ↦ if x.1 = (2 : ℝ)⁻¹ ^ (n + 1) then (1 : Set.Icc (0 : ℝ) 1) else f x
  have hf_cont : Continuous f :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := fun k ↦ by positivity
  have hf_iter : ∀ k : ℕ, (f^[k] (1 : Set.Icc (0 : ℝ) 1)).1 = (2 : ℝ)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (f^[k] (1 : Set.Icc (0 : ℝ) 1)).1 / 2 = (2 : ℝ)⁻¹ ^ (k + 1)
      rw [ih, pow_succ]
      ring
  have hf_conv : IsFinitelyConvergent seq f := by
    rw [isFinitelyConvergent_iff]
    intro x
    by_cases hx0 : x.1 = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      dsimp only [seq]
      split_ifs with h
      · exact absurd (h.symm.trans hx0) (hpow_pos (n + 1)).ne'
      · rfl
    · have hxpos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
      have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hxpos)).exists_forall_of_atTop
      refine ⟨N, fun n hn ↦ ?_⟩
      dsimp only [seq]
      split_ifs with h
      · exact absurd h (hN n hn.le).ne'
      · rfl
  have hseq_sub : ∀ n m : ℕ, 1 ≤ m →
      (seq n)^[m] (1 : Set.Icc (0 : ℝ) 1) ∈ insert (1 : Set.Icc (0 : ℝ) 1) (mapOrbit f 1) := by
    intro n m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Function.iterate_one]
      dsimp only [seq]
      split_ifs
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (map_mem_mapOrbit f 1)
    | succ m hm ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [seq]
      split_ifs
      · exact mem_insert _ _
      · rcases ih with h1 | horb
        · rw [h1]
          exact mem_insert_of_mem _ (map_mem_mapOrbit f 1)
        · rcases mem_mapOrbit_iff.mp horb with ⟨k, hk, hfk⟩
          rw [← hfk, ← Function.iterate_succ_apply' f k 1]
          exact mem_insert_of_mem _ (iterate_mem_mapOrbit (Nat.succ_pos k))
  have hseq_init : ∀ n k : ℕ, k ≤ n + 1 →
      (seq n)^[k] (1 : Set.Icc (0 : ℝ) 1) = f^[k] 1 := by
    intro n k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      dsimp only [seq]
      split_ifs with h
      · rw [hf_iter] at h
        have hlt : k < n + 1 := by omega
        exact absurd h
          ((pow_lt_pow_iff_right_of_lt_one₀ (a := (2 : ℝ)⁻¹)
            (by norm_num) (by norm_num)).mpr hlt).ne'
      · rfl
  have hseq_hit : ∀ n : ℕ, (seq n)^[n + 2] (1 : Set.Icc (0 : ℝ) 1) = 1 := by
    intro n
    rw [Function.iterate_succ_apply', hseq_init n (n + 1) le_rfl]
    dsimp only [seq]
    split_ifs with h
    · rfl
    · exact absurd (hf_iter (n + 1)) h
  have h1_not_orb : (1 : Set.Icc (0 : ℝ) 1) ∉ mapOrbit f 1 := by
    intro h1
    obtain ⟨k, hk, hfk⟩ := mem_mapOrbit_iff.mp h1
    have hval := congrArg Subtype.val hfk
    rw [hf_iter] at hval
    change (2 : ℝ)⁻¹ ^ k = 1 at hval
    have hlt : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have h1_asym : (1 : Set.Icc (0 : ℝ) 1) ∈ asymptoticOrbit seq 1 := by
    rw [mem_asymptoticOrbit_iff]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    exact mem_mapOrbit_iff.mpr ⟨n + 2, by omega, hseq_hit n⟩
  have hfin_basic : ∀ k : ℕ, 1 ≤ k →
      basicIterate seq f k (1 : Set.Icc (0 : ℝ) 1) = some (f^[k] 1) := by
    intro k hk
    refine basicIterate_natCast_of_injOn hf_conv hk fun a b ha hab _ heq ↦ ?_
    have hval := congrArg Subtype.val heq
    rw [hf_iter, hf_iter] at hval
    exact ((pow_lt_pow_iff_right_of_lt_one₀ (a := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).mpr hab).ne' hval
  have hpre_omega : basicOrbitPrefix seq f ω (1 : Set.Icc (0 : ℝ) 1) = mapOrbit f 1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨α, h1α, hlt, hα⟩ := mem_basicOrbitPrefix_iff.mp hy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
      have hk1 : 1 ≤ k := by exact_mod_cast h1α
      rw [hfin_basic k hk1] at hα
      injection hα with heq
      rw [← heq]
      exact iterate_mem_mapOrbit hk1
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_mapOrbit_iff.mp hy
      exact mem_basicOrbitPrefix_iff.mpr
        ⟨k, by exact_mod_cast hk, Ordinal.natCast_lt_omega0 k, hfin_basic k hk⟩
  have hdom_omega : ∀ γ : Ordinal.{0}, 1 ≤ γ → γ < ω →
      (basicIterate seq f γ (1 : Set.Icc (0 : ℝ) 1)).isSome := by
    intro γ h1γ hlt
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
    have hk1 : 1 ≤ k := by exact_mod_cast h1γ
    rw [hfin_basic k hk1]
    simp
  have hnext_omega : IsNextBasicIterate seq (1 : Set.Icc (0 : ℝ) 1)
      (basicOrbitPrefix seq f ω 1) 1 := by
    refine isNextBasicIterate_iff.mpr ⟨h1_asym, hpre_omega ▸ h1_not_orb, ?_, ?_⟩
    · intro y hy
      rw [hpre_omega] at hy
      rcases mem_mapOrbit_iff.mp hy with ⟨k, hk, rfl⟩
      rw [asymptoticLt_iff]
      refine ⟨mapOrbit_subset_asymptoticOrbit hf_conv 1 hy, h1_asym, k, fun n hn ↦ ?_⟩
      refine orbitLt_iff.mpr ⟨?_, mem_mapOrbit_iff.mpr ⟨n + 2, by omega, hseq_hit n⟩,
        k, hk, hseq_init n k (by omega), fun j hj1 hjk hj_eq ↦ ?_⟩
      · exact mem_mapOrbit_iff.mpr ⟨k, hk, hseq_init n k (by omega)⟩
      · have hmem : f^[j] 1 ∈ mapOrbit f 1 := iterate_mem_mapOrbit hj1
        rw [hseq_init n j (by omega)] at hj_eq
        rw [hj_eq] at hmem
        exact h1_not_orb hmem
    · intro w hw hwnot hwne
      have hw_asym := mem_asymptoticOrbit_iff.mp hw
      obtain ⟨n, hn⟩ := hw_asym.exists
      rcases mem_mapOrbit_iff.mp hn with ⟨m, hm, rfl⟩
      rcases hseq_sub n m hm with heq1 | horb
      · exact absurd heq1 hwne
      · exact absurd (hpre_omega.symm ▸ horb) hwnot
  have hbasic_omega : basicIterate seq f ω (1 : Set.Icc (0 : ℝ) 1) = some 1 :=
    (basicIterate_eq_some_iff_of_one_lt (Ordinal.one_lt_omega0) Ordinal.omega0_lt_omega_one
      (1 : Set.Icc (0 : ℝ) 1) 1).mpr ⟨hdom_omega, hnext_omega⟩
  have htrans_omega : transfiniteIterate seq f ω (1 : Set.Icc (0 : ℝ) 1) = some 1 :=
    transfiniteIterate_of_basicIterate hf_conv hbasic_omega
  refine ⟨seq, f, hf_cont, hf_conv, htrans_omega, ?_⟩
  exact (lt_pointDegree_iff hf_conv).mpr (Option.isSome_iff_exists.mpr ⟨1, htrans_omega⟩)

/-- For a constant finitely convergent system, no iterate of order `≥ ω` exists. -/
theorem transfiniteIterate_const_eq_none_of_omega0_le (c : X) (x : X)
    {β : Ordinal.{0}} (hω : ω ≤ β) :
    transfiniteIterate (fun _ _ ↦ c) (fun _ ↦ c) β x = none := by
  have hf : IsFinitelyConvergent (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) :=
    isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have hfin : (mapOrbit (fun _ : X ↦ c) x).Finite := by
    refine (Set.finite_singleton c).subset ?_
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_mapOrbit_iff.mp hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    simp [Function.iterate_succ_apply']
  exact transfiniteIterate_eq_none_of_finite_mapOrbit hf hfin hω

/-- For a constant finitely convergent system, every point has ordinal degree equal to `ω`. -/
theorem pointDegree_const_eq_omega0 (c x : X) :
    pointDegree (fun _ _ ↦ c) (fun _ ↦ c) x = ω := by
  have hf : IsFinitelyConvergent (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) :=
    isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((lt_pointDegree_iff hf).mp hgt)
    rw [transfiniteIterate_const_eq_none_of_omega0_le c x le_rfl] at hy
    cases hy
  · exact omega0_le_pointDegree hf x

end ExtendedIteration

end Dynamics
