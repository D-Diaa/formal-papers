module

public import PaperLib.Dynamics.Topological.Transfinite.ExtendedIteration
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.Hausdorff

/-!
# Transfinite Dynamical Systems, Cycles, and Regularity

This module characterizes transfinite dynamical systems via `Dynamics.IsTransfiniteSystem`,
develops open orbits, transfinite cycles, system ordinal degrees, domain restrictions
`{f}^β : X^{β+1} → X`, `μ`-regularity/closedness/normality and their `μ*`-Baire strengthenings,
finite-system `ω*`-normality, and concrete `[0, 1]` witnesses.

## Main declarations

- `Dynamics.IsTransfiniteSystem`, `Dynamics.IsSeqContinuousSeq`, `Dynamics.IsFiniteTransfiniteSeq`:
  transfinite dynamical systems, sequential continuity, and eventual stabilization.
- `Dynamics.IsOpenTransfiniteOrbitUpTo`, `Dynamics.IsOpenTransfiniteOrbit`,
  `Dynamics.IsTransfiniteCycleAt`, `Dynamics.transfiniteCycleSet`, `Dynamics.IsTransfiniteCycle`,
  `Dynamics.IsLeastOrderTransfiniteCycle`: open orbits and transfinite cycles.
- `Dynamics.systemDegree`, `Dynamics.transfiniteRestriction`,
  `Dynamics.isTransfiniteClosedMap_iff_forall_isTransfiniteClosedSet`: system degree and
  domain restrictions.
- `Dynamics.isTransfiniteStarNormal_omega0`: `ω*`-normality on compact Hausdorff Baire spaces.
-/

public section

open Filter Function Order Set Topology
open scoped Ordinal

namespace Dynamics

section SystemAndSequences

variable {X : Type*}

/-- A pair `(seq, f)` forms a *transfinite dynamical system* on a topological space `X` if `f` is
continuous and `seq` converges finitely to `f`. -/
def IsTransfiniteSystem [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) : Prop :=
  Continuous f ∧ IsFinitelyConvergent seq f

lemma isTransfiniteSystem_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) :
    IsTransfiniteSystem seq f = (Continuous f ∧ IsFinitelyConvergent seq f) := by rfl

@[simp] lemma isTransfiniteSystem_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X} :
    IsTransfiniteSystem seq f ↔ Continuous f ∧ IsFinitelyConvergent seq f := by rfl

/-- Continuity of the limit map in a transfinite dynamical system. -/
lemma IsTransfiniteSystem.continuous [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (h : IsTransfiniteSystem seq f) : Continuous f := h.1

/-- Finite convergence in a transfinite dynamical system. -/
lemma IsTransfiniteSystem.isFinitelyConvergent [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (h : IsTransfiniteSystem seq f) : IsFinitelyConvergent seq f := h.2

/-- Every constant sequence with the same constant limit map forms a transfinite dynamical
system. -/
lemma isTransfiniteSystem_const [TopologicalSpace X] (c : X) :
    IsTransfiniteSystem (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) :=
  ⟨continuous_const, isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩

/-- A sequence `seq : ℕ → X → X` is *sequentially continuous* if every `seq n` is continuous. -/
def IsSeqContinuousSeq [TopologicalSpace X] (seq : ℕ → X → X) : Prop :=
  ∀ n : ℕ, Continuous (seq n)

lemma isSeqContinuousSeq_def [TopologicalSpace X] (seq : ℕ → X → X) :
    IsSeqContinuousSeq seq = ∀ n : ℕ, Continuous (seq n) := by rfl

@[simp] lemma isSeqContinuousSeq_iff [TopologicalSpace X] {seq : ℕ → X → X} :
    IsSeqContinuousSeq seq ↔ ∀ n : ℕ, Continuous (seq n) := by rfl

/-- A sequence `seq : ℕ → X → X` is *finite* with limit `f` if `seq n = f` for all sufficiently
large `n`. -/
def IsFiniteTransfiniteSeq (seq : ℕ → X → X) (f : X → X) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq n = f

lemma isFiniteTransfiniteSeq_def (seq : ℕ → X → X) (f : X → X) :
    IsFiniteTransfiniteSeq seq f = (∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq n = f) := by rfl

@[simp] lemma isFiniteTransfiniteSeq_iff {seq : ℕ → X → X} {f : X → X} :
    IsFiniteTransfiniteSeq seq f ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq n = f := by rfl

/-- Every finite sequence `seq` with limit `f` converges finitely to `f`. -/
theorem isFiniteTransfiniteSeq_isFinitelyConvergent {seq : ℕ → X → X} {f : X → X}
    (h : IsFiniteTransfiniteSeq seq f) : IsFinitelyConvergent seq f := by
  obtain ⟨N, hN⟩ := h
  exact isFinitelyConvergent_iff.mpr fun x ↦ ⟨N, fun n hn ↦ congrFun (hN n hn.le) x⟩

private lemma injOn_iterate_of_infinite_mapOrbit {f : X → X} {x : X}
    (hinf : ¬ (mapOrbit f x).Finite) {a b : ℕ} (hab : a < b) : f^[a] x ≠ f^[b] x := by
  intro heq
  have hmem : ∀ k : ℕ, f^[k] x ∈ (fun j : ℕ ↦ f^[j] x) '' Set.Iio b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkb : k < b
      · exact ⟨k, hkb, rfl⟩
      · have hle : b ≤ k := le_of_not_gt hkb
        have hsub : f^[k] x = f^[k - b + a] x := by
          rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, Nat.sub_add_cancel hle]
          rw [show f^[k - b] (f^[b] x) = f^[k - b] (f^[a] x) by rw [heq]]
          exact (Function.iterate_add_apply f (k - b) a x).symm
        exact hsub ▸ ih _ (by omega)
  exact hinf (((Set.finite_Iio b).image _).subset fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := mem_mapOrbit_iff.mp hy
    exact hmem k)

private lemma asymptoticOrbit_subset_mapOrbit_of_finite {seq : ℕ → X → X} {f : X → X}
    (h : IsFiniteTransfiniteSeq seq f) (x : X) : asymptoticOrbit seq x ⊆ mapOrbit f x := by
  obtain ⟨N, hN⟩ := h
  intro y hy
  obtain ⟨M, hM⟩ := mem_asymptoticOrbit_iff_exists.mp hy
  have hmem := hM (max N M + 1) (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _))
  rwa [hN (max N M + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))] at hmem

private lemma hasTransfiniteIterate_lt_omega0_of_finite {seq : ℕ → X → X} {f : X → X}
    (h : IsFiniteTransfiniteSeq seq f) {x y : X} {β : Ordinal.{0}}
    (hder : HasTransfiniteIterate seq f x β y) : β < ω := by
  have hf := isFiniteTransfiniteSeq_isFinitelyConvergent h
  induction hder with
  | zero _ => exact Ordinal.omega0_pos
  | @basic u z γ hbasic =>
    by_contra! hω
    by_cases hfin : (mapOrbit f u).Finite
    · have hnone := transfiniteIterate_eq_none_of_finite_mapOrbit hf hfin hω
      rw [transfiniteIterate_of_basicIterate hf hbasic] at hnone
      cases hnone
    · obtain ⟨k, hk, hfk⟩ := mem_mapOrbit_iff.mp
        (asymptoticOrbit_subset_mapOrbit_of_finite h u (basicIterate_mem_asymptoticOrbit hf hbasic))
      have hbk : basicIterate seq f k u = some z := by
        rw [← hfk]
        exact basicIterate_natCast_of_injOn hf hk
          (fun _ _ _ hab _ ↦ injOn_iterate_of_infinite_mapOrbit hfin hab)
      rw [← basicIterate_injective hbk hbasic] at hω
      exact (Ordinal.natCast_lt_omega0 k).not_ge hω
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨k₁, rfl⟩ := Ordinal.lt_omega0.mp ih₁
    obtain ⟨k₂, rfl⟩ := Ordinal.lt_omega0.mp ih₂
    exact_mod_cast Ordinal.natCast_lt_omega0 (k₁ + k₂)

/-- For a finite sequence `seq` stabilizing at `f`, all transfinite iterates of order `≥ ω`
are undefined. -/
theorem IsFiniteTransfiniteSeq.transfiniteIterate_eq_none_of_omega0_le {seq : ℕ → X → X}
    {f : X → X} (h : IsFiniteTransfiniteSeq seq f) (x : X) {β : Ordinal.{0}} (hω : ω ≤ β) :
    transfiniteIterate seq f β x = none := by
  have hf := isFiniteTransfiniteSeq_isFinitelyConvergent h
  by_contra hne
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  exact (hasTransfiniteIterate_lt_omega0_of_finite h
    ((transfiniteIterate_eq_some_iff hf).mp hy)).not_ge hω

/-- Every point in a finite transfinite dynamical system has ordinal degree `ω`. -/
theorem IsFiniteTransfiniteSeq.pointDegree_eq_omega0 {seq : ℕ → X → X} {f : X → X}
    (h : IsFiniteTransfiniteSeq seq f) (x : X) : pointDegree seq f x = ω := by
  have hf := isFiniteTransfiniteSeq_isFinitelyConvergent h
  refine le_antisymm ?_ (omega0_le_pointDegree hf x)
  by_contra! hgt
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((lt_pointDegree_iff hf).mp hgt)
  rw [h.transfiniteIterate_eq_none_of_omega0_le x le_rfl] at hy
  cases hy

end SystemAndSequences

section OpenOrbitsAndCycles

variable {X : Type*}

/-- The transfinite orbit of `x` is *`μ`-open* if all defined iterates `transfiniteIterate` at
distinct indices `α < β < μ` take distinct values. -/
def IsOpenTransfiniteOrbitUpTo (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) (x : X) :
    Prop :=
  ∀ α β : Ordinal.{0}, α < β → β < μ → ∀ y z : X,
    transfiniteIterate seq f α x = some y → transfiniteIterate seq f β x = some z → y ≠ z

lemma isOpenTransfiniteOrbitUpTo_def (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) (x : X) :
    IsOpenTransfiniteOrbitUpTo seq f μ x = (∀ α β : Ordinal.{0}, α < β → β < μ → ∀ y z : X,
      transfiniteIterate seq f α x = some y →
      transfiniteIterate seq f β x = some z → y ≠ z) := by rfl

@[simp] lemma isOpenTransfiniteOrbitUpTo_iff {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}}
    {x : X} : IsOpenTransfiniteOrbitUpTo seq f μ x ↔
      ∀ α β : Ordinal.{0}, α < β → β < μ → ∀ y z : X,
        transfiniteIterate seq f α x = some y →
        transfiniteIterate seq f β x = some z → y ≠ z := by rfl

/-- Monotonicity of `IsOpenTransfiniteOrbitUpTo` in the ordinal bound. -/
lemma IsOpenTransfiniteOrbitUpTo.mono {seq : ℕ → X → X} {f : X → X} {μ₁ μ₂ : Ordinal.{0}}
    {x : X} (hle : μ₁ ≤ μ₂) (h : IsOpenTransfiniteOrbitUpTo seq f μ₂ x) :
    IsOpenTransfiniteOrbitUpTo seq f μ₁ x :=
  fun α β hαβ hβ y z hy hz ↦ h α β hαβ (lt_of_lt_of_le hβ hle) y z hy hz

/-- The transfinite orbit of `x` is *open* if it is `μ`-open for every `μ < ω₁`. -/
def IsOpenTransfiniteOrbit (seq : ℕ → X → X) (f : X → X) (x : X) : Prop :=
  ∀ μ : Ordinal.{0}, μ < ω₁ → IsOpenTransfiniteOrbitUpTo seq f μ x

lemma isOpenTransfiniteOrbit_def (seq : ℕ → X → X) (f : X → X) (x : X) :
    IsOpenTransfiniteOrbit seq f x =
      (∀ μ : Ordinal.{0}, μ < ω₁ → IsOpenTransfiniteOrbitUpTo seq f μ x) := by rfl

@[simp] lemma isOpenTransfiniteOrbit_iff {seq : ℕ → X → X} {f : X → X} {x : X} :
    IsOpenTransfiniteOrbit seq f x ↔
      ∀ μ : Ordinal.{0}, μ < ω₁ → IsOpenTransfiniteOrbitUpTo seq f μ x := by rfl

/-- Global characterization of open transfinite orbits across all pairs of distinct ordinals. -/
theorem isOpenTransfiniteOrbit_iff_forall {seq : ℕ → X → X} {f : X → X} {x : X} :
    IsOpenTransfiniteOrbit seq f x ↔
      ∀ α β : Ordinal.{0}, α < β → ∀ y z : X,
        transfiniteIterate seq f α x = some y →
        transfiniteIterate seq f β x = some z → y ≠ z := by
  refine ⟨fun h α β hαβ y z hy hz ↦ ?_, fun h μ _ α β hαβ _ y z hy hz ↦ h α β hαβ y z hy hz⟩
  have hsucc : β + 1 < ω₁ := by
    rw [← Order.succ_eq_add_one]
    exact (Cardinal.isSuccLimit_omega 1).succ_lt (transfiniteIterate_lt_omega_one hz)
  exact h (β + 1) hsucc α β hαβ (Order.lt_succ β) y z hy hz

/-- Along an open transfinite orbit, every defined extended iterate of order `≥ 1` coincides with
the basic transfinite iterate. -/
theorem IsOpenTransfiniteOrbit.basicIterate_eq_transfiniteIterate {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x y : X} (hopen : IsOpenTransfiniteOrbit seq f x)
    {β : Ordinal.{0}} (h1 : 1 ≤ β) (hy : transfiniteIterate seq f β x = some y) :
    basicIterate seq f β x = some y := by
  by_contra hne
  rcases hnone : basicIterate seq f β x with _ | z
  · obtain ⟨α, _, hαβ, hα⟩ := mem_basicOrbitPrefix_iff.mp
      (transfiniteIterate_mem_basicOrbitPrefix_of_none hf h1 hnone hy)
    exact (isOpenTransfiniteOrbit_iff_forall.mp hopen) α β hαβ y y
      (transfiniteIterate_of_basicIterate hf hα) hy rfl
  · have htr := transfiniteIterate_of_basicIterate hf hnone
    rw [hy] at htr; cases htr; exact hne hnone

/-- A point `x` generates a *transfinite cycle of `x`-order `β`* if `β` is the least countable
ordinal `≥ ω` such that `{f}^β(x) = some x`. -/
def IsTransfiniteCycleAt (seq : ℕ → X → X) (f : X → X) (x : X) (β : Ordinal.{0}) : Prop :=
  ω ≤ β ∧ β < ω₁ ∧ transfiniteIterate seq f β x = some x ∧
    ∀ η : Ordinal.{0}, ω ≤ η → η < β → transfiniteIterate seq f η x ≠ some x

lemma isTransfiniteCycleAt_def (seq : ℕ → X → X) (f : X → X) (x : X) (β : Ordinal.{0}) :
    IsTransfiniteCycleAt seq f x β = (ω ≤ β ∧ β < ω₁ ∧ transfiniteIterate seq f β x = some x ∧
      ∀ η : Ordinal.{0}, ω ≤ η → η < β → transfiniteIterate seq f η x ≠ some x) := by rfl

@[simp] lemma isTransfiniteCycleAt_iff {seq : ℕ → X → X} {f : X → X} {x : X} {β : Ordinal.{0}} :
    IsTransfiniteCycleAt seq f x β ↔ ω ≤ β ∧ β < ω₁ ∧ transfiniteIterate seq f β x = some x ∧
      ∀ η : Ordinal.{0}, ω ≤ η → η < β → transfiniteIterate seq f η x ≠ some x := by rfl

/-- The `x`-order of a transfinite cycle at `x` is unique. -/
theorem IsTransfiniteCycleAt.unique_order {seq : ℕ → X → X} {f : X → X} {x : X}
    {β₁ β₂ : Ordinal.{0}} (h₁ : IsTransfiniteCycleAt seq f x β₁)
    (h₂ : IsTransfiniteCycleAt seq f x β₂) : β₁ = β₂ := by
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · exact absurd h₁.2.2.1 (h₂.2.2.2 β₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.2.1 (h₁.2.2.2 β₂ h₂.1 hgt)

/-- The set underlying a transfinite cycle based at `x` of `x`-order `β`:
`insert x (transfiniteOrbitPrefix seq f β x)`. -/
def transfiniteCycleSet (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) : Set X :=
  insert x (transfiniteOrbitPrefix seq f β x)

lemma transfiniteCycleSet_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    transfiniteCycleSet seq f β x = insert x (transfiniteOrbitPrefix seq f β x) := by rfl

@[simp] lemma mem_transfiniteCycleSet_iff {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}}
    {x y : X} :
    y ∈ transfiniteCycleSet seq f β x ↔ y = x ∨ y ∈ transfiniteOrbitPrefix seq f β x := by rfl

/-- The base point `x` always belongs to `Dynamics.transfiniteCycleSet seq f β x`. -/
lemma mem_transfiniteCycleSet_self (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    x ∈ transfiniteCycleSet seq f β x := Or.inl rfl

/-- When `1 ≤ β` and `{f}^β(x) = some x`, `transfiniteCycleSet seq f β x` coincides with
`{y | ∃ η, 1 ≤ η ∧ η ≤ β ∧ transfiniteIterate seq f η x = some y}`. -/
theorem mem_transfiniteCycleSet_iff_le {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}} {x y : X}
    (h1 : 1 ≤ β) (hβ : transfiniteIterate seq f β x = some x) :
    y ∈ transfiniteCycleSet seq f β x ↔
      ∃ η : Ordinal.{0}, 1 ≤ η ∧ η ≤ β ∧ transfiniteIterate seq f η x = some y := by
  constructor
  · rintro (rfl | hy)
    · exact ⟨β, h1, le_rfl, hβ⟩
    · obtain ⟨α, h1α, hlt, hα⟩ := mem_transfiniteOrbitPrefix_iff.mp hy
      exact ⟨α, h1α, hlt.le, hα⟩
  · rintro ⟨η, h1η, hle, hη⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inr (mem_transfiniteOrbitPrefix_iff.mpr ⟨η, h1η, hlt, hη⟩)
    · exact Or.inl (Option.some.inj (hη.symm.trans hβ))

/-- A subset `C : Set X` is a *transfinite cycle* of `x`-order `β` (for some `x`) if
`IsTransfiniteCycleAt seq f x β` and `C = transfiniteCycleSet seq f β x`. -/
def IsTransfiniteCycle (seq : ℕ → X → X) (f : X → X) (C : Set X) (β : Ordinal.{0}) : Prop :=
  ∃ x : X, IsTransfiniteCycleAt seq f x β ∧ C = transfiniteCycleSet seq f β x

lemma isTransfiniteCycle_def (seq : ℕ → X → X) (f : X → X) (C : Set X) (β : Ordinal.{0}) :
    IsTransfiniteCycle seq f C β =
      (∃ x : X, IsTransfiniteCycleAt seq f x β ∧ C = transfiniteCycleSet seq f β x) := by rfl

@[simp] lemma isTransfiniteCycle_iff {seq : ℕ → X → X} {f : X → X} {C : Set X} {β : Ordinal.{0}} :
    IsTransfiniteCycle seq f C β ↔
      ∃ x : X, IsTransfiniteCycleAt seq f x β ∧ C = transfiniteCycleSet seq f β x := by rfl

/-- A transfinite cycle `C` has *minimal cycle order* `β` if `β` is the least ordinal `η` for
which `C` is a transfinite cycle of `x`-order `η`. -/
def IsLeastOrderTransfiniteCycle (seq : ℕ → X → X) (f : X → X) (C : Set X) (β : Ordinal.{0}) :
    Prop :=
  IsTransfiniteCycle seq f C β ∧ ∀ η : Ordinal.{0}, IsTransfiniteCycle seq f C η → β ≤ η

lemma isLeastOrderTransfiniteCycle_def (seq : ℕ → X → X) (f : X → X) (C : Set X)
    (β : Ordinal.{0}) : IsLeastOrderTransfiniteCycle seq f C β =
      (IsTransfiniteCycle seq f C β ∧
        ∀ η : Ordinal.{0}, IsTransfiniteCycle seq f C η → β ≤ η) := by rfl

@[simp] lemma isLeastOrderTransfiniteCycle_iff {seq : ℕ → X → X} {f : X → X} {C : Set X}
    {β : Ordinal.{0}} : IsLeastOrderTransfiniteCycle seq f C β ↔
      IsTransfiniteCycle seq f C β ∧
        ∀ η : Ordinal.{0}, IsTransfiniteCycle seq f C η → β ≤ η := by rfl

/-- The minimal cycle order of a transfinite cycle `C` is unique. -/
theorem IsLeastOrderTransfiniteCycle.unique_order {seq : ℕ → X → X} {f : X → X} {C : Set X}
    {β₁ β₂ : Ordinal.{0}} (h₁ : IsLeastOrderTransfiniteCycle seq f C β₁)
    (h₂ : IsLeastOrderTransfiniteCycle seq f C β₂) : β₁ = β₂ :=
  le_antisymm (h₁.2 β₂ h₂.1) (h₂.2 β₁ h₁.1)

/-- Every transfinite cycle admits a unique least cycle order `β₀ ≤ β`. -/
theorem exists_isLeastOrderTransfiniteCycle_of_isTransfiniteCycle {seq : ℕ → X → X} {f : X → X}
    {C : Set X} {β : Ordinal.{0}} (hC : IsTransfiniteCycle seq f C β) :
    ∃ β₀ : Ordinal.{0}, β₀ ≤ β ∧ IsLeastOrderTransfiniteCycle seq f C β₀ := by
  classical
  let S : Set Ordinal.{0} := {η : Ordinal.{0} | IsTransfiniteCycle seq f C η}
  have hS : S.Nonempty := ⟨β, hC⟩
  exact ⟨sInf S, csInf_le' hC, csInf_mem hS, fun η hη ↦ csInf_le' hη⟩

end OpenOrbitsAndCycles

section SystemDegree

variable {X : Type*}

/-- The ordinal degree `D(X, {f})` of a transfinite system: `⨆ x : X, D(x)`. -/
noncomputable def systemDegree (seq : ℕ → X → X) (f : X → X) : Ordinal.{0} :=
  ⨆ x : X, pointDegree seq f x

lemma systemDegree_def (seq : ℕ → X → X) (f : X → X) :
    systemDegree seq f = ⨆ x : X, pointDegree seq f x := by rfl

/-- Pointwise ordinal degrees are bounded above by `Dynamics.systemDegree`. -/
theorem le_systemDegree (seq : ℕ → X → X) (f : X → X) (x : X) :
    pointDegree seq f x ≤ systemDegree seq f :=
  le_ciSup ⟨ω₁, Set.forall_mem_range.mpr (pointDegree_le_omega_one seq f)⟩ x

/-- Every system ordinal degree is at most `ω₁`. -/
theorem systemDegree_le_omega_one (seq : ℕ → X → X) (f : X → X) : systemDegree seq f ≤ ω₁ :=
  ciSup_le' (pointDegree_le_omega_one seq f)

/-- If `transfiniteDomain seq f μ` is nonempty, then `μ ≤ systemDegree seq f`. -/
theorem systemDegree_ge_of_nonempty_domain {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {μ : Ordinal.{0}}
    (hne : (transfiniteDomain seq f μ).Nonempty) : μ ≤ systemDegree seq f := by
  obtain ⟨x, hx⟩ := hne
  exact ((mem_transfiniteDomain_iff_le_pointDegree hf).mp hx).trans (le_systemDegree seq f x)

/-- On any nonempty space, every finitely convergent system has `ω ≤ systemDegree seq f`. -/
theorem omega0_le_systemDegree [Nonempty X] {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) : ω ≤ systemDegree seq f := by
  let x : X := Classical.arbitrary X
  exact (omega0_le_pointDegree hf x).trans (le_systemDegree seq f x)

/-- On any nonempty space, a constant system has system ordinal degree equal to `ω`. -/
theorem systemDegree_const_eq_omega0 [Nonempty X] (c : X) :
    systemDegree (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) = ω := by
  have hf : IsFinitelyConvergent (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) :=
    isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  exact le_antisymm (ciSup_le' fun x ↦ (pointDegree_const_eq_omega0 c x).le)
    (omega0_le_systemDegree hf)

end SystemDegree

section RegularityAndNormality

variable {X : Type*}

private lemma hasTransfiniteIterate_downward {seq : ℕ → X → X} {f : X → X}
    {x y : X} {β : Ordinal.{0}} (h : HasTransfiniteIterate seq f x β y) :
    ∀ η : Ordinal.{0}, η ≤ β → ∃ w : X, HasTransfiniteIterate seq f x η w := by
  induction h with
  | zero x => intro η hη; rw [le_bot_iff.mp hη]; exact ⟨x, HasTransfiniteIterate.zero x⟩
  | @basic u z γ hbasic =>
    intro η hη
    rcases eq_or_ne η 0 with rfl | hne
    · exact ⟨u, HasTransfiniteIterate.zero u⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (basicIterate_isSome_of_le
        (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)) hη
        (Option.isSome_iff_exists.mpr ⟨z, hbasic⟩))
      exact ⟨w, HasTransfiniteIterate.basic hw⟩
  | @comp u v z α γ h₁ _ ih₁ ih₂ =>
    intro η hη
    rcases le_or_gt η α with hle | hlt
    · exact ih₁ η hle
    · have hle_sub : η - α ≤ γ := by
        rwa [← add_le_add_iff_left α, Ordinal.add_sub_cancel_of_le hlt.le]
      obtain ⟨w, hw⟩ := ih₂ (η - α) hle_sub
      exact ⟨w, (Ordinal.add_sub_cancel_of_le hlt.le) ▸ HasTransfiniteIterate.comp h₁ hw⟩

private lemma transfiniteIterate_isSome_of_le_uncond {seq : ℕ → X → X} {f : X → X}
    {α β : Ordinal.{0}} {x : X} (hle : α ≤ β) (h : (transfiniteIterate seq f β x).isSome) :
    (transfiniteIterate seq f α x).isSome := by
  classical
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  rw [transfiniteIterate_def] at hy; split_ifs at hy with hex
  obtain ⟨w, hw⟩ := hasTransfiniteIterate_downward hex.choose_spec α hle
  rw [transfiniteIterate_def]; split_ifs with hno
  · simp
  · exact absurd ⟨w, hw⟩ hno

/-- The restriction of `{f}^β` as a total map `transfiniteDomain seq f (β + 1) → X`. -/
noncomputable def transfiniteRestriction (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) :
    transfiniteDomain seq f (β + 1) → X :=
  fun x ↦ (transfiniteIterate seq f β x.1).getD x.1

lemma transfiniteRestriction_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) :
    transfiniteRestriction seq f β = fun x ↦ (transfiniteIterate seq f β x.1).getD x.1 := by rfl

lemma transfiniteRestriction_apply (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0})
    (x : transfiniteDomain seq f (β + 1)) :
    transfiniteRestriction seq f β x = (transfiniteIterate seq f β x.1).getD x.1 := by rfl

/-- Evaluating `transfiniteIterate` on `x : transfiniteDomain seq f (β + 1)` recovers
`transfiniteRestriction seq f β x`. -/
@[simp]
theorem transfiniteIterate_transfiniteRestriction (seq : ℕ → X → X) (f : X → X)
    (β : Ordinal.{0}) (x : transfiniteDomain seq f (β + 1)) :
    transfiniteIterate seq f β x.1 = some (transfiniteRestriction seq f β x) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    ((mem_transfiniteDomain_iff.mp x.2) β (Order.lt_succ β))
  rw [transfiniteRestriction_apply, hy, Option.getD_some]

/-- Characterization of `transfiniteRestriction seq f β x` from an iterate equation. -/
theorem transfiniteRestriction_eq_of_iterate {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}}
    {x : transfiniteDomain seq f (β + 1)} {y : X}
    (hy : transfiniteIterate seq f β x.1 = some y) : transfiniteRestriction seq f β x = y :=
  Option.some.inj ((transfiniteIterate_transfiniteRestriction seq f β x).symm.trans hy)

/-- For finite ordinals `n : ℕ`, `transfiniteRestriction seq f n` agrees with `f^[n]`. -/
theorem transfiniteRestriction_natCast {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (n : ℕ)
    (x : transfiniteDomain seq f ((n : Ordinal.{0}) + 1)) :
    transfiniteRestriction seq f n x = f^[n] x.1 :=
  transfiniteRestriction_eq_of_iterate (transfiniteIterate_natCast hf n x.1)

/-- The forward transfinite image `transfiniteImage seq f β A` equals the image of
`Subtype.val ⁻¹' A` under `transfiniteRestriction seq f β`. -/
theorem transfiniteImage_eq_image_restriction (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0})
    (A : Set X) :
    transfiniteImage seq f β A = transfiniteRestriction seq f β '' (Subtype.val ⁻¹' A) := by
  ext y; constructor
  · intro hy
    obtain ⟨x, hxA, hxy⟩ := mem_transfiniteImage_iff.mp hy
    have hdom : x ∈ transfiniteDomain seq f (β + 1) := by
      refine mem_transfiniteDomain_iff.mpr fun η hη ↦ ?_
      rw [← Order.succ_eq_add_one] at hη
      exact transfiniteIterate_isSome_of_le_uncond (Order.lt_succ_iff.mp hη)
        (Option.isSome_iff_exists.mpr ⟨y, hxy⟩)
    exact ⟨⟨x, hdom⟩, hxA, transfiniteRestriction_eq_of_iterate hxy⟩
  · rintro ⟨x, hxA, rfl⟩
    exact mem_transfiniteImage_iff.mpr
      ⟨x.1, hxA, transfiniteIterate_transfiniteRestriction seq f β x⟩

/-- A sequence `(seq, f)` is *`μ`-continuous at `x`* if every restriction `{f}^β` (`β < μ`)
is continuous at `⟨x, hx⟩` whenever `x ∈ transfiniteDomain seq f (β + 1)`. -/
def IsTransfiniteContinuousAt [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (x : X) : Prop :=
  ∀ β : Ordinal.{0}, β < μ → ∀ hx : x ∈ transfiniteDomain seq f (β + 1),
    ContinuousAt (transfiniteRestriction seq f β) ⟨x, hx⟩

lemma isTransfiniteContinuousAt_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (x : X) : IsTransfiniteContinuousAt seq f μ x =
      (∀ β : Ordinal.{0}, β < μ → ∀ hx : x ∈ transfiniteDomain seq f (β + 1),
        ContinuousAt (transfiniteRestriction seq f β) ⟨x, hx⟩) := by rfl

@[simp] lemma isTransfiniteContinuousAt_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {x : X} : IsTransfiniteContinuousAt seq f μ x ↔
      ∀ β : Ordinal.{0}, β < μ → ∀ hx : x ∈ transfiniteDomain seq f (β + 1),
        ContinuousAt (transfiniteRestriction seq f β) ⟨x, hx⟩ := by rfl

/-- A set `S : Set X` is *`μ`-closed* if `{f}^β(closure S)` is closed in `X` for every `β < μ`. -/
def IsTransfiniteClosedSet [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0})
    (S : Set X) : Prop :=
  ∀ β : Ordinal.{0}, β < μ → IsClosed (transfiniteImage seq f β (closure S))

lemma isTransfiniteClosedSet_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : IsTransfiniteClosedSet seq f μ S =
      (∀ β : Ordinal.{0}, β < μ → IsClosed (transfiniteImage seq f β (closure S))) := by rfl

@[simp] lemma isTransfiniteClosedSet_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {S : Set X} : IsTransfiniteClosedSet seq f μ S ↔
      ∀ β : Ordinal.{0}, β < μ → IsClosed (transfiniteImage seq f β (closure S)) := by rfl

/-- A sequence `(seq, f)` is *`μ`-regular* if `μ ≤ systemDegree seq f` and every restriction
`{f}^β : X^{β+1} → X` (`β < μ`) is continuous. -/
def IsTransfiniteRegular [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  μ ≤ systemDegree seq f ∧ ∀ β : Ordinal.{0}, β < μ → Continuous (transfiniteRestriction seq f β)

lemma isTransfiniteRegular_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteRegular seq f μ = (μ ≤ systemDegree seq f ∧
      ∀ β : Ordinal.{0}, β < μ → Continuous (transfiniteRestriction seq f β)) := by rfl

@[simp] lemma isTransfiniteRegular_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteRegular seq f μ ↔ (μ ≤ systemDegree seq f ∧
      ∀ β : Ordinal.{0}, β < μ → Continuous (transfiniteRestriction seq f β)) := by rfl

/-- A `μ`-regular system is `μ`-continuous at every point of `X`. -/
theorem IsTransfiniteRegular.isTransfiniteContinuousAt [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} (hreg : IsTransfiniteRegular seq f μ) (x : X) :
    IsTransfiniteContinuousAt seq f μ x :=
  fun β hβ hx ↦ (hreg.2 β hβ).continuousAt (x := ⟨x, hx⟩)

/-- A sequence `(seq, f)` is *`μ`-closed* (`IsTransfiniteClosedMap`) if every restriction
`{f}^β : X^{β+1} → X` (`β < μ`) is a closed map. -/
def IsTransfiniteClosedMap [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  ∀ β : Ordinal.{0}, β < μ → IsClosedMap (transfiniteRestriction seq f β)

lemma isTransfiniteClosedMap_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteClosedMap seq f μ =
      (∀ β : Ordinal.{0}, β < μ → IsClosedMap (transfiniteRestriction seq f β)) := by rfl

@[simp] lemma isTransfiniteClosedMap_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteClosedMap seq f μ ↔
      ∀ β : Ordinal.{0}, β < μ → IsClosedMap (transfiniteRestriction seq f β) := by rfl

/-- A sequence `(seq, f)` is `μ`-closed as a family of maps if and only if every subset `S ⊆ X`
is `μ`-closed. -/
theorem isTransfiniteClosedMap_iff_forall_isTransfiniteClosedSet [TopologicalSpace X]
    (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsTransfiniteClosedMap seq f μ ↔ ∀ S : Set X, IsTransfiniteClosedSet seq f μ S := by
  constructor
  · intro h S β hβ
    rw [transfiniteImage_eq_image_restriction]
    exact h β hβ _ (isClosed_closure.preimage continuous_subtype_val)
  · intro h β hβ K hK
    obtain ⟨F, hF_closed, rfl⟩ := isClosed_induced_iff.mp hK
    let V : Set (transfiniteDomain seq f (β + 1)) := Subtype.val ⁻¹' F
    have hsub : Subtype.val ⁻¹' closure (Subtype.val '' V) = V :=
      Subset.antisymm (fun _ hx ↦ (closure_minimal (image_preimage_subset _ _) hF_closed) hx)
        (fun x hx ↦ subset_closure ⟨x, hx, rfl⟩)
    rw [show transfiniteRestriction seq f β '' V =
        transfiniteImage seq f β (closure (Subtype.val '' V)) by
      rw [transfiniteImage_eq_image_restriction, hsub]]
    exact h (Subtype.val '' V) β hβ

/-- A sequence `(seq, f)` is *`μ`-normal* if it is both `μ`-regular and `μ`-closed. -/
def IsTransfiniteNormal [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop := IsTransfiniteRegular seq f μ ∧ IsTransfiniteClosedMap seq f μ

lemma isTransfiniteNormal_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteNormal seq f μ =
      (IsTransfiniteRegular seq f μ ∧ IsTransfiniteClosedMap seq f μ) := by rfl

@[simp] lemma isTransfiniteNormal_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteNormal seq f μ ↔
      IsTransfiniteRegular seq f μ ∧ IsTransfiniteClosedMap seq f μ := by rfl

/-- A sequence `(seq, f)` is *`μ*`-regular* if it is `μ`-regular and `transfiniteDomain seq f μ`
is a Baire space. -/
def IsTransfiniteStarRegular [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  IsTransfiniteRegular seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)

lemma isTransfiniteStarRegular_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteStarRegular seq f μ =
      (IsTransfiniteRegular seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)) := by rfl

@[simp] lemma isTransfiniteStarRegular_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteStarRegular seq f μ ↔
      IsTransfiniteRegular seq f μ ∧ BaireSpace (transfiniteDomain seq f μ) := by rfl

/-- A sequence `(seq, f)` is *`μ*`-closed* if it is `μ`-closed and `transfiniteDomain seq f μ` is
a Baire space. -/
def IsTransfiniteStarClosed [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  IsTransfiniteClosedMap seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)

lemma isTransfiniteStarClosed_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteStarClosed seq f μ =
      (IsTransfiniteClosedMap seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)) := by rfl

@[simp] lemma isTransfiniteStarClosed_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteStarClosed seq f μ ↔
      IsTransfiniteClosedMap seq f μ ∧ BaireSpace (transfiniteDomain seq f μ) := by rfl

/-- A sequence `(seq, f)` is *`μ*`-normal* if it is `μ`-normal and `transfiniteDomain seq f μ` is
a Baire space. -/
def IsTransfiniteStarNormal [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  IsTransfiniteNormal seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)

lemma isTransfiniteStarNormal_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsTransfiniteStarNormal seq f μ =
      (IsTransfiniteNormal seq f μ ∧ BaireSpace (transfiniteDomain seq f μ)) := by rfl

@[simp] lemma isTransfiniteStarNormal_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsTransfiniteStarNormal seq f μ ↔
      IsTransfiniteNormal seq f μ ∧ BaireSpace (transfiniteDomain seq f μ) := by rfl

/-- Equivalence between `μ*`-normality and `μ*`-regularity plus `μ*`-closedness. -/
theorem isTransfiniteStarNormal_iff_starRegular_and_starClosed [TopologicalSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} :
    IsTransfiniteStarNormal seq f μ ↔
      IsTransfiniteStarRegular seq f μ ∧ IsTransfiniteStarClosed seq f μ := by
  simp only [isTransfiniteStarNormal_iff, isTransfiniteNormal_iff,
    isTransfiniteStarRegular_iff, isTransfiniteStarClosed_iff]
  tauto

private lemma transfiniteDomain_natCast_succ_eq_univ {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (n : ℕ) :
    transfiniteDomain seq f ((n : Ordinal.{0}) + 1) = Set.univ := by
  have hle : (n : Ordinal.{0}) + 1 ≤ ω := by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact (Ordinal.natCast_lt_omega0 (n + 1)).le
  exact eq_univ_of_univ_subset ((transfiniteDomain_omega0 hf) ▸ transfiniteDomain_antitone hle)

private lemma continuous_transfiniteRestriction_natCast [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) (hcont : Continuous f) (n : ℕ) :
    Continuous (transfiniteRestriction seq f n) := by
  rw [show transfiniteRestriction seq f n = fun x ↦ f^[n] x.1 from
    funext (transfiniteRestriction_natCast hf n)]
  exact (hcont.iterate n).comp continuous_subtype_val

/-- Every finitely convergent sequence with continuous limit map on a nonempty space is
`ω`-regular. -/
theorem isTransfiniteRegular_omega0 [TopologicalSpace X] [Nonempty X] {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) (hcont : Continuous f) :
    IsTransfiniteRegular seq f ω := by
  refine isTransfiniteRegular_iff.mpr ⟨omega0_le_systemDegree hf, fun β hβ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact continuous_transfiniteRestriction_natCast hf hcont n

/-- Every finitely convergent sequence with continuous limit map on a compact Hausdorff space is
`ω`-closed. -/
theorem isTransfiniteClosedMap_omega0 [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f) (hcont : Continuous f) :
    IsTransfiniteClosedMap seq f ω := by
  refine isTransfiniteClosedMap_iff.mpr fun β hβ ↦ ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  have hcomp : CompactSpace (transfiniteDomain seq f ((n : Ordinal.{0}) + 1)) :=
    isCompact_iff_compactSpace.mp
      ((transfiniteDomain_natCast_succ_eq_univ hf n).symm ▸ isCompact_univ)
  exact (continuous_transfiniteRestriction_natCast hf hcont n).isClosedMap

/-- Every finitely convergent sequence with continuous limit map on a nonempty compact Hausdorff
space is `ω`-normal. -/
theorem isTransfiniteNormal_omega0 [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f)
    (hcont : Continuous f) : IsTransfiniteNormal seq f ω :=
  isTransfiniteNormal_iff.mpr
    ⟨isTransfiniteRegular_omega0 hf hcont, isTransfiniteClosedMap_omega0 hf hcont⟩

private lemma baireSpace_transfiniteDomain_omega0 [TopologicalSpace X] [BaireSpace X]
    {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f) :
    BaireSpace (transfiniteDomain seq f ω) :=
  (transfiniteDomain_omega0 hf).symm ▸ isOpen_univ.baireSpace

/-- Every finitely convergent sequence with continuous limit map on a nonempty Baire space is
`ω*`-regular. -/
theorem isTransfiniteStarRegular_omega0 [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f) (hcont : Continuous f) :
    IsTransfiniteStarRegular seq f ω :=
  isTransfiniteStarRegular_iff.mpr
    ⟨isTransfiniteRegular_omega0 hf hcont, baireSpace_transfiniteDomain_omega0 hf⟩

/-- Every finitely convergent sequence with continuous limit map on a compact Hausdorff Baire
space is `ω*`-closed. -/
theorem isTransfiniteStarClosed_omega0 [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BaireSpace X] {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f)
    (hcont : Continuous f) : IsTransfiniteStarClosed seq f ω :=
  isTransfiniteStarClosed_iff.mpr
    ⟨isTransfiniteClosedMap_omega0 hf hcont, baireSpace_transfiniteDomain_omega0 hf⟩

/-- Every finitely convergent sequence with continuous limit map on a nonempty compact Hausdorff
Baire space is `ω*`-normal. -/
theorem isTransfiniteStarNormal_omega0 [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BaireSpace X] [Nonempty X] {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (hcont : Continuous f) :
    IsTransfiniteStarNormal seq f ω :=
  isTransfiniteStarNormal_iff.mpr
    ⟨isTransfiniteNormal_omega0 hf hcont, baireSpace_transfiniteDomain_omega0 hf⟩

end RegularityAndNormality

section Witnesses

/-- On `[0, 1]`, there exists a finite sequentially continuous `ω*`-normal transfinite system
whose system ordinal degree is `ω` and whose transfinite orbits fail to be `ω`-open at every
point. -/
theorem exists_finite_isTransfiniteSystem_starNormal_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsTransfiniteSystem seq f ∧ IsSeqContinuousSeq seq ∧ IsFiniteTransfiniteSeq seq f ∧
      IsTransfiniteStarNormal seq f ω ∧ systemDegree seq f = ω ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        ¬ IsOpenTransfiniteOrbitUpTo seq f ω x ∧ ¬ IsOpenTransfiniteOrbit seq f x := by
  let c : Set.Icc (0 : ℝ) 1 := 0
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ _ ↦ c
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ c
  have hsys : IsTransfiniteSystem seq f := isTransfiniteSystem_const c
  refine ⟨seq, f, hsys, isSeqContinuousSeq_iff.mpr fun _ ↦ continuous_const,
    isFiniteTransfiniteSeq_iff.mpr ⟨0, fun _ _ ↦ rfl⟩,
    isTransfiniteStarNormal_omega0 hsys.isFinitelyConvergent hsys.continuous,
    systemDegree_const_eq_omega0 c, fun x ↦ ?_⟩
  have hfail : ¬ IsOpenTransfiniteOrbitUpTo seq f ω x := by
    intro hopen
    have h1 : transfiniteIterate seq f 1 x = some c := by
      simpa [f] using transfiniteIterate_natCast hsys.isFinitelyConvergent 1 x
    have h2 : transfiniteIterate seq f 2 x = some c := by
      simpa [f] using transfiniteIterate_natCast hsys.isFinitelyConvergent 2 x
    exact hopen 1 2 (by norm_num) (by exact_mod_cast Ordinal.natCast_lt_omega0 2) c c h1 h2 rfl
  exact ⟨hfail, fun hfull ↦ hfail (hfull ω Ordinal.omega0_lt_omega_one)⟩

private lemma infinite_mapOrbit_of_transfiniteIterate_omega0 {X : Type*} {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) {x y : X}
    (hy : transfiniteIterate seq f ω x = some y) : ¬ (mapOrbit f x).Finite := by
  intro hfin; rw [transfiniteIterate_eq_none_of_finite_mapOrbit hf hfin le_rfl] at hy; cases hy

/-- On `[0, 1]`, there exists an `ω*`-normal transfinite dynamical system admitting an infinite
transfinite cycle of least order `ω` at `1` whose trajectory is `ω`-open. -/
theorem exists_transfiniteCycle_omega0_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (C : Set (Set.Icc (0 : ℝ) 1)),
      IsTransfiniteSystem seq f ∧ IsTransfiniteCycleAt seq f 1 ω ∧
      IsTransfiniteCycle seq f C ω ∧ IsLeastOrderTransfiniteCycle seq f C ω ∧
      IsTransfiniteStarNormal seq f ω ∧ IsOpenTransfiniteOrbitUpTo seq f ω 1 ∧
      ω < systemDegree seq f ∧ (1 : Set.Icc (0 : ℝ) 1) ∈ C ∧ C.Infinite := by
  obtain ⟨seq, f, hf_cont, hf_conv, homega, hdeg⟩ := exists_transfiniteIterate_omega0_Icc
  let C : Set (Set.Icc (0 : ℝ) 1) := transfiniteCycleSet seq f ω 1
  have hcat : IsTransfiniteCycleAt seq f 1 ω :=
    ⟨le_rfl, Ordinal.omega0_lt_omega_one, homega, fun _ h1 h2 ↦ absurd h1 h2.not_ge⟩
  have hcyc : IsTransfiniteCycle seq f C ω := ⟨1, hcat, rfl⟩
  have hinf : ¬ (mapOrbit f (1 : Set.Icc (0 : ℝ) 1)).Finite :=
    infinite_mapOrbit_of_transfiniteIterate_omega0 hf_conv homega
  have hopen : IsOpenTransfiniteOrbitUpTo seq f ω 1 := by
    intro α β hαβ hβ y z hy hz
    obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.mp (hαβ.trans hβ)
    obtain ⟨b, rfl⟩ := Ordinal.lt_omega0.mp hβ
    have hya : f^[a] (1 : Set.Icc (0 : ℝ) 1) = y :=
      Option.some.inj ((transfiniteIterate_natCast hf_conv a 1).symm.trans hy)
    have hzb : f^[b] (1 : Set.Icc (0 : ℝ) 1) = z :=
      Option.some.inj ((transfiniteIterate_natCast hf_conv b 1).symm.trans hz)
    rintro rfl
    exact injOn_iterate_of_infinite_mapOrbit hinf (Nat.cast_lt.mp hαβ) (hya.trans hzb.symm)
  have hsubC : mapOrbit f (1 : Set.Icc (0 : ℝ) 1) ⊆ C := by
    intro w hw; obtain ⟨k, hk, rfl⟩ := mem_mapOrbit_iff.mp hw
    exact Or.inr (mem_transfiniteOrbitPrefix_iff.mpr
      ⟨k, by exact_mod_cast hk, Ordinal.natCast_lt_omega0 k,
        transfiniteIterate_natCast hf_conv k 1⟩)
  exact ⟨seq, f, C, ⟨hf_cont, hf_conv⟩, hcat, hcyc, ⟨hcyc, fun η ⟨_, hη_at, _⟩ ↦ hη_at.1⟩,
    isTransfiniteStarNormal_omega0 hf_conv hf_cont, hopen,
    hdeg.trans_le (le_systemDegree seq f 1), mem_transfiniteCycleSet_self seq f ω 1,
    fun hCfin ↦ hinf (hCfin.subset hsubC)⟩

end Witnesses

end Dynamics
