module

public import PaperLib.Dynamics.PeriodicPts.SemigroupPreperiodic

import Mathlib.Data.Set.Finite.Basic

/-!
# Ping-Pong Families and Klein's Ping-Pong Theorem for Semigroups

This module defines Ping-Pong families of self-maps (`Dynamics.IsPingPongFamily`) with pairwise
disjoint trapping domains $U : \alpha \to \mathrm{Set}\,V$ and basepoint $x_0 \in V$, and proves
Klein's Ping-Pong theorem for endomorphism semigroups: orbit trapping inside $\{x_0\} \cup
\bigcup_j U(j)$, injectivity of the basepoint word-evaluation map $w \mapsto \Phi_\phi(w)(x_0)$,
free-semigroup generation (`Dynamics.IsFreeSemigroup`), infinitude of the basepoint semigroup orbit
over nonempty alphabets, absence of semigroup preperiodic and map-preperiodic points throughout the
basepoint orbit, and concrete positive and negative Ping-Pong witnesses on $\mathbb{N}$.

## Main declarations
- `Dynamics.IsPingPongFamily`: Ping-Pong family predicate on $(\phi, U, x_0)$.
- `Dynamics.IsPingPongFamily.injective_evalWord_apply`,
  `Dynamics.IsPingPongFamily.isFreeSemigroup`,
  `Dynamics.IsPingPongFamily.infinite_semigroupOrbit`: Klein's Ping-Pong theorem for basepoint
  orbit injectivity, free endomorphism semigroup generation, and orbit infinitude.
- `Dynamics.IsPingPongFamily.not_isPreperiodic_of_mem_semigroupOrbit`,
  `Dynamics.IsPingPongFamily.not_isPreperiodic_basepoint`,
  `Dynamics.IsPingPongFamily.not_isPreperiodicMap_of_mem_semigroupOrbit`: preperiodicity avoidance
  along the basepoint semigroup orbit.

## Source correspondence
- Section `\label{sec:semigroup-preperiodic-ping-pong}`: `Dynamics.IsPingPongFamily`
- Definition `\label{def:ping-pong-family}`: `Dynamics.IsPingPongFamily`,
  `Dynamics.isPingPongFamily_def`, `Dynamics.isPingPongFamily_iff`,
  `Dynamics.IsPingPongFamily.pairwise_disjoint`, `Dynamics.IsPingPongFamily.notMem_basepoint`,
  `Dynamics.IsPingPongFamily.mapsTo`, `Dynamics.IsPingPongFamily.injOn`
- Theorem `\label{thm:klein-ping-pong-semigroup}`: `Dynamics.IsPingPongFamily.evalWord_mem`,
  `Dynamics.IsPingPongFamily.evalWord_cons_mem`,
  `Dynamics.IsPingPongFamily.evalWord_cons_ne_basepoint`,
  `Dynamics.IsPingPongFamily.semigroupOrbit_subset`,
  `Dynamics.IsPingPongFamily.injective_evalWord_apply`,
  `Dynamics.IsPingPongFamily.evalWord_apply_ne_of_ne`,
  `Dynamics.IsPingPongFamily.isFreeSemigroup`,
  `Dynamics.IsPingPongFamily.infinite_semigroupOrbit`,
  `Dynamics.IsPingPongFamily.not_isPreperiodic_of_mem_semigroupOrbit`,
  `Dynamics.IsPingPongFamily.not_isPreperiodic_basepoint`,
  `Dynamics.IsPingPongFamily.not_isPreperiodicMap_of_mem_semigroupOrbit`,
  `Dynamics.IsPingPongFamily.not_isPreperiodicMap_basepoint`,
  `Dynamics.isPingPongFamily_bool_nat`, `Dynamics.isFreeSemigroup_bool_nat`,
  `Dynamics.infinite_semigroupOrbit_bool_nat`, `Dynamics.not_isPreperiodic_bool_nat_zero`,
  `Dynamics.not_isPingPongFamily_const_succ`
-/

public section

section PingPong

namespace Dynamics

open Function

variable {V α : Type*}

/-- Given a family of self-maps $\phi : \alpha \to V \to V$, a family of subsets
$U : \alpha \to \mathrm{Set}\,V$, and a basepoint $x_0 \in V$, $(\phi, U, x_0)$ is a Ping-Pong
family if the sets $U(i)$ are pairwise disjoint, $x_0 \notin U(i)$ for all $i$, and each
$\phi(i)$ maps $\{x_0\} \cup \bigcup_j U(j)$ injectively into $U(i)$. -/
@[expose]
def IsPingPongFamily (φ : α → V → V) (U : α → Set V) (x₀ : V) : Prop :=
  Pairwise (Disjoint on U) ∧
    (∀ i, x₀ ∉ U i) ∧
    (∀ i, Set.MapsTo (φ i) ({x₀} ∪ ⋃ j, U j) (U i)) ∧
    (∀ i, Set.InjOn (φ i) ({x₀} ∪ ⋃ j, U j))

/-- Definitional equality for `Dynamics.IsPingPongFamily`. -/
lemma isPingPongFamily_def (φ : α → V → V) (U : α → Set V) (x₀ : V) :
    IsPingPongFamily φ U x₀ =
      (Pairwise (Disjoint on U) ∧
        (∀ i, x₀ ∉ U i) ∧
        (∀ i, Set.MapsTo (φ i) ({x₀} ∪ ⋃ j, U j) (U i)) ∧
        (∀ i, Set.InjOn (φ i) ({x₀} ∪ ⋃ j, U j))) :=
  rfl

/-- Characterization of `Dynamics.IsPingPongFamily`. -/
lemma isPingPongFamily_iff (φ : α → V → V) (U : α → Set V) (x₀ : V) :
    IsPingPongFamily φ U x₀ ↔
      Pairwise (Disjoint on U) ∧
        (∀ i, x₀ ∉ U i) ∧
        (∀ i, Set.MapsTo (φ i) ({x₀} ∪ ⋃ j, U j) (U i)) ∧
        (∀ i, Set.InjOn (φ i) ({x₀} ∪ ⋃ j, U j)) :=
  Iff.rfl

namespace IsPingPongFamily

variable {φ : α → V → V} {U : α → Set V} {x₀ : V}

/-- The sets $U(i)$ of a Ping-Pong family are pairwise disjoint. -/
lemma pairwise_disjoint (h : IsPingPongFamily φ U x₀) : Pairwise (Disjoint on U) :=
  h.1

/-- The basepoint $x_0$ of a Ping-Pong family lies outside every $U(i)$. -/
lemma notMem_basepoint (h : IsPingPongFamily φ U x₀) (i : α) : x₀ ∉ U i :=
  h.2.1 i

/-- Each generator $\phi(i)$ of a Ping-Pong family maps $\{x_0\} \cup \bigcup_j U(j)$ into
$U(i)$. -/
lemma mapsTo (h : IsPingPongFamily φ U x₀) (i : α) :
    Set.MapsTo (φ i) ({x₀} ∪ ⋃ j, U j) (U i) :=
  h.2.2.1 i

/-- Each generator $\phi(i)$ of a Ping-Pong family is injective on
$\{x_0\} \cup \bigcup_j U(j)$. -/
lemma injOn (h : IsPingPongFamily φ U x₀) (i : α) :
    Set.InjOn (φ i) ({x₀} ∪ ⋃ j, U j) :=
  h.2.2.2 i

/-- For a Ping-Pong family, evaluating any word $w \in \mathrm{List}\,\alpha$ at $x_0$ stays in
$\{x_0\} \cup \bigcup_j U(j)$. -/
lemma evalWord_mem (h : IsPingPongFamily φ U x₀) (w : List α) :
    evalWord φ w x₀ ∈ ({x₀} : Set V) ∪ ⋃ j, U j := by
  induction w with
  | nil =>
    rw [evalWord_nil_apply]
    exact Set.mem_union_left _ (Set.mem_singleton x₀)
  | cons i w ih =>
    rw [evalWord_cons_apply]
    exact Set.mem_union_right _ (Set.mem_iUnion_of_mem i (h.mapsTo i ih))

/-- For a Ping-Pong family, evaluating a non-empty word $i :: w$ at $x_0$ lands in $U(i)$. -/
lemma evalWord_cons_mem (h : IsPingPongFamily φ U x₀) (i : α) (w : List α) :
    evalWord φ (i :: w) x₀ ∈ U i := by
  rw [evalWord_cons_apply]
  exact h.mapsTo i (h.evalWord_mem w)

/-- For a Ping-Pong family, evaluating any non-empty word $i :: w$ at $x_0$ never returns to
$x_0$. -/
lemma evalWord_cons_ne_basepoint (h : IsPingPongFamily φ U x₀) (i : α) (w : List α) :
    evalWord φ (i :: w) x₀ ≠ x₀ :=
  fun heq ↦ h.notMem_basepoint i (heq ▸ h.evalWord_cons_mem i w)

/-- For a Ping-Pong family, the basepoint semigroup orbit `Dynamics.semigroupOrbit` is contained
in $\{x_0\} \cup \bigcup_j U(j)$. -/
theorem semigroupOrbit_subset (h : IsPingPongFamily φ U x₀) :
    semigroupOrbit φ x₀ ⊆ ({x₀} : Set V) ∪ ⋃ j, U j := by
  intro Q hQ
  rcases mem_semigroupOrbit_iff.mp hQ with ⟨w, rfl⟩
  exact h.evalWord_mem w

/-- Klein's Ping-Pong theorem for basepoint orbit injectivity: for any Ping-Pong family satisfying
`Dynamics.IsPingPongFamily`, the orbit evaluation map $w \mapsto \Phi_\phi(w)(x_0)$ is injective
on $\mathrm{List}\,\alpha$. -/
theorem injective_evalWord_apply (h : IsPingPongFamily φ U x₀) :
    Function.Injective (fun w : List α ↦ evalWord φ w x₀) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ heq
    dsimp only at heq
    cases w₂ with
    | nil => rfl
    | cons i₂ w₂ =>
      rw [evalWord_nil_apply] at heq
      exact False.elim (h.evalWord_cons_ne_basepoint i₂ w₂ heq.symm)
  | cons i₁ w₁ ih =>
    intro w₂ heq
    dsimp only at heq
    cases w₂ with
    | nil =>
      rw [evalWord_nil_apply] at heq
      exact False.elim (h.evalWord_cons_ne_basepoint i₁ w₁ heq)
    | cons i₂ w₂ =>
      have hmem₁ := h.evalWord_cons_mem i₁ w₁
      have hmem₂ := h.evalWord_cons_mem i₂ w₂
      rw [← heq] at hmem₂
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (h.pairwise_disjoint hne) hmem₁ hmem₂
      subst hi
      rw [evalWord_cons_apply, evalWord_cons_apply] at heq
      have hw := h.injOn i₁ (h.evalWord_mem w₁) (h.evalWord_mem w₂) heq
      exact congr_arg (List.cons i₁) (ih hw)

/-- For any Ping-Pong family satisfying `Dynamics.IsPingPongFamily`, distinct words $w_1 \ne w_2$
evaluate to distinct points at the basepoint $x_0$. -/
theorem evalWord_apply_ne_of_ne (h : IsPingPongFamily φ U x₀) {w₁ w₂ : List α} (hne : w₁ ≠ w₂) :
    evalWord φ w₁ x₀ ≠ evalWord φ w₂ x₀ :=
  fun heq ↦ hne (h.injective_evalWord_apply heq)

/-- Klein's Ping-Pong Theorem for Semigroups: any Ping-Pong family generates a free semigroup
(`Dynamics.IsFreeSemigroup`). -/
theorem isFreeSemigroup (h : IsPingPongFamily φ U x₀) : IsFreeSemigroup φ :=
  (isFreeSemigroup_iff φ).mpr fun _ _ heq ↦ h.injective_evalWord_apply (congr_fun heq x₀)

/-- For a Ping-Pong family over a nonempty alphabet $\alpha$, the semigroup orbit
`Dynamics.semigroupOrbit` of the basepoint $x_0$ is infinite. -/
theorem infinite_semigroupOrbit [Nonempty α] (h : IsPingPongFamily φ U x₀) :
    (semigroupOrbit φ x₀).Infinite := by
  obtain ⟨i⟩ := ‹Nonempty α›
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ evalWord φ (List.replicate n i) x₀)
    (fun m n hmn ↦ ?_) (fun n ↦ evalWord_apply_mem_semigroupOrbit φ (List.replicate n i) x₀)
  simpa only [List.length_replicate] using congr_arg List.length (h.injective_evalWord_apply hmn)

/-- For a Ping-Pong family, no point in the semigroup orbit `Dynamics.semigroupOrbit` of the
basepoint $x_0$ is semigroup preperiodic (`Dynamics.IsPreperiodic`). -/
theorem not_isPreperiodic_of_mem_semigroupOrbit (h : IsPingPongFamily φ U x₀) {P : V}
    (hP : P ∈ semigroupOrbit φ x₀) : ¬ IsPreperiodic φ P := by
  rcases mem_semigroupOrbit_iff.mp hP with ⟨w, rfl⟩
  rw [isPreperiodic_iff]
  rintro ⟨f, g, hg, hfix⟩
  rw [← evalWord_append_apply, ← evalWord_append_apply, ← evalWord_append_apply] at hfix
  have heq := congr_arg List.length (h.injective_evalWord_apply hfix)
  simp only [List.length_append] at heq
  exact hg (List.eq_nil_iff_length_eq_zero.mpr (by omega))

/-- For a Ping-Pong family, the basepoint $x_0$ is not semigroup preperiodic. -/
theorem not_isPreperiodic_basepoint (h : IsPingPongFamily φ U x₀) : ¬ IsPreperiodic φ x₀ :=
  h.not_isPreperiodic_of_mem_semigroupOrbit (self_mem_semigroupOrbit φ x₀)

/-- For a Ping-Pong family, no point in the semigroup orbit `Dynamics.semigroupOrbit` of the
basepoint $x_0$ is map-preperiodic (`Dynamics.IsPreperiodicMap`). -/
theorem not_isPreperiodicMap_of_mem_semigroupOrbit (h : IsPingPongFamily φ U x₀) {P : V}
    (hP : P ∈ semigroupOrbit φ x₀) : ¬ IsPreperiodicMap φ P :=
  fun hmap ↦ h.not_isPreperiodic_of_mem_semigroupOrbit hP (IsPreperiodic.of_isPreperiodicMap hmap)

/-- For a Ping-Pong family, the basepoint $x_0$ is not map-preperiodic. -/
theorem not_isPreperiodicMap_basepoint (h : IsPingPongFamily φ U x₀) : ¬ IsPreperiodicMap φ x₀ :=
  h.not_isPreperiodicMap_of_mem_semigroupOrbit (self_mem_semigroupOrbit φ x₀)

end IsPingPongFamily

end Dynamics

end PingPong

section PingPongExamples

namespace Dynamics

/-- The binary affine maps $n \mapsto 2n + 2$ and $n \mapsto 2n + 1$ on $\mathbb{N}$ with positive
even and odd subsets form a Ping-Pong family with basepoint $0$. -/
theorem isPingPongFamily_bool_nat :
    IsPingPongFamily (fun b : Bool ↦ fun n : ℕ ↦ 2 * n + if b then 1 else 2)
      (fun b : Bool ↦ {n : ℕ | 0 < n ∧ n % 2 = if b then 1 else 0}) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b₁ b₂ hb
    rw [Function.onFun, Set.disjoint_left]
    intro n ⟨_, hn₁⟩ ⟨_, hn₂⟩
    cases b₁ <;> cases b₂
    · exact hb rfl
    · dsimp at hn₁ hn₂
      omega
    · dsimp at hn₁ hn₂
      omega
    · exact hb rfl
  · intro b ⟨h0, _⟩
    exact lt_irrefl 0 h0
  · intro b n _
    cases b
    · refine ⟨?_, ?_⟩ <;> · dsimp; omega
    · refine ⟨?_, ?_⟩ <;> · dsimp; omega
  · intro b n₁ _ n₂ _ heq
    cases b <;> · dsimp at heq; omega

/-- The binary affine maps $n \mapsto 2n + 2$ and $n \mapsto 2n + 1$ on $\mathbb{N}$ generate a
free semigroup on `Bool`. -/
theorem isFreeSemigroup_bool_nat :
    IsFreeSemigroup (fun b : Bool ↦ fun n : ℕ ↦ 2 * n + if b then 1 else 2) :=
  isPingPongFamily_bool_nat.isFreeSemigroup

/-- Under the binary affine maps $n \mapsto 2n + 2$ and $n \mapsto 2n + 1$ on $\mathbb{N}$
indexed by `Bool`, the semigroup orbit of $0$ is infinite. -/
theorem infinite_semigroupOrbit_bool_nat :
    (semigroupOrbit (fun b : Bool ↦ fun n : ℕ ↦ 2 * n + if b then 1 else 2) 0).Infinite :=
  isPingPongFamily_bool_nat.infinite_semigroupOrbit

/-- Under the binary affine maps $n \mapsto 2n + 2$ and $n \mapsto 2n + 1$ on $\mathbb{N}$, the
basepoint $0$ is not semigroup preperiodic. -/
theorem not_isPreperiodic_bool_nat_zero :
    ¬ IsPreperiodic (fun b : Bool ↦ fun n : ℕ ↦ 2 * n + if b then 1 else 2) 0 :=
  isPingPongFamily_bool_nat.not_isPreperiodic_basepoint

/-- A constant family of identical successor self-maps indexed by `Bool` cannot form a Ping-Pong
family for any subsets $U$ and basepoint $x_0$. -/
theorem not_isPingPongFamily_const_succ (U : Bool → Set ℕ) (x₀ : ℕ) :
    ¬ IsPingPongFamily (fun _ ↦ fun n : ℕ ↦ n + 1) U x₀ :=
  fun h ↦ not_isFreeSemigroup_const_succ h.isFreeSemigroup

end Dynamics

end PingPongExamples
