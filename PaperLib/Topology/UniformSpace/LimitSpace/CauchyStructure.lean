module

public import PaperLib.Topology.UniformSpace.LimitSpace.Basic

import Mathlib.Algebra.Ring.Parity

/-!
# Sequential Cauchy Structures, Induced Limit Spaces, and Uniform Bases

This module develops sequential Cauchy structures (`PaperLib.LimitSpace.IsCauchyStructure`),
strong Cauchy structures (`PaperLib.LimitSpace.IsStrongCauchyStructure`), injective-sequence and
all-sequence $\mathfrak{C}$-completeness (`PaperLib.LimitSpace.LimSpace.IsComplete` and
`PaperLib.LimitSpace.LimSpace.IsSeqComplete`), standard Cauchy structures from convergent
sequences, Picard orbits, and families of entourages on $X \times X$, and the induced limit
operator `PaperLib.LimitSpace.cauchyLim` together with the Fréchet–Wilson uniqueness theorem.

## Main definitions

- `PaperLib.LimitSpace.IsCauchyStructure`, `PaperLib.LimitSpace.IsStrongCauchyStructure`,
  `PaperLib.LimitSpace.LimSpace.IsComplete`, `PaperLib.LimitSpace.LimSpace.IsSeqComplete`:
  shift-closed and periodic-diagonal-rigid sequential Cauchy families, injective-sequence
  completeness ($\mathfrak{C} \cap s^\infty(X) \subseteq c(X)$), and full sequential completeness
  ($\mathfrak{C} \subseteq c(X)$) of $\Lim$-spaces.
- `PaperLib.LimitSpace.cauchyLim`, `PaperLib.LimitSpace.cauchyLimSpace`: induced limit operator
  $\mathfrak{C}\Lim$ and $\Lim$-space construction under prepending closure.
- `PaperLib.LimitSpace.uniformCauchyStructure`: uniform Cauchy structures induced by families of
  subsets (in particular, `FilterBasis` entourages) on $X \times X$.

## Main results

- `PaperLib.LimitSpace.LimSpace.IsSeqComplete.isComplete`: full sequential completeness implies
  injective-sequence completeness.
- `PaperLib.LimitSpace.LimSpace.isCauchyStructure_convergent`,
  `PaperLib.LimitSpace.isCauchyStructure_orbitsSeq`: Cauchy structures of convergent sequences and
  Picard orbits.
- `PaperLib.LimitSpace.cauchyLim_subset_shift`, `PaperLib.LimitSpace.isFrechet_cauchyLimSpace`:
  shift inclusion and Fréchet–Wilson limit uniqueness.
- `PaperLib.LimitSpace.isCauchyStructure_uniformCauchyStructure`,
  `PaperLib.LimitSpace.prepend_closed_uniformCauchyStructure`,
  `PaperLib.LimitSpace.cauchyLim_uniformCauchyStructure_subset`,
  `PaperLib.LimitSpace.cauchyLim_uniformCauchyStructure_eq`: Cauchy structure, prepending closure,
  and limit-set characterization for families of subsets on $X \times X$.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, Dordrecht, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, Berlin, 1989, doi:10.1007/978-3-642-61703-4.
-/

public section

open Set

namespace PaperLib.LimitSpace

/-! ### Sequential Cauchy Structures and Completeness -/

section CauchyStructureDefs

variable {X : Type*}

/-- A family $\mathfrak{C}$ of sequences in $X$ is a *Cauchy structure* if it is closed under
forward shifting: $\{x_n\} \in \mathfrak{C} \implies \{x_{n+1}\} \in \mathfrak{C}$. -/
def IsCauchyStructure (C : Set (ℕ → X)) : Prop :=
  ∀ ⦃x : ℕ → X⦄, x ∈ C → (fun n ↦ x (n + 1)) ∈ C

/-- Characterization of `PaperLib.LimitSpace.IsCauchyStructure`. -/
lemma isCauchyStructure_iff (C : Set (ℕ → X)) :
    IsCauchyStructure C ↔ ∀ x ∈ C, (fun n ↦ x (n + 1)) ∈ C :=
  Iff.rfl

/-- Shifting a sequence in a Cauchy structure once preserves membership. -/
lemma IsCauchyStructure.shift {C : Set (ℕ → X)} (hC : IsCauchyStructure C)
    {x : ℕ → X} (hx : x ∈ C) :
    (fun n ↦ x (n + 1)) ∈ C :=
  hC hx

/-- Shifting a sequence in a Cauchy structure by $k$ steps preserves membership. -/
lemma IsCauchyStructure.shift_add {C : Set (ℕ → X)} (hC : IsCauchyStructure C)
    {x : ℕ → X} (hx : x ∈ C) (k : ℕ) :
    (fun n ↦ x (n + k)) ∈ C := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := hC ih
    simpa [Nat.add_comm 1 k, Nat.add_assoc] using h

/-- A Cauchy structure $\mathfrak{C}$ is a *strong Cauchy structure* if it contains every constant
sequence $\langle x \rangle$ and satisfies $\langle z_0, \ldots, z_n \rangle \in \mathfrak{C}
\implies z_0 = z_n$ for every nonempty finite tuple $(z_0, \ldots, z_n)$. -/
def IsStrongCauchyStructure (C : Set (ℕ → X)) : Prop :=
  IsCauchyStructure C ∧
    (∀ x : X, constSeq x ∈ C) ∧
    (∀ {n : ℕ} (z : Fin (n + 1) → X), periodicSeq z ∈ C → z 0 = z ⟨n, Nat.lt_succ_self n⟩)

/-- Characterization of `PaperLib.LimitSpace.IsStrongCauchyStructure`. -/
lemma isStrongCauchyStructure_iff (C : Set (ℕ → X)) :
    IsStrongCauchyStructure C ↔
      IsCauchyStructure C ∧
        (∀ x : X, constSeq x ∈ C) ∧
        (∀ {n : ℕ} (z : Fin (n + 1) → X),
          periodicSeq z ∈ C → z 0 = z ⟨n, Nat.lt_succ_self n⟩) :=
  Iff.rfl

/-- Underlying Cauchy structure of a strong Cauchy structure. -/
lemma IsStrongCauchyStructure.isCauchyStructure {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) :
    IsCauchyStructure C :=
  hS.1

/-- Constant sequences belong to any strong Cauchy structure. -/
lemma IsStrongCauchyStructure.constSeq_mem {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) (x : X) :
    constSeq x ∈ C :=
  hS.2.1 x

/-- Endpoint equality for periodic sequences in a strong Cauchy structure. -/
lemma IsStrongCauchyStructure.periodicSeq_eq {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) {n : ℕ} (z : Fin (n + 1) → X)
    (hz : periodicSeq z ∈ C) :
    z 0 = z ⟨n, Nat.lt_succ_self n⟩ :=
  hS.2.2 z hz

/-- If $\langle x \rangle \alt \langle y \rangle$ belongs to a strong Cauchy structure, then
$x = y$. -/
lemma IsStrongCauchyStructure.eq_of_altSeq_constSeq {C : Set (ℕ → X)}
    (hS : IsStrongCauchyStructure C) {x y : X}
    (hxy : altSeq (constSeq x) (constSeq y) ∈ C) :
    x = y := by
  rw [altSeq_constSeq] at hxy
  simpa using hS.periodicSeq_eq ![x, y] hxy

/-- A $\Lim$-space $(X, \Lim)$ is *injective-sequence $\mathfrak{C}$-complete* if every
sequence in $\mathfrak{C} \cap s^\infty(X)$ (i.e. every injective sequence in $\mathfrak{C}$) is
convergent. For all-sequence completeness $\mathfrak{C} \subseteq c(X)$, see
`PaperLib.LimitSpace.LimSpace.IsSeqComplete`. -/
def LimSpace.IsComplete {X : Type*} (L : LimSpace X) (C : Set (ℕ → X)) : Prop :=
  ∀ ⦃x : ℕ → X⦄, x ∈ C → Function.Injective x → x ∈ L.convergent

/-- Characterization of `PaperLib.LimitSpace.LimSpace.IsComplete`. -/
lemma LimSpace.isComplete_iff (L : LimSpace X) (C : Set (ℕ → X)) :
    L.IsComplete C ↔ ∀ x ∈ C, Function.Injective x → x ∈ L.convergent :=
  Iff.rfl

/-- A $\Lim$-space $(X, \Lim)$ is *sequentially $\mathfrak{C}$-complete* (all-sequence
$\mathfrak{C}$-complete) if every sequence in $\mathfrak{C}$ is convergent:
$\mathfrak{C} \subseteq c(X)$. -/
def LimSpace.IsSeqComplete {X : Type*} (L : LimSpace X) (C : Set (ℕ → X)) : Prop :=
  C ⊆ L.convergent

/-- Characterization of `PaperLib.LimitSpace.LimSpace.IsSeqComplete`. -/
lemma LimSpace.isSeqComplete_iff (L : LimSpace X) (C : Set (ℕ → X)) :
    L.IsSeqComplete C ↔ ∀ x ∈ C, x ∈ L.convergent :=
  Iff.rfl

/-- Every sequentially $\mathfrak{C}$-complete $\Lim$-space is injective-sequence
$\mathfrak{C}$-complete. -/
lemma LimSpace.IsSeqComplete.isComplete {L : LimSpace X} {C : Set (ℕ → X)}
    (h : L.IsSeqComplete C) : L.IsComplete C :=
  fun _ hx _ ↦ h hx

/-- In any $\Lim$-space $(X, \Lim)$, the set $c(X)$ of convergent sequences is a Cauchy
structure. -/
lemma LimSpace.isCauchyStructure_convergent (L : LimSpace X) :
    IsCauchyStructure L.convergent := by
  intro x hx
  rwa [L.shift_mem_convergent_iff]

/-- For any self-map $f : X \to X$, the family $O(f)$ of Picard orbit sequences is a Cauchy
structure. -/
lemma isCauchyStructure_orbitsSeq (f : X → X) :
    IsCauchyStructure (orbitsSeq f) := by
  intro x hx
  rw [mem_orbitsSeq_iff] at hx ⊢
  rcases hx with ⟨x₀, rfl⟩
  refine ⟨f x₀, ?_⟩
  ext n
  simp only [orbitSeq_apply]
  exact (Function.iterate_succ_apply f n x₀).symm

end CauchyStructureDefs

/-! ### Induced Limit Operator $\mathfrak{C}\Lim$ and Fréchet–Wilson Uniqueness -/

section InducedLimit

variable {X : Type*}

/-- The limit operator $\mathfrak{C}\Lim$ induced by a family $\mathfrak{C}$ of sequences:
$x \in \mathfrak{C}\Lim\{x_n\} \iff \langle x \rangle \alt \{x_n\} \in \mathfrak{C}$. -/
def cauchyLim (C : Set (ℕ → X)) (x : ℕ → X) : Set X :=
  {a : X | altSeq (constSeq a) x ∈ C}

/-- Definitional unfolding of `PaperLib.LimitSpace.cauchyLim`. -/
lemma cauchyLim_def (C : Set (ℕ → X)) (x : ℕ → X) :
    cauchyLim C x = {a : X | altSeq (constSeq a) x ∈ C} := by
  rfl

@[simp, grind =]
lemma mem_cauchyLim_iff (C : Set (ℕ → X)) (x : ℕ → X) (a : X) :
    a ∈ cauchyLim C x ↔ altSeq (constSeq a) x ∈ C :=
  Iff.rfl

/-- For any Cauchy structure $\mathfrak{C}$, $\mathfrak{C}\Lim\{x_n\} \subseteq
\mathfrak{C}\Lim\{x_{n+1}\}$. -/
lemma cauchyLim_subset_shift {C : Set (ℕ → X)} (hC : IsCauchyStructure C) (x : ℕ → X) :
    cauchyLim C x ⊆ cauchyLim C (fun n ↦ x (n + 1)) := by
  intro a ha
  rw [mem_cauchyLim_iff, ← altSeq_shift_two_const a x]
  exact hC.shift_add ha 2

/-- When a Cauchy structure $\mathfrak{C}$ is closed under prepending
($\{u_{n+1}\} \in \mathfrak{C} \implies \{u_n\} \in \mathfrak{C}$), $\mathfrak{C}\Lim$ defines a
$\Lim$-space structure on $X$. -/
def cauchyLimSpace (C : Set (ℕ → X)) (hC : IsCauchyStructure C)
    (hprepend : ∀ ⦃u : ℕ → X⦄, (fun n ↦ u (n + 1)) ∈ C → u ∈ C) :
    LimSpace X where
  lim := cauchyLim C
  lim_shift x := by
    apply Set.Subset.antisymm (cauchyLim_subset_shift hC x)
    intro a ha
    rw [mem_cauchyLim_iff]
    rw [mem_cauchyLim_iff, ← altSeq_shift_two_const a x] at ha
    exact hprepend (hprepend ha)

@[simp]
lemma cauchyLimSpace_lim (C : Set (ℕ → X)) (hC : IsCauchyStructure C)
    (hprepend : ∀ ⦃u : ℕ → X⦄, (fun n ↦ u (n + 1)) ∈ C → u ∈ C) :
    (cauchyLimSpace C hC hprepend).lim = cauchyLim C := by
  rfl

/-- If $\mathfrak{C}$ is a prepending-closed strong Cauchy structure satisfying the
Fréchet–Wilson transitivity condition, then $(X, \mathfrak{C}\Lim)$ is a $\mathfrak{C}$-Fréchet
space. -/
lemma isFrechet_cauchyLimSpace (C : Set (ℕ → X)) (hS : IsStrongCauchyStructure C)
    (hprepend : ∀ ⦃u : ℕ → X⦄, (fun n ↦ u (n + 1)) ∈ C → u ∈ C)
    (hFW : ∀ x y z : ℕ → X,
      y ∈ C → altSeq x y ∈ C → altSeq y z ∈ C → altSeq x z ∈ C) :
    (cauchyLimSpace C hS.isCauchyStructure hprepend).IsFrechet C := by
  rw [LimSpace.isFrechet_iff]
  intro y hyc hyC
  rw [LimSpace.mem_convergent_iff] at hyc
  rcases hyc with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  ext b
  simp only [cauchyLimSpace_lim, mem_cauchyLim_iff, Set.mem_singleton_iff] at ha ⊢
  constructor
  · intro hb
    have hb' : altSeq y (constSeq b) ∈ C := by
      rw [← altSeq_shift_const b y]
      exact hS.isCauchyStructure.shift hb
    exact (hS.eq_of_altSeq_constSeq (hFW (constSeq a) y (constSeq b) hyC ha hb')).symm
  · rintro rfl
    exact ha

end InducedLimit

/-! ### Cauchy Structures Defined by Families of Entourages on $X \times X$ -/

section UniformBaseCauchy

variable {X : Type*}

/-- The Cauchy structure $\mathfrak{C}_{\mathcal{U}}$ induced by a family $\mathcal{U}$ of subsets
of $X \times X$. -/
def uniformCauchyStructure (U : Set (Set (X × X))) : Set (ℕ → X) :=
  {x : ℕ → X | ∀ u ∈ U, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → (x m, x n) ∈ u}

/-- Definitional unfolding of `PaperLib.LimitSpace.uniformCauchyStructure`. -/
lemma uniformCauchyStructure_def (U : Set (Set (X × X))) :
    uniformCauchyStructure U =
      {x : ℕ → X | ∀ u ∈ U, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → (x m, x n) ∈ u} := by
  rfl

@[grind =]
lemma mem_uniformCauchyStructure_iff (U : Set (Set (X × X))) (x : ℕ → X) :
    x ∈ uniformCauchyStructure U ↔
      ∀ u ∈ U, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → (x m, x n) ∈ u :=
  Iff.rfl

/-- For any family $\mathcal{U}$ of subsets of $X \times X$, $\mathfrak{C}_{\mathcal{U}}$ is a
Cauchy structure. -/
lemma isCauchyStructure_uniformCauchyStructure (U : Set (Set (X × X))) :
    IsCauchyStructure (uniformCauchyStructure U) := by
  intro x hx u hu
  rcases hx u hu with ⟨N, hN⟩
  exact ⟨N, fun m n hm hn ↦ hN (m + 1) (n + 1) (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn)⟩

/-- $\mathfrak{C}_{\mathcal{U}}$ is closed under prepending. -/
lemma prepend_closed_uniformCauchyStructure (U : Set (Set (X × X))) :
    ∀ ⦃x : ℕ → X⦄, (fun n ↦ x (n + 1)) ∈ uniformCauchyStructure U →
      x ∈ uniformCauchyStructure U := by
  intro x hx u hu
  rcases hx u hu with ⟨N, hN⟩
  refine ⟨N + 1, fun m n hm hn ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (N + 1) + m' = (N + m') + 1 by omega, show (N + 1) + n' = (N + n') + 1 by omega]
  exact hN (N + m') (N + n') (Nat.le_add_right N m') (Nat.le_add_right N n')

/-- Forward inclusion for $\mathfrak{C}_{\mathcal{U}}\Lim\{x_n\}$. -/
lemma cauchyLim_uniformCauchyStructure_subset (U : Set (Set (X × X))) (x : ℕ → X) :
    cauchyLim (uniformCauchyStructure U) x ⊆
      {a : X | x ∈ uniformCauchyStructure U ∧
        ∀ u ∈ U, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (x n, a) ∈ u ∧ (a, x n) ∈ u} := by
  intro a ha
  rw [mem_cauchyLim_iff, mem_uniformCauchyStructure_iff] at ha
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases ha u hu with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have h := hN (2 * m + 1) (2 * n + 1) (by omega) (by omega)
    simpa using h
  · rcases ha u hu with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have h := hN (2 * n + 1) (2 * N) (by omega) (by omega)
      simpa using h
    · have h := hN (2 * N) (2 * n + 1) (by omega) (by omega)
      simpa using h

/-- Characterization of $\mathfrak{C}_{\mathcal{U}}\Lim\{x_n\}$ when every entourage in
$\mathcal{U}$ contains the diagonal of $X$. -/
lemma cauchyLim_uniformCauchyStructure_eq (U : Set (Set (X × X)))
    (hrefl : ∀ u ∈ U, ∀ x : X, (x, x) ∈ u) (x : ℕ → X) :
    cauchyLim (uniformCauchyStructure U) x =
      {a : X | x ∈ uniformCauchyStructure U ∧
        ∀ u ∈ U, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (x n, a) ∈ u ∧ (a, x n) ∈ u} := by
  apply Set.Subset.antisymm (cauchyLim_uniformCauchyStructure_subset U x)
  rintro a ⟨hx, ha⟩
  rw [mem_cauchyLim_iff, mem_uniformCauchyStructure_iff]
  intro u hu
  rcases hx u hu with ⟨N₁, hN₁⟩
  rcases ha u hu with ⟨N₂, hN₂⟩
  refine ⟨2 * max N₁ N₂ + 2, fun m n hm hn ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · simpa using hrefl u hu a
  · simpa using (hN₂ q (by omega)).2
  · simpa using (hN₂ p (by omega)).1
  · simpa using hN₁ p q (by omega) (by omega)

end UniformBaseCauchy

end PaperLib.LimitSpace
