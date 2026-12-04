module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Tactic.FinCases

/-!
# Token Swapping on Simple Graphs: Definitions and Basic Properties

This module introduces the foundational definitions and basic algebraic properties of the token
swapping problem on an undirected simple graph $H = (V, E(H))$ under standard Lean axioms:

1. **Adjacent transpositions (`PaperLib.SimpleGraph.IsAdjSwap`)**: permutations of the form
   $\mathrm{swap}(u, v)$ for adjacent vertices $\{u, v\} \in E(H)$, closed under inversion and
   having permutation sign $-1$.
2. **Swap sequences (`PaperLib.SimpleGraph.applySwapSeq`, `PaperLib.SimpleGraph.IsSwapSeq`)**:
   sequential application `S.reverse.prod` of a list of transpositions, reversal duality, subgraph
   monotonicity, and parity congruence with `Equiv.Perm.sign`.
3. **Reachability and token swapping distance (`PaperLib.SimpleGraph.tokenSwapDist`)**: generation
   of $\mathrm{Perm}(V)$ by adjacent swaps on finite connected graphs
   (`PaperLib.SimpleGraph.Connected.exists_isSwapSeq`), minimum swap sequence length
   `tokenSwapDist`, inversion invariance, subgraph anti-monotonicity, and concrete evaluations on
   the $3$-vertex path $P_3$ and triangle $K_3$.

## Main definitions

- `PaperLib.SimpleGraph.IsAdjSwap`: adjacent-transposition predicate for a simple graph.
- `PaperLib.SimpleGraph.applySwapSeq`: sequential product `S.reverse.prod` of a list of swaps.
- `PaperLib.SimpleGraph.IsSwapSeq`: valid swap sequence realizing a permutation on a simple graph.
- `PaperLib.SimpleGraph.tokenSwapDist`: minimum length of a valid swap sequence realizing a
  permutation.

## Main results

- `PaperLib.SimpleGraph.isAdjSwap_swap_iff`, `PaperLib.SimpleGraph.IsAdjSwap.inv`,
  `PaperLib.SimpleGraph.IsAdjSwap.sign`: basic API for adjacent transpositions.
- `PaperLib.SimpleGraph.applySwapSeq_reverse_of_forall_isAdjSwap`,
  `PaperLib.SimpleGraph.sign_applySwapSeq_of_forall_isAdjSwap`: reversal and sign formulas for
  swap sequences.
- `PaperLib.SimpleGraph.IsSwapSeq.reverse`, `PaperLib.SimpleGraph.IsSwapSeq.mono`,
  `PaperLib.SimpleGraph.IsSwapSeq.neg_one_pow_length`,
  `PaperLib.SimpleGraph.IsSwapSeq.length_mod_two_eq`: reversal duality, subgraph monotonicity, and
  parity law.
- `PaperLib.SimpleGraph.Connected.exists_isSwapSeq`,
  `PaperLib.SimpleGraph.Connected.exists_isSwapSeq_length_eq`,
  `PaperLib.SimpleGraph.Connected.tokenSwapDist_mono`,
  `PaperLib.SimpleGraph.tokenSwapDist_inv`, `PaperLib.SimpleGraph.tokenSwapDist_one`,
  `PaperLib.SimpleGraph.Connected.tokenSwapDist_eq_zero_iff`,
  `PaperLib.SimpleGraph.IsAdjSwap.tokenSwapDist_eq_one`: reachability and distance invariants.
- `PaperLib.SimpleGraph.tokenSwapDist_pathGraph_three_swap`,
  `PaperLib.SimpleGraph.tokenSwapDist_top_three_swap`,
  `PaperLib.SimpleGraph.tokenSwapDist_top_three_finRotate`: exact evaluations on $P_3$ and $K_3$.

## References

- É. Bonnet, T. Miltzow, and P. Rzążewski, *Complexity of Token Swapping and Its Variants*,
  Algorithmica **80**(9) (2018), 2656–2682, DOI: `10.1007/s00453-017-0387-0`.
- J. Kawahara, T. Saitoh, and R. Yoshinaka, *The Time Complexity of the Token Swapping Problem and
  Its Parallel Variants*, in: WALCOM 2017, LNCS **10167**, Springer, 2017, pp. 448–459,
  DOI: `10.1007/978-3-319-53925-6_35`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
- B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer, 2001, DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section AdjSwap

variable {V : Type*} [DecidableEq V]

/-- A permutation $\tau \in \mathrm{Perm}(V)$ is an *adjacent swap* (or *adjacent transposition*)
of a simple graph $H$ if there exist adjacent vertices $u \sim_H v$ such that
$\tau = \mathrm{swap}(u, v)$. -/
def IsAdjSwap (H : SimpleGraph V) (τ : Equiv.Perm V) : Prop :=
  ∃ u v : V, H.Adj u v ∧ τ = Equiv.swap u v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsAdjSwap`. -/
theorem isAdjSwap_def (H : SimpleGraph V) (τ : Equiv.Perm V) :
    IsAdjSwap H τ = ∃ u v : V, H.Adj u v ∧ τ = Equiv.swap u v := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsAdjSwap`. -/
@[grind =]
theorem isAdjSwap_iff {H : SimpleGraph V} {τ : Equiv.Perm V} :
    IsAdjSwap H τ ↔ ∃ u v : V, H.Adj u v ∧ τ = Equiv.swap u v :=
  Iff.rfl

/-- Every edge $u \sim_H v$ defines an adjacent swap `Equiv.swap u v`. -/
theorem isAdjSwap_swap {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    IsAdjSwap H (Equiv.swap u v) :=
  ⟨u, v, h, rfl⟩

/-- `Equiv.swap u v` is an adjacent swap of $H$ if and only if $u$ and $v$ are adjacent in $H$. -/
theorem isAdjSwap_swap_iff {H : SimpleGraph V} {u v : V} :
    IsAdjSwap H (Equiv.swap u v) ↔ H.Adj u v := by
  refine ⟨?_, isAdjSwap_swap⟩
  rintro ⟨a, b, hab, hswap⟩
  have ha : Equiv.swap u v a ≠ a := by
    rw [hswap, Equiv.swap_apply_left]
    exact hab.ne.symm
  obtain ⟨_, rfl | rfl⟩ := Equiv.swap_apply_ne_self_iff.mp ha
  · have hb : v = b := by
      simpa only [Equiv.swap_apply_left] using DFunLike.congr_fun hswap a
    exact hb ▸ hab
  · have hb : u = b := by
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using DFunLike.congr_fun hswap a
    exact (hb ▸ hab).symm

/-- Every adjacent swap is a $2$-cycle (`Equiv.Perm.IsSwap`). -/
theorem IsAdjSwap.isSwap {H : SimpleGraph V} {τ : Equiv.Perm V} (h : IsAdjSwap H τ) :
    τ.IsSwap := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact ⟨u, v, huv.ne, rfl⟩

/-- The inverse of an adjacent swap is an adjacent swap (in fact equal to itself). -/
theorem IsAdjSwap.inv {H : SimpleGraph V} {τ : Equiv.Perm V} (h : IsAdjSwap H τ) :
    IsAdjSwap H τ⁻¹ := by
  obtain ⟨u, v, huv, rfl⟩ := h
  simpa only [Equiv.swap_inv] using isAdjSwap_swap huv

/-- Every adjacent swap is an involution (`τ * τ = 1`). -/
theorem IsAdjSwap.mul_self {H : SimpleGraph V} {τ : Equiv.Perm V} (h : IsAdjSwap H τ) :
    τ * τ = 1 := by
  obtain ⟨u, v, _, rfl⟩ := h
  exact Equiv.swap_mul_self u v

/-- Adjacent swaps are monotone with respect to the subgraph order. -/
theorem IsAdjSwap.mono {H H' : SimpleGraph V} (hHH' : H ≤ H') {τ : Equiv.Perm V}
    (h : IsAdjSwap H τ) : IsAdjSwap H' τ := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact isAdjSwap_swap (hHH' huv)

/-- Every adjacent swap on a finite vertex set has permutation sign $-1$. -/
theorem IsAdjSwap.sign [Fintype V] {H : SimpleGraph V} {τ : Equiv.Perm V}
    (h : IsAdjSwap H τ) : Equiv.Perm.sign τ = -1 := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact Equiv.Perm.sign_swap huv.ne

end AdjSwap

section SwapSeq

variable {V : Type*}

/-- Sequential composition `S.reverse.prod` of a list of permutations `S = [τ₁, …, τₖ]`, so that
applying `τ₁ :: S` applies `τ₁` first and then `S`: `(applySwapSeq (τ₁ :: S)) x =
(applySwapSeq S) (τ₁ x)`. -/
def applySwapSeq (S : List (Equiv.Perm V)) : Equiv.Perm V :=
  S.reverse.prod

/-- Definitional unfolding of `PaperLib.SimpleGraph.applySwapSeq`. -/
theorem applySwapSeq_def (S : List (Equiv.Perm V)) :
    applySwapSeq S = S.reverse.prod := by
  rfl

/-- Applying the empty swap sequence gives the identity permutation. -/
@[simp, grind =]
theorem applySwapSeq_nil : applySwapSeq ([] : List (Equiv.Perm V)) = 1 := by
  simp [applySwapSeq]

/-- Applying `τ :: S` applies `τ` first and then `applySwapSeq S`. -/
@[simp, grind =]
theorem applySwapSeq_cons (τ : Equiv.Perm V) (S : List (Equiv.Perm V)) :
    applySwapSeq (τ :: S) = applySwapSeq S * τ := by
  simp [applySwapSeq]

/-- Applying a concatenated swap sequence `S₁ ++ S₂` applies `S₁` followed by `S₂`. -/
@[simp, grind =]
theorem applySwapSeq_append (S₁ S₂ : List (Equiv.Perm V)) :
    applySwapSeq (S₁ ++ S₂) = applySwapSeq S₂ * applySwapSeq S₁ := by
  simp [applySwapSeq]

/-- Appending a single swap `τ` to the end of `S` post-composes by `τ`. -/
theorem applySwapSeq_append_singleton (S : List (Equiv.Perm V)) (τ : Equiv.Perm V) :
    applySwapSeq (S ++ [τ]) = τ * applySwapSeq S := by
  simp

/-- Pointwise evaluation of `applySwapSeq (τ :: S)` applies `τ` first, then `applySwapSeq S`. -/
theorem applySwapSeq_cons_apply (τ : Equiv.Perm V) (S : List (Equiv.Perm V)) (x : V) :
    applySwapSeq (τ :: S) x = applySwapSeq S (τ x) := by
  simp [Equiv.Perm.mul_apply]

/-- Reversing a list of adjacent swaps inverts its sequential product. -/
theorem applySwapSeq_reverse_of_forall_isAdjSwap [DecidableEq V] {H : SimpleGraph V}
    {S : List (Equiv.Perm V)} (hS : ∀ τ ∈ S, IsAdjSwap H τ) :
    applySwapSeq S.reverse = (applySwapSeq S)⁻¹ := by
  induction S with
  | nil => simp
  | cons τ S ih =>
    have hτ : IsAdjSwap H τ := hS τ (by simp)
    have htail : ∀ σ ∈ S, IsAdjSwap H σ := fun σ hσ ↦ hS σ (by simp [hσ])
    rw [List.reverse_cons, applySwapSeq_append_singleton, ih htail, applySwapSeq_cons,
      mul_inv_rev]
    obtain ⟨u, v, _, rfl⟩ := hτ
    simp

/-- The permutation sign of a sequence of $k$ adjacent swaps on a finite vertex set is $(-1)^k$. -/
theorem sign_applySwapSeq_of_forall_isAdjSwap [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {S : List (Equiv.Perm V)} (hS : ∀ τ ∈ S, IsAdjSwap H τ) :
    Equiv.Perm.sign (applySwapSeq S) = (-1 : ℤˣ) ^ S.length := by
  induction S with
  | nil => simp
  | cons τ S ih =>
    have hτ : IsAdjSwap H τ := hS τ (by simp)
    have htail : ∀ σ ∈ S, IsAdjSwap H σ := fun σ hσ ↦ hS σ (by simp [hσ])
    rw [applySwapSeq_cons, map_mul, ih htail, hτ.sign, List.length_cons, pow_succ]

end SwapSeq

section SwapSeq

variable {V : Type*} [DecidableEq V]

/-- A list `S` of permutations is a *valid swap sequence* realizing `σ : Equiv.Perm V` on a simple
graph `H` if every entry of `S` is an adjacent swap of `H` and `applySwapSeq S = σ`. -/
def IsSwapSeq (H : SimpleGraph V) (σ : Equiv.Perm V) (S : List (Equiv.Perm V)) : Prop :=
  (∀ τ ∈ S, IsAdjSwap H τ) ∧ applySwapSeq S = σ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsSwapSeq`. -/
theorem isSwapSeq_def (H : SimpleGraph V) (σ : Equiv.Perm V) (S : List (Equiv.Perm V)) :
    IsSwapSeq H σ S = ((∀ τ ∈ S, IsAdjSwap H τ) ∧ applySwapSeq S = σ) := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsSwapSeq`. -/
@[grind =]
theorem isSwapSeq_iff {H : SimpleGraph V} {σ : Equiv.Perm V} {S : List (Equiv.Perm V)} :
    IsSwapSeq H σ S ↔ (∀ τ ∈ S, IsAdjSwap H τ) ∧ applySwapSeq S = σ :=
  Iff.rfl

/-- The empty sequence is a valid swap sequence for the identity permutation. -/
theorem isSwapSeq_one_nil (H : SimpleGraph V) : IsSwapSeq H 1 [] :=
  ⟨fun _ h ↦ absurd h (List.not_mem_nil), applySwapSeq_nil⟩

/-- Prepending an adjacent swap `τ` to a valid sequence for `σ` yields a valid sequence for
`σ * τ`. -/
theorem IsSwapSeq.cons {H : SimpleGraph V} {σ τ : Equiv.Perm V} {S : List (Equiv.Perm V)}
    (hτ : IsAdjSwap H τ) (hS : IsSwapSeq H σ S) :
    IsSwapSeq H (σ * τ) (τ :: S) := by
  refine ⟨?_, by simp [hS.2]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hτ
  · exact hS.1 x hx

/-- Concatenating valid swap sequences for `σ₁` and `σ₂` yields a valid swap sequence for
`σ₂ * σ₁`. -/
theorem IsSwapSeq.append {H : SimpleGraph V} {σ₁ σ₂ : Equiv.Perm V}
    {S₁ S₂ : List (Equiv.Perm V)} (h₁ : IsSwapSeq H σ₁ S₁)
    (h₂ : IsSwapSeq H σ₂ S₂) : IsSwapSeq H (σ₂ * σ₁) (S₁ ++ S₂) := by
  refine ⟨fun τ hτ ↦ ?_, by simp [h₁.2, h₂.2]⟩
  rcases List.mem_append.mp hτ with hτ₁ | hτ₂
  · exact h₁.1 τ hτ₁
  · exact h₂.1 τ hτ₂

/-- Appending an adjacent swap `τ` to a valid sequence for `σ` yields a valid sequence for
`τ * σ`. -/
theorem IsSwapSeq.append_singleton {H : SimpleGraph V} {σ τ : Equiv.Perm V}
    {S : List (Equiv.Perm V)} (hS : IsSwapSeq H σ S) (hτ : IsAdjSwap H τ) :
    IsSwapSeq H (τ * σ) (S ++ [τ]) := by
  refine ⟨fun x hx ↦ ?_, by simp [hS.2]⟩
  rcases List.mem_append.mp hx with hxS | hxτ
  · exact hS.1 x hxS
  · rw [List.mem_singleton] at hxτ
    exact hxτ ▸ hτ

/-- Reversing a valid swap sequence for `σ` yields a valid swap sequence for `σ⁻¹`. -/
theorem IsSwapSeq.reverse {H : SimpleGraph V} {σ : Equiv.Perm V} {S : List (Equiv.Perm V)}
    (h : IsSwapSeq H σ S) : IsSwapSeq H σ⁻¹ S.reverse := by
  refine ⟨fun τ hτ ↦ h.1 τ (List.mem_reverse.mp hτ), ?_⟩
  rw [applySwapSeq_reverse_of_forall_isAdjSwap h.1, h.2]

/-- Valid swap sequences are monotone under the subgraph order `H ≤ H'`. -/
theorem IsSwapSeq.mono {H H' : SimpleGraph V} (hHH' : H ≤ H') {σ : Equiv.Perm V}
    {S : List (Equiv.Perm V)} (h : IsSwapSeq H σ S) : IsSwapSeq H' σ S :=
  ⟨fun τ hτ ↦ (h.1 τ hτ).mono hHH', h.2⟩

/-- The parity power `(-1 : ℤ) ^ S.length` of any valid swap sequence realizing `σ` equals
`(Equiv.Perm.sign σ : ℤ)`. -/
theorem IsSwapSeq.neg_one_pow_length [Fintype V] {H : SimpleGraph V} {σ : Equiv.Perm V}
    {S : List (Equiv.Perm V)} (h : IsSwapSeq H σ S) :
    (-1 : ℤ) ^ S.length = (Equiv.Perm.sign σ : ℤ) := by
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ S.length := by
    rw [← h.2]
    exact sign_applySwapSeq_of_forall_isAdjSwap h.1
  rw [hsign]
  induction S.length with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Units.val_mul, ih]
    rfl

/-- The length modulo `2` of any valid swap sequence realizing `σ` is determined by
`Equiv.Perm.sign σ`. -/
theorem IsSwapSeq.length_mod_two_eq [Fintype V] {H : SimpleGraph V} {σ : Equiv.Perm V}
    {S : List (Equiv.Perm V)} (h : IsSwapSeq H σ S) :
    ((S.length % 2 : ℕ) : ℤ) = (1 - (Equiv.Perm.sign σ : ℤ)) / 2 := by
  have hpow : (-1 : ℤ) ^ S.length = (Equiv.Perm.sign σ : ℤ) := h.neg_one_pow_length
  rw [← hpow]
  rcases Nat.mod_two_eq_zero_or_one S.length with hmod | hmod
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hmod, hk, pow_mul]
    norm_num
  · have hsub : S.length = 2 * (S.length / 2) + 1 := by omega
    rw [hmod, hsub, pow_add, pow_mul]
    norm_num

end SwapSeq

section ConnectedAndDist

variable {V : Type*} [DecidableEq V]

private lemma swap_eq_swap_mul_swap_mul_swap {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a c = Equiv.swap a b * Equiv.swap b c * Equiv.swap a b := by
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases hxc : x = c
      · rw [hxc, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc,
          Equiv.swap_apply_of_ne_of_ne hxa hxc]

/-- Every walk from `u` to `v` in `H` yields a valid swap sequence realizing `Equiv.swap u v`. -/
theorem Walk.exists_isSwapSeq_swap {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    ∃ S : List (Equiv.Perm V), IsSwapSeq H (Equiv.swap u v) S := by
  induction p with
  | nil => exact ⟨[], ⟨fun _ h ↦ absurd h List.not_mem_nil, by simp [Equiv.Perm.one_def]⟩⟩
  | @cons u w v hadj q ih =>
    by_cases huv : u = v
    · subst huv
      exact ⟨[], ⟨fun _ h ↦ absurd h List.not_mem_nil, by simp [Equiv.Perm.one_def]⟩⟩
    · by_cases hwv : w = v
      · subst hwv
        exact ⟨[Equiv.swap u w],
          ⟨fun τ hτ ↦ by rw [List.mem_singleton] at hτ; exact hτ ▸ isAdjSwap_swap hadj, by simp⟩⟩
      · obtain ⟨S, hS⟩ := ih
        have h1 : IsSwapSeq H (Equiv.swap u w) [Equiv.swap u w] :=
          ⟨fun τ hτ ↦ by rw [List.mem_singleton] at hτ; exact hτ ▸ isAdjSwap_swap hadj, by simp⟩
        refine ⟨[Equiv.swap u w] ++ S ++ [Equiv.swap u w], ?_⟩
        have happ := (h1.append hS).append_singleton (isAdjSwap_swap hadj)
        rwa [← mul_assoc, ← swap_eq_swap_mul_swap_mul_swap hadj.ne hwv huv] at happ

/-- If `u` and `v` are reachable in `H`, there exists a valid swap sequence realizing
`Equiv.swap u v`. -/
theorem Reachable.exists_isSwapSeq_swap {H : SimpleGraph V} {u v : V}
    (h : H.Reachable u v) : ∃ S : List (Equiv.Perm V), IsSwapSeq H (Equiv.swap u v) S :=
  let ⟨p⟩ := h
  Walk.exists_isSwapSeq_swap p

/-- On a finite connected graph `H`, every permutation `σ : Equiv.Perm V` is realized by some valid
swap sequence. -/
theorem Connected.exists_isSwapSeq [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (σ : Equiv.Perm V) : ∃ S : List (Equiv.Perm V), IsSwapSeq H σ S := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], isSwapSeq_one_nil H⟩
  | swap_mul f x y _ ih =>
    obtain ⟨S₁, hS₁⟩ := ih
    obtain ⟨S₂, hS₂⟩ := Reachable.exists_isSwapSeq_swap (hH x y)
    exact ⟨S₁ ++ S₂, hS₁.append hS₂⟩

/-- The *token swapping distance* `tokenSwapDist H σ` on a simple graph `H` is the minimum length
of a valid swap sequence realizing `σ : Equiv.Perm V` (defaulting to `0` if `σ` is unreachable). -/
noncomputable def tokenSwapDist (H : SimpleGraph V) (σ : Equiv.Perm V) : ℕ :=
  sInf {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n}

/-- Definitional unfolding of `PaperLib.SimpleGraph.tokenSwapDist`. -/
theorem tokenSwapDist_def (H : SimpleGraph V) (σ : Equiv.Perm V) :
    tokenSwapDist H σ = sInf {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n} := by
  rfl

/-- Every valid swap sequence realizing `σ` upper-bounds `tokenSwapDist H σ` by its length. -/
theorem tokenSwapDist_le_length {H : SimpleGraph V} {σ : Equiv.Perm V} {S : List (Equiv.Perm V)}
    (h : IsSwapSeq H σ S) : tokenSwapDist H σ ≤ S.length :=
  Nat.sInf_le ⟨S, h, rfl⟩

/-- On a finite connected graph `H`, every permutation `σ` is realized by a valid swap sequence
whose length equals `tokenSwapDist H σ`. -/
theorem Connected.exists_isSwapSeq_length_eq [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (σ : Equiv.Perm V) :
    ∃ S : List (Equiv.Perm V), IsSwapSeq H σ S ∧ S.length = tokenSwapDist H σ := by
  obtain ⟨S₀, hS₀⟩ := Connected.exists_isSwapSeq hH σ
  exact Nat.sInf_mem (⟨S₀.length, S₀, hS₀, rfl⟩ :
    {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n}.Nonempty)

/-- If `σ` is realized by some valid swap sequence in `H` and `H ≤ H'`, then
`tokenSwapDist H' σ ≤ tokenSwapDist H σ`. -/
theorem tokenSwapDist_mono_of_exists {H H' : SimpleGraph V} (hHH' : H ≤ H')
    {σ : Equiv.Perm V} (hReach : ∃ S, IsSwapSeq H σ S) :
    tokenSwapDist H' σ ≤ tokenSwapDist H σ := by
  obtain ⟨S₀, hS₀⟩ := hReach
  obtain ⟨S, hS, hlen⟩ := Nat.sInf_mem (⟨S₀.length, S₀, hS₀, rfl⟩ :
    {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n}.Nonempty)
  calc
    tokenSwapDist H' σ ≤ S.length := tokenSwapDist_le_length (hS.mono hHH')
    _ = tokenSwapDist H σ := hlen

/-- On a finite connected graph `H`, token swapping distance is anti-monotone in `H`: if `H ≤ H'`,
then `tokenSwapDist H' σ ≤ tokenSwapDist H σ`. -/
theorem Connected.tokenSwapDist_mono [Finite V] {H H' : SimpleGraph V} (hH : H.Connected)
    (hHH' : H ≤ H') (σ : Equiv.Perm V) : tokenSwapDist H' σ ≤ tokenSwapDist H σ :=
  tokenSwapDist_mono_of_exists hHH' (Connected.exists_isSwapSeq hH σ)

/-- Token swapping distance is invariant under permutation inversion. -/
@[simp]
theorem tokenSwapDist_inv (H : SimpleGraph V) (σ : Equiv.Perm V) :
    tokenSwapDist H σ⁻¹ = tokenSwapDist H σ := by
  simp only [tokenSwapDist_def]
  congr 1
  ext n
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.reverse, by simpa using hS.reverse, List.length_reverse⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.reverse, hS.reverse, List.length_reverse⟩

/-- The token swapping distance of the identity permutation is `0`. -/
@[simp]
theorem tokenSwapDist_one (H : SimpleGraph V) : tokenSwapDist H 1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using tokenSwapDist_le_length (isSwapSeq_one_nil H))

/-- When `σ` is realized by at least one valid swap sequence in `H`, `tokenSwapDist H σ = 0` if
and only if `σ = 1`. -/
theorem tokenSwapDist_eq_zero_iff_of_exists {H : SimpleGraph V} {σ : Equiv.Perm V}
    (hReach : ∃ S, IsSwapSeq H σ S) : tokenSwapDist H σ = 0 ↔ σ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ tokenSwapDist_one H⟩
  obtain ⟨S₀, hS₀⟩ := hReach
  obtain ⟨S, hS, hlen⟩ := Nat.sInf_mem (⟨S₀.length, S₀, hS₀, rfl⟩ :
    {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n}.Nonempty)
  have hnil : S = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
  rw [← hS.2, hnil, applySwapSeq_nil]

/-- On a finite connected graph `H`, `tokenSwapDist H σ = 0` if and only if `σ = 1`. -/
theorem Connected.tokenSwapDist_eq_zero_iff [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (σ : Equiv.Perm V) : tokenSwapDist H σ = 0 ↔ σ = 1 :=
  tokenSwapDist_eq_zero_iff_of_exists (Connected.exists_isSwapSeq hH σ)

/-- Every adjacent swap has token swapping distance `1`. -/
theorem IsAdjSwap.tokenSwapDist_eq_one {H : SimpleGraph V} {τ : Equiv.Perm V}
    (h : IsAdjSwap H τ) : tokenSwapDist H τ = 1 := by
  have hvalid : IsSwapSeq H τ [τ] :=
    ⟨fun x hx ↦ by simp_all, by simp⟩
  have hle : tokenSwapDist H τ ≤ 1 := by
    simpa using tokenSwapDist_le_length hvalid
  have hne : τ ≠ 1 := by
    obtain ⟨u, v, huv, rfl⟩ := h
    exact fun h1 ↦ huv.ne (Equiv.swap_eq_refl_iff.mp h1)
  have hpos : 0 < tokenSwapDist H τ :=
    Nat.pos_of_ne_zero fun h0 ↦ hne ((tokenSwapDist_eq_zero_iff_of_exists ⟨[τ], hvalid⟩).mp h0)
  omega

end ConnectedAndDist

section SmallEvaluations

/-- On the $3$-vertex path `pathGraph 3`, swapping the endpoints `0` and `2` requires `3` swaps. -/
theorem tokenSwapDist_pathGraph_three_swap :
    tokenSwapDist (pathGraph 3) (Equiv.swap (0 : Fin 3) 2) = 3 := by
  let S : List (Equiv.Perm (Fin 3)) :=
    [Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1]
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have hS : IsSwapSeq (pathGraph 3) (Equiv.swap (0 : Fin 3) 2) S := by
    refine ⟨?_, ?_⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact isAdjSwap_swap h01
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · exact isAdjSwap_swap h12
        · rw [List.mem_singleton] at hτ
          exact hτ ▸ isAdjSwap_swap h01
    · ext x
      fin_cases x <;> decide
  have hle : tokenSwapDist (pathGraph 3) (Equiv.swap (0 : Fin 3) 2) ≤ 3 := by
    simpa [S] using tokenSwapDist_le_length hS
  have hge : 3 ≤ tokenSwapDist (pathGraph 3) (Equiv.swap (0 : Fin 3) 2) := by
    refine le_csInf ⟨S.length, S, hS, rfl⟩ ?_
    rintro n ⟨T, hT, rfl⟩
    have hpow : (-1 : ℤ) ^ T.length = -1 := by
      rw [hT.neg_one_pow_length, Equiv.Perm.sign_swap (by decide)]
      rfl
    have hne0 : T.length ≠ 0 := fun h0 ↦ by simp [h0] at hpow
    have hne2 : T.length ≠ 2 := fun h2 ↦ by simp [h2] at hpow
    have hne1 : T.length ≠ 1 := by
      intro h1
      obtain ⟨τ, rfl⟩ := List.length_eq_one_iff.mp h1
      have hτ : IsAdjSwap (pathGraph 3) τ := hT.1 τ (by simp)
      have hEq : τ = Equiv.swap (0 : Fin 3) 2 := by simpa using hT.2
      have hadj : (pathGraph 3).Adj 0 2 := isAdjSwap_swap_iff.mp (hEq ▸ hτ)
      exact absurd hadj (by decide)
    omega
  omega

/-- On the triangle graph `⊤ : SimpleGraph (Fin 3)`, swapping `0` and `2` takes `1` swap. -/
theorem tokenSwapDist_top_three_swap :
    tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (Equiv.swap (0 : Fin 3) 2) = 1 :=
  (isAdjSwap_swap (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)).tokenSwapDist_eq_one

/-- On the triangle graph `⊤ : SimpleGraph (Fin 3)`, the $3$-cycle `finRotate 3` takes `2` swaps. -/
theorem tokenSwapDist_top_three_finRotate :
    tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (finRotate 3) = 2 := by
  let S : List (Equiv.Perm (Fin 3)) := [Equiv.swap 1 2, Equiv.swap 0 1]
  have hS : IsSwapSeq (⊤ : SimpleGraph (Fin 3)) (finRotate 3) S := by
    refine ⟨?_, ?_⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact isAdjSwap_swap (by decide)
      · rw [List.mem_singleton] at hτ
        exact hτ ▸ isAdjSwap_swap (by decide)
    · ext x
      fin_cases x <;> decide
  have hle : tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (finRotate 3) ≤ 2 := by
    simpa [S] using tokenSwapDist_le_length hS
  have hge : 2 ≤ tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (finRotate 3) := by
    refine le_csInf ⟨S.length, S, hS, rfl⟩ ?_
    rintro n ⟨T, hT, rfl⟩
    have hpow : (-1 : ℤ) ^ T.length = 1 := by
      rw [hT.neg_one_pow_length]
      decide
    have hne1 : T.length ≠ 1 := fun h1 ↦ by simp [h1] at hpow
    have hne0 : T.length ≠ 0 := by
      intro h0
      obtain rfl : T = [] := List.eq_nil_of_length_eq_zero h0
      have h1 : (1 : Equiv.Perm (Fin 3)) = finRotate 3 := by simpa using hT.2
      exact absurd h1 (by decide)
    omega
  omega

end SmallEvaluations

end PaperLib.SimpleGraph
