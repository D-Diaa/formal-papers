/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.GeneralizedMatrixAlgebra

import Mathlib.Tactic.FinCases

/-!
# Partition Reducibility Ideals, Diagonal Characters, and Residual Trace Splitting

This module develops the lattice, partition-refinement, diagonal character splitting, and
residual group-character theory of partial and total reducibility ideals on generalized
matrix algebras (GMAs) of multiplicity-free type $(1, \dots, 1)$, following J. Bellaiche
and G. Chenevier, *Families of Galois Representations and Selmer Groups* (Asterisque 324,
2009, Chapter 1, Section 1.5, Propositions 1.5.1--1.5.3).

## Main definitions and results

* `GenMatrixAlgebra.pairIdeal_self`, `GenMatrixAlgebra.pairIdeal_mul_le`,
  `GenMatrixAlgebra.primePartition`: Self-pairing unit identity $I_{ii} = R$, transitivity
  $I_{ik} I_{kj} \subseteq I_{ij}$, and prime linkage partition (Proposition 1.5.2).
* `GenMatrixAlgebra.reducibilityIdeal_const`,
  `GenMatrixAlgebra.reducibilityIdeal_mono_of_factors`,
  `GenMatrixAlgebra.reducibilityIdeal_le_total`,
  `GenMatrixAlgebra.reducibilityIdeal_eq_of_injective_comp`,
  `GenMatrixAlgebra.reducibilityIdeal_prod_eq_sup`: Refinement lattice calculus.
* `GenMatrixAlgebra.totalReducibilityIdeal_fin2`,
  `GenMatrixAlgebra.totalReducibilityIdeal_fin3`,
  `GenMatrixAlgebra.reducibilityIdeal_fin3_mul_le_pairIdeal_02`: Rank-$2$/$3$ formulas.
* `diagCharMod`, `diagCharMod_mul`, `totalReducibilityIdeal_le_iff_corner_mul`,
  `blockTraceMod`, `reducibilityIdeal_le_iff_blockTraceMod_mul_comm`, `gmaResidualChar`,
  `mk_gmaTrace_rho_eq_sum_gmaResidualChar`: Universal splitting (Prop. 1.5.1).
* `expMatrixGma`, `scalarGma2`, `layeredGma3`, `zmodCubeGma3_strict_filtration`,
  `zmodCubeDiagRep_multiplicity_free_mod3`, `upperTriGmaRep_sharpness`: Witnesses.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped BigOperators

section PairingAndPrimeGraph

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Left unit multiplication by `diagUnit i` acts as the identity on every corner $M_{ij}$. -/
@[scoped simp]
theorem GenMatrixAlgebra.diagUnit_mul_left (E : GenMatrixAlgebra R r M)
    (i j : Fin r) (x : M i j) : E.mulMap i i j (E.diagUnit i) x = x := by
  change E.mulMap i i j ((E.diagEquiv i).symm 1) x = x
  rw [E.mul_diag_left, one_smul]

/-- Right unit multiplication by `diagUnit j` acts as the identity on every corner $M_{ij}$. -/
@[scoped simp]
theorem GenMatrixAlgebra.diagUnit_mul_right (E : GenMatrixAlgebra R r M)
    (i j : Fin r) (x : M i j) : E.mulMap i j j x (E.diagUnit j) = x := by
  change E.mulMap i j j x ((E.diagEquiv j).symm 1) = x
  rw [E.mul_diag_right, one_smul]

/-- The diagonal identification sends `diagUnit i * diagUnit i` to $1 \in R$. -/
@[scoped simp]
theorem GenMatrixAlgebra.diagEquiv_mul_diagUnit (E : GenMatrixAlgebra R r M) (i : Fin r) :
    E.diagEquiv i (E.mulMap i i i (E.diagUnit i) (E.diagUnit i)) = 1 := by
  rw [E.diagEquiv_mul, E.diagEquiv_diagUnit, mul_one]

/-- Every diagonal self-pairing ideal $I_{ii}$ equals the unit ideal $\top = R$. -/
@[scoped simp]
theorem GenMatrixAlgebra.pairIdeal_self (E : GenMatrixAlgebra R r M) (i : Fin r) :
    E.pairIdeal i i = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← E.diagEquiv_mul_diagUnit i]
  exact E.mul_mem_pairIdeal i i (E.diagUnit i) (E.diagUnit i)

/-- Universal upper-bound characterization of a corner pairing ideal $I_{ij} \le I$. -/
theorem GenMatrixAlgebra.pairIdeal_le_iff (E : GenMatrixAlgebra R r M)
    (i j : Fin r) (I : Ideal R) :
    E.pairIdeal i j ≤ I ↔
      ∀ (a : M i j) (b : M j i), E.diagEquiv i (E.mulMap i j i a b) ∈ I := by
  change Ideal.span (Set.range fun p : M i j × M j i =>
    E.diagEquiv i (E.mulMap i j i p.1 p.2)) ≤ I ↔ _
  rw [Ideal.span_le, Set.range_subset_iff]
  exact ⟨fun h a b => h (a, b), fun h ⟨a, b⟩ => h a b⟩

/-- Vanishing criterion $I_{ij} = \bot$ in terms of vanishing of the corner pairing map. -/
theorem GenMatrixAlgebra.pairIdeal_eq_bot_iff (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    E.pairIdeal i j = ⊥ ↔ ∀ (a : M i j) (b : M j i), E.mulMap i j i a b = 0 := by
  rw [eq_bot_iff, E.pairIdeal_le_iff]
  constructor
  · intro h a b
    exact (E.diagEquiv i).map_eq_zero_iff.mp (Ideal.mem_bot.mp (h a b))
  · intro h a b
    rw [Ideal.mem_bot, h a b, map_zero]

/-- Generator-level product formula showing products from $I_{ik}$ and $I_{kj}$ lie in $I_{ij}$. -/
theorem GenMatrixAlgebra.mul_diagEquiv_mem_pairIdeal (E : GenMatrixAlgebra R r M)
    (i k j : Fin r) (a : M i k) (b : M k i) (c : M k j) (d : M j k) :
    E.diagEquiv i (E.mulMap i k i a b) * E.diagEquiv k (E.mulMap k j k c d) ∈
      E.pairIdeal i j := by
  let u : R := E.diagEquiv k (E.mulMap k j k c d)
  have hu : (E.diagEquiv k).symm u = E.mulMap k j k c d :=
    LinearEquiv.symm_apply_apply (E.diagEquiv k) (E.mulMap k j k c d)
  have hassoc :
      E.mulMap i j i (E.mulMap i k j a c) (E.mulMap j k i d b) = u • E.mulMap i k i a b := by
    rw [E.mulMap_assoc i k j i a c (E.mulMap j k i d b), ← E.mulMap_assoc k j k i c d b]
    rw [← hu, E.mul_diag_left k i u b, map_smul]
  have hdiag :
      E.diagEquiv i (E.mulMap i j i (E.mulMap i k j a c) (E.mulMap j k i d b)) =
        E.diagEquiv i (E.mulMap i k i a b) * u := by
    rw [hassoc, map_smul, smul_eq_mul, mul_comm]
  rw [← hdiag]
  exact E.mul_mem_pairIdeal i j (E.mulMap i k j a c) (E.mulMap j k i d b)

private def colonRightIdeal (K : Ideal R) (y : R) : Ideal R where
  carrier := {x : R | x * y ∈ K}
  add_mem' {x₁ x₂} hx₁ hx₂ := by
    change (x₁ + x₂) * y ∈ K
    exact add_mul x₁ x₂ y ▸ K.add_mem hx₁ hx₂
  zero_mem' := by
    change 0 * y ∈ K
    exact (zero_mul y).symm ▸ K.zero_mem
  smul_mem' c {x} hx := by
    change (c • x) * y ∈ K
    rw [smul_eq_mul, mul_assoc]
    exact K.mul_mem_left c hx

private def colonLeftIdeal (K : Ideal R) (x : R) : Ideal R where
  carrier := {y : R | x * y ∈ K}
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    change x * (y₁ + y₂) ∈ K
    exact mul_add x y₁ y₂ ▸ K.add_mem hy₁ hy₂
  zero_mem' := by
    change x * 0 ∈ K
    exact (mul_zero x).symm ▸ K.zero_mem
  smul_mem' c {y} hy := by
    change x * (c • y) ∈ K
    rw [smul_eq_mul, mul_left_comm]
    exact K.mul_mem_left c hy

/-- Multiplicative transitivity $I_{ik} \cdot I_{kj} \le I_{ij}$ of pairing ideals
(Bellaiche--Chenevier, Lemma 1.3.5 and Proposition 1.5.2). -/
theorem GenMatrixAlgebra.pairIdeal_mul_le (E : GenMatrixAlgebra R r M) (i k j : Fin r) :
    E.pairIdeal i k * E.pairIdeal k j ≤ E.pairIdeal i j := by
  rw [Ideal.mul_le]
  intro x hx y hy
  have hle_left : E.pairIdeal k j ≤ colonLeftIdeal (E.pairIdeal i j) x := by
    rw [E.pairIdeal_le_iff]
    intro c d
    have hle_right : E.pairIdeal i k ≤ colonRightIdeal (E.pairIdeal i j)
        (E.diagEquiv k (E.mulMap k j k c d)) := by
      rw [E.pairIdeal_le_iff]
      intro a b
      exact E.mul_diagEquiv_mem_pairIdeal i k j a b c d
    exact hle_right hx
  exact hle_left hy

/-- Residual linkage relation $i \sim_{\mathfrak{p}} j \iff I_{ij} \not\subseteq \mathfrak{p}$
attached to an ideal $\mathfrak{p} \subseteq R$ (Bellaiche--Chenevier, Proposition 1.5.2). -/
@[expose]
def GenMatrixAlgebra.primeLinked (E : GenMatrixAlgebra R r M) (P : Ideal R)
    (i j : Fin r) : Prop :=
  ¬ E.pairIdeal i j ≤ P

/-- Reflexivity of `primeLinked` at any prime ideal $\mathfrak{p} \subset R$. -/
theorem GenMatrixAlgebra.primeLinked_refl (E : GenMatrixAlgebra R r M) (P : Ideal R)
    [P.IsPrime] (i : Fin r) : E.primeLinked P i i := by
  intro h
  rw [E.pairIdeal_self i, top_le_iff] at h
  exact Ideal.IsPrime.ne_top ‹P.IsPrime› h

/-- Symmetry of `primeLinked` for any ideal $P \subseteq R$. -/
theorem GenMatrixAlgebra.primeLinked_symm (E : GenMatrixAlgebra R r M) (P : Ideal R)
    {i j : Fin r} (hij : E.primeLinked P i j) : E.primeLinked P j i := by
  intro hji
  rw [E.pairIdeal_symm j i] at hji
  exact hij hji

/-- Transitivity of `primeLinked` at any prime ideal $\mathfrak{p} \subset R$. -/
theorem GenMatrixAlgebra.primeLinked_trans (E : GenMatrixAlgebra R r M) (P : Ideal R)
    [P.IsPrime] {i k j : Fin r} (hik : E.primeLinked P i k) (hkj : E.primeLinked P k j) :
    E.primeLinked P i j := by
  intro hij
  have hmul : E.pairIdeal i k * E.pairIdeal k j ≤ P := le_trans (E.pairIdeal_mul_le i k j) hij
  rcases (Ideal.IsPrime.mul_le ‹P.IsPrime›).mp hmul with h1 | h2
  · exact hik h1
  · exact hkj h2

/-- Equivalence relation proofs for `primeLinked` at a prime ideal. -/
theorem GenMatrixAlgebra.primeLinked_equivalence (E : GenMatrixAlgebra R r M) (P : Ideal R)
    [P.IsPrime] : Equivalence (E.primeLinked P) :=
  ⟨E.primeLinked_refl P, fun h => E.primeLinked_symm P h,
    fun h1 h2 => E.primeLinked_trans P h1 h2⟩

/-- Setoid on `Fin r` cut out by `primeLinked` at a prime ideal $\mathfrak{p} \subset R$. -/
@[expose]
def GenMatrixAlgebra.primeSetoid (E : GenMatrixAlgebra R r M) (P : Ideal R)
    [P.IsPrime] : Setoid (Fin r) where
  r := E.primeLinked P
  iseqv := E.primeLinked_equivalence P

/-- Canonical residual block partition into `Quotient (E.primeSetoid P)` attached to a
prime ideal $\mathfrak{p} \subset R$ (Bellaiche--Chenevier, Proposition 1.5.2). -/
@[expose]
def GenMatrixAlgebra.primePartition (E : GenMatrixAlgebra R r M) (P : Ideal R)
    [P.IsPrime] (i : Fin r) : Quotient (E.primeSetoid P) :=
  Quotient.mk (E.primeSetoid P) i

end PairingAndPrimeGraph

section LatticeAndRefinement

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Every cross-block pairing ideal $I_{ij}$ with $P(i) \ne P(j)$ is bounded above by $I_P$. -/
theorem GenMatrixAlgebra.pairIdeal_le_reducibilityIdeal (E : GenMatrixAlgebra R r M)
    {S : Type*} (P : Fin r → S) {i j : Fin r} (hij : P i ≠ P j) :
    E.pairIdeal i j ≤ E.reducibilityIdeal P := by
  change E.pairIdeal i j ≤ ⨆ (u : Fin r) (v : Fin r) (_ : P u ≠ P v), E.pairIdeal u v
  exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))

/-- Cross-block corner products $\delta_i(\varphi_{iji}(a, b))$ ($P(i) \ne P(j)$) lie in $I_P$. -/
theorem GenMatrixAlgebra.mul_mem_reducibilityIdeal (E : GenMatrixAlgebra R r M)
    {S : Type*} (P : Fin r → S) {i j : Fin r} (hij : P i ≠ P j) (a : M i j) (b : M j i) :
    E.diagEquiv i (E.mulMap i j i a b) ∈ E.reducibilityIdeal P :=
  E.pairIdeal_le_reducibilityIdeal P hij (E.mul_mem_pairIdeal i j a b)

/-- Universal upper-bound characterization of the partial reducibility ideal $I_P \le I$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_le_iff (E : GenMatrixAlgebra R r M)
    {S : Type*} (P : Fin r → S) (I : Ideal R) :
    E.reducibilityIdeal P ≤ I ↔ ∀ i j : Fin r, P i ≠ P j → E.pairIdeal i j ≤ I := by
  change (⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.pairIdeal i j) ≤ I ↔ _
  simp only [iSup_le_iff]

/-- Every off-diagonal pairing ideal $I_{ij}$ ($i \ne j$) lies inside $I_{\mathrm{red}}$. -/
theorem GenMatrixAlgebra.pairIdeal_le_totalReducibilityIdeal (E : GenMatrixAlgebra R r M)
    {i j : Fin r} (hij : i ≠ j) : E.pairIdeal i j ≤ E.totalReducibilityIdeal :=
  E.pairIdeal_le_reducibilityIdeal id hij

/-- Off-diagonal corner products $\delta_i(\varphi_{iji}(a, b))$ ($i \ne j$) belong to
$I_{\mathrm{red}}$. -/
theorem GenMatrixAlgebra.mul_mem_totalReducibilityIdeal (E : GenMatrixAlgebra R r M)
    {i j : Fin r} (hij : i ≠ j) (a : M i j) (b : M j i) :
    E.diagEquiv i (E.mulMap i j i a b) ∈ E.totalReducibilityIdeal :=
  E.pairIdeal_le_totalReducibilityIdeal hij (E.mul_mem_pairIdeal i j a b)

/-- Universal upper-bound characterization of $I_{\mathrm{red}} \le I$. -/
theorem GenMatrixAlgebra.totalReducibilityIdeal_le_iff (E : GenMatrixAlgebra R r M)
    (I : Ideal R) :
    E.totalReducibilityIdeal ≤ I ↔ ∀ i j : Fin r, i ≠ j → E.pairIdeal i j ≤ I :=
  E.reducibilityIdeal_le_iff id I

/-- The indiscrete 1-block constant partition $P = \mathrm{const}$ has reducibility ideal $\bot$. -/
@[scoped simp]
theorem GenMatrixAlgebra.reducibilityIdeal_const (E : GenMatrixAlgebra R r M)
    {S : Type*} (s₀ : S) : E.reducibilityIdeal (fun _ : Fin r => s₀) = ⊥ := by
  rw [eq_bot_iff, E.reducibilityIdeal_le_iff]
  exact fun _ _ hij => False.elim (hij rfl)

/-- Any partition into a subsingleton label type has vanishing reducibility ideal. -/
theorem GenMatrixAlgebra.reducibilityIdeal_eq_bot_of_subsingleton
    (E : GenMatrixAlgebra R r M) {S : Type*} [Subsingleton S] (P : Fin r → S) :
    E.reducibilityIdeal P = ⊥ := by
  rw [eq_bot_iff, E.reducibilityIdeal_le_iff]
  exact fun i j hij => False.elim (hij (Subsingleton.elim (P i) (P j)))

/-- Every GMA of block size $r \le 1$ has vanishing total reducibility ideal. -/
theorem GenMatrixAlgebra.totalReducibilityIdeal_eq_bot_of_le_one
    (E : GenMatrixAlgebra R r M) (hr : r ≤ 1) : E.totalReducibilityIdeal = ⊥ := by
  rw [eq_bot_iff, E.totalReducibilityIdeal_le_iff]
  intro i j hij
  exact False.elim (hij (Fin.ext (by omega)))

/-- Kernel-refinement monotonicity: if $P_2(i) = P_2(j) \implies P_1(i) = P_1(j)$, then
$I_{P_1} \le I_{P_2}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_mono_of_kernel_le (E : GenMatrixAlgebra R r M)
    {S₁ S₂ : Type*} (P₁ : Fin r → S₁) (P₂ : Fin r → S₂)
    (href : ∀ i j : Fin r, P₂ i = P₂ j → P₁ i = P₁ j) :
    E.reducibilityIdeal P₁ ≤ E.reducibilityIdeal P₂ := by
  rw [E.reducibilityIdeal_le_iff]
  exact fun i j hij => E.pairIdeal_le_reducibilityIdeal P₂ (fun h => hij (href i j h))

/-- Partition-refinement monotonicity: if $P_1 = f \circ P_2$, then $I_{P_1} \le I_{P_2}$
(Bellaiche--Chenevier, Section 1.5.1). -/
theorem GenMatrixAlgebra.reducibilityIdeal_mono_of_factors (E : GenMatrixAlgebra R r M)
    {S₁ S₂ : Type*} (P₁ : Fin r → S₁) (P₂ : Fin r → S₂) (f : S₂ → S₁)
    (hf : P₁ = f ∘ P₂) : E.reducibilityIdeal P₁ ≤ E.reducibilityIdeal P₂ := by
  apply E.reducibilityIdeal_mono_of_kernel_le P₁ P₂
  intro i j h2
  rw [hf]
  exact congrArg f h2

/-- Every partial reducibility ideal $I_P$ is contained in $I_{\mathrm{red}}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_le_total (E : GenMatrixAlgebra R r M)
    {S : Type*} (P : Fin r → S) : E.reducibilityIdeal P ≤ E.totalReducibilityIdeal :=
  E.reducibilityIdeal_mono_of_factors P id P rfl

/-- Invariance of $I_P$ under injective relabeling $f \circ P$ of partition blocks. -/
theorem GenMatrixAlgebra.reducibilityIdeal_eq_of_injective_comp
    (E : GenMatrixAlgebra R r M) {S₁ S₂ : Type*} (P : Fin r → S₁) (f : S₁ → S₂)
    (hf : Function.Injective f) : E.reducibilityIdeal (f ∘ P) = E.reducibilityIdeal P := by
  apply le_antisymm
  · exact E.reducibilityIdeal_mono_of_factors (f ∘ P) P f rfl
  · exact E.reducibilityIdeal_mono_of_kernel_le P (f ∘ P) (fun _ _ hfp => hf hfp)

/-- Every injective block assignment $P : \mathrm{Fin}\,r \to S$ cuts out $I_{\mathrm{red}}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_eq_total_of_injective
    (E : GenMatrixAlgebra R r M) {S : Type*} (P : Fin r → S) (hP : Function.Injective P) :
    E.reducibilityIdeal P = E.totalReducibilityIdeal :=
  E.reducibilityIdeal_eq_of_injective_comp id P hP

/-- Common-refinement join law: $I_{(P_1, P_2)} = I_{P_1} \sqcup I_{P_2}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_prod_eq_sup (E : GenMatrixAlgebra R r M)
    {S₁ S₂ : Type*} (P₁ : Fin r → S₁) (P₂ : Fin r → S₂) :
    E.reducibilityIdeal (fun i => (P₁ i, P₂ i)) =
      E.reducibilityIdeal P₁ ⊔ E.reducibilityIdeal P₂ := by
  apply le_antisymm
  · rw [E.reducibilityIdeal_le_iff]
    intro i j hij
    by_cases h1 : P₁ i = P₁ j
    · exact le_trans
        (E.pairIdeal_le_reducibilityIdeal P₂ (fun h2 => hij (Prod.ext h1 h2))) le_sup_right
    · exact le_trans (E.pairIdeal_le_reducibilityIdeal P₁ h1) le_sup_left
  · exact sup_le
      (E.reducibilityIdeal_mono_of_factors P₁ (fun i => (P₁ i, P₂ i)) Prod.fst rfl)
      (E.reducibilityIdeal_mono_of_factors P₂ (fun i => (P₁ i, P₂ i)) Prod.snd rfl)

/-- The residual partition `primePartition` at a prime $\mathfrak{p}$ satisfies
$I_{\mathcal{P}_{\mathfrak{p}}} \le \mathfrak{p}$ (Bellaiche--Chenevier, Prop. 1.5.2(i)). -/
theorem GenMatrixAlgebra.reducibilityIdeal_primePartition_le (E : GenMatrixAlgebra R r M)
    (P : Ideal R) [P.IsPrime] : E.reducibilityIdeal (E.primePartition P) ≤ P := by
  rw [E.reducibilityIdeal_le_iff]
  intro i j hij
  by_contra hnot
  exact hij (Quotient.sound hnot)

/-- Universal property of `primeLinked`: $I_Q \le P$ iff $Q$ is constant on
`primeLinked` pairs (Bellaiche--Chenevier, Proposition 1.5.2(ii)). -/
theorem GenMatrixAlgebra.reducibilityIdeal_le_prime_iff (E : GenMatrixAlgebra R r M)
    (P : Ideal R) {S : Type*} (Q : Fin r → S) :
    E.reducibilityIdeal Q ≤ P ↔ ∀ i j : Fin r, E.primeLinked P i j → Q i = Q j := by
  rw [E.reducibilityIdeal_le_iff]
  constructor
  · intro h i j hlink
    by_contra hne
    exact hlink (h i j hne)
  · intro h i j hne
    by_contra hnot
    exact hne (h i j hnot)

/-- Maximality of `primePartition` among partition ideals contained in $\mathfrak{p}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_le_primePartition_of_le
    (E : GenMatrixAlgebra R r M) (P : Ideal R) [P.IsPrime] {S : Type*} (Q : Fin r → S)
    (hQ : E.reducibilityIdeal Q ≤ P) :
    E.reducibilityIdeal Q ≤ E.reducibilityIdeal (E.primePartition P) := by
  have hconst := (E.reducibilityIdeal_le_prime_iff P Q).mp hQ
  exact E.reducibilityIdeal_mono_of_kernel_le Q (E.primePartition P)
    (fun i j hquot => hconst i j (Quotient.exact hquot))

/-- Monotonicity of `offDiagPathSubmodule` in the base ideal $I \subseteq R$. -/
theorem GenMatrixAlgebra.offDiagPathSubmodule_mono (E : GenMatrixAlgebra R r M)
    {I J : Ideal R} (hIJ : I ≤ J) (i j : Fin r) :
    E.offDiagPathSubmodule I i j ≤ E.offDiagPathSubmodule J i j := by
  change (I • (⊤ : Submodule R (M i j))) ⊔ _ ≤ (J • (⊤ : Submodule R (M i j))) ⊔ _
  exact sup_le_sup_right (Submodule.smul_mono_left hIJ) _

end LatticeAndRefinement

section RankTwoAndThreeFormulas

variable {R : Type*} [CommRing R]

private lemma fin2_eq_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin3_eq_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Explicit rank-$2$ formula: $I_{\mathrm{red}} = I_{01}$ for any $2 \times 2$ GMA. -/
theorem GenMatrixAlgebra.totalReducibilityIdeal_fin2
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) : E.totalReducibilityIdeal = E.pairIdeal 0 1 := by
  apply le_antisymm
  · rw [E.totalReducibilityIdeal_le_iff]
    intro i j hij
    rcases fin2_eq_or i with rfl | rfl
    · rcases fin2_eq_or j with rfl | rfl
      · exact False.elim (hij rfl)
      · exact le_rfl
    · rcases fin2_eq_or j with rfl | rfl
      · rw [E.pairIdeal_symm 1 0]
      · exact False.elim (hij rfl)
  · exact E.pairIdeal_le_totalReducibilityIdeal zero_ne_one

/-- Symmetric rank-$2$ formula $I_{\mathrm{red}} = I_{10}$. -/
theorem GenMatrixAlgebra.totalReducibilityIdeal_fin2_symm
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) : E.totalReducibilityIdeal = E.pairIdeal 1 0 := by
  rw [E.totalReducibilityIdeal_fin2, E.pairIdeal_symm]

/-- Dichotomy for rank-$2$ partition ideals: every partition yields $\bot$ or $I_{\mathrm{red}}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin2_dichotomy
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) {S : Type*} (P : Fin 2 → S) :
    E.reducibilityIdeal P = ⊥ ∨ E.reducibilityIdeal P = E.totalReducibilityIdeal := by
  by_cases h01 : P 0 = P 1
  · left
    rw [eq_bot_iff, E.reducibilityIdeal_le_iff]
    intro i j hij
    rcases fin2_eq_or i with rfl | rfl
    · rcases fin2_eq_or j with rfl | rfl
      · exact False.elim (hij rfl)
      · exact False.elim (hij h01)
    · rcases fin2_eq_or j with rfl | rfl
      · exact False.elim (hij h01.symm)
      · exact False.elim (hij rfl)
  · right
    apply le_antisymm (E.reducibilityIdeal_le_total P)
    rw [E.totalReducibilityIdeal_fin2]
    exact E.pairIdeal_le_reducibilityIdeal P h01

/-- In rank $2$, the off-diagonal path submodule $J_{ij}(E, I)$ collapses to $I \cdot M_{ij}$
when $i \ne j$ (Bellaiche--Chenevier, Remark 1.5.6). -/
theorem GenMatrixAlgebra.offDiagPathSubmodule_fin2
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 2 M) (I : Ideal R) {i j : Fin 2} (hij : i ≠ j) :
    E.offDiagPathSubmodule I i j = I • (⊤ : Submodule R (M i j)) := by
  change (I • (⊤ : Submodule R (M i j))) ⊔
    (⨆ (k : Fin 2) (_ : k ≠ i) (_ : k ≠ j),
      Submodule.span R (Set.range fun p : M i k × M k j => E.mulMap i k j p.1 p.2)) =
    I • (⊤ : Submodule R (M i j))
  rw [sup_eq_left, iSup_le_iff]
  intro k
  simp only [iSup_le_iff]
  intro hki hkj
  exfalso
  omega

private lemma fin3_reducibilityIdeal_le
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) {S : Type*} (P : Fin 3 → S) (K : Ideal R)
    (h01 : P 0 ≠ P 1 → E.pairIdeal 0 1 ≤ K)
    (h02 : P 0 ≠ P 2 → E.pairIdeal 0 2 ≤ K)
    (h12 : P 1 ≠ P 2 → E.pairIdeal 1 2 ≤ K) : E.reducibilityIdeal P ≤ K := by
  rw [E.reducibilityIdeal_le_iff]
  intro i j hij
  rcases fin3_eq_or i with rfl | rfl | rfl
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · exact h01 hij
    · exact h02 hij
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · rw [E.pairIdeal_symm 1 0]
      exact h01 hij.symm
    · exact False.elim (hij rfl)
    · exact h12 hij
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · rw [E.pairIdeal_symm 2 0]
      exact h02 hij.symm
    · rw [E.pairIdeal_symm 2 1]
      exact h12 hij.symm
    · exact False.elim (hij rfl)

/-- Canonical $(1 + 2)$ two-block partition of `Fin 3` isolating singleton `{k}`. -/
@[expose]
def fin3BlockSplit (k : Fin 3) (i : Fin 3) : Bool := decide (i = k)

/-- Explicit $(1 + 2)$ formula isolating `0`: $I_{\{0\}\sqcup\{1,2\}} = I_{01} \sqcup I_{02}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin3BlockSplit_zero
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.reducibilityIdeal (fin3BlockSplit 0) = E.pairIdeal 0 1 ⊔ E.pairIdeal 0 2 :=
  le_antisymm
    (fin3_reducibilityIdeal_le E (fin3BlockSplit 0) _
      (fun _ => le_sup_left) (fun _ => le_sup_right) (fun h => False.elim (h rfl)))
    (sup_le
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 0) Bool.false_ne_true.symm)
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 0) Bool.false_ne_true.symm))

/-- Explicit $(1 + 2)$ formula isolating `1`: $I_{\{1\}\sqcup\{0,2\}} = I_{01} \sqcup I_{12}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin3BlockSplit_one
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.reducibilityIdeal (fin3BlockSplit 1) = E.pairIdeal 0 1 ⊔ E.pairIdeal 1 2 :=
  le_antisymm
    (fin3_reducibilityIdeal_le E (fin3BlockSplit 1) _
      (fun _ => le_sup_left) (fun h => False.elim (h rfl)) (fun _ => le_sup_right))
    (sup_le
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 1) Bool.false_ne_true)
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 1) Bool.false_ne_true.symm))

/-- Explicit $(2 + 1)$ formula isolating `2`: $I_{\{0,1\}\sqcup\{2\}} = I_{02} \sqcup I_{12}$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin3BlockSplit_two
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.reducibilityIdeal (fin3BlockSplit 2) = E.pairIdeal 0 2 ⊔ E.pairIdeal 1 2 :=
  le_antisymm
    (fin3_reducibilityIdeal_le E (fin3BlockSplit 2) _
      (fun h => False.elim (h rfl)) (fun _ => le_sup_left) (fun _ => le_sup_right))
    (sup_le
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 2) Bool.false_ne_true)
      (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 2) Bool.false_ne_true))

/-- Explicit $(1 + 1 + 1)$ formula:
$I_{\mathrm{red}} = I_{01} \sqcup I_{02} \sqcup I_{12}$. -/
theorem GenMatrixAlgebra.totalReducibilityIdeal_fin3
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.totalReducibilityIdeal = E.pairIdeal 0 1 ⊔ E.pairIdeal 0 2 ⊔ E.pairIdeal 1 2 :=
  le_antisymm
    (fin3_reducibilityIdeal_le E id _
      (fun _ => le_trans le_sup_left le_sup_left)
      (fun _ => le_trans le_sup_right le_sup_left)
      (fun _ => le_sup_right))
    (sup_le
      (sup_le (E.pairIdeal_le_totalReducibilityIdeal (Fin.ne_of_val_ne (by omega)))
        (E.pairIdeal_le_totalReducibilityIdeal (Fin.ne_of_val_ne (by omega))))
      (E.pairIdeal_le_totalReducibilityIdeal (Fin.ne_of_val_ne (by omega))))

/-- Joining the $(1 + 2)$ and $(2 + 1)$ partial ideals recovers $I_{\mathrm{red}}$ in rank $3$. -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin3_sup_zero_two
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.reducibilityIdeal (fin3BlockSplit 0) ⊔ E.reducibilityIdeal (fin3BlockSplit 2) =
      E.totalReducibilityIdeal := by
  rw [E.reducibilityIdeal_fin3BlockSplit_zero, E.reducibilityIdeal_fin3BlockSplit_two]
  rw [E.totalReducibilityIdeal_fin3]
  apply le_antisymm
  · exact sup_le
      (sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_left))
      (sup_le (le_trans le_sup_right le_sup_left) le_sup_right)
  · exact sup_le
      (sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_left))
      (le_trans le_sup_right le_sup_right)

/-- Rank-$3$ transitivity bound:
$I_{\{0\}\sqcup\{1,2\}} \cdot I_{\{0,1\}\sqcup\{2\}} \le I_{02}$
(Bellaiche--Chenevier, Propositions 1.5.2--1.5.3). -/
theorem GenMatrixAlgebra.reducibilityIdeal_fin3_mul_le_pairIdeal_02
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) :
    E.reducibilityIdeal (fin3BlockSplit 0) * E.reducibilityIdeal (fin3BlockSplit 2) ≤
      E.pairIdeal 0 2 := by
  rw [E.reducibilityIdeal_fin3BlockSplit_zero, E.reducibilityIdeal_fin3BlockSplit_two]
  rw [Ideal.mul_le]
  intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  have h11 : x₁ * y₁ ∈ E.pairIdeal 0 2 := (E.pairIdeal 0 2).mul_mem_left x₁ hy₁
  have h12 : x₁ * y₂ ∈ E.pairIdeal 0 2 :=
    E.pairIdeal_mul_le 0 1 2 (Ideal.mul_mem_mul hx₁ hy₂)
  have h21 : x₂ * y₁ ∈ E.pairIdeal 0 2 := (E.pairIdeal 0 2).mul_mem_left x₂ hy₁
  have h22 : x₂ * y₂ ∈ E.pairIdeal 0 2 := (E.pairIdeal 0 2).mul_mem_right y₂ hx₂
  have hexpand : (x₁ + x₂) * (y₁ + y₂) = (x₁ * y₁ + x₁ * y₂) + (x₂ * y₁ + x₂ * y₂) := by ring
  rw [hexpand]
  exact (E.pairIdeal 0 2).add_mem
    ((E.pairIdeal 0 2).add_mem h11 h12) ((E.pairIdeal 0 2).add_mem h21 h22)

/-- Prime-locus decomposition in rank $3$: $I_{02} \le \mathfrak{p}$ iff
$I_{\{0\}\sqcup\{1,2\}} \le \mathfrak{p}$ or $I_{\{0,1\}\sqcup\{2\}} \le \mathfrak{p}$. -/
theorem GenMatrixAlgebra.pairIdeal_fin3_02_le_prime_iff
    {M : Fin 3 → Fin 3 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R 3 M) (P : Ideal R) [P.IsPrime] :
    E.pairIdeal 0 2 ≤ P ↔
      E.reducibilityIdeal (fin3BlockSplit 0) ≤ P ∨
        E.reducibilityIdeal (fin3BlockSplit 2) ≤ P := by
  constructor
  · intro h02
    exact (Ideal.IsPrime.mul_le ‹P.IsPrime›).mp
      (le_trans E.reducibilityIdeal_fin3_mul_le_pairIdeal_02 h02)
  · rintro (h0 | h2)
    · exact le_trans
        (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 0) Bool.false_ne_true.symm) h0
    · exact le_trans (E.pairIdeal_le_reducibilityIdeal (fin3BlockSplit 2) Bool.false_ne_true) h2

end RankTwoAndThreeFormulas

section DiagonalAndBlockTraceSplitting

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Elementary matrix element supported in a single corner $(i, j)$ of a GMA. -/
@[expose]
def gmaSingle (E : GenMatrixAlgebra R r M) (i j : Fin r) (m : M i j) : GmaElem E where
  entry u v := if hu : u = i then if hv : v = j then hu ▸ hv ▸ m else 0 else 0

@[scoped simp]
theorem gmaSingle_entry_self (E : GenMatrixAlgebra R r M) (i j : Fin r) (m : M i j) :
    (gmaSingle E i j m).entry i j = m := by
  change (if hu : i = i then if hv : j = j then hu ▸ hv ▸ m else 0 else 0) = m
  simp only [↓reduceDIte]

theorem gmaSingle_entry_of_ne_left (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (m : M i j) {u v : Fin r} (hu : u ≠ i) : (gmaSingle E i j m).entry u v = 0 := by
  change (if h : u = i then if hv : v = j then h ▸ hv ▸ m else 0 else 0) = 0
  simp only [hu, ↓reduceDIte]

theorem gmaSingle_entry_of_ne_right (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (m : M i j) {u v : Fin r} (hv : v ≠ j) : (gmaSingle E i j m).entry u v = 0 := by
  change (if hu : u = i then if h : v = j then hu ▸ h ▸ m else 0 else 0) = 0
  by_cases hu : u = i
  · subst hu
    simp only [hv, ↓reduceDIte]
  · simp only [hu, ↓reduceDIte]

theorem gmaSingle_entry_diag_of_ne (E : GenMatrixAlgebra R r M) {i j : Fin r}
    (hij : i ≠ j) (m : M i j) (k : Fin r) : (gmaSingle E i j m).entry k k = 0 := by
  by_cases hki : k = i
  · subst hki
    exact gmaSingle_entry_of_ne_right E k j m hij
  · exact gmaSingle_entry_of_ne_left E i j m hki

/-- Diagonal $(i, i)$-entry of `gmaSingle E i j a * gmaSingle E j i b`. -/
@[scoped simp]
theorem gmaMul_gmaSingle_entry_diag_self (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (a : M i j) (b : M j i) :
    (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)).entry i i = E.mulMap i j i a b := by
  change (∑ k : Fin r,
    E.mulMap i k i ((gmaSingle E i j a).entry i k) ((gmaSingle E j i b).entry k i)) =
      E.mulMap i j i a b
  rw [Finset.sum_eq_single j]
  · rw [gmaSingle_entry_self, gmaSingle_entry_self]
  · intro k _ hkj
    rw [gmaSingle_entry_of_ne_right E i j a hkj, map_zero, LinearMap.zero_apply]
  · exact fun hj => False.elim (hj (Finset.mem_univ j))

/-- Every other diagonal $(u, u)$-entry ($u \ne i$) of `gmaSingle E i j a * gmaSingle E j i b`
vanishes. -/
theorem gmaMul_gmaSingle_entry_diag_of_ne (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (a : M i j) (b : M j i) {u : Fin r} (hu : u ≠ i) :
    (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)).entry u u = 0 := by
  change (∑ k : Fin r,
    E.mulMap u k u ((gmaSingle E i j a).entry u k) ((gmaSingle E j i b).entry k u)) = 0
  apply Finset.sum_eq_zero
  intro k _
  rw [gmaSingle_entry_of_ne_left E i j a hu, map_zero, LinearMap.zero_apply]

/-- Unconditional $i$-th diagonal projection $E \to R / I$ modulo any ideal $I \subseteq R$. -/
@[expose]
def diagProjMod (E : GenMatrixAlgebra R r M) (I : Ideal R) (i : Fin r) (x : GmaElem E) : R ⧸ I :=
  Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i))

@[scoped simp]
theorem diagProjMod_apply (E : GenMatrixAlgebra R r M) (I : Ideal R) (i : Fin r) (x : GmaElem E) :
    diagProjMod E I i x = Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i)) := rfl

/-- Guarded $i$-th diagonal character $E \to R / I$ when $I_{\mathrm{red}} \le I$ (Prop. 1.5.1). -/
@[expose]
def diagCharMod (E : GenMatrixAlgebra R r M) (I : Ideal R) (hI : E.totalReducibilityIdeal ≤ I)
    (i : Fin r) (x : GmaElem E) : R ⧸ I :=
  let _ := hI
  Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i))

@[scoped simp]
theorem diagCharMod_apply (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) (x : GmaElem E) :
    diagCharMod E I hI i x = Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i)) := rfl

/-- Identity preservation `diagProjMod E I i (gmaOne E) = 1` for every ideal $I$. -/
@[scoped simp]
theorem diagProjMod_one (E : GenMatrixAlgebra R r M) (I : Ideal R) (i : Fin r) :
    diagProjMod E I i (gmaOne E) = 1 := by
  have hentry : (gmaOne E).entry i i = E.diagUnit i := by
    change (if h : i = i then h ▸ E.diagUnit i else 0) = E.diagUnit i
    simp only [↓reduceDIte]
  rw [diagProjMod_apply, hentry, E.diagEquiv_diagUnit, map_one]

/-- Identity preservation of `diagCharMod` modulo $I \supseteq I_{\mathrm{red}}$. -/
@[scoped simp]
theorem diagCharMod_one (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) : diagCharMod E I hI i (gmaOne E) = 1 :=
  diagProjMod_one E I i

/-- Strict multiplicativity of `diagCharMod` modulo $I \supseteq I_{\mathrm{red}}$ (Prop. 1.5.1). -/
@[scoped simp]
theorem diagCharMod_mul (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) (x y : GmaElem E) :
    diagCharMod E I hI i (gmaMul E x y) = diagCharMod E I hI i x * diagCharMod E I hI i y := by
  have hentry :
      (gmaMul E x y).entry i i = ∑ j : Fin r, E.mulMap i j i (x.entry i j) (y.entry j i) := rfl
  rw [diagCharMod_apply, hentry, map_sum, map_sum, Finset.sum_eq_single i]
  · rw [E.diagEquiv_mul, map_mul]
    rfl
  · intro j _ hji
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hI (E.mul_mem_totalReducibilityIdeal hji.symm (x.entry i j) (y.entry j i))
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

/-- Quotient functoriality of `diagCharMod` along an ideal inclusion $I \le J$. -/
theorem factor_diagCharMod (E : GenMatrixAlgebra R r M) {I J : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) (hIJ : I ≤ J) (i : Fin r) (x : GmaElem E) :
    Ideal.Quotient.factor hIJ (diagCharMod E I hI i x) =
      diagCharMod E J (le_trans hI hIJ) i x := rfl

/-- Modulo $I \supseteq I_{\mathrm{red}}$, the GMA trace splits as the sum of `diagCharMod`. -/
theorem mk_gmaTrace_eq_sum_diagCharMod (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (hI : E.totalReducibilityIdeal ≤ I) (x : GmaElem E) :
    Ideal.Quotient.mk I (gmaTrace E x) = ∑ i : Fin r, diagCharMod E I hI i x := by
  have htr : gmaTrace E x = ∑ i : Fin r, E.diagEquiv i (x.entry i i) := rfl
  rw [htr, map_sum]
  rfl

/-- Converse universal property on elementary corner pairs: multiplicativity on opposite
off-diagonal corners forces $I_{\mathrm{red}} \le I$. -/
theorem totalReducibilityIdeal_le_of_corner_mul (E : GenMatrixAlgebra R r M) (I : Ideal R)
    (hcorner : ∀ i j : Fin r, i ≠ j → ∀ (a : M i j) (b : M j i),
      diagProjMod E I i (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)) =
        diagProjMod E I i (gmaSingle E i j a) * diagProjMod E I i (gmaSingle E j i b)) :
    E.totalReducibilityIdeal ≤ I := by
  rw [E.totalReducibilityIdeal_le_iff]
  intro i j hij
  rw [E.pairIdeal_le_iff]
  intro a b
  have hspec := hcorner i j hij a b
  rw [diagProjMod_apply, gmaMul_gmaSingle_entry_diag_self] at hspec
  rw [diagProjMod_apply, gmaSingle_entry_diag_of_ne E hij a i, map_zero, map_zero, zero_mul]
    at hspec
  exact Ideal.Quotient.eq_zero_iff_mem.mp hspec

/-- Exact corner-pair characterization of $I_{\mathrm{red}} \le I$. -/
theorem totalReducibilityIdeal_le_iff_corner_mul (E : GenMatrixAlgebra R r M) (I : Ideal R) :
    E.totalReducibilityIdeal ≤ I ↔
      ∀ i j : Fin r, i ≠ j → ∀ (a : M i j) (b : M j i),
        diagProjMod E I i (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)) =
          diagProjMod E I i (gmaSingle E i j a) *
            diagProjMod E I i (gmaSingle E j i b) :=
  ⟨fun hI i _ _ a b => diagCharMod_mul E I hI i (gmaSingle E i _ a) (gmaSingle E _ i b),
    totalReducibilityIdeal_le_of_corner_mul E I⟩

/-- Full universal characterization of $I_{\mathrm{red}}$ as the unique smallest ideal modulo
which all $r$ diagonal projections preserve GMA multiplication (Proposition 1.5.1). -/
theorem totalReducibilityIdeal_le_iff_diagProjMod_mul (E : GenMatrixAlgebra R r M)
    (I : Ideal R) :
    E.totalReducibilityIdeal ≤ I ↔
      ∀ (i : Fin r) (x y : GmaElem E),
        diagProjMod E I i (gmaMul E x y) = diagProjMod E I i x * diagProjMod E I i y :=
  ⟨fun hI i x y => diagCharMod_mul E I hI i x y,
    fun hmul => totalReducibilityIdeal_le_of_corner_mul E I
      (fun i j _ a b => hmul i (gmaSingle E i j a) (gmaSingle E j i b))⟩

/-- Order-theoretic `IsLeast` universal property of `E.totalReducibilityIdeal`. -/
theorem isLeast_totalReducibilityIdeal (E : GenMatrixAlgebra R r M) :
    IsLeast
      {I : Ideal R | ∀ (i : Fin r) (x y : GmaElem E),
        diagProjMod E I i (gmaMul E x y) = diagProjMod E I i x * diagProjMod E I i y}
      E.totalReducibilityIdeal :=
  ⟨(totalReducibilityIdeal_le_iff_diagProjMod_mul E E.totalReducibilityIdeal).mp le_rfl,
    fun I hI => (totalReducibilityIdeal_le_iff_diagProjMod_mul E I).mpr hI⟩

/-- Partial block-trace functional $T_s(x) = \sum_{P(i) = s} \delta_i(x_{ii}) \bmod I$
attached to a partition $P : \mathrm{Fin}\,r \to S$ (Bellaiche--Chenevier, Prop. 1.5.1). -/
@[expose]
def blockTraceMod (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S]
    (P : Fin r → S) (I : Ideal R) (s : S) (x : GmaElem E) : R ⧸ I :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r => P i = s),
    Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i))

/-- Value of `blockTraceMod` on `gmaOne E` equals the block multiplicity. -/
@[scoped simp]
theorem blockTraceMod_one (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S]
    (P : Fin r → S) (I : Ideal R) (s : S) :
    blockTraceMod E P I s (gmaOne E) =
      ((Finset.univ.filter (fun i : Fin r => P i = s)).card : R ⧸ I) := by
  unfold blockTraceMod
  have hterm :
      ∀ i ∈ Finset.univ.filter (fun i : Fin r => P i = s),
        Ideal.Quotient.mk I (E.diagEquiv i ((gmaOne E).entry i i)) = (1 : R ⧸ I) :=
    fun i _ => diagProjMod_one E I i
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_one]

/-- Fiberwise decomposition of the total GMA trace modulo $I$ into partial block traces. -/
theorem sum_blockTraceMod_eq_mk_gmaTrace (E : GenMatrixAlgebra R r M)
    {S : Type*} [DecidableEq S] (P : Fin r → S) (I : Ideal R) (x : GmaElem E) :
    ∑ s ∈ Finset.univ.image P, blockTraceMod E P I s x =
      Ideal.Quotient.mk I (gmaTrace E x) := by
  unfold blockTraceMod
  have htr : gmaTrace E x = ∑ i : Fin r, E.diagEquiv i (x.entry i i) := rfl
  rw [htr, map_sum]
  exact Finset.sum_fiberwise_of_maps_to
    (fun i _ => Finset.mem_image_of_mem P (Finset.mem_univ i))
    (fun i => Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i)))

/-- Evaluation of `blockTraceMod` at `s = P i` on an opposite-corner product. -/
theorem blockTraceMod_corner_mul_self (E : GenMatrixAlgebra R r M)
    {S : Type*} [DecidableEq S] (P : Fin r → S) (I : Ideal R) (i j : Fin r)
    (a : M i j) (b : M j i) :
    blockTraceMod E P I (P i) (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)) =
      Ideal.Quotient.mk I (E.diagEquiv i (E.mulMap i j i a b)) := by
  unfold blockTraceMod
  rw [Finset.sum_eq_single i]
  · rw [gmaMul_gmaSingle_entry_diag_self]
  · intro u _ hui
    rw [gmaMul_gmaSingle_entry_diag_of_ne E i j a b hui, map_zero, map_zero]
  · exact fun hi => False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

/-- Vanishing of `blockTraceMod` at `s = P i` on reversed cross-block corner products. -/
theorem blockTraceMod_corner_mul_rev_of_ne (E : GenMatrixAlgebra R r M)
    {S : Type*} [DecidableEq S] (P : Fin r → S) (I : Ideal R) {i j : Fin r}
    (hij : P i ≠ P j) (a : M i j) (b : M j i) :
    blockTraceMod E P I (P i) (gmaMul E (gmaSingle E j i b) (gmaSingle E i j a)) = 0 := by
  unfold blockTraceMod
  apply Finset.sum_eq_zero
  intro u hu
  have huj : u ≠ j := fun h => hij (h ▸ (Finset.mem_filter.mp hu).2).symm
  rw [gmaMul_gmaSingle_entry_diag_of_ne E j i b a huj, map_zero, map_zero]

/-- Block-diagonal trace-splitting equivalence for an arbitrary partition $P$:
$I_P \le I$ iff partial block traces modulo $I$ annihilate cross-block corner products. -/
theorem reducibilityIdeal_le_iff_blockTraceMod_corner_zero (E : GenMatrixAlgebra R r M)
    {S : Type*} [DecidableEq S] (P : Fin r → S) (I : Ideal R) :
    E.reducibilityIdeal P ≤ I ↔
      ∀ i j : Fin r, P i ≠ P j → ∀ (a : M i j) (b : M j i),
        blockTraceMod E P I (P i) (gmaMul E (gmaSingle E i j a) (gmaSingle E j i b)) = 0 := by
  rw [E.reducibilityIdeal_le_iff]
  constructor
  · intro hI i j hij a b
    rw [blockTraceMod_corner_mul_self, Ideal.Quotient.eq_zero_iff_mem]
    exact (E.pairIdeal_le_iff i j I).mp (hI i j hij) a b
  · intro hzero i j hij
    rw [E.pairIdeal_le_iff]
    intro a b
    have hz := hzero i j hij a b
    rw [blockTraceMod_corner_mul_self, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact hz

/-- Central trace symmetry of partial block traces modulo $I \supseteq I_P$: each
`blockTraceMod E P I s` satisfies $T_s(xy) = T_s(yx)$ on $E$ iff $I_P \le I$
(Bellaiche--Chenevier, Proposition 1.5.1). -/
theorem reducibilityIdeal_le_iff_blockTraceMod_mul_comm (E : GenMatrixAlgebra R r M)
    {S : Type*} [DecidableEq S] (P : Fin r → S) (I : Ideal R) :
    E.reducibilityIdeal P ≤ I ↔
      ∀ (s : S) (x y : GmaElem E),
        blockTraceMod E P I s (gmaMul E x y) = blockTraceMod E P I s (gmaMul E y x) := by
  constructor
  · intro hI s x y
    let B := Finset.univ.filter (fun u : Fin r => P u = s)
    have hexpand : ∀ u v : GmaElem E,
        blockTraceMod E P I s (gmaMul E u v) =
          ∑ i ∈ B, ∑ j ∈ B,
            Ideal.Quotient.mk I
              (E.diagEquiv i (E.mulMap i j i (u.entry i j) (v.entry j i))) := by
      intro u v
      unfold blockTraceMod
      apply Finset.sum_congr rfl
      intro i hi
      have hpi : P i = s := (Finset.mem_filter.mp hi).2
      have hentry : (gmaMul E u v).entry i i =
          ∑ j : Fin r, E.mulMap i j i (u.entry i j) (v.entry j i) := rfl
      rw [hentry, map_sum, map_sum]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hjB
      have hpj : P j ≠ s := fun h => hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hI (E.mul_mem_reducibilityIdeal P (hpi ▸ hpj.symm) (u.entry i j) (v.entry j i))
    rw [hexpand x y, hexpand y x, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [E.trace_symm i j (x.entry i j) (y.entry j i)]
  · intro hcomm
    rw [reducibilityIdeal_le_iff_blockTraceMod_corner_zero]
    intro i j hij a b
    rw [hcomm (P i) (gmaSingle E i j a) (gmaSingle E j i b)]
    exact blockTraceMod_corner_mul_rev_of_ne E P I hij a b

/-- Multiplicative residual group character $\chi_i : G \to (R / I)^\times$ induced by a
GMA group representation $\rho : G \to E$ modulo $I \supseteq I_{\mathrm{red}}$. -/
@[expose]
def gmaResidualChar {E : GenMatrixAlgebra R r M} {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (I : Ideal R) (hI : E.totalReducibilityIdeal ≤ I)
    (i : Fin r) : G →* (R ⧸ I)ˣ where
  toFun g :=
    { val := diagCharMod E I hI i (ρ.rho g)
      inv := diagCharMod E I hI i (ρ.rho g⁻¹)
      val_inv := by
        rw [← diagCharMod_mul, ← ρ.rho_mul, mul_inv_cancel, ρ.rho_one, diagCharMod_one]
      inv_val := by
        rw [← diagCharMod_mul, ← ρ.rho_mul, inv_mul_cancel, ρ.rho_one, diagCharMod_one] }
  map_one' := Units.ext (by
    change diagCharMod E I hI i (ρ.rho 1) = 1
    rw [ρ.rho_one, diagCharMod_one])
  map_mul' g h := Units.ext (by
    change diagCharMod E I hI i (ρ.rho (g * h)) =
      diagCharMod E I hI i (ρ.rho g) * diagCharMod E I hI i (ρ.rho h)
    rw [ρ.rho_mul, diagCharMod_mul])

@[scoped simp]
theorem coe_gmaResidualChar_apply {E : GenMatrixAlgebra R r M} {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (I : Ideal R) (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) (g : G) :
    ((gmaResidualChar ρ I hI i g : (R ⧸ I)ˣ) : R ⧸ I) = diagCharMod E I hI i (ρ.rho g) := rfl

/-- Quotient functoriality of `gmaResidualChar` along an ideal inclusion $I \le J$. -/
theorem unitsMap_comp_gmaResidualChar {E : GenMatrixAlgebra R r M} {G : Type*} [Group G]
    (ρ : GmaRepHom E G) {I J : Ideal R} (hI : E.totalReducibilityIdeal ≤ I)
    (hIJ : I ≤ J) (i : Fin r) :
    (Units.map (Ideal.Quotient.factor hIJ).toMonoidHom).comp (gmaResidualChar ρ I hI i) =
      gmaResidualChar ρ J (le_trans hI hIJ) i := MonoidHom.ext fun _ => rfl

/-- Residual trace splitting $\mathcal{T}(\rho(g)) \bmod I = \sum_{i=1}^r \chi_i(g)$. -/
theorem mk_gmaTrace_rho_eq_sum_gmaResidualChar {E : GenMatrixAlgebra R r M} {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (I : Ideal R) (hI : E.totalReducibilityIdeal ≤ I) (g : G) :
    Ideal.Quotient.mk I (gmaTrace E (ρ.rho g)) =
      ∑ i : Fin r, ((gmaResidualChar ρ I hI i g : (R ⧸ I)ˣ) : R ⧸ I) :=
  mk_gmaTrace_eq_sum_diagCharMod E I hI (ρ.rho g)

/-- Characteristic-free quadratic determinant splitting for rank-$2$ GMA representations
modulo $I \supseteq I_{\mathrm{red}}$. -/
theorem mk_bilinearDet2_rho_fin2 {G : Type*} [Group G]
    {M₂ : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M₂ i j)] [∀ i j, Module R (M₂ i j)]
    {E₂ : GenMatrixAlgebra R 2 M₂} (ρ : GmaRepHom E₂ G)
    (I : Ideal R) (hI : E₂.totalReducibilityIdeal ≤ I) (g h : G) :
    Ideal.Quotient.mk I
      (gmaTrace E₂ (ρ.rho g) * gmaTrace E₂ (ρ.rho h) - gmaTrace E₂ (ρ.rho (g * h))) =
      ((gmaResidualChar ρ I hI 0 g : (R ⧸ I)ˣ) : R ⧸ I) *
        ((gmaResidualChar ρ I hI 1 h : (R ⧸ I)ˣ) : R ⧸ I) +
      ((gmaResidualChar ρ I hI 1 g : (R ⧸ I)ˣ) : R ⧸ I) *
        ((gmaResidualChar ρ I hI 0 h : (R ⧸ I)ˣ) : R ⧸ I) := by
  rw [map_sub, map_mul, mk_gmaTrace_rho_eq_sum_gmaResidualChar ρ I hI g]
  rw [mk_gmaTrace_rho_eq_sum_gmaResidualChar ρ I hI h]
  rw [mk_gmaTrace_rho_eq_sum_gmaResidualChar ρ I hI (g * h)]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [map_mul (gmaResidualChar ρ I hI 0) g h, Units.val_mul]
  rw [map_mul (gmaResidualChar ρ I hI 1) g h, Units.val_mul]
  ring

end DiagonalAndBlockTraceSplitting

section WitnessesAndSharpness

/-- Valuation-exponent GMA over $R$ with $M_{ij} = R$ and
$\varphi_{ijk}(x, y) = \pi^{m_{ij} + m_{jk} - m_{ik}} x y$ (Bellaiche--Chenevier, Ex. 1.3.4). -/
@[expose]
def expMatrixGma (R : Type*) [CommRing R] {r : ℕ} (π : R) (m : Fin r → Fin r → ℕ)
    (hdiag : ∀ i : Fin r, m i i = 0) (htri : ∀ i j k : Fin r, m i k ≤ m i j + m j k) :
    GenMatrixAlgebra R r (fun _ _ => R) where
  mulMap i j k :=
    { toFun := fun x =>
        { toFun := fun y => π ^ (m i j + m j k - m i k) * (x * y)
          map_add' := fun _ _ => by ring
          map_smul' := fun c y => by
            change π ^ (m i j + m j k - m i k) * (x * (c • y)) =
              c • (π ^ (m i j + m j k - m i k) * (x * y))
            rw [smul_eq_mul, smul_eq_mul, mul_left_comm x c y, mul_left_comm _ c _] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        change π ^ (m i j + m j k - m i k) * ((x₁ + x₂) * y) =
          π ^ (m i j + m j k - m i k) * (x₁ * y) + π ^ (m i j + m j k - m i k) * (x₂ * y)
        ring
      map_smul' := fun c x => LinearMap.ext fun y => by
        change π ^ (m i j + m j k - m i k) * ((c • x) * y) =
          c • (π ^ (m i j + m j k - m i k) * (x * y))
        rw [smul_eq_mul, smul_eq_mul]
        ring }
  diagEquiv _ := LinearEquiv.refl R R
  mul_diag_left i j c x := by
    change π ^ (m i i + m i j - m i j) * (c * x) = c • x
    rw [hdiag i, zero_add, Nat.sub_self, pow_zero, one_mul, smul_eq_mul]
  mul_diag_right i j x c := by
    change π ^ (m i j + m j j - m i j) * (x * c) = c • x
    rw [hdiag j, add_zero, Nat.sub_self, pow_zero, one_mul, smul_eq_mul, mul_comm]
  diagEquiv_mul i a b := by
    change π ^ (m i i + m i i - m i i) * (a * b) = a * b
    rw [hdiag i, Nat.sub_self, pow_zero, one_mul]
  mulMap_assoc i j k l a b c := by
    change π ^ (m i k + m k l - m i l) * (π ^ (m i j + m j k - m i k) * (a * b) * c) =
      π ^ (m i j + m j l - m i l) * (a * (π ^ (m j k + m k l - m j l) * (b * c)))
    have h1 := htri i j k
    have h2 := htri i k l
    have h3 := htri i j l
    have h4 := htri j k l
    have hexp : (m i j + m j k - m i k) + (m i k + m k l - m i l) =
        (m i j + m j l - m i l) + (m j k + m k l - m j l) := by omega
    calc
      π ^ (m i k + m k l - m i l) * (π ^ (m i j + m j k - m i k) * (a * b) * c)
        = π ^ ((m i j + m j k - m i k) + (m i k + m k l - m i l)) * (a * b * c) := by
            rw [pow_add]
            ring
      _ = π ^ ((m i j + m j l - m i l) + (m j k + m k l - m j l)) * (a * b * c) := by rw [hexp]
      _ = π ^ (m i j + m j l - m i l) * (a * (π ^ (m j k + m k l - m j l) * (b * c))) := by
            rw [pow_add]
            ring
  trace_symm i j a b := by
    change π ^ (m i j + m j i - m i i) * (a * b) = π ^ (m j i + m i j - m j j) * (b * a)
    rw [hdiag i, hdiag j, add_comm (m i j) (m j i), mul_comm a b]

/-- Exact pairing ideal formula $I_{ij} = (\pi^{m_{ij} + m_{ji}})$ for `expMatrixGma`. -/
theorem pairIdeal_expMatrixGma (R : Type*) [CommRing R] {r : ℕ} (π : R)
    (m : Fin r → Fin r → ℕ) (hdiag : ∀ i : Fin r, m i i = 0)
    (htri : ∀ i j k : Fin r, m i k ≤ m i j + m j k) (i j : Fin r) :
    (expMatrixGma R π m hdiag htri).pairIdeal i j = Ideal.span {π ^ (m i j + m j i)} := by
  apply le_antisymm
  · rw [(expMatrixGma R π m hdiag htri).pairIdeal_le_iff]
    intro a b
    have hval : (expMatrixGma R π m hdiag htri).diagEquiv i
        ((expMatrixGma R π m hdiag htri).mulMap i j i a b) =
          π ^ (m i j + m j i) * (a * b) := by
      change π ^ (m i j + m j i - m i i) * (a * b) = π ^ (m i j + m j i) * (a * b)
      rw [hdiag i, Nat.sub_zero]
    rw [hval, Ideal.mem_span_singleton]
    exact ⟨a * b, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (expMatrixGma R π m hdiag htri).diagEquiv i
        ((expMatrixGma R π m hdiag htri).mulMap i j i 1 1) = π ^ (m i j + m j i) := by
      change π ^ (m i j + m j i - m i i) * (1 * 1) = π ^ (m i j + m j i)
      rw [hdiag i, Nat.sub_zero, mul_one, mul_one]
    rw [← h1]
    exact (expMatrixGma R π m hdiag htri).mul_mem_pairIdeal i j 1 1

/-- Canonical $2 \times 2$ scalar-pairing GMA over $R$ with pairing scalar $c \in R$. -/
@[expose]
def scalarGma2 (R : Type*) [CommRing R] (c : R) : GenMatrixAlgebra R 2 (fun _ _ => R) :=
  expMatrixGma R c (fun i j => if i.1 = 0 ∧ j.1 = 1 then 1 else 0)
    (fun i => by fin_cases i <;> rfl)
    (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp <;> omega)

/-- The total reducibility ideal of `scalarGma2 R c` equals $(c)$. -/
@[scoped simp]
theorem totalReducibilityIdeal_scalarGma2 (R : Type*) [CommRing R] (c : R) :
    (scalarGma2 R c).totalReducibilityIdeal = Ideal.span {c} := by
  rw [(scalarGma2 R c).totalReducibilityIdeal_fin2]
  unfold scalarGma2
  rw [pairIdeal_expMatrixGma]
  have hexp : (if (0 : Fin 2).1 = 0 ∧ (1 : Fin 2).1 = 1 then 1 else 0) +
      (if (1 : Fin 2).1 = 0 ∧ (0 : Fin 2).1 = 1 then 1 else 0) = 1 := rfl
  rw [hexp, pow_one]

/-- Explicit $3 \times 3$ exponent matrix giving $I_{01} = I_{02} = (\pi^2)$, $I_{12} = (\pi)$. -/
@[expose]
def layeredExp3 (i j : Fin 3) : ℕ :=
  if i.1 = j.1 then 0 else if i.1 = 2 ∧ j.1 = 1 then 0 else 1

/-- Explicit $3 \times 3$ GMA over $R$ with $I_{\{0\}\sqcup\{1,2\}} = (\pi^2)$ and
$I_{\mathrm{red}} = (\pi)$. -/
@[expose]
def layeredGma3 (R : Type*) [CommRing R] (π : R) : GenMatrixAlgebra R 3 (fun _ _ => R) :=
  expMatrixGma R π layeredExp3
    (fun i => by fin_cases i <;> rfl)
    (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [layeredExp3] <;> omega)

/-- The $(1 + 2)$ partial reducibility ideal of `layeredGma3 R π` isolating `0` is $(\pi^2)$. -/
theorem reducibilityIdeal_layeredGma3_zero (R : Type*) [CommRing R] (π : R) :
    (layeredGma3 R π).reducibilityIdeal (fin3BlockSplit 0) = Ideal.span {π ^ 2} := by
  rw [(layeredGma3 R π).reducibilityIdeal_fin3BlockSplit_zero]
  unfold layeredGma3
  rw [pairIdeal_expMatrixGma, pairIdeal_expMatrixGma]
  have h01 : layeredExp3 0 1 + layeredExp3 1 0 = 2 := rfl
  have h02 : layeredExp3 0 2 + layeredExp3 2 0 = 2 := rfl
  rw [h01, h02, sup_idem]

/-- The $(1 + 1 + 1)$ total reducibility ideal of `layeredGma3 R π` equals $(\pi)$. -/
theorem totalReducibilityIdeal_layeredGma3 (R : Type*) [CommRing R] (π : R) :
    (layeredGma3 R π).totalReducibilityIdeal = Ideal.span {π} := by
  rw [(layeredGma3 R π).totalReducibilityIdeal_fin3]
  unfold layeredGma3
  rw [pairIdeal_expMatrixGma, pairIdeal_expMatrixGma, pairIdeal_expMatrixGma]
  have h01 : layeredExp3 0 1 + layeredExp3 1 0 = 2 := rfl
  have h02 : layeredExp3 0 2 + layeredExp3 2 0 = 2 := rfl
  have h12 : layeredExp3 1 2 + layeredExp3 2 1 = 1 := rfl
  rw [h01, h02, h12, sup_idem, pow_one, sup_eq_right]
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨π, sq π⟩

private lemma zmod_cube_sq_ne_zero {p : ℕ} (hp : 2 ≤ p) : ((p : ZMod (p ^ 3)) ^ 2) ≠ 0 := by
  rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
  have hpos : 0 < p ^ 2 := by positivity
  have hlt : p ^ 2 < p ^ 3 := by
    calc
      p ^ 2 = p ^ 2 * 1 := (mul_one (p ^ 2)).symm
      _ < p ^ 2 * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ = p ^ 3 := by ring
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

/-- Witness 1 ($3 \times 3$ GMA over $\mathbb{Z}/p^3\mathbb{Z}$): for every $p \ge 2$,
`layeredGma3 (ZMod (p ^ 3)) p` has $\bot < I_{\{0\}\sqcup\{1,2\}} < I_{\mathrm{red}} < \top$. -/
theorem zmodCubeGma3_strict_filtration {p : ℕ} (hp : 2 ≤ p) :
    let E := layeredGma3 (ZMod (p ^ 3)) (p : ZMod (p ^ 3))
    E.reducibilityIdeal (fun _ : Fin 3 => (0 : Fin 1)) = ⊥ ∧
      ⊥ < E.reducibilityIdeal (fin3BlockSplit 0) ∧
      E.reducibilityIdeal (fin3BlockSplit 0) < E.totalReducibilityIdeal ∧
      E.totalReducibilityIdeal < ⊤ := by
  dsimp only
  let π : ZMod (p ^ 3) := (p : ZMod (p ^ 3))
  have hπ2 : π ^ 2 ≠ 0 := zmod_cube_sq_ne_zero hp
  have hπ3 : π ^ 3 = 0 := by
    change ((p : ZMod (p ^ 3)) ^ 3) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self (p ^ 3)]
  refine ⟨(layeredGma3 (ZMod (p ^ 3)) π).reducibilityIdeal_const 0, ?_, ?_, ?_⟩
  · rw [reducibilityIdeal_layeredGma3_zero, bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hπ2
  · rw [reducibilityIdeal_layeredGma3_zero, totalReducibilityIdeal_layeredGma3]
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr
      ((Ideal.mem_span_singleton).mpr ⟨π, sq π⟩)) (fun hle => ?_)
    rcases (Ideal.mem_span_singleton).mp ((Ideal.span_singleton_le_iff_mem _).mp hle) with ⟨k, hk⟩
    have hmul : π * π = π * (π ^ 2 * k) := congrArg (π * ·) hk
    have hcube : π * (π ^ 2 * k) = π ^ 3 * k := by ring
    rw [← sq, hcube, hπ3, zero_mul] at hmul
    exact hπ2 hmul
  · rw [totalReducibilityIdeal_layeredGma3, lt_top_iff_ne_top, ne_eq, Ideal.eq_top_iff_one]
    intro h1
    rcases (Ideal.mem_span_singleton).mp h1 with ⟨k, hk⟩
    have hmul : π ^ 2 * 1 = π ^ 2 * (π * k) := congrArg (π ^ 2 * ·) hk
    have hcube : π ^ 2 * (π * k) = π ^ 3 * k := by ring
    rw [mul_one, hcube, hπ3, zero_mul] at hmul
    exact hπ2 hmul

private lemma int_mul_ne_one_of_ge_two {p k : ℤ} (hp : 2 ≤ p) : p * k ≠ 1 := by
  intro hk
  by_cases hpos : 0 < k
  · have hge2 : 2 ≤ p * k := by
      calc
        2 = 2 * 1 := by ring
        _ ≤ p * k := Int.mul_le_mul hp hpos (by omega) (by omega)
    omega
  · have hnp : p * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (not_lt.mp hpos)
    omega

/-- Witness 2 ($3 \times 3$ GMA over $\mathbb{Z}$): for every integer $p \ge 2$,
`layeredGma3 ℤ p` has strictly nested ideals $\bot < (p^2\mathbb{Z}) < (p\mathbb{Z}) < \top$. -/
theorem intGma3_strict_filtration {p : ℤ} (hp : 2 ≤ p) :
    let E := layeredGma3 ℤ p
    ⊥ < E.reducibilityIdeal (fin3BlockSplit 0) ∧
      E.reducibilityIdeal (fin3BlockSplit 0) < E.totalReducibilityIdeal ∧
      E.totalReducibilityIdeal < ⊤ := by
  dsimp only
  rw [reducibilityIdeal_layeredGma3_zero, totalReducibilityIdeal_layeredGma3]
  refine ⟨?_, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
    positivity
  · refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr
      ((Ideal.mem_span_singleton).mpr ⟨p, sq p⟩)) (fun hle => ?_)
    rcases (Ideal.mem_span_singleton).mp ((Ideal.span_singleton_le_iff_mem _).mp hle) with ⟨k, hk⟩
    have h1 : p * (1 - p * k) = 0 := by
      calc p * (1 - p * k) = p - p ^ 2 * k := by ring
        _ = 0 := sub_eq_zero.mpr hk
    rcases mul_eq_zero.mp h1 with hp0 | hpk
    · omega
    · exact int_mul_ne_one_of_ge_two hp (sub_eq_zero.mp hpk).symm
  · rw [lt_top_iff_ne_top, ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact fun ⟨k, hk⟩ => int_mul_ne_one_of_ge_two hp hk.symm

/-- Entrywise $2 \times 2$ extensionality criterion for elements of a rank-$2$ GMA. -/
theorem gmaElem2_ext {R' : Type*} [CommRing R']
    {M' : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M' i j)] [∀ i j, Module R' (M' i j)]
    {E' : GenMatrixAlgebra R' 2 M'} {x y : GmaElem E'}
    (h00 : x.entry 0 0 = y.entry 0 0) (h01 : x.entry 0 1 = y.entry 0 1)
    (h10 : x.entry 1 0 = y.entry 1 0) (h11 : x.entry 1 1 = y.entry 1 1) : x = y := by
  ext i j
  rcases fin2_eq_or i with rfl | rfl
  · rcases fin2_eq_or j with rfl | rfl
    · exact h00
    · exact h01
  · rcases fin2_eq_or j with rfl | rfl
    · exact h10
    · exact h11

private lemma scalarGma2_mul_entry {R' : Type*} [CommRing R'] (c : R')
    (x y : GmaElem (scalarGma2 R' c)) (a b : Fin 2) :
    (gmaMul (scalarGma2 R' c) x y).entry a b =
      (scalarGma2 R' c).mulMap a 0 b (x.entry a 0) (y.entry 0 b) +
        (scalarGma2 R' c).mulMap a 1 b (x.entry a 1) (y.entry 1 b) :=
  Fin.sum_univ_two fun k => (scalarGma2 R' c).mulMap a k b (x.entry a k) (y.entry k b)

/-- Upper-triangular $2 \times 2$ element $\begin{pmatrix} d_0 & n \\ 0 & d_1 \end{pmatrix}$
in `scalarGma2 R' c`. -/
@[expose]
def scalarGma2Upper (R' : Type*) [CommRing R'] (c d₀ d₁ n : R') : GmaElem (scalarGma2 R' c) :=
  { entry := fun i j =>
      if i = 0 ∧ j = 0 then d₀ else if i = 0 ∧ j = 1 then n else if i = 1 ∧ j = 1 then d₁ else 0 }

/-- Multiplication law for upper-triangular elements in `scalarGma2 R' c`. -/
theorem scalarGma2Upper_mul (R' : Type*) [CommRing R'] (c a₀ a₁ n₁ b₀ b₁ n₂ : R') :
    gmaMul (scalarGma2 R' c) (scalarGma2Upper R' c a₀ a₁ n₁) (scalarGma2Upper R' c b₀ b₁ n₂) =
      scalarGma2Upper R' c (a₀ * b₀) (a₁ * b₁) (a₀ * n₂ + n₁ * b₁) :=
  gmaElem2_ext
    (by
      rw [scalarGma2_mul_entry]
      change c ^ 0 * (a₀ * b₀) + c ^ 1 * (n₁ * 0) = a₀ * b₀
      ring)
    (by
      rw [scalarGma2_mul_entry]
      change c ^ 0 * (a₀ * n₂) + c ^ 0 * (n₁ * b₁) = a₀ * n₂ + n₁ * b₁
      ring)
    (by
      rw [scalarGma2_mul_entry]
      change c ^ 0 * (0 * b₀) + c ^ 0 * (a₁ * 0) = 0
      ring)
    (by
      rw [scalarGma2_mul_entry]
      change c ^ 1 * (0 * n₂) + c ^ 0 * (a₁ * b₁) = a₁ * b₁
      ring)

/-- Witness 3 (Residually multiplicity-free $2 \times 2$ GMA representation over
$\mathbb{Z}/p^3\mathbb{Z}$): diagonal unit representation $u \mapsto \mathrm{diag}(u, 1)$. -/
@[expose]
def zmodCubeDiagRep (p : ℕ) :
    GmaRepHom (scalarGma2 (ZMod (p ^ 3)) (p : ZMod (p ^ 3))) (ZMod (p ^ 3))ˣ where
  rho u := scalarGma2Upper (ZMod (p ^ 3)) (p : ZMod (p ^ 3)) (u : ZMod (p ^ 3)) 1 0
  rho_one := gmaElem2_ext Units.val_one rfl rfl rfl
  rho_mul u v := by
    rw [scalarGma2Upper_mul, Units.val_mul, mul_one, mul_zero, zero_mul, add_zero]

/-- Over $\mathbb{Z}/27\mathbb{Z}$ ($p = 3$), `zmodCubeDiagRep 3` has proper non-zero
reducibility ideal $(3)$ and distinct residual characters $\chi_0 \ne \chi_1$. -/
theorem zmodCubeDiagRep_multiplicity_free_mod3 :
    let E := scalarGma2 (ZMod 27) (3 : ZMod 27)
    E.totalReducibilityIdeal = Ideal.span {(3 : ZMod 27)} ∧
      gmaResidualChar (zmodCubeDiagRep 3) E.totalReducibilityIdeal le_rfl 0 ≠
        gmaResidualChar (zmodCubeDiagRep 3) E.totalReducibilityIdeal le_rfl 1 := by
  dsimp only
  let E := scalarGma2 (ZMod 27) (3 : ZMod 27)
  refine ⟨totalReducibilityIdeal_scalarGma2 (ZMod 27) (3 : ZMod 27), fun hchar => ?_⟩
  let u : (ZMod 27)ˣ := Units.mkOfMulEqOne (-1) (-1) (by ring)
  have heval : Ideal.Quotient.mk E.totalReducibilityIdeal (-1 : ZMod 27) =
      Ideal.Quotient.mk E.totalReducibilityIdeal (1 : ZMod 27) :=
    congrArg (fun χ : (ZMod 27)ˣ →* (ZMod 27 ⧸ E.totalReducibilityIdeal)ˣ =>
      ((χ u : (ZMod 27 ⧸ E.totalReducibilityIdeal)ˣ) : ZMod 27 ⧸ E.totalReducibilityIdeal)) hchar
  have hsub : Ideal.Quotient.mk E.totalReducibilityIdeal ((-1 : ZMod 27) - 1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact heval
  rw [Ideal.Quotient.eq_zero_iff_mem, totalReducibilityIdeal_scalarGma2] at hsub
  rcases Ideal.mem_span_singleton.mp hsub with ⟨k, hk⟩
  have hmul : (9 : ZMod 27) * ((-1 : ZMod 27) - 1) = (9 : ZMod 27) * (3 * k) :=
    congrArg ((9 : ZMod 27) * ·) hk
  have hzero : (9 : ZMod 27) * (3 * k) = ((27 : ℕ) : ZMod 27) * k := by
    norm_num
    ring
  rw [ZMod.natCast_self 27, zero_mul] at hzero
  rw [hzero] at hmul
  exact absurd (show (9 : ℕ) = 0 from congrArg ZMod.val hmul) (by omega)

/-- Non-diagonal upper-triangular $2 \times 2$ GMA representation of
$G = \mathrm{Multiplicative}\,\mathbb{Z}$ into `scalarGma2 ℤ 0`. -/
@[expose]
def upperTriGmaRep : GmaRepHom (scalarGma2 ℤ 0) (Multiplicative ℤ) where
  rho g := scalarGma2Upper ℤ 0 1 1 (Multiplicative.toAdd g)
  rho_one := gmaElem2_ext rfl rfl rfl rfl
  rho_mul g h := by
    rw [scalarGma2Upper_mul, mul_one]
    apply congrArg (scalarGma2Upper ℤ 0 1 1)
    change Multiplicative.toAdd g + Multiplicative.toAdd h =
      1 * Multiplicative.toAdd h + Multiplicative.toAdd g * 1
    ring

/-- Upper-right corner cocycle $g \mapsto \mathrm{toAdd}(g)$ extracted from
`upperTriGmaRep`, lying in $Z^1(\mathrm{Multiplicative}\,\mathbb{Z}, \mathbb{Z}(1))$. -/
@[expose]
def upperTriCornerCocycle : TwistedCocycle ℤ (Multiplicative ℤ) ℤ 1 :=
  ⟨fun g => (upperTriGmaRep.rho g).entry 0 1, fun g h => by
    change Multiplicative.toAdd g + Multiplicative.toAdd h =
      (((1 : (Multiplicative ℤ) →* ℤˣ) g : ℤˣ) : ℤ) • Multiplicative.toAdd h +
        Multiplicative.toAdd g
    rw [MonoidHom.one_apply, Units.val_one, one_smul, add_comm]⟩

/-- Sharpness Counterexample Theorem: `upperTriGmaRep` has $I_{\mathrm{red}} = \bot$ and
constant trace $2$, yet has non-zero off-diagonal entries and a non-zero class in
`TwistedH1 ℤ (Multiplicative ℤ) ℤ 1` (Remark 1.5.4). -/
theorem upperTriGmaRep_sharpness :
    (scalarGma2 ℤ 0).totalReducibilityIdeal = ⊥ ∧
      (∀ g : Multiplicative ℤ, gmaTrace (scalarGma2 ℤ 0) (upperTriGmaRep.rho g) = 2) ∧
      (upperTriGmaRep.rho (Multiplicative.ofAdd 1)).entry 0 1 = 1 ∧
      mkTwistedH1 (N := ℤ) (1 : Multiplicative ℤ →* ℤˣ) upperTriCornerCocycle ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalReducibilityIdeal_scalarGma2, Ideal.span_singleton_eq_bot]
  · intro g
    have htr : gmaTrace (scalarGma2 ℤ 0) (upperTriGmaRep.rho g) =
        (scalarGma2 ℤ 0).diagEquiv 0 ((upperTriGmaRep.rho g).entry 0 0) +
          (scalarGma2 ℤ 0).diagEquiv 1 ((upperTriGmaRep.rho g).entry 1 1) :=
      Fin.sum_univ_two fun k =>
        (scalarGma2 ℤ 0).diagEquiv k ((upperTriGmaRep.rho g).entry k k)
    rw [htr]
    change (1 : ℤ) + 1 = 2
    norm_num
  · rfl
  · intro hzero
    rcases (Submodule.Quotient.mk_eq_zero _).mp hzero with ⟨n, hn⟩
    have heval :
        (coboundaryMap ℤ (Multiplicative ℤ) ℤ 1 n).1 (Multiplicative.ofAdd 1) =
          upperTriCornerCocycle.1 (Multiplicative.ofAdd 1) :=
      congrArg (fun c : TwistedCocycle ℤ (Multiplicative ℤ) ℤ 1 =>
        c.1 (Multiplicative.ofAdd 1)) hn
    have hlhs : (coboundaryMap ℤ (Multiplicative ℤ) ℤ 1 n).1 (Multiplicative.ofAdd 1) = 0 := by
      change ((((1 : Multiplicative ℤ →* ℤˣ) (Multiplicative.ofAdd 1) : ℤˣ) : ℤ) - 1) • n = 0
      rw [MonoidHom.one_apply, Units.val_one, sub_self, zero_smul]
    have hrhs : upperTriCornerCocycle.1 (Multiplicative.ofAdd 1) = 1 := rfl
    rw [hlhs, hrhs] at heval
    omega

end WitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
