module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Subset-Indexed Excess Virtual Classes, Fulton Leg Decompositions, and Weil-Divisor Degrees

This module develops subset-indexed excess Chern factors, cycle digests, and virtual fundamental
classes over commutative semirings (`ExcessIntersection.excessChernFactor`,
`ExcessIntersection.subsetCycleDigest`, `ExcessIntersection.excessVirtualClass`), the recursive
leg-peeling decomposition along `ExcessIntersection.finsetSuccEquivSum`, Fulton's singleton leg
decomposition mixin (`ExcessIntersection.IsFultonLegDecomposed`), multilinear factorized virtual
class expansions, and canonical specialization to weighted degrees of integral Weil divisors
(`TauCeti.AlgebraicGeometry.WeilDivisor`, `WeilDivisor.weightedDegree`, and
`WeilDivisor.OrderSystem`), including linear-equivalence descent and effectiveness positivity.

## Main declarations

- `ExcessIntersection.finsetSuccEquivSum`: canonical bijection decomposing
  $\mathcal{P}(\{0, \dots, r\})$ into subsets not containing $0$ and subsets containing $0$.
- `ExcessIntersection.excessChernFactor`, `ExcessIntersection.subsetCycleDigest`,
  `ExcessIntersection.excessVirtualClass`: complement Chern product $\prod_{k \notin I} c_k$,
  subset cycle digest $(\prod_{k \notin I} c_k) Z_I$, and total subset virtual class
  $\sum_{I \subseteq \{0, \dots, r - 1\}} (\prod_{k \notin I} c_k) Z_I$, with ring homomorphism
  pushforward (`ExcessIntersection.map_excessVirtualClass`) and recursive leg-peeling
  (`ExcessIntersection.excessVirtualClass_succ`).
- `ExcessIntersection.IsFultonLegDecomposed`, `ExcessIntersection.excessVirtualClass_zero_eq_one`,
  `ExcessIntersection.excessVirtualClass_one_eq_totalLeg`,
  `ExcessIntersection.excessVirtualClass_factorized`: Fulton's singleton leg decomposition mixin
  ($Z_\emptyset = 1$ and $t_k = Z_{\{k\}} + c_k$), low-leg normalizations, and multilinear product
  expansion $\prod_{k = 0}^{r - 1} (z_k + c_k)$.
- `ExcessIntersection.weilDivisorVirtualClass`,
  `ExcessIntersection.weilDivisorVirtualClass_eq_prod_weightedDegree_add`,
  `ExcessIntersection.weilDivisorVirtualClass_congr_of_linearlyEquivalent`,
  `ExcessIntersection.weilDivisorVirtualClass_nonneg`: canonical $\mathbb{Z}$-valued virtual class
  attached to $r$ excess and transverse integral Weil divisors under `WeilDivisor.weightedDegree`,
  invariance under legwise linear equivalence in `WeilDivisor.OrderSystem`, and nonnegativity on
  effective divisors.
-/

@[expose] public section

namespace ExcessIntersection

open TauCeti.AlgebraicGeometry

section SubsetPartitionEquiv

/-- Canonical equivalence decomposing subsets of $\{0, \dots, r\}$ into subsets not containing $0$
and subsets containing $0$. -/
def finsetSuccEquivSum (r : ℕ) :
    (Finset (Fin r) ⊕ Finset (Fin r)) ≃ Finset (Fin (r + 1)) where
  toFun
    | Sum.inl J => J.map ⟨Fin.succ, Fin.succ_injective r⟩
    | Sum.inr J => insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩)
  invFun I :=
    if (0 : Fin (r + 1)) ∈ I then
      Sum.inr (Finset.univ.filter fun k : Fin r ↦ k.succ ∈ I)
    else
      Sum.inl (Finset.univ.filter fun k : Fin r ↦ k.succ ∈ I)
  left_inv x := by
    cases x with
    | inl J =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false,
        exists_false, ite_false]
      congr 1
      ext k
      simp
    | inr J =>
      simp only [Finset.mem_insert_self, ite_true]
      congr 1
      ext k
      simp [Fin.succ_ne_zero]
  right_inv I := by
    by_cases h0 : (0 : Fin (r + 1)) ∈ I
    · simp only [h0, ite_true]
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ k => simp
    · simp only [h0, ite_false]
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ k => simp

/-- Evaluating `ExcessIntersection.finsetSuccEquivSum` on `Sum.inl` embeds $J$ via `Fin.succ`. -/
@[simp, grind =]
lemma finsetSuccEquivSum_inl (r : ℕ) (J : Finset (Fin r)) :
    finsetSuccEquivSum r (Sum.inl J) = J.map ⟨Fin.succ, Fin.succ_injective r⟩ :=
  rfl

/-- Evaluating `ExcessIntersection.finsetSuccEquivSum` on `Sum.inr` inserts $0$ into the
`Fin.succ`-image of $J$. -/
@[simp, grind =]
lemma finsetSuccEquivSum_inr (r : ℕ) (J : Finset (Fin r)) :
    finsetSuccEquivSum r (Sum.inr J) = insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩) :=
  rfl

/-- Inverse evaluation of `ExcessIntersection.finsetSuccEquivSum` classifying
$I \subseteq \{0, \dots, r\}$ by membership of $0$. -/
@[simp, grind =]
lemma finsetSuccEquivSum_symm_apply (r : ℕ) (I : Finset (Fin (r + 1))) :
    (finsetSuccEquivSum r).symm I =
      if (0 : Fin (r + 1)) ∈ I then
        Sum.inr (Finset.univ.filter fun k : Fin r ↦ k.succ ∈ I)
      else
        Sum.inl (Finset.univ.filter fun k : Fin r ↦ k.succ ∈ I) :=
  rfl

/-- Absent-$0$ restriction $Z^{(0)}_J = Z_{\mathrm{succ}(J)}$ of an $(r + 1)$-leg subset family to
subsets of the remaining $r$ legs. -/
def restrictBaseCycleAbsent {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α)
    (J : Finset (Fin r)) : α :=
  Z (J.map ⟨Fin.succ, Fin.succ_injective r⟩)

/-- Definitional unfolding of `ExcessIntersection.restrictBaseCycleAbsent`. -/
lemma restrictBaseCycleAbsent_def {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α) :
    restrictBaseCycleAbsent Z = fun J ↦ Z (J.map ⟨Fin.succ, Fin.succ_injective r⟩) :=
  rfl

/-- Evaluation of `ExcessIntersection.restrictBaseCycleAbsent` at a subset $J \subseteq
\{0, \dots, r - 1\}$. -/
@[simp, grind =]
lemma restrictBaseCycleAbsent_apply {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α)
    (J : Finset (Fin r)) :
    restrictBaseCycleAbsent Z J = Z (J.map ⟨Fin.succ, Fin.succ_injective r⟩) :=
  rfl

/-- Present-$0$ restriction $Z^{(1)}_J = Z_{\{0\} \cup \mathrm{succ}(J)}$ of an $(r + 1)$-leg
subset family to subsets containing leg $0$. -/
def restrictBaseCyclePresent {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α)
    (J : Finset (Fin r)) : α :=
  Z (insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩))

/-- Definitional unfolding of `ExcessIntersection.restrictBaseCyclePresent`. -/
lemma restrictBaseCyclePresent_def {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α) :
    restrictBaseCyclePresent Z =
      fun J ↦ Z (insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩)) :=
  rfl

/-- Evaluation of `ExcessIntersection.restrictBaseCyclePresent` at a subset $J \subseteq
\{0, \dots, r - 1\}$. -/
@[simp, grind =]
lemma restrictBaseCyclePresent_apply {r : ℕ} {α : Type*} (Z : Finset (Fin (r + 1)) → α)
    (J : Finset (Fin r)) :
    restrictBaseCyclePresent Z J = Z (insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩)) :=
  rfl

end SubsetPartitionEquiv

section ExcessVirtualClassAndFultonDecomposition

open Finset

variable {r : ℕ} {R : Type*} [CommSemiring R]

/-- Complement excess Chern product $C(c, I) = \prod_{k \notin I} c_k \in R$ attached to legwise
Chern factors $c : \mathrm{Fin}\,r \to R$ and a subset $I \subseteq \{0, \dots, r - 1\}$. -/
def excessChernFactor (c : Fin r → R) (I : Finset (Fin r)) : R :=
  ∏ k ∈ Finset.univ \ I, c k

/-- Definitional unfolding of `ExcessIntersection.excessChernFactor`. -/
lemma excessChernFactor_def (c : Fin r → R) :
    excessChernFactor c = fun I ↦ ∏ k ∈ Finset.univ \ I, c k :=
  rfl

/-- Evaluation of `ExcessIntersection.excessChernFactor` at a leg subset $I$. -/
@[simp, grind =]
lemma excessChernFactor_apply (c : Fin r → R) (I : Finset (Fin r)) :
    excessChernFactor c I = ∏ k ∈ Finset.univ \ I, c k :=
  rfl

/-- On the full leg set `Finset.univ`, `ExcessIntersection.excessChernFactor` equals $1$. -/
lemma excessChernFactor_univ (c : Fin r → R) :
    excessChernFactor c Finset.univ = 1 := by
  simp

/-- On the empty leg subset $\emptyset$, `ExcessIntersection.excessChernFactor` is the full product
$\prod_{k : \mathrm{Fin}\,r} c_k$. -/
lemma excessChernFactor_empty (c : Fin r → R) :
    excessChernFactor c ∅ = ∏ k : Fin r, c k := by
  simp

/-- Cycle digest contribution $\Delta(c, Z, I) = \left(\prod_{k \notin I} c_k\right) \cdot Z_I$
associated to legwise Chern factors $c : \mathrm{Fin}\,r \to R$, refined transverse base cycles
$Z : \mathrm{Finset}(\mathrm{Fin}\,r) \to R$, and $I \subseteq \{0, \dots, r - 1\}$. -/
def subsetCycleDigest (c : Fin r → R) (Z : Finset (Fin r) → R) (I : Finset (Fin r)) : R :=
  excessChernFactor c I * Z I

/-- Definitional unfolding of `ExcessIntersection.subsetCycleDigest`. -/
lemma subsetCycleDigest_def (c : Fin r → R) (Z : Finset (Fin r) → R) :
    subsetCycleDigest c Z = fun I ↦ excessChernFactor c I * Z I :=
  rfl

/-- Evaluation of `ExcessIntersection.subsetCycleDigest` at a leg subset $I$. -/
@[simp, grind =]
lemma subsetCycleDigest_apply (c : Fin r → R) (Z : Finset (Fin r) → R) (I : Finset (Fin r)) :
    subsetCycleDigest c Z I = excessChernFactor c I * Z I :=
  rfl

/-- Subset-indexed excess virtual class
$[c, Z]^{\mathrm{vir}} = \sum_{I \subseteq \{0, \dots, r - 1\}}
\left(\prod_{k \notin I} c_k\right) Z_I \in R$. -/
def excessVirtualClass (c : Fin r → R) (Z : Finset (Fin r) → R) : R :=
  ∑ I : Finset (Fin r), subsetCycleDigest c Z I

/-- Definitional unfolding of `ExcessIntersection.excessVirtualClass`. -/
lemma excessVirtualClass_def (c : Fin r → R) :
    excessVirtualClass c = fun Z ↦ ∑ I : Finset (Fin r), subsetCycleDigest c Z I :=
  rfl

/-- Evaluation of `ExcessIntersection.excessVirtualClass` as the sum of cycle digests over all leg
subsets $I \subseteq \{0, \dots, r - 1\}$. -/
@[simp, grind =]
lemma excessVirtualClass_apply (c : Fin r → R) (Z : Finset (Fin r) → R) :
    excessVirtualClass c Z = ∑ I : Finset (Fin r), subsetCycleDigest c Z I :=
  rfl

/-- For $r = 0$ legs, `ExcessIntersection.excessVirtualClass` evaluates to the ambient base cycle
$Z_\emptyset$. -/
lemma excessVirtualClass_zero (c : Fin 0 → R) (Z : Finset (Fin 0) → R) :
    excessVirtualClass c Z = Z ∅ := by
  rw [excessVirtualClass_apply, Finset.univ_unique, Finset.sum_singleton, subsetCycleDigest_apply,
    excessChernFactor_apply]
  have hdefault : (default : Finset (Fin 0)) = ∅ := rfl
  rw [hdefault, Finset.sdiff_empty, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

/-- Applying a ring homomorphism $f : R \to+* S$ commutes with
`ExcessIntersection.excessChernFactor`. -/
lemma map_excessChernFactor {S : Type*} [CommSemiring S] (f : R →+* S) (c : Fin r → R)
    (I : Finset (Fin r)) :
    f (excessChernFactor c I) = excessChernFactor (f ∘ c) I := by
  simp [Function.comp_def]

/-- Applying a ring homomorphism $f : R \to+* S$ commutes with
`ExcessIntersection.subsetCycleDigest`. -/
lemma map_subsetCycleDigest {S : Type*} [CommSemiring S] (f : R →+* S) (c : Fin r → R)
    (Z : Finset (Fin r) → R) (I : Finset (Fin r)) :
    f (subsetCycleDigest c Z I) = subsetCycleDigest (f ∘ c) (f ∘ Z) I := by
  simp [map_mul]

/-- Applying a ring homomorphism $f : R \to+* S$ commutes with
`ExcessIntersection.excessVirtualClass`. -/
theorem map_excessVirtualClass {S : Type*} [CommSemiring S] (f : R →+* S) (c : Fin r → R)
    (Z : Finset (Fin r) → R) :
    f (excessVirtualClass c Z) = excessVirtualClass (f ∘ c) (f ∘ Z) := by
  rw [excessVirtualClass_apply, excessVirtualClass_apply, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ map_subsetCycleDigest f c Z I

/-- For $c : \mathrm{Fin}(r + 1) \to R$ and $J \subseteq \{0, \dots, r - 1\}$,
`ExcessIntersection.excessChernFactor` on $\mathrm{succ}(J)$ factors out $c_0$ times the
`Fin.succ`-shifted Chern product at $J$. -/
lemma excessChernFactor_map_succ (c : Fin (r + 1) → R) (J : Finset (Fin r)) :
    excessChernFactor c (J.map ⟨Fin.succ, Fin.succ_injective r⟩) =
      c 0 * excessChernFactor (c ∘ Fin.succ) J := by
  have heq : Finset.univ \ J.map ⟨Fin.succ, Fin.succ_injective r⟩ =
      insert (0 : Fin (r + 1)) ((Finset.univ \ J).map ⟨Fin.succ, Fin.succ_injective r⟩) := by
    ext x
    cases x using Fin.cases <;> simp
  rw [excessChernFactor_apply, heq, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

/-- For $c : \mathrm{Fin}(r + 1) \to R$ and $J \subseteq \{0, \dots, r - 1\}$,
`ExcessIntersection.excessChernFactor` on $\{0\} \cup \mathrm{succ}(J)$ coincides with the
`Fin.succ`-shifted Chern product at $J$. -/
lemma excessChernFactor_insert_zero_map_succ (c : Fin (r + 1) → R) (J : Finset (Fin r)) :
    excessChernFactor c (insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩)) =
      excessChernFactor (c ∘ Fin.succ) J := by
  have heq : Finset.univ \ insert 0 (J.map ⟨Fin.succ, Fin.succ_injective r⟩) =
      (Finset.univ \ J).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
    ext x
    cases x using Fin.cases <;> simp
  rw [excessChernFactor_apply, heq, Finset.prod_map]
  rfl

/-- Recursive leg-peeling decomposition of `ExcessIntersection.excessVirtualClass` for $(r + 1)$
legs according to whether $0 \in \{0, \dots, r\}$ lies in the subset $I$. -/
theorem excessVirtualClass_succ (c : Fin (r + 1) → R) (Z : Finset (Fin (r + 1)) → R) :
    excessVirtualClass c Z =
      c 0 * excessVirtualClass (c ∘ Fin.succ) (restrictBaseCycleAbsent Z) +
        excessVirtualClass (c ∘ Fin.succ) (restrictBaseCyclePresent Z) := by
  rw [excessVirtualClass_apply, ← Equiv.sum_comp (finsetSuccEquivSum r), Fintype.sum_sum_type]
  congr 1
  · rw [excessVirtualClass_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [finsetSuccEquivSum_inl, subsetCycleDigest_apply, subsetCycleDigest_apply,
      excessChernFactor_map_succ, restrictBaseCycleAbsent_apply, mul_assoc]
  · rw [excessVirtualClass_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [finsetSuccEquivSum_inr, subsetCycleDigest_apply, subsetCycleDigest_apply,
      excessChernFactor_insert_zero_map_succ, restrictBaseCyclePresent_apply]

/-- Fulton's singleton leg-decomposition relation on local excess Chern factors
$c : \mathrm{Fin}\,r \to R$, total pullback leg classes $t : \mathrm{Fin}\,r \to R$, and refined
transverse base cycles $Z : \mathrm{Finset}(\mathrm{Fin}\,r) \to R$: the empty subset carries the
unit ambient class $Z_\emptyset = 1$ and each total leg class decomposes as
$t_k = Z_{\{k\}} + c_k$. -/
class IsFultonLegDecomposed (c t : Fin r → R) (Z : Finset (Fin r) → R) : Prop where
  /-- Unit ambient normalization $Z_\emptyset = 1$. -/
  base_empty : Z ∅ = 1
  /-- Singleton leg decomposition $t_k = Z_{\{k\}} + c_k$ for all $k \in \mathrm{Fin}\,r$. -/
  total_eq : ∀ k : Fin r, t k = Z {k} + c k

/-- Characterization of `ExcessIntersection.IsFultonLegDecomposed` by $Z_\emptyset = 1$ and the
singleton leg identities $t_k = Z_{\{k\}} + c_k$. -/
@[simp, grind =]
lemma isFultonLegDecomposed_iff {c t : Fin r → R} {Z : Finset (Fin r) → R} :
    IsFultonLegDecomposed c t Z ↔
      Z ∅ = 1 ∧ ∀ k : Fin r, t k = Z {k} + c k :=
  ⟨fun h ↦ ⟨h.base_empty, h.total_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Ring homomorphisms preserve `ExcessIntersection.IsFultonLegDecomposed`. -/
lemma IsFultonLegDecomposed.map {S : Type*} [CommSemiring S] {c t : Fin r → R}
    {Z : Finset (Fin r) → R} (h : IsFultonLegDecomposed c t Z) (f : R →+* S) :
    IsFultonLegDecomposed (f ∘ c) (f ∘ t) (f ∘ Z) where
  base_empty := by simp [h.base_empty]
  total_eq k := by simp [h.total_eq k]

/-- Absent-$0$ restriction preserves `ExcessIntersection.IsFultonLegDecomposed`. -/
lemma IsFultonLegDecomposed.restrictSuccAbsent {c t : Fin (r + 1) → R}
    {Z : Finset (Fin (r + 1)) → R} (h : IsFultonLegDecomposed c t Z) :
    IsFultonLegDecomposed (c ∘ Fin.succ) (t ∘ Fin.succ) (restrictBaseCycleAbsent Z) where
  base_empty := by simpa using h.base_empty
  total_eq k := by simpa using h.total_eq k.succ

/-- Under `ExcessIntersection.IsFultonLegDecomposed` on $r = 0$ legs,
`ExcessIntersection.excessVirtualClass` equals $1$. -/
lemma excessVirtualClass_zero_eq_one (c t : Fin 0 → R) (Z : Finset (Fin 0) → R)
    [h : IsFultonLegDecomposed c t Z] :
    excessVirtualClass c Z = 1 := by
  rw [excessVirtualClass_zero, h.base_empty]

/-- Under `ExcessIntersection.IsFultonLegDecomposed` on $r = 1$ leg,
`ExcessIntersection.excessVirtualClass` recovers the total pullback leg class $t_0$. -/
theorem excessVirtualClass_one_eq_totalLeg (c t : Fin 1 → R) (Z : Finset (Fin 1) → R)
    [h : IsFultonLegDecomposed c t Z] :
    excessVirtualClass c Z = t 0 := by
  have habs := h.restrictSuccAbsent
  rw [excessVirtualClass_succ, excessVirtualClass_zero_eq_one (c ∘ Fin.succ) (t ∘ Fin.succ)
      (restrictBaseCycleAbsent Z),
    mul_one, excessVirtualClass_zero, restrictBaseCyclePresent_apply]
  have hempty : insert (0 : Fin 1) ((∅ : Finset (Fin 0)).map ⟨Fin.succ, Fin.succ_injective 0⟩) =
      ({0} : Finset (Fin 1)) := by
    simp
  rw [hempty, add_comm, ← h.total_eq 0]

/-- Factorized transverse base cycle family $Z_I = \prod_{k \in I} z_k$ attached to legwise
transverse divisor classes $z : \mathrm{Fin}\,r \to R$. -/
def factorizedBaseCycle (z : Fin r → R) (I : Finset (Fin r)) : R :=
  ∏ k ∈ I, z k

/-- Definitional unfolding of `ExcessIntersection.factorizedBaseCycle`. -/
lemma factorizedBaseCycle_def (z : Fin r → R) :
    factorizedBaseCycle z = fun I ↦ ∏ k ∈ I, z k :=
  rfl

/-- Evaluation of `ExcessIntersection.factorizedBaseCycle` at a leg subset $I$. -/
@[simp, grind =]
lemma factorizedBaseCycle_apply (z : Fin r → R) (I : Finset (Fin r)) :
    factorizedBaseCycle z I = ∏ k ∈ I, z k :=
  rfl

/-- Every factorized base cycle family `ExcessIntersection.factorizedBaseCycle z` with local Chern
factors $c$ and total leg classes $t_k = z_k + c_k$ satisfies
`ExcessIntersection.IsFultonLegDecomposed`. -/
lemma isFultonLegDecomposed_factorized (c z : Fin r → R) :
    IsFultonLegDecomposed c (fun k ↦ z k + c k) (factorizedBaseCycle z) where
  base_empty := by simp
  total_eq k := by simp

/-- Multilinear excess-intersection product identity: for legwise Chern factors $c_k$ and
transverse leg classes $z_k$, the subset-indexed virtual class equals
$\prod_{k = 0}^{r - 1} (z_k + c_k)$. -/
theorem excessVirtualClass_factorized (c z : Fin r → R) :
    excessVirtualClass c (factorizedBaseCycle z) = ∏ k : Fin r, (z k + c k) := by
  rw [excessVirtualClass_apply, Finset.prod_add z c Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [subsetCycleDigest_apply, excessChernFactor_apply, factorizedBaseCycle_apply, mul_comm]

/-- Under `ExcessIntersection.IsFultonLegDecomposed c t (factorizedBaseCycle z)`,
`ExcessIntersection.excessVirtualClass` equals the product of the total leg classes
$\prod_{k = 0}^{r - 1} t_k$. -/
theorem excessVirtualClass_factorized_eq_prod_totalLeg (c t z : Fin r → R)
    [h : IsFultonLegDecomposed c t (factorizedBaseCycle z)] :
    excessVirtualClass c (factorizedBaseCycle z) = ∏ k : Fin r, t k := by
  rw [excessVirtualClass_factorized]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simpa using (h.total_eq k).symm

end ExcessVirtualClassAndFultonDecomposition

section WeilDivisorExcessIntersection

open Finset

variable {r : ℕ}

/-- Canonical $\mathbb{Z}$-valued excess virtual class attached to $r$ legwise excess Weil divisors
$C_k \in \mathrm{WeilDivisor}\,X$ and transverse special Weil divisors
$D_k \in \mathrm{WeilDivisor}\,X$ under the weighted degree homomorphism
`WeilDivisor.weightedDegree`. -/
noncomputable def weilDivisorVirtualClass {X : Type*} (w : X → ℤ)
    (C D : Fin r → WeilDivisor X) : ℤ :=
  excessVirtualClass (fun k ↦ WeilDivisor.weightedDegree w (C k))
    (factorizedBaseCycle fun k ↦ WeilDivisor.weightedDegree w (D k))

/-- Definitional unfolding of `ExcessIntersection.weilDivisorVirtualClass`. -/
lemma weilDivisorVirtualClass_def {X : Type*} (w : X → ℤ) :
    weilDivisorVirtualClass (r := r) w = fun C D ↦
      excessVirtualClass (fun k ↦ WeilDivisor.weightedDegree w (C k))
        (factorizedBaseCycle fun k ↦ WeilDivisor.weightedDegree w (D k)) :=
  rfl

/-- Evaluation of `ExcessIntersection.weilDivisorVirtualClass` on legwise excess and transverse
Weil divisors $C$ and $D$. -/
@[simp, grind =]
lemma weilDivisorVirtualClass_apply {X : Type*} (w : X → ℤ)
    (C D : Fin r → WeilDivisor X) :
    weilDivisorVirtualClass w C D =
      excessVirtualClass (fun k ↦ WeilDivisor.weightedDegree w (C k))
        (factorizedBaseCycle fun k ↦ WeilDivisor.weightedDegree w (D k)) :=
  rfl

/-- Legwise Weil-divisor weighted degrees
$(k \mapsto \deg_w(C_k),\; k \mapsto \deg_w(D_k + C_k),\; Z^{\mathrm{fact}}(k \mapsto \deg_w(D_k)))$
satisfy `ExcessIntersection.IsFultonLegDecomposed`. -/
lemma isFultonLegDecomposed_ofWeilDivisors {X : Type*} (w : X → ℤ)
    (C D : Fin r → WeilDivisor X) :
    IsFultonLegDecomposed
      (fun k ↦ WeilDivisor.weightedDegree w (C k))
      (fun k ↦ WeilDivisor.weightedDegree w (D k + C k))
      (factorizedBaseCycle fun k ↦ WeilDivisor.weightedDegree w (D k)) where
  base_empty := by simp
  total_eq k := by simp

/-- The Weil-divisor excess virtual class `ExcessIntersection.weilDivisorVirtualClass w C D` equals
the product of the weighted degrees of the total leg Weil divisors $D_k + C_k$. -/
theorem weilDivisorVirtualClass_eq_prod_weightedDegree_add {X : Type*} (w : X → ℤ)
    (C D : Fin r → WeilDivisor X) :
    weilDivisorVirtualClass w C D = ∏ k : Fin r, WeilDivisor.weightedDegree w (D k + C k) := by
  rw [weilDivisorVirtualClass_apply, excessVirtualClass_factorized]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (WeilDivisor.weightedDegree_add w (D k) (C k)).symm

/-- Under a `WeilDivisor.OrderSystem` whose principal divisors have weighted degree zero
(`S.IsWeightedDegreeZero w`), `ExcessIntersection.weilDivisorVirtualClass` is invariant under
legwise linear equivalence of both excess and transverse Weil divisors. -/
theorem weilDivisorVirtualClass_congr_of_linearlyEquivalent
    {X G : Type*} [AddCommGroup G] (S : WeilDivisor.OrderSystem X G)
    (w : X → ℤ) (hw : S.IsWeightedDegreeZero w)
    {C C' D D' : Fin r → WeilDivisor X}
    (hC : ∀ k : Fin r, S.LinearlyEquivalent (C k) (C' k))
    (hD : ∀ k : Fin r, S.LinearlyEquivalent (D k) (D' k)) :
    weilDivisorVirtualClass w C D = weilDivisorVirtualClass w C' D' := by
  have hC_deg :
      (fun k ↦ WeilDivisor.weightedDegree w (C k)) =
        fun k ↦ WeilDivisor.weightedDegree w (C' k) := by
    ext k
    exact S.weightedDegree_eq_of_linearlyEquivalent w hw (hC k)
  have hD_deg :
      (fun k ↦ WeilDivisor.weightedDegree w (D k)) =
        fun k ↦ WeilDivisor.weightedDegree w (D' k) := by
    ext k
    exact S.weightedDegree_eq_of_linearlyEquivalent w hw (hD k)
  rw [weilDivisorVirtualClass_apply, weilDivisorVirtualClass_apply, hC_deg, hD_deg]

/-- When $w \ge 0$ and all legwise excess and transverse Weil divisors $C_k, D_k$ are effective
($0 \le C_k$ and $0 \le D_k$), `ExcessIntersection.weilDivisorVirtualClass w C D` is nonnegative. -/
theorem weilDivisorVirtualClass_nonneg {X : Type*} {w : X → ℤ}
    (hw : ∀ x : X, 0 ≤ w x) {C D : Fin r → WeilDivisor X}
    (hC : ∀ k : Fin r, 0 ≤ C k) (hD : ∀ k : Fin r, 0 ≤ D k) :
    0 ≤ weilDivisorVirtualClass w C D := by
  rw [weilDivisorVirtualClass_eq_prod_weightedDegree_add]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  rw [WeilDivisor.weightedDegree_add]
  exact add_nonneg (WeilDivisor.weightedDegree_nonneg (fun x _ ↦ hw x) (hD k))
    (WeilDivisor.weightedDegree_nonneg (fun x _ ↦ hw x) (hC k))

end WeilDivisorExcessIntersection

section TwoLegExcessWitnesses

/-- Concrete $2$-leg excess Chern factors $c_k = k + 2$ over $\mathbb{Z}$. -/
def twoLegChernFactor (k : Fin 2) : ℤ :=
  (k.val : ℤ) + 2

/-- Concrete $2$-leg total divisor classes $t_k = k + 4$ over $\mathbb{Z}$. -/
def twoLegTotalClass (k : Fin 2) : ℤ :=
  (k.val : ℤ) + 4

/-- Concrete non-factorized $2$-leg base cycle classes $Z_I = |I| + 1$ over $\mathbb{Z}$. -/
def twoLegBaseCycle (I : Finset (Fin 2)) : ℤ :=
  (I.card : ℤ) + 1

/-- `(twoLegChernFactor, twoLegTotalClass, twoLegBaseCycle)` satisfies
`ExcessIntersection.IsFultonLegDecomposed`. -/
lemma isFultonLegDecomposed_twoLeg :
    IsFultonLegDecomposed twoLegChernFactor twoLegTotalClass twoLegBaseCycle where
  base_empty := by decide
  total_eq k := by fin_cases k <;> decide

/-- The virtual class of `(twoLegChernFactor, twoLegBaseCycle)` equals $19$. -/
lemma excessVirtualClass_twoLeg :
    excessVirtualClass twoLegChernFactor twoLegBaseCycle = 19 := by
  decide

/-- Concrete $2$-leg transverse classes $z_k = 2 k + 1$ over $\mathbb{Z}$. -/
def twoLegFactorizedTransverse (k : Fin 2) : ℤ :=
  2 * (k.val : ℤ) + 1

/-- `(twoLegChernFactor, z + c, factorizedBaseCycle twoLegFactorizedTransverse)` satisfies
`ExcessIntersection.IsFultonLegDecomposed`. -/
lemma isFultonLegDecomposed_twoLegFactorized :
    IsFultonLegDecomposed twoLegChernFactor
      (fun k ↦ twoLegFactorizedTransverse k + twoLegChernFactor k)
      (factorizedBaseCycle twoLegFactorizedTransverse) :=
  isFultonLegDecomposed_factorized _ _

/-- By the multilinear excess-intersection product identity, the virtual class of the factorized
$2$-leg witness equals $(1 + 2)(3 + 3) = 18$. -/
lemma excessVirtualClass_twoLegFactorized :
    excessVirtualClass twoLegChernFactor (factorizedBaseCycle twoLegFactorizedTransverse) = 18 := by
  rw [excessVirtualClass_factorized, Fin.prod_univ_two]
  decide

/-- Concrete $2$-leg excess Weil divisors $C_k = (k + 2)[0]$ on $\mathrm{Fin}\,2$. -/
noncomputable def twoLegExcessWeilDiv (k : Fin 2) : WeilDivisor (Fin 2) :=
  ((k.val : ℤ) + 2) • WeilDivisor.ofPoint 0

/-- Concrete $2$-leg transverse Weil divisors $D_k = (k + 1)[0] + k[1]$ on $\mathrm{Fin}\,2$. -/
noncomputable def twoLegTransverseWeilDiv (k : Fin 2) : WeilDivisor (Fin 2) :=
  ((k.val : ℤ) + 1) • WeilDivisor.ofPoint 0 + (k.val : ℤ) • WeilDivisor.ofPoint 1

/-- With unit prime-divisor weights on $\mathrm{Fin}\,2$,
`ExcessIntersection.weilDivisorVirtualClass` on `(twoLegExcessWeilDiv, twoLegTransverseWeilDiv)`
coincides with the factorized $2$-leg virtual class. -/
lemma weilDivisorVirtualClass_twoLeg_eq_factorized :
    weilDivisorVirtualClass (fun _ : Fin 2 ↦ (1 : ℤ)) twoLegExcessWeilDiv
        twoLegTransverseWeilDiv =
      excessVirtualClass twoLegChernFactor (factorizedBaseCycle twoLegFactorizedTransverse) := by
  rw [weilDivisorVirtualClass_apply]
  congr 1
  · ext k
    simp [twoLegExcessWeilDiv, twoLegChernFactor, map_zsmul]
  · congr 1
    ext k
    simp only [twoLegTransverseWeilDiv, WeilDivisor.weightedDegree_add, map_zsmul,
      WeilDivisor.weightedDegree_ofPoint, smul_eq_mul, mul_one, twoLegFactorizedTransverse]
    ring

/-- The Weil-divisor virtual class on `(twoLegExcessWeilDiv, twoLegTransverseWeilDiv)` equals
$18$. -/
lemma weilDivisorVirtualClass_twoLeg :
    weilDivisorVirtualClass (fun _ : Fin 2 ↦ (1 : ℤ)) twoLegExcessWeilDiv
        twoLegTransverseWeilDiv = 18 := by
  rw [weilDivisorVirtualClass_twoLeg_eq_factorized, excessVirtualClass_twoLegFactorized]

/-- Concrete order-of-vanishing system on $\mathrm{Fin}\,2$ with value group $\mathbb{Z}$ given by
$\mathrm{ord}_0(n) = n$ and $\mathrm{ord}_1(n) = -n$, whose principal divisors are
$\mathrm{div}(n) = n[0] - n[1]$. -/
def twoLegOrderSystem : WeilDivisor.OrderSystem (Fin 2) ℤ where
  ord
    | 0 => AddMonoidHom.id ℤ
    | 1 => -AddMonoidHom.id ℤ
  finite_support _ := Set.toFinite _

/-- Definitional unfolding of `ExcessIntersection.twoLegOrderSystem`. -/
lemma twoLegOrderSystem_def :
    twoLegOrderSystem =
      { ord := fun
          | 0 => AddMonoidHom.id ℤ
          | 1 => -AddMonoidHom.id ℤ
        finite_support := fun _ ↦ Set.toFinite _ } :=
  rfl

/-- At point $0 \in \mathrm{Fin}\,2$, the order homomorphism of
`ExcessIntersection.twoLegOrderSystem` is $\mathrm{id}_{\mathbb{Z}}$. -/
@[simp, grind =]
lemma twoLegOrderSystem_ord_zero :
    twoLegOrderSystem.ord 0 = AddMonoidHom.id ℤ :=
  rfl

/-- At point $1 \in \mathrm{Fin}\,2$, the order homomorphism of
`ExcessIntersection.twoLegOrderSystem` is $-\mathrm{id}_{\mathbb{Z}}$. -/
@[simp, grind =]
lemma twoLegOrderSystem_ord_one :
    twoLegOrderSystem.ord 1 = -AddMonoidHom.id ℤ :=
  rfl

/-- Every principal divisor of `ExcessIntersection.twoLegOrderSystem` has unit-weighted degree zero
on $\mathrm{Fin}\,2$. -/
lemma isWeightedDegreeZero_twoLegOrderSystem :
    twoLegOrderSystem.IsWeightedDegreeZero (fun _ : Fin 2 ↦ (1 : ℤ)) := by
  intro g
  rw [WeilDivisor.weightedDegree_one_eq_degree, WeilDivisor.degree_apply]
  change ∑ x ∈ (twoLegOrderSystem.principalDivisor g).support,
      WeilDivisor.coeff (twoLegOrderSystem.principalDivisor g) x = 0
  rw [Finset.sum_subset (Finset.subset_univ _)
      (fun x _ hx ↦ not_not.mp (mt WeilDivisor.mem_support_iff.mpr hx)),
    Fin.sum_univ_two, twoLegOrderSystem.coeff_principalDivisor,
    twoLegOrderSystem.coeff_principalDivisor, twoLegOrderSystem_ord_zero,
    twoLegOrderSystem_ord_one]
  simp

/-- Concrete $2$-leg transverse Weil divisors $D'_k = D_k + \mathrm{div}(1)$ on $\mathrm{Fin}\,2$
obtained by shifting `ExcessIntersection.twoLegTransverseWeilDiv` by the principal divisor of
$1 \in \mathbb{Z}$ under `ExcessIntersection.twoLegOrderSystem`. -/
noncomputable def twoLegShiftedTransverseWeilDiv (k : Fin 2) : WeilDivisor (Fin 2) :=
  twoLegTransverseWeilDiv k + twoLegOrderSystem.principalDivisor 1

/-- Definitional unfolding of `ExcessIntersection.twoLegShiftedTransverseWeilDiv`. -/
lemma twoLegShiftedTransverseWeilDiv_def :
    twoLegShiftedTransverseWeilDiv =
      fun k ↦ twoLegTransverseWeilDiv k + twoLegOrderSystem.principalDivisor 1 :=
  rfl

/-- Legwise evaluation of `ExcessIntersection.twoLegShiftedTransverseWeilDiv` as
$D_k + \mathrm{div}(1)$. -/
@[simp, grind =]
lemma twoLegShiftedTransverseWeilDiv_apply (k : Fin 2) :
    twoLegShiftedTransverseWeilDiv k =
      twoLegTransverseWeilDiv k + twoLegOrderSystem.principalDivisor 1 :=
  rfl

/-- Shifting `ExcessIntersection.twoLegTransverseWeilDiv` legwise by the principal divisor of
$1 \in \mathbb{Z}$ under `ExcessIntersection.twoLegOrderSystem` preserves the unit-weighted
Weil-divisor virtual class $18$. -/
theorem weilDivisorVirtualClass_twoLegShifted :
    weilDivisorVirtualClass (fun _ : Fin 2 ↦ (1 : ℤ)) twoLegExcessWeilDiv
        twoLegShiftedTransverseWeilDiv = 18 :=
  (weilDivisorVirtualClass_congr_of_linearlyEquivalent twoLegOrderSystem
      (fun _ : Fin 2 ↦ (1 : ℤ)) isWeightedDegreeZero_twoLegOrderSystem
      (fun k ↦ WeilDivisor.OrderSystem.LinearlyEquivalent.refl twoLegOrderSystem
        (twoLegExcessWeilDiv k))
      (fun k ↦ by
        rw [twoLegShiftedTransverseWeilDiv_apply]
        exact twoLegOrderSystem.linearlyEquivalent_add_principalDivisor
          (twoLegTransverseWeilDiv k) 1)).trans
    weilDivisorVirtualClass_twoLeg

/-- Concrete negative witness over $\mathbb{Z}$: replacing the total leg classes of
`(twoLegChernFactor, twoLegBaseCycle)` by $0$ violates `ExcessIntersection.IsFultonLegDecomposed`
at leg $k = 0$. -/
theorem not_isFultonLegDecomposed_twoLeg_zero_total :
    ¬ IsFultonLegDecomposed twoLegChernFactor (fun _ : Fin 2 ↦ (0 : ℤ)) twoLegBaseCycle := by
  intro h
  exact absurd (h.total_eq 0) (by decide)

/-- Non-vacuity witness: over any nontrivial commutative semiring $R$, there exist $2$-leg classes
`(c, t, Z)` with $c \ne 0$ and $Z \ne 0$ satisfying
`ExcessIntersection.IsFultonLegDecomposed c t Z`. -/
theorem exists_isFultonLegDecomposed {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ (c t : Fin 2 → R) (Z : Finset (Fin 2) → R),
      c ≠ 0 ∧ Z ≠ 0 ∧ IsFultonLegDecomposed c t Z := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 2, factorizedBaseCycle (fun _ ↦ 1),
    fun hc ↦ (one_ne_zero : (1 : R) ≠ 0) ?_, fun hZ ↦ (one_ne_zero : (1 : R) ≠ 0) ?_, ?_⟩
  · simpa using congr_fun hc 0
  · simpa using congr_fun hZ ∅
  · have h := isFultonLegDecomposed_factorized (fun _ : Fin 2 ↦ (1 : R)) (fun _ : Fin 2 ↦ (1 : R))
    rwa [show (fun _ : Fin 2 ↦ (1 : R) + 1) = fun _ ↦ 2 by ext; exact one_add_one_eq_two] at h

/-- Non-tautology witness: over any nontrivial commutative semiring $R$, there exist $2$-leg
classes `(c, t, Z)` violating `ExcessIntersection.IsFultonLegDecomposed c t Z`. -/
theorem exists_not_isFultonLegDecomposed {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ (c t : Fin 2 → R) (Z : Finset (Fin 2) → R), ¬ IsFultonLegDecomposed c t Z := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  exact zero_ne_one h.base_empty

end TwoLegExcessWitnesses

end ExcessIntersection
