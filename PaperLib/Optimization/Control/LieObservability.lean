/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Defs

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Observability of One-Parameter Automorphism Flows on Topological and Lie Groups

This module develops the general theory of observability and local observability for quotient
pairs $(\varphi, \pi_K)$ on topological groups, where
$\varphi : \mathbb{R} \to \mathrm{Aut}(G)$ is a continuous one-parameter group of automorphisms
and $\pi_K : G \to G / K$ is the canonical projection onto the left coset space of a subgroup
$K \le G$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **One-parameter automorphism flows (`ControlTheory.OneParamMulAut`)**: continuous homomorphisms
   $\varphi : \mathbb{R} \to \mathrm{Aut}(G)$, conjugation along topological group
   isomorphisms (`ControlTheory.OneParamMulAut.conj`), and real matrix-exponential flows
   `ControlTheory.OneParamMulAut.ofMatrixExp` on `Multiplicative (n → ℝ)`.
2. **Quotient-pair observability and invariant subgroups (`ControlTheory.QuotientPair`)**:
   pointwise and global observability (`IsObservableAt`, `IsObservable`) and local observability
   (`IsLocallyObservableAt`, `IsLocallyObservable`), forward-invariant unobservable subgroup
   $I_+ = \{g \in G \mid \forall t \ge 0,\; \varphi(t)(g) \in K\}$ (`unobservableSubgroup`),
   two-sided invariant subgroup $I$ (`twoSidedUnobservableSubgroup`), and fixed-point subgroup
   $\mathrm{Fix}(\varphi)$ (`fixedSubgroup`).
3. **Topological characterizations and commutator obstructions**: equivalence of observability with
   $I_+ = \bot$, equivalence of local observability with discreteness of $I_+$
   (Ayala–Hacibekiroglu–Kizil), the global observability criterion $I_+$ discrete and
   $\mathrm{Fix}(\varphi) \sqcap K = \bot$ (Ayala–Hacibekiroglu), kernel-equivalence invariance,
   conjugation invariance, and the commutator obstruction showing that if $[G, G] \le K$ (in
   particular $K = \ker h$ for a homomorphism into a commutative group) and $[G, G]$ is
   non-discrete, then $(\varphi, \pi_K)$ is neither locally observable nor observable.
4. **One-dimensional subspace observability for linear exponential flows**: exact eigenvector
   characterization `ControlTheory.isObservable_ofMatrixExp_lineSubgroup_iff` for
   $K_v = \mathbb{R} v$ ($v \ne 0$) together with concrete positive and eigenvector witnesses.

## Main definitions

- `ControlTheory.OneParamMulAut`, `ControlTheory.OneParamMulAut.conj`,
  `ControlTheory.matrixExpMulAut`, `ControlTheory.OneParamMulAut.ofMatrixExp`.
- `ControlTheory.QuotientPair.IsObservableAt`, `ControlTheory.QuotientPair.IsLocallyObservableAt`,
  `ControlTheory.QuotientPair.IsObservable`, `ControlTheory.QuotientPair.IsLocallyObservable`,
  `ControlTheory.QuotientPair.unobservableSubgroup`,
  `ControlTheory.QuotientPair.twoSidedUnobservableSubgroup`,
  `ControlTheory.QuotientPair.fixedSubgroup`.
- `ControlTheory.lineMultiplicativeSubgroup`.

## Main results

- `ControlTheory.QuotientPair.isObservableAt_iff_unobservableSubgroup_eq_bot`,
  `ControlTheory.QuotientPair.isObservable_iff_unobservableSubgroup_eq_bot`,
  `ControlTheory.QuotientPair.isObservable_iff_isObservableAt`: global and pointwise observability
  equivalences via triviality of `unobservableSubgroup`.
- `ControlTheory.QuotientPair.isLocallyObservableAt_iff_discreteTopology`,
  `ControlTheory.QuotientPair.isLocallyObservable_iff_discreteTopology`,
  `ControlTheory.QuotientPair.isLocallyObservable_iff_isLocallyObservableAt`:
  Ayala–Hacibekiroglu–Kizil discreteness characterization of local observability.
- `ControlTheory.QuotientPair.isObservable_of_discreteTopology_of_inf_eq_bot`,
  `ControlTheory.QuotientPair.isObservable_iff_discreteTopology_and_inf_eq_bot`:
  Ayala–Hacibekiroglu global observability criterion combining discreteness and fixed points.
- `ControlTheory.QuotientPair.isObservable_congr_subgroup`,
  `ControlTheory.QuotientPair.isLocallyObservable_congr_subgroup`,
  `ControlTheory.QuotientPair.isObservable_ker_congr`,
  `ControlTheory.QuotientPair.isLocallyObservable_ker_congr`,
  `ControlTheory.QuotientPair.isObservable_conj_iff`,
  `ControlTheory.QuotientPair.isLocallyObservable_conj_iff`: congruence and conjugation
  invariance of observability and local observability.
- `ControlTheory.QuotientPair.commutator_le_twoSidedUnobservableSubgroup_of_le`,
  `ControlTheory.QuotientPair.not_isLocallyObservable_of_commutator_le`,
  `ControlTheory.QuotientPair.not_isObservable_of_commutator_le`,
  `ControlTheory.QuotientPair.not_isLocallyObservable_ker_of_commGroup`,
  `ControlTheory.QuotientPair.not_isObservable_ker_of_commGroup`: commutator and abelian-quotient
  obstructions to observability.
- `ControlTheory.isLocallyObservable_ofMatrixExp_lineSubgroup_iff`,
  `ControlTheory.isObservable_ofMatrixExp_lineSubgroup_iff`,
  `ControlTheory.witness_matrixExp_lineSubgroup_observable_and_eigenvector`: eigenvector
  characterization and explicit two-dimensional witnesses for linear exponential flows modulo
  one-dimensional subspaces.

## References

- Victor Ayala and Juan Tirao, *Linear control systems on Lie groups and controllability*,
  Proceedings of Symposia in Pure Mathematics **64** (1998), American Mathematical Society,
  47–64, `doi:10.1090/pspum/064/1654529`.
- Héctor J. Sussmann and Velimir Jurdjevic, *Controllability of nonlinear systems*, Journal of
  Differential Equations **12** (1972), 95–116, `doi:10.1016/0022-0396(72)90007-1`.
- G. W. Haynes and H. Hermes, *Nonlinear controllability via Lie theory*, SIAM Journal on Control
  **8** (1970), 450–460, `doi:10.1137/0308033`.
- Sigurður Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies
  in Mathematics **34**, American Mathematical Society, 2001, `doi:10.1090/gsm/034`.
- Jean-Michel Coron, *Control and Nonlinearity*, Mathematical Surveys and Monographs **136**,
  American Mathematical Society, 2009, ISBN `9780821849187`, `doi:10.1090/surv/136`.

## Tags

control theory, Lie groups, observability, local observability, one-parameter automorphism group,
matrix exponential
-/

public section

namespace ControlTheory

open Filter Matrix Topology

/-! ### 1. One-parameter groups of continuous group automorphisms -/

/-- A continuous one-parameter group of automorphisms of a topological group `G`. -/
@[ext]
structure OneParamMulAut (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying family of group automorphisms indexed by `ℝ`. -/
  toFun : ℝ → MulAut G
  /-- At time `0`, the automorphism is the identity. -/
  map_zero' : toFun 0 = 1
  /-- One-parameter group composition law `φ (s + t) = φ s * φ t`. -/
  map_add' : ∀ s t : ℝ, toFun (s + t) = toFun s * toFun t
  /-- Every orbit `t ↦ φ t g` is continuous in `t`. -/
  continuous_apply' : ∀ g : G, Continuous (fun t : ℝ ↦ toFun t g)

namespace OneParamMulAut

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : CoeFun (OneParamMulAut G) (fun _ ↦ ℝ → MulAut G) :=
  ⟨OneParamMulAut.toFun⟩

/-- Evaluates a one-parameter automorphism flow at time `0` to the identity. -/
@[simp]
theorem map_zero (φ : OneParamMulAut G) : φ 0 = 1 :=
  φ.map_zero'

/-- Additive-to-multiplicative law `φ (s + t) = φ s * φ t` for a one-parameter flow. -/
@[simp]
theorem map_add (φ : OneParamMulAut G) (s t : ℝ) : φ (s + t) = φ s * φ t :=
  φ.map_add' s t

/-- Each orbit `t ↦ φ t g` is continuous. -/
theorem continuous_apply (φ : OneParamMulAut G) (g : G) :
    Continuous (fun t : ℝ ↦ φ t g) :=
  φ.continuous_apply' g

/-- Negating time inverts the automorphism: `φ (-t) = (φ t)⁻¹`. -/
@[simp]
theorem map_neg (φ : OneParamMulAut G) (t : ℝ) : φ (-t) = (φ t)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← φ.map_add, neg_add_cancel, φ.map_zero]

/-- Subtraction law `φ (s - t) = φ s * (φ t)⁻¹`. -/
theorem map_sub (φ : OneParamMulAut G) (s t : ℝ) : φ (s - t) = φ s * (φ t)⁻¹ := by
  rw [sub_eq_add_neg, φ.map_add, φ.map_neg]

end Basic

section Conj

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Conjugates a one-parameter automorphism flow along a topological group isomorphism. -/
@[expose] def conj (e : G ≃* H) (he : Continuous e) (_he' : Continuous e.symm)
    (φ : OneParamMulAut G) : OneParamMulAut H where
  toFun t :=
    { toFun := fun h ↦ e (φ t (e.symm h))
      invFun := fun h ↦ e ((φ t)⁻¹ (e.symm h))
      left_inv := fun h ↦ by simp
      right_inv := fun h ↦ by simp
      map_mul' := fun h₁ h₂ ↦ by simp }
  map_zero' := by
    ext h
    simp
  map_add' s t := by
    ext h
    simp
  continuous_apply' h :=
    he.comp (φ.continuous_apply (e.symm h))

/-- Evaluation formula for `OneParamMulAut.conj`. -/
@[simp]
theorem conj_apply (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
    (φ : OneParamMulAut G) (t : ℝ) (h : H) :
    conj e he he' φ t h = e (φ t (e.symm h)) := rfl

end Conj

end OneParamMulAut

/-! ### 2. Quotient pairs, invariant subgroups, and observability characterizations -/

namespace QuotientPair

section General

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A quotient pair `(φ, π_K)` is observable at `x₁` if every `x₂ ≠ x₁` is separated from `x₁`
in `G ⧸ K` at some time `t ≥ 0`. -/
@[expose] def IsObservableAt (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) : Prop :=
  ∀ x₂ : G, x₂ ≠ x₁ →
    ∃ t : ℝ, 0 ≤ t ∧ (QuotientGroup.mk (φ t x₁) : G ⧸ K) ≠ QuotientGroup.mk (φ t x₂)

/-- Definitional unfolding of `QuotientPair.IsObservableAt`. -/
lemma isObservableAt_def (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsObservableAt φ K x₁ ↔
      ∀ x₂ : G, x₂ ≠ x₁ →
        ∃ t : ℝ, 0 ≤ t ∧ (QuotientGroup.mk (φ t x₁) : G ⧸ K) ≠ QuotientGroup.mk (φ t x₂) :=
  Iff.rfl

/-- A quotient pair `(φ, π_K)` is locally observable at `x₁` if some neighborhood of `x₁` is
separated from `x₁` in `G ⧸ K` at nonnegative times. -/
@[expose] def IsLocallyObservableAt (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) : Prop :=
  ∃ U ∈ nhds x₁, ∀ x₂ ∈ U, x₂ ≠ x₁ →
    ∃ t : ℝ, 0 ≤ t ∧ (QuotientGroup.mk (φ t x₁) : G ⧸ K) ≠ QuotientGroup.mk (φ t x₂)

/-- Definitional unfolding of `QuotientPair.IsLocallyObservableAt`. -/
lemma isLocallyObservableAt_def (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsLocallyObservableAt φ K x₁ ↔
      ∃ U ∈ nhds x₁, ∀ x₂ ∈ U, x₂ ≠ x₁ →
        ∃ t : ℝ, 0 ≤ t ∧ (QuotientGroup.mk (φ t x₁) : G ⧸ K) ≠ QuotientGroup.mk (φ t x₂) :=
  Iff.rfl

/-- Global observability of `(φ, π_K)`: observable at every element of `G`. -/
@[expose] def IsObservable (φ : OneParamMulAut G) (K : Subgroup G) : Prop :=
  ∀ x : G, IsObservableAt φ K x

/-- Definitional unfolding of `QuotientPair.IsObservable`. -/
lemma isObservable_def (φ : OneParamMulAut G) (K : Subgroup G) :
    IsObservable φ K ↔ ∀ x : G, IsObservableAt φ K x :=
  Iff.rfl

/-- Global local observability of `(φ, π_K)`: locally observable at every element of `G`. -/
@[expose] def IsLocallyObservable (φ : OneParamMulAut G) (K : Subgroup G) : Prop :=
  ∀ x : G, IsLocallyObservableAt φ K x

/-- Definitional unfolding of `QuotientPair.IsLocallyObservable`. -/
lemma isLocallyObservable_def (φ : OneParamMulAut G) (K : Subgroup G) :
    IsLocallyObservable φ K ↔ ∀ x : G, IsLocallyObservableAt φ K x :=
  Iff.rfl

/-- The forward-invariant unobservable subgroup
`I₊ = {g ∈ G | ∀ t ≥ 0, φ t g ∈ K}`. -/
@[expose] def unobservableSubgroup (φ : OneParamMulAut G) (K : Subgroup G) : Subgroup G where
  carrier := {g : G | ∀ t : ℝ, 0 ≤ t → φ t g ∈ K}
  mul_mem' := fun ha hb t ht ↦ by
    rw [map_mul]
    exact K.mul_mem (ha t ht) (hb t ht)
  one_mem' := fun t _ ↦ by
    rw [map_one]
    exact K.one_mem
  inv_mem' := fun ha t ht ↦ by
    rw [map_inv]
    exact K.inv_mem (ha t ht)

/-- Membership in `QuotientPair.unobservableSubgroup`. -/
@[simp]
theorem mem_unobservableSubgroup_iff (φ : OneParamMulAut G) (K : Subgroup G) (g : G) :
    g ∈ unobservableSubgroup φ K ↔ ∀ t : ℝ, 0 ≤ t → φ t g ∈ K :=
  Iff.rfl

/-- The two-sided invariant subgroup `I = {g ∈ G | ∀ t : ℝ, φ t g ∈ K}`. -/
@[expose] def twoSidedUnobservableSubgroup (φ : OneParamMulAut G) (K : Subgroup G) :
    Subgroup G where
  carrier := {g : G | ∀ t : ℝ, φ t g ∈ K}
  mul_mem' := fun ha hb t ↦ by
    rw [map_mul]
    exact K.mul_mem (ha t) (hb t)
  one_mem' := fun t ↦ by
    rw [map_one]
    exact K.one_mem
  inv_mem' := fun ha t ↦ by
    rw [map_inv]
    exact K.inv_mem (ha t)

/-- Membership in `QuotientPair.twoSidedUnobservableSubgroup`. -/
@[simp]
theorem mem_twoSidedUnobservableSubgroup_iff (φ : OneParamMulAut G) (K : Subgroup G) (g : G) :
    g ∈ twoSidedUnobservableSubgroup φ K ↔ ∀ t : ℝ, φ t g ∈ K :=
  Iff.rfl

/-- The fixed-point subgroup `Fix(φ) = {g ∈ G | ∀ t : ℝ, φ t g = g}` of `φ`. -/
@[expose] def fixedSubgroup (φ : OneParamMulAut G) : Subgroup G where
  carrier := {g : G | ∀ t : ℝ, φ t g = g}
  mul_mem' := fun ha hb t ↦ by rw [map_mul, ha t, hb t]
  one_mem' := fun t ↦ map_one (φ t)
  inv_mem' := fun ha t ↦ by rw [map_inv, ha t]

/-- Membership in `QuotientPair.fixedSubgroup`. -/
@[simp]
theorem mem_fixedSubgroup_iff (φ : OneParamMulAut G) (g : G) :
    g ∈ fixedSubgroup φ ↔ ∀ t : ℝ, φ t g = g :=
  Iff.rfl

/-- Two-sided invariant elements form a subgroup of the forward-invariant subgroup. -/
theorem twoSidedUnobservableSubgroup_le_unobservableSubgroup
    (φ : OneParamMulAut G) (K : Subgroup G) :
    twoSidedUnobservableSubgroup φ K ≤ unobservableSubgroup φ K :=
  fun _ hg t _ ↦ hg t

/-- Every element in `Fix(φ) ⊓ K` lies in `twoSidedUnobservableSubgroup φ K`. -/
theorem fixedSubgroup_inf_le_twoSidedUnobservableSubgroup
    (φ : OneParamMulAut G) (K : Subgroup G) :
    fixedSubgroup φ ⊓ K ≤ twoSidedUnobservableSubgroup φ K := by
  intro g ⟨hfix, hK⟩ t
  rw [(mem_fixedSubgroup_iff φ g).mp hfix t]
  exact hK

private lemma quotient_mk_eq_iff_mem (φ : OneParamMulAut G) (K : Subgroup G)
    (x₁ x₂ : G) (t : ℝ) :
    (QuotientGroup.mk (φ t x₁) : G ⧸ K) = QuotientGroup.mk (φ t x₂) ↔
      φ t (x₁⁻¹ * x₂) ∈ K := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]

private lemma quotient_mk_ne_iff_not_mem (φ : OneParamMulAut G) (K : Subgroup G)
    (x₁ x₂ : G) (t : ℝ) :
    (QuotientGroup.mk (φ t x₁) : G ⧸ K) ≠ QuotientGroup.mk (φ t x₂) ↔
      φ t (x₁⁻¹ * x₂) ∉ K :=
  (quotient_mk_eq_iff_mem φ K x₁ x₂ t).not

/-- Pointwise observability at `x₁` is equivalent to triviality of `unobservableSubgroup φ K`. -/
theorem isObservableAt_iff_unobservableSubgroup_eq_bot
    (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsObservableAt φ K x₁ ↔ unobservableSubgroup φ K = ⊥ := by
  rw [isObservableAt_def, Subgroup.eq_bot_iff_forall]
  constructor
  · intro h g hg
    by_contra hg1
    have hx₂ : x₁ * g ≠ x₁ := mt mul_eq_left.mp hg1
    obtain ⟨t, ht, hne⟩ := h (x₁ * g) hx₂
    rw [quotient_mk_ne_iff_not_mem, inv_mul_cancel_left] at hne
    exact hne (hg t ht)
  · intro h x₂ hx₂
    by_contra hall
    push Not at hall
    have hmem : x₁⁻¹ * x₂ ∈ unobservableSubgroup φ K := fun t ht ↦
      (quotient_mk_eq_iff_mem φ K x₁ x₂ t).mp (hall t ht)
    exact hx₂ (inv_mul_eq_one.mp (h (x₁⁻¹ * x₂) hmem)).symm

/-- Global observability is equivalent to triviality of `unobservableSubgroup φ K`. -/
theorem isObservable_iff_unobservableSubgroup_eq_bot
    (φ : OneParamMulAut G) (K : Subgroup G) :
    IsObservable φ K ↔ unobservableSubgroup φ K = ⊥ := by
  simp only [isObservable_def, isObservableAt_iff_unobservableSubgroup_eq_bot, forall_const]

/-- Observability at a single point `x₁` is equivalent to global observability. -/
theorem isObservable_iff_isObservableAt
    (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsObservable φ K ↔ IsObservableAt φ K x₁ := by
  rw [isObservable_iff_unobservableSubgroup_eq_bot,
    isObservableAt_iff_unobservableSubgroup_eq_bot]

end General

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Ayala–Hacibekiroglu–Kizil characterization of local observability**:
`(φ, π_K)` is locally observable at `x₁` if and only if `unobservableSubgroup φ K` has the
discrete topology. -/
theorem isLocallyObservableAt_iff_discreteTopology
    (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsLocallyObservableAt φ K x₁ ↔ DiscreteTopology (unobservableSubgroup φ K) := by
  rw [isLocallyObservableAt_def, discreteTopology_iff_isOpen_singleton]
  constructor
  · -- Step 1: Translate a separating neighborhood of `x₁` to isolate any `y ∈ I₊`.
    rintro ⟨U, hU, hsep⟩ ⟨y, hy⟩
    have hU1 : (fun z : G ↦ x₁ * (y⁻¹ * z)) ⁻¹' U ∈ nhds y := by
      have hcont : Continuous (fun z : G ↦ x₁ * (y⁻¹ * z)) :=
        continuous_const.mul (continuous_const.mul continuous_id)
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hU
    obtain ⟨W, hWU, hWopen, hyW⟩ := mem_nhds_iff.mp hU1
    rw [isOpen_induced_iff]
    refine ⟨W, hWopen, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hzW
      have hmemU : x₁ * (y⁻¹ * z) ∈ U := hWU hzW
      by_contra hzy
      have hne : x₁ * (y⁻¹ * z) ≠ x₁ := by
        intro heq
        exact hzy (inv_mul_eq_one.mp (mul_eq_left.mp heq)).symm
      obtain ⟨t, ht, hquot⟩ := hsep (x₁ * (y⁻¹ * z)) hmemU hne
      rw [quotient_mk_ne_iff_not_mem, inv_mul_cancel_left] at hquot
      exact hquot
        ((unobservableSubgroup φ K).mul_mem ((unobservableSubgroup φ K).inv_mem hy) hz t ht)
    · rintro rfl
      exact hyW
  · -- Step 2: Left-translate an open `{1}` neighborhood in `I₊` to a neighborhood of `x₁`.
    intro hdisc
    have hopen1 : IsOpen ({(1 : unobservableSubgroup φ K)} : Set (unobservableSubgroup φ K)) :=
      hdisc 1
    rw [isOpen_induced_iff] at hopen1
    obtain ⟨V, hVopen, hVeq⟩ := hopen1
    have h1V : (1 : G) ∈ V := by
      have hmem : (1 : unobservableSubgroup φ K) ∈ Subtype.val ⁻¹' V := by
        rw [hVeq]
        exact Set.mem_singleton _
      exact hmem
    refine ⟨(fun z : G ↦ x₁⁻¹ * z) ⁻¹' V, ?_, ?_⟩
    · have hcont : Continuous (fun z : G ↦ x₁⁻¹ * z) := continuous_const.mul continuous_id
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hVopen.mem_nhds h1V
    · intro x₂ hx₂ hne
      by_contra hall
      push Not at hall
      have hmemI : x₁⁻¹ * x₂ ∈ unobservableSubgroup φ K := fun t ht ↦
        (quotient_mk_eq_iff_mem φ K x₁ x₂ t).mp (hall t ht)
      have hmemPre : (⟨x₁⁻¹ * x₂, hmemI⟩ : unobservableSubgroup φ K) ∈ Subtype.val ⁻¹' V := hx₂
      rw [hVeq, Set.mem_singleton_iff, Subtype.ext_iff] at hmemPre
      exact hne (inv_mul_eq_one.mp hmemPre).symm

/-- Global local observability is equivalent to discreteness of `unobservableSubgroup φ K`. -/
theorem isLocallyObservable_iff_discreteTopology
    (φ : OneParamMulAut G) (K : Subgroup G) :
    IsLocallyObservable φ K ↔ DiscreteTopology (unobservableSubgroup φ K) := by
  simp only [isLocallyObservable_def, isLocallyObservableAt_iff_discreteTopology, forall_const]

/-- Local observability at a single point `x₁` is equivalent to global local observability. -/
theorem isLocallyObservable_iff_isLocallyObservableAt
    (φ : OneParamMulAut G) (K : Subgroup G) (x₁ : G) :
    IsLocallyObservable φ K ↔ IsLocallyObservableAt φ K x₁ := by
  rw [isLocallyObservable_iff_discreteTopology, isLocallyObservableAt_iff_discreteTopology]

end TopologicalGroup

section GlobalDiscreteCharacterization

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Ayala–Hacibekiroglu theorem**: if `unobservableSubgroup φ K` is discrete and
`fixedSubgroup φ ⊓ K = ⊥`, then `(φ, π_K)` is globally observable. -/
theorem isObservable_of_discreteTopology_of_inf_eq_bot
    (φ : OneParamMulAut G) (K : Subgroup G)
    (hdisc : DiscreteTopology (unobservableSubgroup φ K))
    (hfix : fixedSubgroup φ ⊓ K = ⊥) :
    IsObservable φ K := by
  rw [isObservable_iff_unobservableSubgroup_eq_bot, Subgroup.eq_bot_iff_forall]
  intro g hg
  -- Step 1: Forward invariance and connectedness of `[0, ∞)` force `φ t g = g` for all `t ≥ 0`.
  let γ : Set.Ici (0 : ℝ) → unobservableSubgroup φ K := fun t ↦
    ⟨φ t.1 g, fun s hs ↦ by
      change (φ s * φ t.1) g ∈ K
      rw [← φ.map_add]
      exact hg (s + t.1) (add_nonneg hs t.2)⟩
  have hγ_cont : Continuous γ :=
    (φ.continuous_apply g).comp continuous_subtype_val |>.subtype_mk _
  let t₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have hclopen : IsClopen (γ ⁻¹' {γ t₀}) :=
    ⟨(isClosed_discrete _).preimage hγ_cont, (isOpen_discrete _).preimage hγ_cont⟩
  have : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ici (0 : ℝ)).isPreconnected
  have huniv : γ ⁻¹' {γ t₀} = Set.univ :=
    hclopen.eq_univ ⟨t₀, rfl⟩
  have hnonneg : ∀ t : ℝ, 0 ≤ t → φ t g = g := fun t ht ↦ by
    have hmem : (⟨t, ht⟩ : Set.Ici (0 : ℝ)) ∈ γ ⁻¹' {γ t₀} := by
      rw [huniv]
      exact Set.mem_univ _
    simpa [γ, t₀] using congrArg Subtype.val hmem
  -- Step 2: Extend time-invariance to negative `t` and conclude `g ∈ Fix(φ) ⊓ K = ⊥`.
  have hfix_g : g ∈ fixedSubgroup φ := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hnonneg t ht
    · have hneg : 0 ≤ -t := by linarith
      calc
        φ t g = φ t (φ (-t) g) := by rw [hnonneg (-t) hneg]
        _ = (φ t * φ (-t)) g := rfl
        _ = φ (t + -t) g := by rw [← φ.map_add]
        _ = g := by simp
  have hK_g : g ∈ K := by
    simpa using hg 0 le_rfl
  have hmem_inf : g ∈ fixedSubgroup φ ⊓ K := ⟨hfix_g, hK_g⟩
  rwa [hfix, Subgroup.mem_bot] at hmem_inf

/-- Complete characterization of global observability in terms of discreteness of the
unobservable subgroup and triviality of `Fix(φ) ⊓ K`. -/
theorem isObservable_iff_discreteTopology_and_inf_eq_bot
    (φ : OneParamMulAut G) (K : Subgroup G) :
    IsObservable φ K ↔
      DiscreteTopology (unobservableSubgroup φ K) ∧ fixedSubgroup φ ⊓ K = ⊥ := by
  constructor
  · intro hobs
    have hbot := (isObservable_iff_unobservableSubgroup_eq_bot φ K).mp hobs
    refine ⟨?_, ?_⟩
    · rw [discreteTopology_iff_isOpen_singleton]
      intro ⟨x, hx⟩
      have hx1 : x = 1 := (Subgroup.eq_bot_iff_forall _).mp hbot x hx
      subst hx1
      convert isOpen_univ
      ext ⟨y, hy⟩
      simp [(Subgroup.eq_bot_iff_forall _).mp hbot y hy]
    · rw [eq_bot_iff]
      calc
        fixedSubgroup φ ⊓ K ≤ twoSidedUnobservableSubgroup φ K :=
          fixedSubgroup_inf_le_twoSidedUnobservableSubgroup φ K
        _ ≤ unobservableSubgroup φ K :=
          twoSidedUnobservableSubgroup_le_unobservableSubgroup φ K
        _ = ⊥ := hbot
  · rintro ⟨hdisc, hfix⟩
    exact isObservable_of_discreteTopology_of_inf_eq_bot φ K hdisc hfix

end GlobalDiscreteCharacterization

section CongruenceAndTransport

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Observability depends only on the subgroup `K`. -/
theorem isObservable_congr_subgroup (φ : OneParamMulAut G) {K₁ K₂ : Subgroup G}
    (hK : K₁ = K₂) :
    IsObservable φ K₁ ↔ IsObservable φ K₂ := by
  subst hK
  rfl

/-- Local observability depends only on the subgroup `K`. -/
theorem isLocallyObservable_congr_subgroup (φ : OneParamMulAut G) {K₁ K₂ : Subgroup G}
    (hK : K₁ = K₂) :
    IsLocallyObservable φ K₁ ↔ IsLocallyObservable φ K₂ := by
  subst hK
  rfl

/-- Two homomorphisms with equal kernels induce equivalent observability properties. -/
theorem isObservable_ker_congr (φ : OneParamMulAut G) {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (h₁ : G →* H₁) (h₂ : G →* H₂) (hker : h₁.ker = h₂.ker) :
    IsObservable φ h₁.ker ↔ IsObservable φ h₂.ker :=
  isObservable_congr_subgroup φ hker

/-- Two homomorphisms with equal kernels induce equivalent local observability properties. -/
theorem isLocallyObservable_ker_congr (φ : OneParamMulAut G) {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (h₁ : G →* H₁) (h₂ : G →* H₂) (hker : h₁.ker = h₂.ker) :
    IsLocallyObservable φ h₁.ker ↔ IsLocallyObservable φ h₂.ker :=
  isLocallyObservable_congr_subgroup φ hker

private lemma mem_unobservableSubgroup_conj_iff {H : Type*} [Group H] [TopologicalSpace H]
    (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
    (φ : OneParamMulAut G) (K : Subgroup G) (y : H) :
    y ∈ unobservableSubgroup (OneParamMulAut.conj e he he' φ) (K.map e.toMonoidHom) ↔
      e.symm y ∈ unobservableSubgroup φ K := by
  constructor
  · intro hy t ht
    obtain ⟨k, hk, heq⟩ := hy t ht
    simp only [OneParamMulAut.conj_apply, MulEquiv.coe_toMonoidHom] at heq
    rwa [← e.injective heq]
  · intro hy t ht
    exact ⟨φ t (e.symm y), hy t ht, by simp⟩

/-- Global observability is invariant under topological group isomorphisms. -/
theorem isObservable_conj_iff {H : Type*} [Group H] [TopologicalSpace H]
    (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
    (φ : OneParamMulAut G) (K : Subgroup G) :
    IsObservable (OneParamMulAut.conj e he he' φ) (K.map e.toMonoidHom) ↔
      IsObservable φ K := by
  rw [isObservable_iff_unobservableSubgroup_eq_bot, isObservable_iff_unobservableSubgroup_eq_bot,
    Subgroup.eq_bot_iff_forall, Subgroup.eq_bot_iff_forall]
  constructor
  · intro hH g hg
    have hmap : e g ∈ unobservableSubgroup (OneParamMulAut.conj e he he' φ) (K.map e.toMonoidHom) :=
      (mem_unobservableSubgroup_conj_iff e he he' φ K (e g)).mpr (by simp [hg])
    exact e.injective ((hH (e g) hmap).trans (map_one e).symm)
  · intro hG y hy
    have h1 := hG (e.symm y) ((mem_unobservableSubgroup_conj_iff e he he' φ K y).mp hy)
    simpa using congrArg e h1

/-- Local observability is invariant under topological group isomorphisms. -/
theorem isLocallyObservable_conj_iff {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
    (φ : OneParamMulAut G) (K : Subgroup G) :
    IsLocallyObservable (OneParamMulAut.conj e he he' φ) (K.map e.toMonoidHom) ↔
      IsLocallyObservable φ K := by
  rw [isLocallyObservable_iff_discreteTopology, isLocallyObservable_iff_discreteTopology]
  let iso : unobservableSubgroup φ K ≃ₜ
      unobservableSubgroup (OneParamMulAut.conj e he he' φ) (K.map e.toMonoidHom) :=
    { toFun := fun g ↦ ⟨e g.1,
        (mem_unobservableSubgroup_conj_iff e he he' φ K (e g.1)).mpr (by simp [g.2])⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        (mem_unobservableSubgroup_conj_iff e he he' φ K y.1).mp y.2⟩
      left_inv := fun g ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he'.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨fun _ ↦ iso.isEmbedding.discreteTopology, fun _ ↦ iso.symm.isEmbedding.discreteTopology⟩

end CongruenceAndTransport

section CommutatorObstruction

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every automorphism preserves the commutator subgroup, so if `commutator G ≤ K`, then
`commutator G ≤ twoSidedUnobservableSubgroup φ K`. -/
theorem commutator_le_twoSidedUnobservableSubgroup_of_le
    (φ : OneParamMulAut G) {K : Subgroup G} (hK : commutator G ≤ K) :
    commutator G ≤ twoSidedUnobservableSubgroup φ K := by
  intro g hg t
  apply hK
  have hle : commutator G ≤ Subgroup.comap (φ t).toMonoidHom (commutator G) := by
    change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ Subgroup.comap (φ t).toMonoidHom (commutator G)
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hle hg

/-- If `K` contains the commutator subgroup `[G, G]` and `[G, G]` is non-discrete, then
`(φ, π_K)` is not locally observable. -/
theorem not_isLocallyObservable_of_commutator_le [IsTopologicalGroup G]
    (φ : OneParamMulAut G) {K : Subgroup G} (hK : commutator G ≤ K)
    (hnd : ¬ DiscreteTopology (commutator G)) :
    ¬ IsLocallyObservable φ K := by
  rw [isLocallyObservable_iff_discreteTopology]
  intro hdisc
  have hle : commutator G ≤ unobservableSubgroup φ K :=
    (commutator_le_twoSidedUnobservableSubgroup_of_le φ hK).trans
      (twoSidedUnobservableSubgroup_le_unobservableSubgroup φ K)
  have hemb : Topology.IsEmbedding (Subgroup.inclusion hle) :=
    Topology.IsEmbedding.inclusion hle
  exact hnd hemb.discreteTopology

/-- If `K` contains the commutator subgroup `[G, G]` and `[G, G]` is non-discrete, then
`(φ, π_K)` is not globally observable. -/
theorem not_isObservable_of_commutator_le [IsTopologicalGroup G]
    (φ : OneParamMulAut G) {K : Subgroup G} (hK : commutator G ≤ K)
    (hnd : ¬ DiscreteTopology (commutator G)) :
    ¬ IsObservable φ K := by
  intro hobs
  have hdisc : DiscreteTopology (unobservableSubgroup φ K) :=
    (isObservable_iff_discreteTopology_and_inf_eq_bot φ K).mp hobs |>.1
  exact not_isLocallyObservable_of_commutator_le φ hK hnd
    ((isLocallyObservable_iff_discreteTopology φ K).mpr hdisc)

/-- For any group homomorphism `h : G →* H` into a commutative group `H`, `commutator G ≤ h.ker`.
Hence if `commutator G` is non-discrete, `(φ, π_{ker h})` is never locally observable. -/
theorem not_isLocallyObservable_ker_of_commGroup [IsTopologicalGroup G]
    (φ : OneParamMulAut G) {H : Type*} [CommGroup H] (h : G →* H)
    (hnd : ¬ DiscreteTopology (commutator G)) :
    ¬ IsLocallyObservable φ h.ker :=
  not_isLocallyObservable_of_commutator_le φ (Group.Abelianization.commutator_le_ker h) hnd

/-- For any group homomorphism `h : G →* H` into a commutative group `H`, if `commutator G` is
non-discrete, `(φ, π_{ker h})` is never globally observable. -/
theorem not_isObservable_ker_of_commGroup [IsTopologicalGroup G]
    (φ : OneParamMulAut G) {H : Type*} [CommGroup H] (h : G →* H)
    (hnd : ¬ DiscreteTopology (commutator G)) :
    ¬ IsObservable φ h.ker :=
  not_isObservable_of_commutator_le φ (Group.Abelianization.commutator_le_ker h) hnd

end CommutatorObstruction

end QuotientPair

/-! ### 3. Linear matrix-exponential flows and one-dimensional subspace observability -/

section LineSubgroup

/-- The one-dimensional subgroup `ℝ ∙ v` inside `Multiplicative (n → ℝ)`. -/
@[expose] def lineMultiplicativeSubgroup {n : Type*} (v : n → ℝ) :
    Subgroup (Multiplicative (n → ℝ)) where
  carrier := {w : Multiplicative (n → ℝ) | ∃ c : ℝ, w.toAdd = c • v}
  mul_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    exact ⟨ca + cb, by simp [ha, hb, add_smul]⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro a ⟨ca, ha⟩
    exact ⟨-ca, by simp [ha, neg_smul]⟩

/-- Membership in `ControlTheory.lineMultiplicativeSubgroup`. -/
@[simp]
theorem mem_lineMultiplicativeSubgroup_iff {n : Type*} (v : n → ℝ) (w : Multiplicative (n → ℝ)) :
    w ∈ lineMultiplicativeSubgroup v ↔ ∃ c : ℝ, w.toAdd = c • v :=
  Iff.rfl

private lemma lineSubgroup_non_discrete {n : Type*} {v : n → ℝ} (hv : v ≠ 0) :
    ¬ DiscreteTopology (lineMultiplicativeSubgroup v) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro hopen
  have h1 := hopen (1 : lineMultiplicativeSubgroup v)
  rw [isOpen_induced_iff] at h1
  obtain ⟨U, hUopen, hUeq⟩ := h1
  have h1U : (1 : Multiplicative (n → ℝ)) ∈ U := by
    have hmem : (1 : lineMultiplicativeSubgroup v) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact Set.mem_singleton _
    exact hmem
  let γ : ℝ → Multiplicative (n → ℝ) := fun c ↦ Multiplicative.ofAdd (c • v)
  have hγ_cont : Continuous γ :=
    continuous_ofAdd.comp (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ γ ⁻¹' U := by simpa [γ] using h1U
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (hγ_cont.isOpen_preimage U hUopen) 0 h0
  have hmemU : γ (δ / 2) ∈ U := by
    apply hδball
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδpos)]
    linarith
  have hmemSub : (⟨γ (δ / 2), ⟨δ / 2, rfl⟩⟩ : lineMultiplicativeSubgroup v) ∈
      Subtype.val ⁻¹' U := hmemU
  rw [hUeq, Set.mem_singleton_iff, Subtype.ext_iff] at hmemSub
  have hsmul : (δ / 2) • v = 0 := by
    simpa [γ] using congrArg Multiplicative.toAdd hmemSub
  rcases smul_eq_zero.mp hsmul with hδ0 | hv0
  · linarith
  · exact hv hv0

end LineSubgroup

section MatrixExpFlow

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_add_mulVec (D : Matrix n n ℝ) (s t : ℝ) (v : n → ℝ) :
    NormedSpace.exp ((s + t) • D) *ᵥ v =
      NormedSpace.exp (s • D) *ᵥ (NormedSpace.exp (t • D) *ᵥ v) := by
  rw [add_smul, Matrix.exp_add_of_commute (s • D) (t • D)
    (((Commute.refl D).smul_left s).smul_right t), Matrix.mulVec_mulVec]

/-- The linear automorphism `v ↦ exp (t • D) *ᵥ v` of `Multiplicative (n → ℝ)`. -/
@[expose] noncomputable def matrixExpMulAut (D : Matrix n n ℝ) (t : ℝ) :
    MulAut (Multiplicative (n → ℝ)) where
  toFun v := Multiplicative.ofAdd (NormedSpace.exp (t • D) *ᵥ v.toAdd)
  invFun v := Multiplicative.ofAdd (NormedSpace.exp ((-t) • D) *ᵥ v.toAdd)
  left_inv v := by
    simp only [toAdd_ofAdd]
    rw [← exp_smul_add_mulVec, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      ofAdd_toAdd]
  right_inv v := by
    simp only [toAdd_ofAdd]
    rw [← exp_smul_add_mulVec, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      ofAdd_toAdd]
  map_mul' u v := by
    simp only [toAdd_mul, Matrix.mulVec_add, ofAdd_add]

/-- The continuous one-parameter group of automorphisms `t ↦ exp (t • D)` on
`Multiplicative (n → ℝ)`. -/
@[expose] noncomputable def OneParamMulAut.ofMatrixExp (D : Matrix n n ℝ) :
    OneParamMulAut (Multiplicative (n → ℝ)) where
  toFun := matrixExpMulAut D
  map_zero' := by
    ext v i
    simp [matrixExpMulAut]
  map_add' s t := by
    ext v i
    simp [matrixExpMulAut, exp_smul_add_mulVec]
  continuous_apply' v :=
    continuous_ofAdd.comp <| by
      open scoped Matrix.Norms.Operator in
      have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • D) :=
        NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      open scoped Matrix.Norms.Operator in
      let L : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
        ⟨⟨fun M ↦ M *ᵥ v.toAdd, fun _ _ ↦ Matrix.add_mulVec _ _ _⟩,
          fun _ _ ↦ Matrix.smul_mulVec _ _ _⟩
      exact L.continuous_of_finiteDimensional.comp hexp

/-- Evaluation formula for `OneParamMulAut.ofMatrixExp`. -/
@[simp]
theorem OneParamMulAut.ofMatrixExp_apply (D : Matrix n n ℝ) (t : ℝ)
    (v : Multiplicative (n → ℝ)) :
    OneParamMulAut.ofMatrixExp D t v =
      Multiplicative.ofAdd (NormedSpace.exp (t • D) *ᵥ v.toAdd) :=
  rfl

private lemma exp_smul_mulVec_of_eigenvector (D : Matrix n n ℝ) {v : n → ℝ} {μ : ℝ}
    (heig : D *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • D) *ᵥ v = Real.exp (t * μ) • v := by
  -- Step 1: Compute `(t • D) ^ k *ᵥ v = (t * μ) ^ k • v` inductively for every `k : ℕ`.
  have hpow : ∀ k : ℕ, (t • D) ^ k *ᵥ v = (t * μ) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((t • D) ^ (k + 1)) *ᵥ v
          = ((t • D) ^ k * (t • D)) *ᵥ v := by rw [pow_succ]
        _ = (t • D) ^ k *ᵥ ((t • D) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (t • D) ^ k *ᵥ (t • (D *ᵥ v)) := by rw [Matrix.smul_mulVec]
        _ = (t • D) ^ k *ᵥ ((t * μ) • v) := by rw [heig, smul_smul]
        _ = (t * μ) • ((t • D) ^ k *ᵥ v) := Matrix.mulVec_smul _ _ _
        _ = (t * μ) ^ (k + 1) • v := by rw [ih, smul_smul, mul_comm, pow_succ]
  -- Step 2: Match the coordinatewise matrix exponential series with `Real.exp (t * μ) * v i`.
  ext i
  have hcoord :
      HasSum (fun k : ℕ ↦ ∑ j : n, ((Nat.factorial k : ℝ)⁻¹ * ((t • D) ^ k) i j) * v j)
        ((NormedSpace.exp (t • D) *ᵥ v) i) := by
    have hj : ∀ j ∈ Finset.univ,
        HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ * ((t • D) ^ k) i j) * v j)
          (NormedSpace.exp (t • D) i j * v j) := by
      intro j _
      have h0 := (Matrix.exp_series_hasSum_exp_apply (t • D) i j).mul_right (v j)
      refine h0.congr_fun fun k ↦ ?_
      simp [Rat.smul_def]
    simpa [Matrix.mulVec, dotProduct] using hasSum_sum hj
  have hre :
      HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ * (t * μ) ^ k) * v i)
        (Real.exp (t * μ) * v i) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)).mul_right (v i)
    rw [← Real.exp_eq_exp_ℝ] at h0
    refine h0.congr_fun fun k ↦ ?_
    simp [smul_eq_mul]
  have hfun_eq :
      (fun k : ℕ ↦ ∑ j : n, ((Nat.factorial k : ℝ)⁻¹ * ((t • D) ^ k) i j) * v j) =
        (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ * (t * μ) ^ k) * v i) := by
    funext k
    have hmul : (∑ j : n, ((Nat.factorial k : ℝ)⁻¹ * ((t • D) ^ k) i j) * v j) =
        (Nat.factorial k : ℝ)⁻¹ * ((t • D) ^ k *ᵥ v) i := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, hpow k]
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun_eq] at hcoord
  exact hcoord.unique hre

private lemma mem_unobservableSubgroup_lineSubgroup_iff
    (D : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0) :
    Multiplicative.ofAdd v ∈
      QuotientPair.unobservableSubgroup (OneParamMulAut.ofMatrixExp D)
        (lineMultiplicativeSubgroup v) ↔ ∃ μ : ℝ, D *ᵥ v = μ • v := by
  rw [QuotientPair.mem_unobservableSubgroup_iff]
  constructor
  · -- Step 1: Differentiate `(exp (t • D) *ᵥ v) i₀ / v i₀` on `(0, ∞)` at `t = 0`.
    intro hall
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    let μfn : ℝ → ℝ := fun t ↦ (NormedSpace.exp (t • D) *ᵥ v) i₀ / v i₀
    let μ : ℝ := (D *ᵥ v) i₀ / v i₀
    have hexp_deriv : ∀ i : n,
        HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • D) *ᵥ v) i) ((D *ᵥ v) i) 0 := by
      intro i
      have hd := Matrix.hasDerivAt_exp_smul_mulVec D v 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at hd
      rw [hasDerivAt_pi] at hd
      exact hd i
    have hμ_deriv : HasDerivAt μfn μ 0 := by
      simpa [μfn, μ] using (hexp_deriv i₀).div_const (v i₀)
    refine ⟨μ, funext fun i ↦ ?_⟩
    have hprod_deriv : HasDerivAt (fun t : ℝ ↦ μfn t * v i) (μ * v i) 0 :=
      hμ_deriv.mul_const (v i)
    have heq_on : Set.EqOn (fun t : ℝ ↦ (NormedSpace.exp (t • D) *ᵥ v) i)
        (fun t : ℝ ↦ μfn t * v i) (Set.Ioi 0) := by
      intro t ht
      obtain ⟨c, hc⟩ := (mem_lineMultiplicativeSubgroup_iff v _).mp (hall t (le_of_lt ht))
      simp only [OneParamMulAut.ofMatrixExp_apply, toAdd_ofAdd] at hc
      have hci : (NormedSpace.exp (t • D) *ᵥ v) i = c * v i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i
      have hci₀ : (NormedSpace.exp (t • D) *ᵥ v) i₀ = c * v i₀ := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i₀
      have hce : c = μfn t := by
        simp only [μfn, hci₀]
        field_simp
      exact hci.trans (congrArg (· * v i) hce)
    have h0eq : μfn 0 * v i = (NormedSpace.exp ((0 : ℝ) • D) *ᵥ v) i := by
      simp [μfn, hi₀]
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ μfn t * v i) ((D *ᵥ v) i) (Set.Ioi 0) 0 :=
      (hexp_deriv i).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall heq_on.symm) h0eq
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi (0 : ℝ)) h1
      hprod_deriv.hasDerivWithinAt
  · -- Step 2: Eigenvectors stay on the line `ℝ ∙ v` with scalar `Real.exp (t * μ)`.
    rintro ⟨μ, hμ⟩ t _
    rw [OneParamMulAut.ofMatrixExp_apply, toAdd_ofAdd, mem_lineMultiplicativeSubgroup_iff]
    exact ⟨Real.exp (t * μ), exp_smul_mulVec_of_eigenvector D hμ t⟩

private lemma unobservableSubgroup_lineSubgroup_eq_bot_of_not_mem
    (D : Matrix n n ℝ) (v : n → ℝ)
    (hv_not_I : Multiplicative.ofAdd v ∉
      QuotientPair.unobservableSubgroup (OneParamMulAut.ofMatrixExp D)
        (lineMultiplicativeSubgroup v)) :
    QuotientPair.unobservableSubgroup (OneParamMulAut.ofMatrixExp D)
      (lineMultiplicativeSubgroup v) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro w hw
  by_contra hw1
  have hw0 := hw 0 le_rfl
  simp only [OneParamMulAut.map_zero, MulAut.one_apply] at hw0
  obtain ⟨c, hc⟩ := (mem_lineMultiplicativeSubgroup_iff v w).mp hw0
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hw1
    apply Multiplicative.toAdd.injective
    simpa using hc
  apply hv_not_I
  intro t ht
  obtain ⟨c', hc'⟩ := (mem_lineMultiplicativeSubgroup_iff v _).mp (hw t ht)
  simp only [OneParamMulAut.ofMatrixExp_apply, toAdd_ofAdd] at hc' ⊢
  rw [hc, Matrix.mulVec_smul] at hc'
  refine ⟨c⁻¹ * c', ?_⟩
  have h1 : c⁻¹ • (c • (NormedSpace.exp (t • D) *ᵥ v)) = c⁻¹ • (c' • v) :=
    congrArg (c⁻¹ • ·) hc'
  have h2 : NormedSpace.exp (t • D) *ᵥ v = (c⁻¹ * c') • v := by
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul] at h1
  simpa using h2

/-- For a one-dimensional subspace `K_v = ℝ ∙ v` (`v ≠ 0`), `(exp(t D), π_{K_v})` is locally
observable if and only if `v` is not an eigenvector of `D`. -/
theorem isLocallyObservable_ofMatrixExp_lineSubgroup_iff
    (D : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0) :
    QuotientPair.IsLocallyObservable (OneParamMulAut.ofMatrixExp D)
      (lineMultiplicativeSubgroup v) ↔ ¬ ∃ μ : ℝ, D *ᵥ v = μ • v := by
  rw [QuotientPair.isLocallyObservable_iff_discreteTopology,
    ← mem_unobservableSubgroup_lineSubgroup_iff D hv]
  let Iplus := QuotientPair.unobservableSubgroup (OneParamMulAut.ofMatrixExp D)
    (lineMultiplicativeSubgroup v)
  constructor
  · intro hdisc hvI
    have hle : lineMultiplicativeSubgroup v ≤ Iplus := by
      rintro w ⟨c, hc⟩ t ht
      obtain ⟨c', hc'⟩ := (mem_lineMultiplicativeSubgroup_iff v _).mp (hvI t ht)
      simp only [OneParamMulAut.ofMatrixExp_apply, toAdd_ofAdd] at hc' ⊢
      refine ⟨c * c', ?_⟩
      rw [hc, Matrix.mulVec_smul, hc', smul_smul, toAdd_ofAdd]
    have hemb : Topology.IsEmbedding (Subgroup.inclusion hle) :=
      Topology.IsEmbedding.inclusion hle
    exact lineSubgroup_non_discrete hv hemb.discreteTopology
  · intro hv_not_I
    rw [unobservableSubgroup_lineSubgroup_eq_bot_of_not_mem D v hv_not_I]
    infer_instance

/-- For a one-dimensional subspace `K_v = ℝ ∙ v` (`v ≠ 0`), `(exp(t D), π_{K_v})` is globally
observable if and only if `v` is not an eigenvector of `D`. -/
theorem isObservable_ofMatrixExp_lineSubgroup_iff
    (D : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0) :
    QuotientPair.IsObservable (OneParamMulAut.ofMatrixExp D)
      (lineMultiplicativeSubgroup v) ↔ ¬ ∃ μ : ℝ, D *ᵥ v = μ • v := by
  rw [← isLocallyObservable_ofMatrixExp_lineSubgroup_iff D hv]
  constructor
  · intro hobs
    exact (QuotientPair.isLocallyObservable_iff_discreteTopology _ _).mpr
      ((QuotientPair.isObservable_iff_discreteTopology_and_inf_eq_bot
        (OneParamMulAut.ofMatrixExp D) (lineMultiplicativeSubgroup v)).mp hobs).1
  · intro hloc
    by_contra hnobs
    have hvI : Multiplicative.ofAdd v ∈
        QuotientPair.unobservableSubgroup (OneParamMulAut.ofMatrixExp D)
          (lineMultiplicativeSubgroup v) := by
      by_contra hv_not_I
      have hbot := unobservableSubgroup_lineSubgroup_eq_bot_of_not_mem D v hv_not_I
      exact hnobs ((QuotientPair.isObservable_iff_unobservableSubgroup_eq_bot _ _).mpr hbot)
    exact (isLocallyObservable_ofMatrixExp_lineSubgroup_iff D hv).mp hloc
      ((mem_unobservableSubgroup_lineSubgroup_iff D hv).mp hvI)

/-- Concrete positive and eigenvector-sharpness witnesses under standard Lean axioms for
one-dimensional quotient observability under `OneParamMulAut.ofMatrixExp`. -/
theorem witness_matrixExp_lineSubgroup_observable_and_eigenvector :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let v_obs : Fin 2 → ℝ := ![0, 1]
    let v_eig : Fin 2 → ℝ := ![1, 0]
    QuotientPair.IsObservable (OneParamMulAut.ofMatrixExp D)
        (lineMultiplicativeSubgroup v_obs) ∧
      ¬ QuotientPair.IsLocallyObservable (OneParamMulAut.ofMatrixExp D)
        (lineMultiplicativeSubgroup v_eig) := by
  intro D v_obs v_eig
  have hv_obs_ne : v_obs ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [v_obs] at h1
  have hv_eig_ne : v_eig ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v_eig] at h0
  rw [isObservable_ofMatrixExp_lineSubgroup_iff D hv_obs_ne,
    isLocallyObservable_ofMatrixExp_lineSubgroup_iff D hv_eig_ne, not_not]
  constructor
  · rintro ⟨μ, hμ⟩
    have h0 := congrFun hμ 0
    simp [D, v_obs, Matrix.mulVec, dotProduct] at h0
  · refine ⟨0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [D, v_eig, Matrix.mulVec, dotProduct]

end MatrixExpFlow

end ControlTheory
