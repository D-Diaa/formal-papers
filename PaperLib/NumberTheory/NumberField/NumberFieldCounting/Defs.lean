/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.NumberTheory.LocalField.Discriminant.Basic
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Mass
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.NumberField.Discriminant.Relative
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant

/-!
# Canonical Carriers for Malle Counting, Pushforward Discriminants, and $H^1_{\mathrm{ur}}$

This module establishes the foundational, domain-canonical infrastructure for counting extensions
of a number field $k$ with prescribed transitive permutation Galois group $G \le S_n$ ordered by
relative discriminant, together with:

1. **Permutation index and Malle's $a$-invariant**: `PaperLib.Equiv.Perm.permIndex`,
   `PaperLib.Subgroup.malleA`, `PaperLib.Subgroup.IsConcentratedIn`,
   `PaperLib.Subgroup.IsConcentrated`, and `PaperLib.Subgroup.pushforwardPermIndex`.
2. **Galois surjections, field families, and discriminants**:
   `PaperLib.NumberField.ContinuousSurjection`,
   `PaperLib.NumberField.ContinuousSurjection.fixedFieldOfStab`,
   `PaperLib.NumberField.ContinuousSurjection.relDiscrIdeal`,
   `PaperLib.NumberField.ContinuousSurjection.relDiscrNorm`,
   `PaperLib.NumberField.galoisExtensionSet`, `PaperLib.NumberField.galoisExtensionSetBounded`,
   `PaperLib.NumberField.galoisExtensionCount`,
   `PaperLib.NumberField.continuousSurjectionBounded`, and
   `PaperLib.NumberField.continuousSurjectionCount`.
3. **Malle's $b$-invariant and twisted $b$-invariant**: `PaperLib.NumberField.malleB`,
   `PaperLib.NumberField.twistedMalleB`, built on the canonical profinite cyclotomic character
   `TauCeti.profiniteCyclotomicCharacter`.
4. **Canonical open conjectures**: `PaperLib.NumberField.NumberFieldCountingConjecture`,
   `PaperLib.NumberField.WeakMalleConjecture`, `PaperLib.NumberField.StrongMalleConjecture`,
   `PaperLib.NumberField.TwistedNumberFieldCountingConjecture`, and
   `PaperLib.NumberField.WeakMallePushforwardConjecture` (strictly as `def ... : Prop` predicates).
5. **Unramified continuous Galois cohomology $H^1_{\mathrm{ur}}(k, A)$**:
   `PaperLib.NumberField.unramifiedH1` on
   `TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup k) A`, defined by vanishing on every
   finite inertia subgroup and every archimedean decomposition group.
6. **Local discriminant exponents and pushforward discriminant $q_*\mathrm{disc}_G(\pi)$**:
   `PaperLib.NumberField.localDiscrExp`, `PaperLib.NumberField.pushforwardLocalDiscrExp`,
   `PaperLib.NumberField.pushforwardDiscrNorm`, and `PaperLib.NumberField.pushforwardDiscrBounded`.
7. **Wreath products in the imprimitive representation and imprimitive tower types**:
   `PaperLib.Subgroup.wreathSubgroup`, `PaperLib.Subgroup.IsImprimitiveTowerType`, and
   `PaperLib.Subgroup.regularPermSubgroup`.

## Main declarations

- `PaperLib.Equiv.Perm.permIndex`, `PaperLib.Subgroup.malleA`,
  `PaperLib.Subgroup.IsConcentratedIn`, `PaperLib.Subgroup.IsConcentrated`,
  `PaperLib.Subgroup.pushforwardPermIndex`
- `PaperLib.NumberField.ContinuousSurjection`,
  `PaperLib.NumberField.ContinuousSurjection.relDiscrNorm`,
  `PaperLib.NumberField.galoisExtensionSet`, `PaperLib.NumberField.galoisExtensionCount`,
  `PaperLib.NumberField.continuousSurjectionCount`
- `PaperLib.NumberField.malleB`, `PaperLib.NumberField.malleB_le_card`,
  `PaperLib.NumberField.malleB_pos`, `PaperLib.NumberField.twistedCyclotomicAction`,
  `PaperLib.NumberField.twistedCyclotomicAction_eq`, `PaperLib.NumberField.twistedMalleB`,
  `PaperLib.NumberField.unramifiedH1`
- `PaperLib.NumberField.NumberFieldCountingConjecture`,
  `PaperLib.NumberField.TwistedNumberFieldCountingConjecture`,
  `PaperLib.NumberField.WeakMallePushforwardConjecture`
- `PaperLib.NumberField.pushforwardDiscrNorm`, `PaperLib.Subgroup.wreathSubgroup`,
  `PaperLib.Subgroup.mem_wreathBaseSubgroup_iff`, `PaperLib.Subgroup.IsImprimitiveTowerType`
-/

public section

open scoped NumberField Topology BigOperators Pointwise
open Asymptotics Filter IsDedekindDomain TauCeti

universe u

/-! ### 1. Permutation index, Malle's $a$-invariant, concentration, and pushforward index -/

namespace PaperLib

namespace Equiv.Perm

section PermIndex

variable {n : ℕ}

/-- The **index** of a permutation $g \in S_n$ is $\mathrm{ind}(g) = n - \#\{\text{orbits of } g\}$,
where every fixed point counts as an orbit (`TauCeti.orbitCount`). -/
@[expose] noncomputable def permIndex (g : Equiv.Perm (Fin n)) : ℕ :=
  n - TauCeti.orbitCount g

/-- Definitional unfolding of `PaperLib.Equiv.Perm.permIndex`. -/
theorem permIndex_def (g : Equiv.Perm (Fin n)) :
    permIndex g = n - TauCeti.orbitCount g := rfl

/-- The identity permutation has index `0`. -/
@[simp, grind =]
theorem permIndex_one : permIndex (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [permIndex_def, TauCeti.orbitCount_one, Nat.card_fin, Nat.sub_self]

/-- Conjugation preserves the permutation index. -/
@[simp, grind =]
theorem permIndex_conj (g h : Equiv.Perm (Fin n)) :
    permIndex (h * g * h⁻¹) = permIndex g := by
  rw [permIndex_def, permIndex_def, TauCeti.orbitCount_conj]

/-- A permutation has index strictly less than `n` whenever `n > 0`. -/
theorem permIndex_lt_of_pos (hn : 0 < n) (g : Equiv.Perm (Fin n)) : permIndex g < n := by
  rw [permIndex_def, TauCeti.orbitCount_def]
  have : Nonempty (Quotient (_root_.Equiv.Perm.SameCycle.setoid g)) := ⟨Quotient.mk'' ⟨0, hn⟩⟩
  have hpos : 0 < Nat.card (Quotient (_root_.Equiv.Perm.SameCycle.setoid g)) := Nat.card_pos
  omega

/-- The index of `g` vanishes if and only if `g = 1`. -/
@[simp, grind =]
theorem permIndex_eq_zero_iff (g : Equiv.Perm (Fin n)) : permIndex g = 0 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact permIndex_one⟩
  rw [permIndex_def] at h
  have hle : TauCeti.orbitCount g ≤ n := by
    simpa [Nat.card_fin] using Equiv.Perm.orbitCount_le_card g
  have heq : TauCeti.orbitCount g = n := by omega
  rw [TauCeti.orbitCount_def] at heq
  have : Fintype (Quotient (_root_.Equiv.Perm.SameCycle.setoid g)) := Fintype.ofFinite _
  have hbij : Function.Bijective (Quotient.mk (_root_.Equiv.Perm.SameCycle.setoid g) : Fin n → _) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨Quotient.mk_surjective, by simpa [Nat.card_eq_fintype_card] using heq.symm⟩
  ext x
  have hgx : g x = x := (hbij.1 (Quotient.sound ⟨1, by simp⟩)).symm
  simp [hgx]

/-- Every non-identity permutation has strictly positive index. -/
theorem permIndex_pos_of_ne_one {g : Equiv.Perm (Fin n)} (hg : g ≠ 1) : 0 < permIndex g :=
  Nat.pos_of_ne_zero (mt (permIndex_eq_zero_iff g).mp hg)

/-- Every permutation has index at most `n`. -/
theorem permIndex_le (g : Equiv.Perm (Fin n)) : permIndex g ≤ n := Nat.sub_le _ _

/-- A transposition `Equiv.swap a b` (`a ≠ b`) has permutation index `1`. -/
theorem permIndex_swap {a b : Fin n} (hab : a ≠ b) : permIndex (Equiv.swap a b) = 1 := by
  rw [permIndex_def]
  have hswap := TauCeti.orbitCount_mul_swap_add_one (τ := (1 : Equiv.Perm (Fin n)))
    (a := a) (p := b) rfl hab
  rw [one_mul, TauCeti.orbitCount_one, Nat.card_fin] at hswap
  omega

/-- Transporting a permutation along an equivalence `Fin n ≃ Fin m` preserves `permIndex`. -/
theorem permIndex_permCongr {m : ℕ} (e : Fin n ≃ Fin m) (g : Equiv.Perm (Fin n)) :
    permIndex (e.permCongr g) = permIndex g := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  have hconj : e.permCongr g = e * g * e⁻¹ := by ext x; simp [Equiv.Perm.mul_apply]
  rw [permIndex_def, permIndex_def, hconj, TauCeti.orbitCount_conj]

end PermIndex

end Equiv.Perm

namespace Subgroup

section MalleA

variable {n : ℕ}

/-- **Malle's $a$-invariant** of a subset $U \subseteq S_n$:
$a(U) = \min_{g \in U \setminus \{1\}} \mathrm{ind}(g)$, or $0$ if $U \subseteq \{1\}$. -/
@[expose] noncomputable def malleASet (U : Set (Equiv.Perm (Fin n))) : ℕ :=
  sInf (Equiv.Perm.permIndex '' (U \ {1}))

/-- Definitional unfolding of `PaperLib.Subgroup.malleASet`. -/
theorem malleASet_def (U : Set (Equiv.Perm (Fin n))) :
    malleASet U = sInf (Equiv.Perm.permIndex '' (U \ {1})) := rfl

/-- **Malle's $a$-invariant** of a permutation subgroup $G \le S_n$. -/
@[expose] noncomputable def malleA (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  malleASet (G : Set (Equiv.Perm (Fin n)))

/-- Definitional unfolding of `PaperLib.Subgroup.malleA`. -/
theorem malleA_def (G : Subgroup (Equiv.Perm (Fin n))) :
    malleA G = sInf (Equiv.Perm.permIndex '' ((G : Set (Equiv.Perm (Fin n))) \ {1})) := rfl

/-- If $U$ contains a non-identity element, then `malleASet U` is achieved at some
$g \in U \setminus \{1\}$. -/
theorem exists_mem_malleASet_eq {U : Set (Equiv.Perm (Fin n))} (hne : (U \ {1}).Nonempty) :
    ∃ g ∈ U, g ≠ 1 ∧ Equiv.Perm.permIndex g = malleASet U := by
  rcases Nat.sInf_mem (hne.image Equiv.Perm.permIndex) with ⟨g, ⟨hgU, hg1⟩, hgeq⟩
  exact ⟨g, hgU, hg1, hgeq⟩

/-- Every non-identity element $g \in U$ satisfies `malleASet U ≤ permIndex g`. -/
theorem malleASet_le_permIndex {U : Set (Equiv.Perm (Fin n))} {g : Equiv.Perm (Fin n)}
    (hgU : g ∈ U) (hg1 : g ≠ 1) : malleASet U ≤ Equiv.Perm.permIndex g :=
  Nat.sInf_le ⟨g, ⟨hgU, hg1⟩, rfl⟩

/-- `malleASet U` is strictly positive whenever `U` contains a non-identity element. -/
theorem malleASet_pos {U : Set (Equiv.Perm (Fin n))} (hne : (U \ {1}).Nonempty) :
    0 < malleASet U := by
  obtain ⟨g, _, hg1, hgeq⟩ := exists_mem_malleASet_eq hne
  exact hgeq ▸ Equiv.Perm.permIndex_pos_of_ne_one hg1

/-- Every non-identity element $g \in G$ satisfies `malleA G ≤ permIndex g`. -/
theorem malleA_le_permIndex {G : Subgroup (Equiv.Perm (Fin n))} {g : Equiv.Perm (Fin n)}
    (hgG : g ∈ G) (hg1 : g ≠ 1) : malleA G ≤ Equiv.Perm.permIndex g :=
  malleASet_le_permIndex hgG hg1

/-- For a nontrivial subgroup $G \le S_n$, `malleA G` is strictly positive. -/
theorem malleA_pos {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) : 0 < malleA G := by
  apply malleASet_pos; by_contra h
  exact hG ((Subgroup.eq_bot_iff_forall G).mpr fun g hg ↦ by_contra fun hg1 ↦ h ⟨g, hg, hg1⟩)

/-- Antitonicity of `malleASet` on subsets containing a non-identity element. -/
theorem malleASet_anti {U V : Set (Equiv.Perm (Fin n))} (hUV : U ⊆ V)
    (hU : (U \ {1}).Nonempty) : malleASet V ≤ malleASet U := by
  obtain ⟨g, hgU, hg1, hgeq⟩ := exists_mem_malleASet_eq hU
  exact hgeq ▸ malleASet_le_permIndex (hUV hgU) hg1

/-- The subgroup of $G$ generated by all minimal-index elements of $G$. -/
@[expose] noncomputable def minIndexSubgroup (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure
    {g ∈ (G : Set (Equiv.Perm (Fin n))) | g ≠ 1 ∧ Equiv.Perm.permIndex g = malleA G}

/-- Definitional unfolding of `PaperLib.Subgroup.minIndexSubgroup`. -/
theorem minIndexSubgroup_def (G : Subgroup (Equiv.Perm (Fin n))) :
    minIndexSubgroup G =
      Subgroup.closure
        {g ∈ (G : Set (Equiv.Perm (Fin n))) | g ≠ 1 ∧ Equiv.Perm.permIndex g = malleA G} :=
  rfl

/-- `minIndexSubgroup G` is contained in `G`. -/
theorem minIndexSubgroup_le (G : Subgroup (Equiv.Perm (Fin n))) : minIndexSubgroup G ≤ G :=
  (Subgroup.closure_le G).mpr fun _ hg ↦ hg.1

/-- `minIndexSubgroup G` is normal in `G` because permutation index is constant on conjugacy
classes. -/
theorem minIndexSubgroup_normal_in (G : Subgroup (Equiv.Perm (Fin n))) :
    ((minIndexSubgroup G).subgroupOf G).Normal := by
  constructor; intro x hx g; change g.1 * x.1 * g.1⁻¹ ∈ minIndexSubgroup G
  rw [minIndexSubgroup_def] at hx ⊢
  refine Subgroup.closure_induction
    (p := fun y _ ↦ g.1 * y * g.1⁻¹ ∈ minIndexSubgroup G) ?_ (by simp) ?_ ?_ hx
  · intro y hy
    refine Subgroup.subset_closure ⟨G.mul_mem (G.mul_mem g.2 hy.1) (G.inv_mem g.2),
      fun heq ↦ hy.2.1 (by simpa [mul_assoc] using congrArg (fun z ↦ g.1⁻¹ * z * g.1) heq),
      by rw [Equiv.Perm.permIndex_conj, hy.2.2]⟩
  · intro y z _ _ hy hz
    convert Subgroup.mul_mem _ hy hz using 1; group
  · intro y _ hy
    convert Subgroup.inv_mem _ hy using 1; group

/-- A permutation subgroup $G \le S_n$ is **concentrated in** a proper normal subgroup
$T \triangleleft G$ if $T < G$, $T$ is normal in $G$, and $T$ contains every minimal-index element
of $G$. -/
@[expose] def IsConcentratedIn (G T : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  T < G ∧ (T.subgroupOf G).Normal ∧
    ∀ g ∈ G, g ≠ 1 → Equiv.Perm.permIndex g = malleA G → g ∈ T

/-- Definitional unfolding of `PaperLib.Subgroup.IsConcentratedIn`. -/
@[grind =]
theorem isConcentratedIn_iff (G T : Subgroup (Equiv.Perm (Fin n))) :
    IsConcentratedIn G T ↔
      T < G ∧ (T.subgroupOf G).Normal ∧
        ∀ g ∈ G, g ≠ 1 → Equiv.Perm.permIndex g = malleA G → g ∈ T :=
  Iff.rfl

/-- A permutation subgroup $G \le S_n$ is **concentrated** if it is concentrated in some proper
normal subgroup $T \triangleleft G$. -/
@[expose] def IsConcentrated (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ T : Subgroup (Equiv.Perm (Fin n)), IsConcentratedIn G T

/-- Definitional unfolding of `PaperLib.Subgroup.IsConcentrated`. -/
theorem isConcentrated_def (G : Subgroup (Equiv.Perm (Fin n))) :
    IsConcentrated G ↔ ∃ T : Subgroup (Equiv.Perm (Fin n)), IsConcentratedIn G T :=
  Iff.rfl

/-- A permutation subgroup $G$ is concentrated if and only if its minimal-index elements generate a
proper subgroup of $G$. -/
theorem isConcentrated_iff_minIndexSubgroup_lt (G : Subgroup (Equiv.Perm (Fin n))) :
    IsConcentrated G ↔ minIndexSubgroup G < G := by
  constructor
  · rintro ⟨T, hTlt, _, hTmin⟩
    have hle : minIndexSubgroup G ≤ T :=
      (Subgroup.closure_le T).mpr fun g ⟨hgG, hg1, hgmin⟩ ↦ hTmin g hgG hg1 hgmin
    exact lt_of_le_of_lt hle hTlt
  · intro hlt
    exact ⟨minIndexSubgroup G, hlt, minIndexSubgroup_normal_in G,
      fun g hgG hg1 hgmin ↦ Subgroup.subset_closure ⟨hgG, hg1, hgmin⟩⟩

/-- **Pushforward index function**: for $T \triangleleft G \le S_n$ with quotient map
$q : G \to G/T$, $(q_*\mathrm{ind})(x) = \min \{ \mathrm{ind}(h) : h \in G,\ q(h) = x \}$. -/
@[expose] noncomputable def pushforwardPermIndex {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) (x : G ⧸ T) : ℕ :=
  sInf {k : ℕ | ∃ h : G, QuotientGroup.mk h = x ∧ Equiv.Perm.permIndex h.1 = k}

/-- Definitional unfolding of `PaperLib.Subgroup.pushforwardPermIndex`. -/
theorem pushforwardPermIndex_def {G : Subgroup (Equiv.Perm (Fin n))} (T : Subgroup G)
    (x : G ⧸ T) : pushforwardPermIndex T x =
      sInf {k : ℕ | ∃ h : G, QuotientGroup.mk h = x ∧ Equiv.Perm.permIndex h.1 = k} := rfl

/-- At the identity coset, the pushforward index vanishes. -/
@[simp, grind =]
theorem pushforwardPermIndex_one {G : Subgroup (Equiv.Perm (Fin n))} (T : Subgroup G) [T.Normal] :
    pushforwardPermIndex T (1 : G ⧸ T) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨1, rfl, Equiv.Perm.permIndex_one⟩)

/-- Every lift $h \in G$ of $x \in G/T$ has index at least `pushforwardPermIndex T x`. -/
theorem pushforwardPermIndex_le {G : Subgroup (Equiv.Perm (Fin n))} (T : Subgroup G) (h : G) :
    pushforwardPermIndex T (QuotientGroup.mk h) ≤ Equiv.Perm.permIndex h.1 :=
  Nat.sInf_le ⟨h, rfl, rfl⟩

/-- The pushforward index is attained at some lift $h \in G$ of $x \in G/T$. -/
theorem exists_pushforwardPermIndex_eq {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) (x : G ⧸ T) :
    ∃ h : G, QuotientGroup.mk h = x ∧ Equiv.Perm.permIndex h.1 = pushforwardPermIndex T x := by
  obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective x
  have hne : {k : ℕ | ∃ h : G, QuotientGroup.mk h = x ∧ Equiv.Perm.permIndex h.1 = k}.Nonempty :=
    ⟨Equiv.Perm.permIndex h₀.1, h₀, hh₀, rfl⟩
  exact Nat.sInf_mem hne

/-- The **regular permutation representation** of a finite group $H$ of cardinality $m$ on
`Fin m`, chosen via a bijection `H ≃ Fin m`. -/
@[expose] noncomputable def regularPermSubgroup {H : Type*} [Group H] (e : H ≃ Fin (Nat.card H)) :
    Subgroup (Equiv.Perm (Fin (Nat.card H))) :=
  (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H H)).range

/-- Definitional unfolding of `Subgroup.regularPermSubgroup`. -/
theorem regularPermSubgroup_def {H : Type*} [Group H] (e : H ≃ Fin (Nat.card H)) :
    regularPermSubgroup e =
      (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H H)).range := rfl

/-- The subgroup of $G \le S_n$ fixing `0 : Fin n`. -/
@[expose] def pointStab {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) : Subgroup G :=
  MulAction.stabilizer G (⟨0, hn⟩ : Fin n)

/-- Definitional unfolding of `Subgroup.pointStab`. -/
theorem pointStab_def {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    pointStab hn G = MulAction.stabilizer G (⟨0, hn⟩ : Fin n) := rfl

/-- Membership in `Subgroup.pointStab`. -/
@[simp, grind =]
theorem mem_pointStab_iff {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (g : G) :
    g ∈ pointStab hn G ↔ g.1 ⟨0, hn⟩ = ⟨0, hn⟩ := Iff.rfl

/-- The natural embedding of `PermSubgroupWreathProduct H (Fin m) B` into
`Equiv.Perm (Fin (m * n))` via `TauCeti.WreathProduct.imprimitiveToPerm` and `finProdFinEquiv`. -/
@[expose] noncomputable def wreathSubgroupEmbedding {n m : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    TauCeti.PermSubgroupWreathProduct H (Fin m) B →* Equiv.Perm (Fin (m * n)) :=
  (finProdFinEquiv.permCongrHom.toMonoidHom).comp
    ((TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin n)) (Fin m) (Fin n)).comp
      (SemidirectProduct.map
        (MonoidHom.pi fun i ↦ H.subtype.comp (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i))
        B.subtype (fun _ ↦ by ext f i; rfl)))

/-- The **imprimitive wreath product subgroup** $H \wr B \le S_{mn}$ (range of
`wreathSubgroupEmbedding H B`). -/
@[expose] noncomputable def wreathSubgroup {n m : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    Subgroup (Equiv.Perm (Fin (m * n))) := (wreathSubgroupEmbedding H B).range

/-- Definitional unfolding of `Subgroup.wreathSubgroup`. -/
theorem wreathSubgroup_def {n m : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (B : Subgroup (Equiv.Perm (Fin m))) :
    wreathSubgroup H B = (wreathSubgroupEmbedding H B).range := rfl

/-- `wreathSubgroupEmbedding` is injective when `0 < n`. -/
theorem wreathSubgroupEmbedding_injective {n m : ℕ} (hn : 0 < n)
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    Function.Injective (wreathSubgroupEmbedding H B) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (Equiv.permCongrHom finProdFinEquiv).injective.comp
    ((TauCeti.WreathProduct.imprimitiveToPerm_injective
      (Equiv.Perm (Fin n)) (Fin m) (Fin n)).comp fun x y hxy ↦ ?_)
  exact SemidirectProduct.ext
    (funext fun i ↦ Subtype.ext (by simpa using congrArg (fun z ↦ z.left i) hxy))
    (Subtype.ext (by simpa using congrArg SemidirectProduct.right hxy))

/-- The canonical isomorphism `PermSubgroupWreathProduct H (Fin m) B ≃* wreathSubgroup H B`
for `0 < n`. -/
@[expose] noncomputable def wreathSubgroupMulEquiv {n m : ℕ} (hn : 0 < n)
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    TauCeti.PermSubgroupWreathProduct H (Fin m) B ≃* wreathSubgroup H B :=
  MulEquiv.ofBijective ((wreathSubgroupEmbedding H B).rangeRestrict)
    ⟨fun _ _ h ↦ wreathSubgroupEmbedding_injective hn H B (congrArg Subtype.val h),
     (wreathSubgroupEmbedding H B).rangeRestrict_surjective⟩

/-- The base subgroup $H^m \triangleleft H \wr B$ inside `Equiv.Perm (Fin (m * n))`. -/
@[expose] noncomputable def wreathBaseSubgroup {n m : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    Subgroup (Equiv.Perm (Fin (m * n))) :=
  (SemidirectProduct.inl.range).map (wreathSubgroupEmbedding H B)

/-- Definitional unfolding of `Subgroup.wreathBaseSubgroup`. -/
theorem wreathBaseSubgroup_def {n m : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (B : Subgroup (Equiv.Perm (Fin m))) :
    wreathBaseSubgroup H B = (SemidirectProduct.inl.range).map (wreathSubgroupEmbedding H B) := rfl

/-- An element of `S_{mn}` lies in `wreathBaseSubgroup H B` iff it lies in `wreathSubgroup H B`
and has trivial `B`-component under `wreathSubgroupMulEquiv`. -/
theorem mem_wreathBaseSubgroup_iff {n m : ℕ} (hn : 0 < n)
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m)))
    (g : Equiv.Perm (Fin (m * n))) :
    g ∈ wreathBaseSubgroup H B ↔ ∃ h : g ∈ wreathSubgroup H B,
      ((wreathSubgroupMulEquiv hn H B).symm ⟨g, h⟩).right = 1 := by
  constructor
  · rintro ⟨x, ⟨f, rfl⟩, rfl⟩
    refine ⟨⟨SemidirectProduct.inl f, rfl⟩, ?_⟩
    change ((wreathSubgroupMulEquiv hn H B).symm
      (wreathSubgroupMulEquiv hn H B (SemidirectProduct.inl f))).right = 1
    rw [MulEquiv.symm_apply_apply]; rfl
  · rintro ⟨h, hr⟩
    set x := (wreathSubgroupMulEquiv hn H B).symm ⟨g, h⟩
    refine ⟨x, ⟨x.left, SemidirectProduct.ext rfl hr.symm⟩, ?_⟩
    exact congrArg Subtype.val ((wreathSubgroupMulEquiv hn H B).apply_symm_apply ⟨g, h⟩)

/-- A subgroup $G \le S_{mn}$ has **imprimitive tower type** $(H, B)$ if $G \le H \wr B$,
the projection $G \to B$ is surjective, and the projection of $G \cap H^m$ onto each coordinate
$i \in \mathrm{Fin}\,m$ surjects onto $H$. -/
@[expose] def IsImprimitiveTowerType {n m : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin (m * n))))
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) : Prop :=
  ∃ hle : G ≤ wreathSubgroup H B,
    Function.Surjective (fun g : G ↦
      ((wreathSubgroupMulEquiv hn H B).symm ⟨g.1, hle g.2⟩).right) ∧
    ∀ i : Fin m, Function.Surjective (fun g : ↥(G ⊓ wreathBaseSubgroup H B) ↦
      ((wreathSubgroupMulEquiv hn H B).symm ⟨g.1, hle g.2.1⟩).left i)

/-- Definitional unfolding of `Subgroup.IsImprimitiveTowerType`. -/
theorem isImprimitiveTowerType_iff {n m : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin (m * n))))
    (H : Subgroup (Equiv.Perm (Fin n))) (B : Subgroup (Equiv.Perm (Fin m))) :
    IsImprimitiveTowerType hn G H B ↔
      ∃ hle : G ≤ wreathSubgroup H B,
        Function.Surjective (fun g : G ↦
          ((wreathSubgroupMulEquiv hn H B).symm ⟨g.1, hle g.2⟩).right) ∧
        ∀ i : Fin m, Function.Surjective (fun g : ↥(G ⊓ wreathBaseSubgroup H B) ↦
          ((wreathSubgroupMulEquiv hn H B).symm ⟨g.1, hle g.2.1⟩).left i) :=
  Iff.rfl

/-- Two subgroups $G_1, G_2 \le S_n$ are **isomorphic as permutation groups** iff they are
conjugate in $S_n$. -/
@[expose] def IsPermIso {n : ℕ} (G₁ G₂ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), G₁.map (MulAut.conj σ).toMonoidHom = G₂

/-- Definitional unfolding of `PaperLib.Subgroup.IsPermIso`. -/
@[grind =]
theorem isPermIso_iff {n : ℕ} (G₁ G₂ : Subgroup (Equiv.Perm (Fin n))) :
    IsPermIso G₁ G₂ ↔ ∃ σ : Equiv.Perm (Fin n), G₁.map (MulAut.conj σ).toMonoidHom = G₂ :=
  Iff.rfl

/-- `IsPermIso` is reflexive. -/
theorem isPermIso_refl {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : IsPermIso G G :=
  ⟨1, by ext x; simp⟩

/-- `IsPermIso` is symmetric. -/
theorem IsPermIso.symm {n : ℕ} {G₁ G₂ : Subgroup (Equiv.Perm (Fin n))}
    (h : IsPermIso G₁ G₂) : IsPermIso G₂ G₁ := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ⁻¹, ?_⟩
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [mul_assoc] using hy,
    fun hx ↦ ⟨σ * x * σ⁻¹, ⟨x, hx, rfl⟩, by group⟩⟩

/-- `IsPermIso` is transitive. -/
theorem IsPermIso.trans {n : ℕ} {G₁ G₂ G₃ : Subgroup (Equiv.Perm (Fin n))}
    (h₁ : IsPermIso G₁ G₂) (h₂ : IsPermIso G₂ G₃) : IsPermIso G₁ G₃ := by
  rcases h₁ with ⟨σ₁, rfl⟩; rcases h₂ with ⟨σ₂, rfl⟩
  refine ⟨σ₂ * σ₁, ?_⟩
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨σ₁ * y * σ₁⁻¹, ⟨y, hy, rfl⟩, by group⟩,
    by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩⟩

end MalleA

end Subgroup

/-! ### 2. Continuous surjections, field families, discriminants, and Malle's $b$-invariants -/

namespace NumberField

section GaloisCounting

/-- The type $\mathrm{Sur}(G_k, H)$ of continuous surjective group homomorphisms from the absolute
Galois group $G_k = \mathrm{Gal}(k^s/k)$ onto a finite discrete group $H$ (equivalently, group
homomorphisms $G_k \to^* H$ with open kernel and surjective map). -/
structure ContinuousSurjection (k : Type*) [Field k] (H : Type*) [Group H] where
  /-- The underlying group homomorphism `G_k →* H`. -/
  toMonoidHom : TauCeti.AbsoluteGaloisGroup k →* H
  /-- Continuity into the discrete group `H`, expressed by openness of the kernel in the Krull
  topology on `G_k`. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set (TauCeti.AbsoluteGaloisGroup k))
  /-- Surjectivity onto `H`. -/
  surjective : Function.Surjective toMonoidHom

namespace ContinuousSurjection

section Basic

variable {k : Type*} [Field k] {H : Type*} [Group H]

/-- View a `ContinuousSurjection k H` as a function `G_k → H`. -/
instance instCoeFunContinuousSurjection :
    CoeFun (ContinuousSurjection k H) (fun _ ↦ TauCeti.AbsoluteGaloisGroup k → H) :=
  ⟨fun π ↦ π.toMonoidHom⟩

/-- Two continuous surjections are equal iff they agree pointwise on `G_k`. -/
@[ext]
theorem ext {π₁ π₂ : ContinuousSurjection k H}
    (h : ∀ σ : TauCeti.AbsoluteGaloisGroup k, π₁ σ = π₂ σ) : π₁ = π₂ := by
  cases π₁; cases π₂; congr 1; ext σ; exact h σ

/-- Any continuous surjection is continuous with respect to any discrete topology on `H`. -/
theorem continuous [TopologicalSpace H] [DiscreteTopology H] (π : ContinuousSurjection k H) :
    Continuous π := by
  rw [continuous_discrete_rng]; intro h
  by_cases hmem : ∃ σ₀, π σ₀ = h
  · rcases hmem with ⟨σ₀, rfl⟩
    have hpre : π ⁻¹' {π σ₀} = (fun g : TauCeti.AbsoluteGaloisGroup k ↦ σ₀⁻¹ * g) ⁻¹'
        (π.toMonoidHom.ker : Set (TauCeti.AbsoluteGaloisGroup k)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    exact hpre ▸ π.isOpen_ker.preimage (continuous_const_mul σ₀⁻¹)
  · have hemp : π ⁻¹' {h} = ∅ := Set.eq_empty_of_forall_notMem fun g hg ↦ hmem ⟨g, hg⟩
    exact hemp ▸ isOpen_empty

/-- View `π` as a `ContinuousMonoidHom` when `H` carries the discrete topology. -/
@[expose] noncomputable def toContinuousMonoidHom [TopologicalSpace H] [DiscreteTopology H]
    (π : ContinuousSurjection k H) : TauCeti.AbsoluteGaloisGroup k →ₜ* H :=
  ⟨π.toMonoidHom, π.continuous⟩

@[simp, grind =]
theorem toContinuousMonoidHom_apply [TopologicalSpace H] [DiscreteTopology H]
    (π : ContinuousSurjection k H) (σ : TauCeti.AbsoluteGaloisGroup k) :
    π.toContinuousMonoidHom σ = π σ := rfl

/-- Pushforward of a continuous surjection along a surjective group homomorphism `q : H →* Q`. -/
@[expose]
noncomputable def pushforward {Q : Type*} [Group Q] (q : H →* Q) (hq : Function.Surjective q)
    (π : ContinuousSurjection k H) : ContinuousSurjection k Q where
  toMonoidHom := q.comp π.toMonoidHom
  isOpen_ker := Subgroup.isOpen_mono (H₁ := π.toMonoidHom.ker) (fun σ hσ ↦ by
    simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply] at hσ ⊢
    rw [hσ, map_one]) π.isOpen_ker
  surjective := hq.comp π.surjective

@[simp, grind =]
theorem pushforward_apply {Q : Type*} [Group Q] (q : H →* Q) (hq : Function.Surjective q)
    (π : ContinuousSurjection k H) (σ : TauCeti.AbsoluteGaloisGroup k) :
    π.pushforward q hq σ = q (π σ) := rfl

/-- The pushforward map $q_* : \mathrm{Sur}(G_k, H) \to \mathrm{Sur}(G_k, H/T)$ along the
canonical quotient $q : H \to H/T$ for a normal subgroup $T \triangleleft H$. -/
@[expose] noncomputable def quotientPushforward (T : Subgroup H) [T.Normal] :
    ContinuousSurjection k H → ContinuousSurjection k (H ⧸ T) :=
  pushforward (QuotientGroup.mk' T) QuotientGroup.mk_surjective

@[simp, grind =]
theorem quotientPushforward_apply (T : Subgroup H) [T.Normal]
    (π : ContinuousSurjection k H) (σ : TauCeti.AbsoluteGaloisGroup k) :
    quotientPushforward T π σ = QuotientGroup.mk (π σ) := rfl

/-- The preimage $\pi^{-1}(S)$ of any subgroup $S \le H$ is open in $G_k$. -/
theorem isOpen_comap (π : ContinuousSurjection k H) (S : Subgroup H) :
    IsOpen ((S.comap π.toMonoidHom : Subgroup (TauCeti.AbsoluteGaloisGroup k)) :
      Set (TauCeti.AbsoluteGaloisGroup k)) :=
  Subgroup.isOpen_mono (H₁ := π.toMonoidHom.ker)
    (fun σ hσ ↦ by change π σ ∈ S; rw [MonoidHom.mem_ker.mp hσ]; exact S.one_mem) π.isOpen_ker

/-- The Galois splitting field of `π` inside `SeparableClosure k`, namely the fixed field of
`ker π`. -/
@[expose] noncomputable def splittingField (π : ContinuousSurjection k H) :
    IntermediateField k (SeparableClosure k) :=
  IntermediateField.fixedField π.toMonoidHom.ker

/-- Definitional unfolding of `ContinuousSurjection.splittingField`. -/
theorem splittingField_def (π : ContinuousSurjection k H) :
    π.splittingField = IntermediateField.fixedField π.toMonoidHom.ker := rfl

/-- The fixed field inside `SeparableClosure k` associated to a subgroup $S \le H$, namely the
fixed field of $\pi^{-1}(S)$. -/
@[expose] noncomputable def fixedFieldOfSubgroup (π : ContinuousSurjection k H) (S : Subgroup H) :
    IntermediateField k (SeparableClosure k) :=
  IntermediateField.fixedField (S.comap π.toMonoidHom)

/-- Definitional unfolding of `ContinuousSurjection.fixedFieldOfSubgroup`. -/
theorem fixedFieldOfSubgroup_def (π : ContinuousSurjection k H) (S : Subgroup H) :
    π.fixedFieldOfSubgroup S = IntermediateField.fixedField (S.comap π.toMonoidHom) := rfl

/-- The fixed field of $\pi^{-1}(S)$ is a finite extension of $k$. -/
instance instFiniteDimensionalFixedFieldOfSubgroup (π : ContinuousSurjection k H)
    (S : Subgroup H) : FiniteDimensional k (π.fixedFieldOfSubgroup S) :=
  have hopen := π.isOpen_comap S
  have hfix : (π.fixedFieldOfSubgroup S).fixingSubgroup = S.comap π.toMonoidHom :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ hopen⟩
  (InfiniteGalois.isOpen_iff_finite (π.fixedFieldOfSubgroup S)).mp (hfix ▸ hopen)

/-- The splitting field of $\pi$ is a finite extension of $k$. -/
instance instFiniteDimensionalSplittingField (π : ContinuousSurjection k H) :
    FiniteDimensional k π.splittingField :=
  have hfix : π.splittingField.fixingSubgroup = π.toMonoidHom.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ π.isOpen_ker⟩
  (InfiniteGalois.isOpen_iff_finite π.splittingField).mp (hfix ▸ π.isOpen_ker)

end Basic

section Discriminant

variable {k : Type*} [Field k] [NumberField k]

/-- The fixed field of $\pi^{-1}(S)$ is a number field when $k$ is a number field. -/
instance instNumberFieldFixedFieldOfSubgroup {H : Type*} [Group H]
    (π : ContinuousSurjection k H) (S : Subgroup H) :
    NumberField (π.fixedFieldOfSubgroup S) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap k _).injective
  to_finiteDimensional := FiniteDimensional.trans ℚ k (π.fixedFieldOfSubgroup S)

/-- For $G \le S_n$ with $n > 0$ and $\pi \in \mathrm{Sur}(G_k, G)$, the associated degree-$n$
extension $F(\pi) = (k^s)^{\pi^{-1}(\mathrm{Stab}_G(0))}$. -/
noncomputable abbrev fixedFieldOfStab {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : IntermediateField k (SeparableClosure k) :=
  π.fixedFieldOfSubgroup (Subgroup.pointStab hn G)

/-- The relative discriminant ideal $\mathrm{disc}_G(\pi) = \mathrm{disc}(F(\pi)/k)$ in
$\mathcal{O}_k$. -/
@[expose] noncomputable def relDiscrIdeal {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : Ideal (𝓞 k) :=
  TauCeti.relDiscr (𝓞 k) (𝓞 (π.fixedFieldOfStab hn))

/-- Definitional unfolding of `ContinuousSurjection.relDiscrIdeal`. -/
theorem relDiscrIdeal_def {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) :
    π.relDiscrIdeal hn = TauCeti.relDiscr (𝓞 k) (𝓞 (π.fixedFieldOfStab hn)) := rfl

/-- The absolute norm $|\mathrm{disc}_G(\pi)| \in \mathbb{N}$ of the relative discriminant ideal. -/
@[expose] noncomputable def relDiscrNorm {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : ℕ := Ideal.absNorm (π.relDiscrIdeal hn)

/-- Definitional unfolding of `relDiscrNorm`. -/
theorem relDiscrNorm_def {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : π.relDiscrNorm hn = Ideal.absNorm (π.relDiscrIdeal hn) := rfl

/-- The relative discriminant norm is always strictly positive. -/
theorem relDiscrNorm_pos {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : 0 < π.relDiscrNorm hn :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (TauCeti.relDiscr_ne_bot (A := 𝓞 k) (B := 𝓞 (π.fixedFieldOfStab hn))))

/-- The relative discriminant norm is at least `1`. -/
theorem one_le_relDiscrNorm {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (π : ContinuousSurjection k G) : 1 ≤ π.relDiscrNorm hn := π.relDiscrNorm_pos hn

end Discriminant

end ContinuousSurjection

section Families

section FieldOnly

variable (k : Type*) [Field k]

/-- A finite subextension $L \subseteq k^s$ of $k$ has **Galois closure permutation group**
isomorphic to $G \le S_n$ (`n > 0`) if $L = F(\pi)$ for some $\pi \in \mathrm{Sur}(G_k, G)$
(equivalently, $[L:k] = n$ and $\mathrm{Gal}(\widetilde{L}/k)$ acting on the $n$ embeddings
$L \hookrightarrow \widetilde{L}$ is conjugate to $G$ in $S_n$). -/
@[expose] def HasGaloisClosureGroup {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (L : IntermediateField k (SeparableClosure k)) : Prop :=
  ∃ π : ContinuousSurjection k G,
    π.fixedFieldOfSubgroup (Subgroup.pointStab hn G) = L

/-- Definitional unfolding of `NumberField.HasGaloisClosureGroup`. -/
theorem hasGaloisClosureGroup_def {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (L : IntermediateField k (SeparableClosure k)) :
    HasGaloisClosureGroup k hn G L ↔
      ∃ π : ContinuousSurjection k G,
        π.fixedFieldOfSubgroup (Subgroup.pointStab hn G) = L := Iff.rfl

/-- Every field $L$ satisfying `HasGaloisClosureGroup k hn G L` is finite over $k$. -/
theorem finiteDimensional_of_hasGaloisClosureGroup {n : ℕ} (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} {L : IntermediateField k (SeparableClosure k)}
    (hL : HasGaloisClosureGroup k hn G L) : FiniteDimensional k L := by
  rcases hL with ⟨π, rfl⟩; infer_instance

/-- The set $\mathcal{F}_{n,k}(G)$ of all $G$-extensions of $k$ inside $k^s$. -/
@[expose] def galoisExtensionSet {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (IntermediateField k (SeparableClosure k)) := {L | HasGaloisClosureGroup k hn G L}

@[simp, grind =]
theorem mem_galoisExtensionSet_iff {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (L : IntermediateField k (SeparableClosure k)) :
    L ∈ galoisExtensionSet k hn G ↔ HasGaloisClosureGroup k hn G L := Iff.rfl

/-- The image $q_*\mathrm{Sur}(G_k, G) \subseteq \mathrm{Sur}(G_k, G/T)$ of liftable surjections. -/
@[expose] noncomputable def pushforwardSurjectionSet {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] : Set (ContinuousSurjection k (G ⧸ T)) :=
  Set.range (ContinuousSurjection.quotientPushforward (k := k) T)

@[grind =]
theorem mem_pushforwardSurjectionSet_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (π : ContinuousSurjection k (G ⧸ T)) :
    π ∈ pushforwardSurjectionSet k T ↔
      ∃ ψ : ContinuousSurjection k G, ContinuousSurjection.quotientPushforward T ψ = π :=
  Iff.rfl

end FieldOnly

variable (k : Type*) [Field k] [NumberField k]

/-- Prove `NumberField` for a finite intermediate field of `SeparableClosure k`. Exposed as a
scoped instance in `NumberField.NumberFieldCounting` to avoid orphan global instances on
Mathlib's `IntermediateField`. -/
theorem numberFieldOfIntermediateField
    (L : IntermediateField k (SeparableClosure k)) [FiniteDimensional k L] : NumberField L :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap k L).injective
    to_finiteDimensional := FiniteDimensional.trans ℚ k L }

namespace NumberFieldCounting

/-- Scoped `NumberField` instance for finite intermediate fields of `SeparableClosure k`. -/
scoped instance instNumberFieldIntermediateField
    (L : IntermediateField k (SeparableClosure k)) [FiniteDimensional k L] :
    NumberField L := numberFieldOfIntermediateField k L

end NumberFieldCounting

/-- The relative discriminant norm $|\mathrm{disc}(L/k)|$ of a finite subextension $L/k$ in
$k^s$. -/
@[expose] noncomputable def intermediateRelDiscrNorm (L : IntermediateField k (SeparableClosure k))
    [FiniteDimensional k L] : ℕ :=
  have : NumberField L := numberFieldOfIntermediateField k L
  Ideal.absNorm (TauCeti.relDiscr (𝓞 k) (𝓞 L))

/-- Definitional unfolding of `NumberField.intermediateRelDiscrNorm`. -/
theorem intermediateRelDiscrNorm_def (L : IntermediateField k (SeparableClosure k))
    [FiniteDimensional k L] :
    intermediateRelDiscrNorm k L =
      have : NumberField L := numberFieldOfIntermediateField k L
      Ideal.absNorm (TauCeti.relDiscr (𝓞 k) (𝓞 L)) := rfl

/-- The bounded family $\mathcal{F}_{n,k}(G; X)$ of $G$-extensions of $k$ inside $k^s$ with
$|\mathrm{disc}(L/k)| \le X$. -/
@[expose]
def galoisExtensionSetBounded {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) :
    Set (IntermediateField k (SeparableClosure k)) :=
  {L | ∃ hL : HasGaloisClosureGroup k hn G L,
    (@intermediateRelDiscrNorm k _ _ L
      (finiteDimensional_of_hasGaloisClosureGroup k hn hL) : ℝ) ≤ X}

@[grind =]
theorem mem_galoisExtensionSetBounded_iff {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ)
    (L : IntermediateField k (SeparableClosure k)) :
    L ∈ galoisExtensionSetBounded k hn G X ↔
      ∃ hL : HasGaloisClosureGroup k hn G L,
        (@intermediateRelDiscrNorm k _ _ L
          (finiteDimensional_of_hasGaloisClosureGroup k hn hL) : ℝ) ≤ X := Iff.rfl

/-- The counting function $\#\mathcal{F}_{n,k}(G; X)$ as a natural number (`Set.ncard`). -/
@[expose] noncomputable def galoisExtensionCount {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) : ℕ :=
  (galoisExtensionSetBounded k hn G X).ncard

/-- Definitional unfolding of `NumberField.galoisExtensionCount`. -/
theorem galoisExtensionCount_def {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (X : ℝ) : galoisExtensionCount k hn G X = (galoisExtensionSetBounded k hn G X).ncard := rfl

/-- The bounded surjection set $\mathrm{Sur}(G_k, G; X) = \{\pi \in \mathrm{Sur}(G_k, G) :
|\mathrm{disc}_G(\pi)| \le X\}$. -/
@[expose] def continuousSurjectionBounded {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (X : ℝ) : Set (ContinuousSurjection k G) := {π | (π.relDiscrNorm hn : ℝ) ≤ X}

@[simp, grind =]
theorem mem_continuousSurjectionBounded_iff {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) (π : ContinuousSurjection k G) :
    π ∈ continuousSurjectionBounded k hn G X ↔ (π.relDiscrNorm hn : ℝ) ≤ X := Iff.rfl

/-- The surjection counting function $\#\mathrm{Sur}(G_k, G; X)$. -/
@[expose] noncomputable def continuousSurjectionCount {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) : ℕ :=
  (continuousSurjectionBounded k hn G X).ncard

/-- Definitional unfolding of `NumberField.continuousSurjectionCount`. -/
theorem continuousSurjectionCount_def {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) :
    continuousSurjectionCount k hn G X = (continuousSurjectionBounded k hn G X).ncard := rfl

/-- The fiber $\{\psi \in q_*^{-1}(\pi) : |\mathrm{disc}_G(\psi)| \le X\}$ over
$\pi \in \mathrm{Sur}(G_k, G/T)$. -/
@[expose] def surjectionFiberBounded {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (π : ContinuousSurjection k (G ⧸ T)) (X : ℝ) :
    Set (ContinuousSurjection k G) :=
  {ψ | ContinuousSurjection.quotientPushforward T ψ = π ∧ (ψ.relDiscrNorm hn : ℝ) ≤ X}

@[simp, grind =]
theorem mem_surjectionFiberBounded_iff {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (π : ContinuousSurjection k (G ⧸ T)) (X : ℝ)
    (ψ : ContinuousSurjection k G) :
    ψ ∈ surjectionFiberBounded k hn T π X ↔
      ContinuousSurjection.quotientPushforward T ψ = π ∧ (ψ.relDiscrNorm hn : ℝ) ≤ X := Iff.rfl

/-- The fiber counting function $\#\{\psi \in q_*^{-1}(\pi) : |\mathrm{disc}_G(\psi)| \le X\}$. -/
@[expose]
noncomputable def surjectionFiberCount {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (π : ContinuousSurjection k (G ⧸ T)) (X : ℝ) : ℕ :=
  (surjectionFiberBounded k hn T π X).ncard

/-- Definitional unfolding of `NumberField.surjectionFiberCount`. -/
theorem surjectionFiberCount_def {n : ℕ} (hn : 0 < n) {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (π : ContinuousSurjection k (G ⧸ T)) (X : ℝ) :
    surjectionFiberCount k hn T π X = (surjectionFiberBounded k hn T π X).ncard := rfl

/-- The bounded image $q_*\mathrm{Sur}(G_k, G; X) \subseteq \mathrm{Sur}(G_k, G/T)$. -/
@[expose] noncomputable def pushforwardSurjectionBounded {n : ℕ} (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} (T : Subgroup G) [T.Normal] (X : ℝ) :
    Set (ContinuousSurjection k (G ⧸ T)) :=
  ContinuousSurjection.quotientPushforward T '' continuousSurjectionBounded k hn G X

@[grind =]
theorem mem_pushforwardSurjectionBounded_iff {n : ℕ} (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} (T : Subgroup G) [T.Normal] (X : ℝ)
    (π : ContinuousSurjection k (G ⧸ T)) :
    π ∈ pushforwardSurjectionBounded k hn T X ↔
      ∃ ψ : ContinuousSurjection k G,
        (ψ.relDiscrNorm hn : ℝ) ≤ X ∧ ContinuousSurjection.quotientPushforward T ψ = π :=
  Iff.rfl

end Families

end GaloisCounting

/-! ### 3. Twisted abelian Galois modules, cyclotomic action, and $b$-invariants -/

section TwistedModule

variable (k : Type*) [Field k]

/-- The Galois module $T(\pi)$ attached to an abelian normal subgroup $T \triangleleft G$ and
$\pi \in \mathrm{Sur}(G_k, G/T)$, wrapped over `Additive T`. -/
@[ext]
structure TwistedAbelianModule {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) where
  /-- The underlying additive element of `T`. -/
  toAdditive : Additive T

namespace TwistedAbelianModule

private theorem conj_indep {G : Type*} [Group G] {T : Subgroup G}
    (hTab' : ∀ a b : T, a * b = b * a) (g₁ g₂ : G)
    (h : QuotientGroup.mk g₁ = (QuotientGroup.mk g₂ : G ⧸ T)) (t : T) :
    g₁ * t.1 * g₁⁻¹ = g₂ * t.1 * g₂⁻¹ := by
  have hd : g₂⁻¹ * g₁ ∈ T := QuotientGroup.eq.mp h.symm
  have hval : (g₂⁻¹ * g₁) * t.1 = t.1 * (g₂⁻¹ * g₁) :=
    congrArg Subtype.val (hTab' ⟨g₂⁻¹ * g₁, hd⟩ t)
  calc g₁ * t.1 * g₁⁻¹ = g₂ * ((g₂⁻¹ * g₁) * t.1) * g₁⁻¹ := by group
    _ = g₂ * (t.1 * (g₂⁻¹ * g₁)) * g₁⁻¹ := by rw [hval]
    _ = g₂ * t.1 * g₂⁻¹ := by group

variable {k} {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
  (T : Subgroup G) [hTN : T.Normal] (hTab : ∀ a b : T, a * b = b * a)
  (π : ContinuousSurjection k (G ⧸ T))

/-- Wrap an element of `Additive T` in `TwistedAbelianModule k T hTab π`. -/
@[expose] def ofAdditive (x : Additive T) : TwistedAbelianModule k T hTab π := ⟨x⟩

/-- Canonical equivalence `TwistedAbelianModule k T hTab π ≃ Additive T`. -/
@[expose] def equivAdditive : TwistedAbelianModule k T hTab π ≃ Additive T where
  toFun := toAdditive
  invFun := ofAdditive T hTab π
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toAdditive_ofAdditive (x : Additive T) :
    (ofAdditive (k := k) T hTab π x).toAdditive = x := rfl

@[simp, grind =]
theorem ofAdditive_toAdditive (x : TwistedAbelianModule k T hTab π) :
    ofAdditive (k := k) T hTab π x.toAdditive = x := rfl

/-- The underlying `AddCommGroup` on `TwistedAbelianModule`. -/
noncomputable instance instAddCommGroup : AddCommGroup (TwistedAbelianModule k T hTab π) :=
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := hTab }
  let _ : Zero (TwistedAbelianModule k T hTab π) := ⟨⟨0⟩⟩
  let _ : Add (TwistedAbelianModule k T hTab π) := ⟨fun x y ↦ ⟨x.toAdditive + y.toAdditive⟩⟩
  let _ : Neg (TwistedAbelianModule k T hTab π) := ⟨fun x ↦ ⟨-x.toAdditive⟩⟩
  let _ : Sub (TwistedAbelianModule k T hTab π) := ⟨fun x y ↦ ⟨x.toAdditive - y.toAdditive⟩⟩
  let _ : SMul ℕ (TwistedAbelianModule k T hTab π) := ⟨fun m x ↦ ⟨m • x.toAdditive⟩⟩
  let _ : SMul ℤ (TwistedAbelianModule k T hTab π) := ⟨fun z x ↦ ⟨z • x.toAdditive⟩⟩
  Function.Injective.addCommGroup toAdditive (fun _ _ h ↦ TwistedAbelianModule.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Discrete topology on `TwistedAbelianModule`. -/
instance instTopologicalSpace : TopologicalSpace (TwistedAbelianModule k T hTab π) := ⊥

/-- Discrete topology instance on `TwistedAbelianModule`. -/
instance instDiscreteTopology : DiscreteTopology (TwistedAbelianModule k T hTab π) := ⟨rfl⟩

/-- `TwistedAbelianModule` is a topological additive group under the discrete topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TwistedAbelianModule k T hTab π) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- `TwistedAbelianModule` is finite since `T ≤ G ≤ S_n` is finite. -/
instance instFinite : Finite (TwistedAbelianModule k T hTab π) :=
  Finite.of_injective toAdditive (fun _ _ h ↦ TwistedAbelianModule.ext h)

/-- The canonical conjugation `DistribMulAction` of $G_k$ on $T(\pi)$ via $\pi : G_k \to G/T$. -/
noncomputable instance instDistribMulAction :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup k) (TwistedAbelianModule k T hTab π) where
  smul σ x :=
    let g : G := (QuotientGroup.mk_surjective (π σ)).choose
    ⟨Additive.ofMul ⟨g * (Additive.toMul x.toAdditive).1 * g⁻¹,
      hTN.conj_mem (Additive.toMul x.toAdditive).1 (Additive.toMul x.toAdditive).2 g⟩⟩
  one_smul x := by
    let g₁ : G := (QuotientGroup.mk_surjective (π 1)).choose
    have h1 : QuotientGroup.mk g₁ = (QuotientGroup.mk (1 : G) : G ⧸ T) := by
      rw [(QuotientGroup.mk_surjective (π 1)).choose_spec]; exact map_one π.toMonoidHom
    apply TwistedAbelianModule.ext; apply Additive.toMul.injective; apply Subtype.ext
    change g₁ * (Additive.toMul x.toAdditive).1 * g₁⁻¹ = (Additive.toMul x.toAdditive).1
    simpa [one_mul, mul_one, inv_one] using conj_indep hTab g₁ 1 h1 (Additive.toMul x.toAdditive)
  mul_smul σ₁ σ₂ x := by
    let g₁ := (QuotientGroup.mk_surjective (π σ₁)).choose
    let g₂ := (QuotientGroup.mk_surjective (π σ₂)).choose
    let g₁₂ := (QuotientGroup.mk_surjective (π (σ₁ * σ₂))).choose
    have hq : QuotientGroup.mk g₁₂ = (QuotientGroup.mk (g₁ * g₂) : G ⧸ T) := by
      rw [(QuotientGroup.mk_surjective (π (σ₁ * σ₂))).choose_spec, map_mul π.toMonoidHom,
        QuotientGroup.mk_mul, (QuotientGroup.mk_surjective (π σ₁)).choose_spec,
        (QuotientGroup.mk_surjective (π σ₂)).choose_spec]
    apply TwistedAbelianModule.ext; apply Additive.toMul.injective; apply Subtype.ext
    change g₁₂ * (Additive.toMul x.toAdditive).1 * g₁₂⁻¹ =
      g₁ * (g₂ * (Additive.toMul x.toAdditive).1 * g₂⁻¹) * g₁⁻¹
    rw [conj_indep hTab g₁₂ (g₁ * g₂) hq (Additive.toMul x.toAdditive)]; group
  smul_zero σ := by
    apply TwistedAbelianModule.ext; apply Additive.toMul.injective; apply Subtype.ext
    change _ * (1 : G) * _ = 1; group
  smul_add σ x y := by
    apply TwistedAbelianModule.ext; apply Additive.toMul.injective; apply Subtype.ext
    change _ * ((Additive.toMul x.toAdditive).1 * (Additive.toMul y.toAdditive).1) * _ =
      (_ * (Additive.toMul x.toAdditive).1 * _) * (_ * (Additive.toMul y.toAdditive).1 * _)
    group

/-- The conjugation action of $G_k$ on $T(\pi)$ is continuous because $\pi$ has open kernel. -/
instance instContinuousSMul :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup k) (TwistedAbelianModule k T hTab π) where
  continuous_smul := by
    classical
    let _ : TopologicalSpace (G ⧸ T) := ⊥
    have hdisc : DiscreteTopology (G ⧸ T) := ⟨rfl⟩
    let act (p : (G ⧸ T) × TwistedAbelianModule k T hTab π) :
        TwistedAbelianModule k T hTab π :=
      let g : G := (QuotientGroup.mk_surjective p.1).choose
      ⟨Additive.ofMul ⟨g * (Additive.toMul p.2.toAdditive).1 * g⁻¹,
        hTN.conj_mem (Additive.toMul p.2.toAdditive).1 (Additive.toMul p.2.toAdditive).2 g⟩⟩
    change Continuous (act ∘ Prod.map π id)
    exact continuous_of_discreteTopology.comp (π.continuous.prodMap continuous_id)

end TwistedAbelianModule

end TwistedModule

section MalleB

variable (k : Type u) [Field k] [NumberField k]

/-- The cyclotomic exponent of $\sigma \in G_k$ modulo $m > 0$, read from the canonical profinite
cyclotomic character `TauCeti.profiniteCyclotomicCharacter` via
`absoluteGaloisGroupRestrictEquiv`. -/
@[expose]
noncomputable def cyclotomicMod (m : ℕ+) (σ : TauCeti.AbsoluteGaloisGroup k) : (ZMod m)ˣ :=
  Units.map (TauCeti.zHat.toZMod.{u} m)
    (TauCeti.profiniteCyclotomicCharacter.{u, u} k
      ((TauCeti.absoluteGaloisGroupRestrictEquiv.{u} k).symm σ))

/-- The group-level cyclotomic power action $\sigma \cdot g = g^{\chi(\sigma)^{-1}}$ on a finite
group $H$ (using $m = |H| > 0$). -/
@[expose] noncomputable def cyclotomicPowerAction {H : Type*} [Group H] [Finite H]
    (σ : TauCeti.AbsoluteGaloisGroup k) (g : H) : H :=
  let m : ℕ+ := ⟨Nat.card H, Nat.card_pos⟩
  g ^ (((cyclotomicMod k m σ)⁻¹ : (ZMod m)ˣ) : ZMod m).val

/-- Equivalence relation on $G$-conjugacy classes of minimal-index elements generated by the
cyclotomic action $g \mapsto g^{\chi(\sigma)^{-1}}$. -/
@[expose] def malleOrbitRel {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (g₁ g₂ : {g : G // g ≠ 1 ∧ Equiv.Perm.permIndex g.1 = Subgroup.malleA G}) : Prop :=
  ∃ (σ : TauCeti.AbsoluteGaloisGroup k) (h : G),
    h * cyclotomicPowerAction k σ g₁.1 * h⁻¹ = g₂.1

/-- **Malle's $b$-invariant** $b(k, G)$: the number of orbits of minimal-index conjugacy classes
in $G$ under the cyclotomic action of $G_k$. -/
@[expose] noncomputable def malleB {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  Nat.card (Quot (malleOrbitRel k G))

/-- Definitional unfolding of `PaperLib.NumberField.malleB`. -/
theorem malleB_def {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    malleB k G = Nat.card (Quot (malleOrbitRel k G)) := rfl

/-- `malleB k G` is at most `Nat.card G`. -/
theorem malleB_le_card {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    malleB k G ≤ Nat.card G :=
  (Nat.card_le_card_of_surjective (Quot.mk (malleOrbitRel k G))
    (fun q ↦ Quot.inductionOn q fun x ↦ ⟨x, rfl⟩)).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- When `G` is nontrivial, `malleB k G` is at least `1`. -/
theorem malleB_pos {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    0 < malleB k G := by
  obtain ⟨g, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := G)).mp hG
  obtain ⟨x, hxG, hx1, hxeq⟩ := Subgroup.exists_mem_malleASet_eq
    ⟨g.1, g.2, fun h ↦ hg1 (Subtype.ext h)⟩
  have : Nonempty (Quot (malleOrbitRel k G)) :=
    ⟨Quot.mk _ ⟨⟨x, hxG⟩, fun h ↦ hx1 (congrArg Subtype.val h), hxeq⟩⟩
  exact Nat.card_pos

/-- The twisted cyclotomic Galois action of $G_k$ on an abelian normal subgroup $T \triangleleft G$
induced by $\pi \in \mathrm{Sur}(G_k, G/T)$:
$\sigma \cdot t = (g t g^{-1})^{\chi(\sigma)^{-1}}$ for any lift $g \in G$ of $\pi(\sigma)$,
independent of the choice of lift $g$ because $T$ is abelian. -/
@[expose] noncomputable def twistedCyclotomicAction {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) (σ : TauCeti.AbsoluteGaloisGroup k) (t : T) : T :=
  let conj_t : T := Additive.toMul
    (σ • TwistedAbelianModule.ofAdditive (k := k) T hTab π (Additive.ofMul t)).toAdditive
  cyclotomicPowerAction k σ conj_t

/-- `twistedCyclotomicAction` conjugates $t$ by any lift $g \in G$ of $\pi(\sigma)$ and raises to
$\chi(\sigma)^{-1}$, independently of the choice of lift $g$. -/
theorem twistedCyclotomicAction_eq {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [hTN : T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) (σ : TauCeti.AbsoluteGaloisGroup k) (t : T)
    {g : G} (hg : QuotientGroup.mk g = π σ) :
    twistedCyclotomicAction k T hTab π σ t =
      cyclotomicPowerAction k σ ⟨g * t.1 * g⁻¹, hTN.conj_mem t.1 t.2 g⟩ := by
  rw [twistedCyclotomicAction]; congr 1; apply Subtype.ext
  exact TwistedAbelianModule.conj_indep hTab (QuotientGroup.mk_surjective (π σ)).choose g
    ((QuotientGroup.mk_surjective (π σ)).choose_spec.trans hg.symm) t

/-- Equivalence relation on minimal-index elements of $T$ induced by `twistedCyclotomicAction`. -/
@[expose] def twistedMalleOrbitRel {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T))
    (t₁ t₂ : {t : T // t ≠ 1 ∧ Equiv.Perm.permIndex t.1.1 =
      Subgroup.malleA (T.map G.subtype)}) : Prop :=
  ∃ σ : TauCeti.AbsoluteGaloisGroup k, twistedCyclotomicAction k T hTab π σ t₁.1 = t₂.1

/-- **Alberts's twisted $b$-invariant** $b(k, T(\pi))$: the number of orbits of minimal-index
elements of an abelian normal subgroup $T \triangleleft G$ under `twistedCyclotomicAction`. -/
@[expose] noncomputable def twistedMalleB {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) : ℕ :=
  Nat.card (Quot (twistedMalleOrbitRel k T hTab π))

/-- Definitional unfolding of `PaperLib.NumberField.twistedMalleB`. -/
theorem twistedMalleB_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) :
    twistedMalleB k T hTab π = Nat.card (Quot (twistedMalleOrbitRel k T hTab π)) := rfl

/-- `twistedMalleB k T hTab π` is at most `Nat.card T`. -/
theorem twistedMalleB_le_card {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (π : ContinuousSurjection k (G ⧸ T)) : twistedMalleB k T hTab π ≤ Nat.card T :=
  (Nat.card_le_card_of_surjective (Quot.mk (twistedMalleOrbitRel k T hTab π))
    (fun q ↦ Quot.inductionOn q fun x ↦ ⟨x, rfl⟩)).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- When `T` is nontrivial, `twistedMalleB k T hTab π` is at least `1`. -/
theorem twistedMalleB_pos {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (hTab : ∀ a b : T, a * b = b * a)
    (hT : T ≠ ⊥) (π : ContinuousSurjection k (G ⧸ T)) :
    0 < twistedMalleB k T hTab π := by
  obtain ⟨t, ht1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := T)).mp hT
  have hne : (((T.map G.subtype : Subgroup (Equiv.Perm (Fin n))) :
      Set (Equiv.Perm (Fin n))) \ {1}).Nonempty :=
    ⟨t.1.1, ⟨t.1, t.2, rfl⟩, fun h ↦ ht1 (Subtype.ext (Subtype.ext h))⟩
  obtain ⟨g, ⟨t', ht'T, rfl⟩, hg1, hgeq⟩ := Subgroup.exists_mem_malleASet_eq hne
  have : Nonempty (Quot (twistedMalleOrbitRel k T hTab π)) :=
    ⟨Quot.mk _ ⟨⟨t', ht'T⟩, fun h ↦ hg1 (congrArg (fun z : T ↦ z.1.1) h), hgeq⟩⟩
  exact Nat.card_pos

end MalleB

/-! ### 4. Canonical open conjectures (Malle's Conjecture and Twisted Malle) -/

section OpenConjectures

/-- **Number Field Counting Conjecture** (Malle 2002, 2004): for a number field $k$ and a
nontrivial transitive permutation group $G \le S_n$, there exist constants $a, b, c > 0$ such that
$\#\mathcal{F}_{n,k}(G; X) \sim c X^{1/a} (\log X)^{b-1}$ as $X \to \infty$.

Canonical open-conjecture `Prop` predicate (never declared as a `megatheorem`). -/
@[expose]
def NumberFieldCountingConjecture (k : Type*) [Field k] [NumberField k] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ →
    ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ~[atTop]
        fun X : ℝ ↦ c * X ^ (1 / a) * (Real.log X) ^ (b - 1)

/-- Definitional unfolding of `PaperLib.NumberField.NumberFieldCountingConjecture`. -/
theorem numberFieldCountingConjecture_def (k : Type*) [Field k] [NumberField k] {n : ℕ}
    (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    NumberFieldCountingConjecture k hn G ↔ (MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ →
      ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
        (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ~[atTop]
          fun X : ℝ ↦ c * X ^ (1 / a) * (Real.log X) ^ (b - 1)) := Iff.rfl

/-- **Weak Form of Malle's Conjecture** (Malle 2002): for nontrivial transitive $G \le S_n$,
$X^{1/a(G)} \ll_{k,G} \#\mathcal{F}_{n,k}(G; X) \ll_{k,G,\varepsilon} X^{1/a(G)+\varepsilon}$
for all $\varepsilon > 0$. -/
@[expose] def WeakMalleConjecture (k : Type*) [Field k] [NumberField k] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ →
    (fun X : ℝ ↦ X ^ (1 / (Subgroup.malleA G : ℝ))) =O[atTop]
        (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ∧
      ∀ ε > (0 : ℝ), (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / (Subgroup.malleA G : ℝ) + ε)

/-- Definitional unfolding of `PaperLib.NumberField.WeakMalleConjecture`. -/
theorem weakMalleConjecture_def (k : Type*) [Field k] [NumberField k] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    WeakMalleConjecture k hn G ↔ (MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ →
      (fun X : ℝ ↦ X ^ (1 / (Subgroup.malleA G : ℝ))) =O[atTop]
          (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ∧
        ∀ ε > (0 : ℝ), (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) =O[atTop]
          fun X : ℝ ↦ X ^ (1 / (Subgroup.malleA G : ℝ) + ε)) := Iff.rfl

/-- **Strong Form of Malle's Conjecture** (Malle 2004): the number field counting conjecture holds
with $a = a(G)$ and $b = b(k, G)$. (Known to have counterexamples, e.g. Klüners 2005 for
$C_3 \wr C_2$.) -/
@[expose] def StrongMalleConjecture (k : Type*) [Field k] [NumberField k] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ → ∃ c > (0 : ℝ),
    (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ~[atTop]
      fun X : ℝ ↦ c * X ^ (1 / (Subgroup.malleA G : ℝ)) * (Real.log X) ^ ((malleB k G : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.NumberField.StrongMalleConjecture`. -/
theorem strongMalleConjecture_def (k : Type*) [Field k] [NumberField k] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    StrongMalleConjecture k hn G ↔ (MulAction.IsPretransitive G (Fin n) → G ≠ ⊥ →
      ∃ c > (0 : ℝ), (fun X : ℝ ↦ (galoisExtensionCount k hn G X : ℝ)) ~[atTop]
        fun X : ℝ ↦
          c * X ^ (1 / (Subgroup.malleA G : ℝ)) * (Real.log X) ^ ((malleB k G : ℝ) - 1)) :=
  Iff.rfl

/-- **Twisted Number Field Counting Conjecture** (Alberts 2021, Conjecture 3.10): for a
transitive permutation group $G \le S_n$, a nontrivial proper normal subgroup $T \triangleleft G$,
and liftable $\pi \in q_*\mathrm{Sur}(G_k, G)$, there exist $a, b, c > 0$ such that
$\#\{\psi \in q_*^{-1}(\pi) : |\mathrm{disc}_G(\psi)| \le X\} \sim c X^{1/a} (\log X)^{b-1}$. -/
@[expose] def TwistedNumberFieldCountingConjecture (k : Type*) [Field k] [NumberField k] {n : ℕ}
    (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (T : Subgroup G) [T.Normal]
    (π : ContinuousSurjection k (G ⧸ T)) : Prop :=
  MulAction.IsPretransitive G (Fin n) → T ≠ ⊥ → T < ⊤ → π ∈ pushforwardSurjectionSet k T →
    ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      (fun X : ℝ ↦ (surjectionFiberCount k hn T π X : ℝ)) ~[atTop]
        fun X : ℝ ↦ c * X ^ (1 / a) * (Real.log X) ^ (b - 1)

/-- Definitional unfolding of `PaperLib.NumberField.TwistedNumberFieldCountingConjecture`. -/
theorem twistedNumberFieldCountingConjecture_def (k : Type*) [Field k] [NumberField k] {n : ℕ}
    (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (T : Subgroup G) [T.Normal]
    (π : ContinuousSurjection k (G ⧸ T)) :
    TwistedNumberFieldCountingConjecture k hn G T π ↔
      (MulAction.IsPretransitive G (Fin n) → T ≠ ⊥ → T < ⊤ → π ∈ pushforwardSurjectionSet k T →
        ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
          (fun X : ℝ ↦ (surjectionFiberCount k hn T π X : ℝ)) ~[atTop]
            fun X : ℝ ↦ c * X ^ (1 / a) * (Real.log X) ^ (b - 1)) := Iff.rfl

end OpenConjectures

/-! ### 5. Unramified continuous Galois cohomology $H^1_{\mathrm{ur}}(k, A)$ -/

section UnramifiedCohomology

open _root_.NumberField (InfinitePlace)

variable (k : Type*) [Field k] [NumberField k]

/-- A fixed choice of embedding $k^s \hookrightarrow k_v^s$ at a finite place $v$ of $k$, yielding
the decomposition map $G_{k_v} \to G_k$. -/
@[expose] noncomputable def finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 k)) :
    SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k) :=
  IsSepClosed.lift

/-- The continuous decomposition group map $G_{k_v} \toₜ* G_k$ at a finite place $v$. -/
@[expose] noncomputable def finiteDecompositionMap (v : HeightOneSpectrum (𝓞 k)) :
    TauCeti.AbsoluteGaloisGroup (v.adicCompletion k) →ₜ* TauCeti.AbsoluteGaloisGroup k :=
  TauCeti.absoluteGaloisGroupMap (finitePlaceEmbedding k v)

/-- The inertia subgroup inside $G_{k_v} = \mathrm{Gal}(k_v^s / k_v)$ at a finite place $v$. -/
@[expose] noncomputable def finiteInertiaSubgroup (v : HeightOneSpectrum (𝓞 k)) :
    Subgroup (TauCeti.AbsoluteGaloisGroup (v.adicCompletion k)) :=
  (TauCeti.inertiaSubgroup (v.adicCompletion k)).map
    (TauCeti.absoluteGaloisGroupRestrictEquiv (v.adicCompletion k)).toMonoidHom

/-- The continuous inertia homomorphism $I_v \toₜ* G_k$ at a finite place $v$. -/
@[expose] noncomputable def finiteInertiaMap (v : HeightOneSpectrum (𝓞 k)) :
    finiteInertiaSubgroup k v →ₜ* TauCeti.AbsoluteGaloisGroup k :=
  (finiteDecompositionMap k v).comp
    ⟨(finiteInertiaSubgroup k v).subtype, continuous_subtype_val⟩

/-- A fixed choice of embedding $k^s \hookrightarrow k_w^s$ at an infinite place $w$ of $k$. -/
@[expose] noncomputable def infinitePlaceEmbedding (w : InfinitePlace k) :
    SeparableClosure k →ₐ[k] SeparableClosure (InfinitePlace.Completion w) :=
  IsSepClosed.lift

/-- The continuous archimedean decomposition group map $G_{k_w} \toₜ* G_k$ at an infinite
place $w$. -/
@[expose] noncomputable def infiniteDecompositionMap (w : InfinitePlace k) :
    TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w) →ₜ* TauCeti.AbsoluteGaloisGroup k :=
  TauCeti.absoluteGaloisGroupMap (infinitePlaceEmbedding k w)

/-- Pullback of a continuous `G_k`-action on `A` along a continuous homomorphism
`φ : H →ₜ* G_k`. -/
theorem continuousSMul_compHom {G H A : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] [AddCommGroup A] [TopologicalSpace A]
    [DistribMulAction G A] [ContinuousSMul G A] (φ : H →ₜ* G) :
    let _ : DistribMulAction H A := DistribMulAction.compHom A φ.toMonoidHom
    ContinuousSMul H A := by
  let _ : DistribMulAction H A := DistribMulAction.compHom A φ.toMonoidHom
  refine ⟨?_⟩
  have hcomp : (fun p : H × A ↦ p.1 • p.2) =
      (fun p : G × A ↦ p.1 • p.2) ∘ Prod.map φ id := rfl
  rw [hcomp]
  exact continuous_smul.comp (φ.continuous.prodMap continuous_id)

/-- Localization of $H^1(G_k, A)$ to the finite inertia group $I_v$. -/
@[expose] noncomputable def restrictFiniteInertia {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (TauCeti.AbsoluteGaloisGroup k) A]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup k) A] (v : HeightOneSpectrum (𝓞 k)) :
    let _ : DistribMulAction (finiteInertiaSubgroup k v) A :=
      DistribMulAction.compHom A (finiteInertiaMap k v).toMonoidHom
    let _ : ContinuousSMul (finiteInertiaSubgroup k v) A :=
      continuousSMul_compHom (finiteInertiaMap k v)
    TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup k) A →+
      TauCeti.ContCohomology.H1 (finiteInertiaSubgroup k v) A :=
  let _ : DistribMulAction (finiteInertiaSubgroup k v) A :=
    DistribMulAction.compHom A (finiteInertiaMap k v).toMonoidHom
  let _ : ContinuousSMul (finiteInertiaSubgroup k v) A :=
    continuousSMul_compHom (finiteInertiaMap k v)
  TauCeti.ContCohomology.explicitMap1 (TauCeti.AbsoluteGaloisGroup k) A
    (finiteInertiaSubgroup k v) A (finiteInertiaMap k v)
    (AddMonoidHom.id A) continuous_id (fun _ _ ↦ rfl)

/-- Localization of $H^1(G_k, A)$ to the archimedean decomposition group $G_{k_w}$. -/
@[expose] noncomputable def restrictInfinitePlace {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (TauCeti.AbsoluteGaloisGroup k) A]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup k) A] (w : InfinitePlace k) :
    let _ : DistribMulAction (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A :=
      DistribMulAction.compHom A (infiniteDecompositionMap k w).toMonoidHom
    let _ : ContinuousSMul (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A :=
      continuousSMul_compHom (infiniteDecompositionMap k w)
    TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup k) A →+
      TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A :=
  let _ : DistribMulAction (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A :=
    DistribMulAction.compHom A (infiniteDecompositionMap k w).toMonoidHom
  let _ : ContinuousSMul (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A :=
    continuousSMul_compHom (infiniteDecompositionMap k w)
  TauCeti.ContCohomology.explicitMap1 (TauCeti.AbsoluteGaloisGroup k) A
    (TauCeti.AbsoluteGaloisGroup (InfinitePlace.Completion w)) A (infiniteDecompositionMap k w)
    (AddMonoidHom.id A) continuous_id (fun _ _ ↦ rfl)

/-- The **unramified first Galois cohomology group** $H^1_{\mathrm{ur}}(k, A) \le H^1(G_k, A)$
for a continuous $G_k$-module $A$: the subgroup of cohomology classes restricting to `0` on every
finite inertia group $I_v$ and every archimedean decomposition group $G_{k_w}$. -/
@[expose] noncomputable def unramifiedH1 (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (TauCeti.AbsoluteGaloisGroup k) A]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup k) A] :
    AddSubgroup (TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup k) A) :=
  (⨅ v : HeightOneSpectrum (𝓞 k), (restrictFiniteInertia k v).ker) ⊓
  (⨅ w : InfinitePlace k, (restrictInfinitePlace k w).ker)

/-- Membership criterion for `NumberField.unramifiedH1`. -/
theorem mem_unramifiedH1_iff {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (TauCeti.AbsoluteGaloisGroup k) A]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup k) A]
    (c : TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup k) A) :
    c ∈ unramifiedH1 k A ↔
      (∀ v : HeightOneSpectrum (𝓞 k), restrictFiniteInertia k v c = 0) ∧
      (∀ w : InfinitePlace k, restrictInfinitePlace k w c = 0) := by
  simp [unramifiedH1, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

end UnramifiedCohomology

/-! ### 6. Local discriminant exponents and pushforward discriminant $q_*\mathrm{disc}_G(\pi)$ -/

section PushforwardDiscriminant

variable (k : Type*) [Field k] [NumberField k]

/-- A local continuous homomorphism from $G_{k_v}$ to a discrete group $H$ (a group homomorphism
with open kernel). -/
structure LocalHom (v : HeightOneSpectrum (𝓞 k)) (H : Type*) [Group H] where
  /-- Underlying group homomorphism `G_{k_v} →* H`. -/
  toMonoidHom : TauCeti.AbsoluteGaloisGroup (v.adicCompletion k) →* H
  /-- Openness of the kernel in the Krull topology on `G_{k_v}`. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set (TauCeti.AbsoluteGaloisGroup (v.adicCompletion k)))

namespace LocalHom

variable {k} {v : HeightOneSpectrum (𝓞 k)} {H : Type*} [Group H]

/-- View a `LocalHom k v H` as a function `G_{k_v} → H`. -/
instance instCoeFunLocalHom :
    CoeFun (LocalHom k v H) (fun _ ↦ TauCeti.AbsoluteGaloisGroup (v.adicCompletion k) → H) :=
  ⟨fun ψ ↦ ψ.toMonoidHom⟩

/-- Two local homomorphisms are equal iff they agree pointwise on `G_{k_v}`. -/
@[ext]
theorem ext {ψ₁ ψ₂ : LocalHom k v H} (h : ∀ σ, ψ₁ σ = ψ₂ σ) : ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂; congr 1; ext σ; exact h σ

/-- Restrict a global `ContinuousSurjection k H` to a local homomorphism at `v`. -/
@[expose] noncomputable def ofGlobal (π : ContinuousSurjection k H) (v : HeightOneSpectrum (𝓞 k)) :
    LocalHom k v H where
  toMonoidHom := π.toMonoidHom.comp (finiteDecompositionMap k v).toMonoidHom
  isOpen_ker := by
    change IsOpen ((finiteDecompositionMap k v) ⁻¹' (π.toMonoidHom.ker : Set _))
    exact π.isOpen_ker.preimage (finiteDecompositionMap k v).continuous

@[simp, grind =]
theorem ofGlobal_apply (π : ContinuousSurjection k H) (v : HeightOneSpectrum (𝓞 k))
    (σ : TauCeti.AbsoluteGaloisGroup (v.adicCompletion k)) :
    ofGlobal π v σ = π (finiteDecompositionMap k v σ) := rfl

/-- The `TauCeti.GaloisSet` induced by a local continuous homomorphism into $G \le S_n$. -/
@[expose] noncomputable def toGaloisSet {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (v : HeightOneSpectrum (𝓞 k)) (ψv : LocalHom k v G) :
    TauCeti.GaloisSet (v.adicCompletion k) n :=
  ⟨G.subtype.comp ψv.toMonoidHom, by
    convert ψv.isOpen_ker using 1; ext σ; simp [MonoidHom.mem_ker]⟩

@[simp, grind =]
theorem toGaloisSet_val {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (v : HeightOneSpectrum (𝓞 k)) (ψv : LocalHom k v G)
    (σ : TauCeti.AbsoluteGaloisGroup (v.adicCompletion k)) :
    (toGaloisSet (k := k) v ψv).val σ = (ψv σ).1 := rfl

end LocalHom

/-- The local discriminant exponent $f_v(\psi_v)$ of a local continuous homomorphism
$\psi_v : G_{k_v} \to G \le S_n$ at a finite place $v$ of $k$: the `TauCeti.GaloisSet`
discriminant exponent of the induced labelled Galois set on `Fin n`. -/
@[expose] noncomputable def localDiscrExp {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (v : HeightOneSpectrum (𝓞 k)) (ψv : LocalHom k v G) : ℕ :=
  (LocalHom.toGaloisSet v ψv).discriminantExponent

/-- Definitional unfolding of `NumberField.localDiscrExp`. -/
theorem localDiscrExp_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (v : HeightOneSpectrum (𝓞 k))
    (ψv : LocalHom k v G) :
    localDiscrExp k v ψv = (LocalHom.toGaloisSet v ψv).discriminantExponent := rfl

/-- The **pushforward local discriminant exponent** $q_* f_v(\pi_v) \in \mathbb{N} \cup \{\infty\}$:
the minimum of $f_v(\psi_v)$ over all continuous lifts $\psi_v : G_{k_v} \to G$ of
$\pi_v : G_{k_v} \to H$ along $q : G \to H$, or $\top$ if no local lift exists. -/
@[expose] noncomputable def pushforwardLocalDiscrExp {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (v : HeightOneSpectrum (𝓞 k))
    (πv : LocalHom k v H) : WithTop ℕ :=
  sInf {m : WithTop ℕ | ∃ ψv : LocalHom k v G,
    (∀ σ, q (ψv σ) = πv σ) ∧ (localDiscrExp k v ψv : WithTop ℕ) = m}

/-- Definitional unfolding of `NumberField.pushforwardLocalDiscrExp`. -/
theorem pushforwardLocalDiscrExp_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (v : HeightOneSpectrum (𝓞 k)) (πv : LocalHom k v H) :
    pushforwardLocalDiscrExp k q v πv = sInf {m : WithTop ℕ | ∃ ψv : LocalHom k v G,
      (∀ σ, q (ψv σ) = πv σ) ∧ (localDiscrExp k v ψv : WithTop ℕ) = m} := rfl

/-- If $\psi_v$ is a local lift of $\pi_v$ along $q$, then
$q_* f_v(\pi_v) \le f_v(\psi_v)$. -/
theorem pushforwardLocalDiscrExp_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (v : HeightOneSpectrum (𝓞 k))
    (πv : LocalHom k v H) (ψv : LocalHom k v G) (hψv : ∀ σ, q (ψv σ) = πv σ) :
    pushforwardLocalDiscrExp k q v πv ≤ (localDiscrExp k v ψv : WithTop ℕ) :=
  csInf_le (OrderBot.bddBelow _) ⟨ψv, hψv, rfl⟩

/-- The **pushforward discriminant norm** $|q_*\mathrm{disc}_G(\pi)| \in \mathbb{N} \cup \{\infty\}$
for $\pi \in \mathrm{Sur}(G_k, H)$ along $q : G \to H$:
$\prod_v |\mathfrak{p}_v|^{q_* f_v(\pi|_{G_{k_v}})}$ as an extended natural number (`ℕ∞`,
returning `⊤` if some local lift fails to exist or infinitely many places have positive
exponent). -/
@[expose] noncomputable def pushforwardDiscrNorm {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (π : ContinuousSurjection k H) : ℕ∞ := by
  classical
  let locExp (v : HeightOneSpectrum (𝓞 k)) : WithTop ℕ :=
    pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v)
  exact if (∀ v, locExp v ≠ ⊤) ∧ (Function.support fun v ↦ (locExp v).untopD 0).Finite then
    ((∏ᶠ v : HeightOneSpectrum (𝓞 k),
      (Ideal.absNorm v.asIdeal) ^ ((locExp v).untopD 0) : ℕ) : ℕ∞)
  else ⊤

/-- Definitional unfolding of `NumberField.pushforwardDiscrNorm`. -/
theorem pushforwardDiscrNorm_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (π : ContinuousSurjection k H) :
    pushforwardDiscrNorm k q π = by
      classical
      let locExp := fun v ↦ pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v)
      exact if (∀ v, locExp v ≠ ⊤) ∧ (Function.support fun v ↦ (locExp v).untopD 0).Finite then
        ((∏ᶠ v : HeightOneSpectrum (𝓞 k),
          (Ideal.absNorm v.asIdeal) ^ ((locExp v).untopD 0) : ℕ) : ℕ∞)
      else ⊤ := rfl

/-- When every finite place admits a local lift and only finitely many have positive pushforward
exponent, `pushforwardDiscrNorm` evaluates as the finite Euler product over places. -/
theorem pushforwardDiscrNorm_eq_finprod_of_finite {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (π : ContinuousSurjection k H)
    (hne_top : ∀ v, pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v) ≠ ⊤)
    (hfin : (Function.support fun v ↦
      (pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v)).untopD 0).Finite) :
    pushforwardDiscrNorm k q π =
      ((∏ᶠ v : HeightOneSpectrum (𝓞 k), (Ideal.absNorm v.asIdeal) ^
        ((pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v)).untopD 0) : ℕ) : ℕ∞) := by
  rw [pushforwardDiscrNorm_def]; exact ite_eq_left ⟨hne_top, hfin⟩

/-- If some place lacks a local lift or infinitely many places have positive pushforward exponent,
`pushforwardDiscrNorm` equals `⊤`. -/
theorem pushforwardDiscrNorm_eq_top_of_not {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Type*} [Group H] (q : G →* H) (π : ContinuousSurjection k H)
    (hnot : ¬ ((∀ v, pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v) ≠ ⊤) ∧
      (Function.support fun v ↦
        (pushforwardLocalDiscrExp k q v (LocalHom.ofGlobal π v)).untopD 0).Finite)) :
    pushforwardDiscrNorm k q π = ⊤ := by
  rw [pushforwardDiscrNorm_def]; exact ite_eq_right hnot

/-- The bounded set $\mathrm{Sur}_{q_*\mathrm{disc}}(G_k, G/T; X)$ of surjections with
$|q_*\mathrm{disc}_G(\pi)| \le X$. -/
@[expose] def pushforwardDiscrBounded {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (X : ℝ) : Set (ContinuousSurjection k (G ⧸ T)) :=
  {π | ∃ d : ℕ, pushforwardDiscrNorm k (QuotientGroup.mk' T) π = (d : ℕ∞) ∧ (d : ℝ) ≤ X}

@[grind =]
theorem mem_pushforwardDiscrBounded_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : Subgroup G) [T.Normal] (X : ℝ) (π : ContinuousSurjection k (G ⧸ T)) :
    π ∈ pushforwardDiscrBounded k T X ↔
      ∃ d : ℕ, pushforwardDiscrNorm k (QuotientGroup.mk' T) π = (d : ℕ∞) ∧ (d : ℝ) ≤ X :=
  Iff.rfl

/-- **Weak Form of Malle's Conjecture for Pushforward Discriminants**
(Ellenberg–Venkatesh 2005, Question 4.3): for transitive $G \le S_n$ and proper normal
$T \triangleleft G$,
$\#\{\pi \in \mathrm{Sur}(G_k, G/T) : |q_*\mathrm{disc}_G(\pi)| \le X\} \ll_\varepsilon
X^{1/a(G \setminus T) + \varepsilon}$.

Canonical open-conjecture `Prop` predicate. -/
@[expose] def WeakMallePushforwardConjecture {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (T : Subgroup G) [T.Normal] : Prop :=
  MulAction.IsPretransitive G (Fin n) → T < ⊤ → ∀ ε > (0 : ℝ),
    (fun X : ℝ ↦ ((pushforwardDiscrBounded k T X).ncard : ℝ)) =O[atTop] fun X : ℝ ↦
      X ^ (1 / (Subgroup.malleASet ((G : Set (Equiv.Perm (Fin n))) \
        (T.map G.subtype : Set (Equiv.Perm (Fin n)))) : ℝ) + ε)

/-- Definitional unfolding of `NumberField.WeakMallePushforwardConjecture`. -/
theorem weakMallePushforwardConjecture_def {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (T : Subgroup G) [T.Normal] :
    WeakMallePushforwardConjecture k G T ↔
      (MulAction.IsPretransitive G (Fin n) → T < ⊤ → ∀ ε > (0 : ℝ),
        (fun X : ℝ ↦ ((pushforwardDiscrBounded k T X).ncard : ℝ)) =O[atTop] fun X : ℝ ↦
          X ^ (1 / (Subgroup.malleASet ((G : Set (Equiv.Perm (Fin n))) \
            (T.map G.subtype : Set (Equiv.Perm (Fin n)))) : ℝ) + ε)) := Iff.rfl

end PushforwardDiscriminant

end NumberField

end PaperLib
