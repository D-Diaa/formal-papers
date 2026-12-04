/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.DistributiveLattice.PriestleyDuality.Basic

import PaperLib.Order.DistributiveLattice.PriestleyDuality.Category
import Mathlib.Order.PrimeSeparator

/-!
# Prime-Filter Separation and Priestley Space Duality

This module develops Birkhoff's prime-filter and prime-ideal separation theorems for bounded
distributive lattices, the compact totally order-disconnected Priestley space structure on the
spectrum of prime filters, the full Priestley representation isomorphism with contravariant
functoriality and morphism bijection, the recovery of Stone duality for Boolean algebras when the
Priestley order is discrete, and concrete separation and sharpness witnesses on `Bool` and `Fin 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Order.DistributiveLattice.LatticePrimeFilter`: prime-filter spectrum of a bounded
  distributive lattice, reusing `Order.PriestleySpectrum`.
* `PaperLib.Order.DistributiveLattice.latticePrimeFilterEquivPrimeIdeal`,
  `PaperLib.Order.DistributiveLattice.latticePrimeFilterEquivBoolHom`: bijections between prime
  filters, prime ideals, and `Bool`-valued bounded lattice homomorphisms.
* `PaperLib.Order.DistributiveLattice.PriestleySpace`,
  `PaperLib.Order.DistributiveLattice.priestleyBasicClopenUpper`: compact totally
  order-disconnected Priestley spaces and basic clopen upper sets on the prime-filter spectrum.
* `PaperLib.Order.DistributiveLattice.priestleyClopenUpsetLatticeIso`,
  `PaperLib.Order.DistributiveLattice.priestleyClopenUpsetBoundedLatticeHom`,
  `PaperLib.Order.DistributiveLattice.priestleyEvalOrderIso`,
  `PaperLib.Order.DistributiveLattice.priestleyEvalHomeomorph`,
  `PaperLib.Order.DistributiveLattice.priestleyComapClopenUpperSet`,
  `PaperLib.Order.DistributiveLattice.priestleySpectrumComap`,
  `PaperLib.Order.DistributiveLattice.priestleyHomEquiv`: algebraic and spatial Priestley
  representation isomorphisms, contravariant pullbacks, and full morphism bijection.
* `PaperLib.Order.DistributiveLattice.clopenUpperSetOrderIsoClopensOfDiscrete`,
  `PaperLib.Order.DistributiveLattice.stoneDualityClopensIso`: Stone duality for Boolean
  algebras via discrete-ordered Priestley spaces.

## Main results

* `PaperLib.Order.DistributiveLattice.birkhoff_primeFilter_separation`,
  `PaperLib.Order.DistributiveLattice.birkhoff_primeIdeal_separation`,
  `PaperLib.Order.DistributiveLattice.exists_latticePrimeFilter_mem_notMem_of_not_le`,
  `PaperLib.Order.DistributiveLattice.le_iff_forall_latticePrimeFilter`,
  `PaperLib.Order.DistributiveLattice.eq_iff_forall_latticePrimeFilter`: Birkhoff's prime-filter
  and prime-ideal separation theorems and principal separation corollaries.
* `PaperLib.Order.DistributiveLattice.PriestleySpace.t2Space`,
  `PaperLib.Order.DistributiveLattice.PriestleySpace.totallyDisconnectedSpace`,
  `PaperLib.Order.DistributiveLattice.PriestleySpace.isClosed_Ici`,
  `PaperLib.Order.DistributiveLattice.PriestleySpace.isClosed_Iic`,
  `PaperLib.Order.DistributiveLattice.priestleySpace_latticePrimeFilter`: Hausdorff separation,
  total disconnectedness, closed order cones, and the Priestley structure on
  `LatticePrimeFilter L`.
* `PaperLib.Order.DistributiveLattice.priestleyClopenUpset_naturality`: naturality of Priestley
  representation with respect to bounded lattice homomorphisms.
* `PaperLib.Order.DistributiveLattice.latticePrimeFilter_discrete_of_booleanAlgebra`,
  `PaperLib.Order.DistributiveLattice.complementedLattice_of_discrete_latticePrimeFilter`,
  `PaperLib.Order.DistributiveLattice.complementedLattice_iff_discrete_latticePrimeFilter`:
  Boolean specialization and characterization of complemented bounded distributive lattices.
* `PaperLib.Order.DistributiveLattice.priestleySpace_bool`,
  `PaperLib.Order.DistributiveLattice.discrete_latticePrimeFilter_bool`,
  `PaperLib.Order.DistributiveLattice.exists_lt_latticePrimeFilter_fin3`,
  `PaperLib.Order.DistributiveLattice.not_complementedLattice_fin3`,
  `PaperLib.Order.DistributiveLattice.not_priestleySpace_indiscrete_bool`: concrete separation and
  sharpness witnesses on `Bool` and `Fin 3`.

## References

* [G. Birkhoff, *Rings of sets*][birkhoff1937] (1937), Duke Math. J. **3**(3), 443–454,
  doi:10.1215/S0012-7094-37-00334-X.
* [M. H. Stone, *Topological representations of distributive lattices and Brouwerian logics*]
  [Stone1938] (1938), Časopis pro pěstování matematiky a fysiky **67**(1), 1–25.
* [H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*]
  (1970), Bull. London Math. Soc. **2**(2), 186–190.
* [H. A. Priestley, *Ordered topological spaces and the representation of distributive lattices*]
  (1972), Proc. London Math. Soc. (3) **24**(3), 507–530.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second edition, Cambridge University Press, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.

## Tags

prime filter, prime ideal, Birkhoff separation, Priestley duality, Stone duality
-/

public section

namespace PaperLib.Order.DistributiveLattice

/-! ### Section 1: Prime Filters and Birkhoff's Separation Theorem -/

section PrimeFilters

/-- The type of prime order filters on a bounded distributive lattice `L`, reusing the canonical
`Order.PriestleySpectrum L` carrier with its inclusion partial order and Priestley topology. -/
abbrev LatticePrimeFilter (L : Type*) [DistribLattice L] [BoundedOrder L] :=
  Order.PriestleySpectrum L

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- Two prime filters on `L` are equal if and only if they have the same elements. -/
theorem latticePrimeFilter_ext {P Q : LatticePrimeFilter L} (h : ∀ a, a ∈ P ↔ a ∈ Q) :
    P = Q :=
  Order.PriestleySpectrum.ext h

/-- Every prime filter contains the top element `⊤`. -/
theorem latticePrimeFilter_top_mem (P : LatticePrimeFilter L) : (⊤ : L) ∈ P :=
  P.top_mem

/-- No prime filter contains the bottom element `⊥`. -/
theorem latticePrimeFilter_bot_notMem (P : LatticePrimeFilter L) : (⊥ : L) ∉ P :=
  P.bot_notMem

/-- A prime filter contains a binary meet `a ⊓ b` iff it contains both `a` and `b`. -/
theorem latticePrimeFilter_inf_mem_iff {P : LatticePrimeFilter L} {a b : L} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P :=
  P.inf_mem_iff

/-- A prime filter contains a binary join `a ⊔ b` iff it contains `a` or `b`. -/
theorem latticePrimeFilter_sup_mem_iff {P : LatticePrimeFilter L} {a b : L} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P :=
  P.sup_mem_iff

/-- Prime filters are upward closed under the lattice order. -/
theorem latticePrimeFilter_mem_of_le {P : LatticePrimeFilter L} {a b : L}
    (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.mem_of_le hab ha

private lemma isPrime_of_bot_notMem_of_sup_mem {F : Order.PFilter L}
    (hbot : (⊥ : L) ∉ F) (hsup : ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F) : F.IsPrime := by
  refine ⟨⟨?_, ⟨⊥, hbot⟩, ?_⟩⟩
  · intro a b hab hb ha
    exact hb (F.mem_of_le hab ha)
  · intro a ha b hb
    refine ⟨a ⊔ b, fun hab ↦ (hsup a b hab).elim ha hb, le_sup_left, le_sup_right⟩

private def complPrimeIdeal (P : LatticePrimeFilter L) : {I : Order.Ideal L // I.IsPrime} :=
  let pair := P.isPrime'.toPrimePair
  ⟨pair.I, pair.I_isPrime⟩

private lemma coe_complPrimeIdeal (P : LatticePrimeFilter L) :
    ((complPrimeIdeal P).1 : Set L) = (P : Set L)ᶜ :=
  P.isPrime'.toPrimePair.compl_F_eq_I.symm

/-- The set-theoretic complement of a prime filter is the carrier of a prime ideal. -/
theorem latticePrimeFilter_compl_isPrimeIdeal (P : LatticePrimeFilter L) :
    ∃ I : Order.Ideal L, I.IsPrime ∧ (I : Set L) = (P : Set L)ᶜ :=
  ⟨(complPrimeIdeal P).1, (complPrimeIdeal P).2, coe_complPrimeIdeal P⟩

private def complPrimeFilter (I : {J : Order.Ideal L // J.IsPrime}) : LatticePrimeFilter L :=
  let pair := I.2.toPrimePair
  ⟨pair.F, pair.F_isPrime⟩

variable (L) in
/-- Bijection between prime filters on `L` and prime ideals on `L` via set complementation. -/
def latticePrimeFilterEquivPrimeIdeal :
    LatticePrimeFilter L ≃ {I : Order.Ideal L // I.IsPrime} where
  toFun := complPrimeIdeal
  invFun := complPrimeFilter
  left_inv P := latticePrimeFilter_ext fun a ↦ by
    change ¬ ¬ (a ∈ P) ↔ a ∈ P
    exact not_not
  right_inv I := Subtype.ext <| SetLike.ext fun a ↦ by
    change ¬ ¬ (a ∈ I.1) ↔ a ∈ I.1
    exact not_not

/-- The carrier of `latticePrimeFilterEquivPrimeIdeal L P` is the complement of `P`. -/
@[simp] theorem coe_latticePrimeFilterEquivPrimeIdeal_apply (P : LatticePrimeFilter L) :
    ((latticePrimeFilterEquivPrimeIdeal L P).1 : Set L) = (P : Set L)ᶜ :=
  coe_complPrimeIdeal P

/-- An element belongs to the prime ideal complementary to `P` iff it does not belong to `P`. -/
@[simp] theorem mem_latticePrimeFilterEquivPrimeIdeal_iff {P : LatticePrimeFilter L} {a : L} :
    a ∈ (latticePrimeFilterEquivPrimeIdeal L P).1 ↔ a ∉ P := by
  change a ∈ ((latticePrimeFilterEquivPrimeIdeal L P).1 : Set L) ↔ a ∉ P
  rw [coe_latticePrimeFilterEquivPrimeIdeal_apply]
  rfl

/-- An element belongs to the prime filter complementary to a prime ideal `I` iff it does not
belong to `I`. -/
@[simp] theorem mem_latticePrimeFilterEquivPrimeIdeal_symm_iff
    {I : {J : Order.Ideal L // J.IsPrime}} {a : L} :
    a ∈ (latticePrimeFilterEquivPrimeIdeal L).symm I ↔ a ∉ I.1 :=
  Iff.rfl

private noncomputable def toBoolHom (P : LatticePrimeFilter L) : BoundedLatticeHom L Bool where
  toFun := P.indicator
  map_sup' a b := Bool.eq_iff_iff.mpr <| by
    change P.indicator (a ⊔ b) = true ↔ (P.indicator a || P.indicator b) = true
    simp only [Bool.or_eq_true, Order.PriestleySpectrum.indicator_eq_true_iff,
      Order.PriestleySpectrum.sup_mem_iff]
  map_inf' a b := Bool.eq_iff_iff.mpr <| by
    change P.indicator (a ⊓ b) = true ↔ (P.indicator a && P.indicator b) = true
    simp only [Bool.and_eq_true, Order.PriestleySpectrum.indicator_eq_true_iff,
      Order.PriestleySpectrum.inf_mem_iff]
  map_top' := Order.PriestleySpectrum.indicator_eq_true_iff.mpr P.top_mem
  map_bot' := Order.PriestleySpectrum.indicator_eq_false_iff.mpr P.bot_notMem

private def ofBoolHom (φ : BoundedLatticeHom L Bool) : LatticePrimeFilter L :=
  let F : Order.PFilter L :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : L | φ a = true})
        ⟨⊤, map_top φ⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, by
          change φ (a ⊓ b) = true
          rw [map_inf, ha, hb]
          rfl, inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ by
          change φ b = true
          have hle : φ a ≤ φ b := OrderHomClass.mono φ hab
          rw [ha] at hle
          exact eq_top_iff.mpr hle)
  have hF_prime : F.IsPrime := by
    apply isPrime_of_bot_notMem_of_sup_mem
    · change φ ⊥ ≠ true
      rw [map_bot]
      decide
    · intro a b hab
      change φ (a ⊔ b) = true at hab
      rw [map_sup] at hab
      change φ a = true ∨ φ b = true
      cases ha : φ a <;> cases hb : φ b
      · rw [ha, hb] at hab
        exact absurd hab (by decide)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  ⟨F, hF_prime⟩

variable (L) in
/-- Bijection between prime filters on `L` and bounded lattice homomorphisms `L → Bool`. -/
noncomputable def latticePrimeFilterEquivBoolHom :
    LatticePrimeFilter L ≃ BoundedLatticeHom L Bool where
  toFun := toBoolHom
  invFun := ofBoolHom
  left_inv P := latticePrimeFilter_ext fun a ↦ by
    change P.indicator a = true ↔ a ∈ P
    exact Order.PriestleySpectrum.indicator_eq_true_iff
  right_inv φ := by
    ext a
    change (ofBoolHom φ).indicator a = φ a
    exact Bool.eq_iff_iff.mpr Order.PriestleySpectrum.indicator_eq_true_iff

/-- The Boolean homomorphism attached to `P` evaluates to `true` at `a` iff `a ∈ P`. -/
@[simp] theorem latticePrimeFilterEquivBoolHom_apply_eq_true_iff
    {P : LatticePrimeFilter L} {a : L} :
    latticePrimeFilterEquivBoolHom L P a = true ↔ a ∈ P :=
  Order.PriestleySpectrum.indicator_eq_true_iff

/-- An element belongs to the prime filter associated to `φ : BoundedLatticeHom L Bool` iff
`φ a = true`. -/
@[simp] theorem mem_latticePrimeFilterEquivBoolHom_symm_iff
    {φ : BoundedLatticeHom L Bool} {a : L} :
    a ∈ (latticePrimeFilterEquivBoolHom L).symm φ ↔ φ a = true :=
  Iff.rfl

/-- **Birkhoff's Prime-Filter Separation Theorem**: if a filter `F` and an ideal `I` in a bounded
distributive lattice `L` are disjoint, then there exists a prime filter `P` containing `F` and
disjoint from `I`. Proved via `DistribLattice.prime_ideal_of_disjoint_filter_ideal` (Zorn's lemma
and distributivity). -/
theorem birkhoff_primeFilter_separation (F : Order.PFilter L) (I : Order.Ideal L)
    (hdisj : Disjoint (F : Set L) (I : Set L)) :
    ∃ P : LatticePrimeFilter L,
      (F : Set L) ⊆ (P : Set L) ∧ Disjoint (P : Set L) (I : Set L) := by
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let pair := hJ.toPrimePair
  refine ⟨⟨pair.F, pair.F_isPrime⟩, ?_, pair.disjoint.symm.mono_right hIJ⟩
  intro a haF
  change a ∈ (pair.F : Set L)
  rw [← pair.compl_I_eq_F, Set.mem_compl_iff]
  exact Set.disjoint_left.mp hFJ haF

omit [BoundedOrder L] in
/-- **Birkhoff's Prime-Ideal Separation Theorem** (dual form): if an ideal `I` and a filter `F` in
a distributive lattice `L` are disjoint, then there exists a prime ideal `J` containing `I` and
disjoint from `F`. -/
theorem birkhoff_primeIdeal_separation (I : Order.Ideal L) (F : Order.PFilter L)
    (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ J : Order.Ideal L,
      J.IsPrime ∧ (I : Set L) ⊆ (J : Set L) ∧ Disjoint (J : Set L) (F : Set L) := by
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj.symm
  exact ⟨J, hJ, hIJ, hFJ.symm⟩

/-- Principal separation: if `¬ a ≤ b`, there is a prime filter containing `a` and omitting `b`. -/
theorem exists_latticePrimeFilter_mem_notMem_of_not_le {a b : L} (hab : ¬ a ≤ b) :
    ∃ P : LatticePrimeFilter L, a ∈ P ∧ b ∉ P := by
  have hdisj : Disjoint (Order.PFilter.principal a : Set L) (Order.Ideal.principal b : Set L) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    exact hab ((Order.PFilter.mem_principal.mp hxa).trans (Order.Ideal.mem_principal.mp hxb))
  obtain ⟨P, hFP, hPI⟩ :=
    birkhoff_primeFilter_separation (Order.PFilter.principal a) (Order.Ideal.principal b) hdisj
  refine ⟨P, hFP (Order.PFilter.mem_principal.mpr le_rfl), fun hbP ↦ ?_⟩
  exact Set.disjoint_left.mp hPI hbP (Order.Ideal.mem_principal.mpr le_rfl)

/-- Prime filters determine the partial order on a bounded distributive lattice. -/
theorem le_iff_forall_latticePrimeFilter {a b : L} :
    a ≤ b ↔ ∀ P : LatticePrimeFilter L, a ∈ P → b ∈ P := by
  refine ⟨fun hab P ha ↦ P.mem_of_le hab ha, fun h ↦ ?_⟩
  by_contra hab
  obtain ⟨P, haP, hbP⟩ := exists_latticePrimeFilter_mem_notMem_of_not_le hab
  exact hbP (h P haP)

/-- Prime filters separate elements of a bounded distributive lattice. -/
theorem eq_iff_forall_latticePrimeFilter {a b : L} :
    a = b ↔ ∀ P : LatticePrimeFilter L, a ∈ P ↔ b ∈ P := by
  refine ⟨fun h P ↦ h ▸ Iff.rfl, fun h ↦ le_antisymm ?_ ?_⟩
  · exact le_iff_forall_latticePrimeFilter.mpr fun P ha ↦ (h P).mp ha
  · exact le_iff_forall_latticePrimeFilter.mpr fun P hb ↦ (h P).mpr hb

end PrimeFilters

/-! ### Section 2: Priestley Space `(Spec_P(L), ≤, τ_P)` -/

section PriestleySpaceSection

/-- A compact partially ordered topological space satisfying Priestley's total
order-disconnectedness separation axiom. Defined as a plain `Prop` predicate to avoid orphan
typeclass instances. -/
def PriestleySpace (X : Type*) [PartialOrder X] [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ _root_.PriestleySpace X

/-- Definitional unfolding of `PaperLib.Order.DistributiveLattice.PriestleySpace`. -/
theorem priestleySpace_def (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    PriestleySpace X = (CompactSpace X ∧ _root_.PriestleySpace X) := by
  rfl

/-- Characterization of `PaperLib.Order.DistributiveLattice.PriestleySpace` as compactness
together with total order-disconnectedness. -/
theorem priestleySpace_iff (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    PriestleySpace X ↔ CompactSpace X ∧ _root_.PriestleySpace X :=
  Iff.rfl

variable {X : Type*} [PartialOrder X] [TopologicalSpace X]

/-- Every Priestley space is compact. -/
theorem PriestleySpace.compactSpace (hX : PriestleySpace X) : CompactSpace X :=
  hX.1

/-- Every Priestley space is totally order-disconnected. -/
theorem PriestleySpace.totallyOrderDisconnected (hX : PriestleySpace X) :
    _root_.PriestleySpace X :=
  hX.2

/-- Every Priestley space is Hausdorff (`T2Space`). -/
theorem PriestleySpace.t2Space (hX : PriestleySpace X) : T2Space X :=
  let _ : _root_.PriestleySpace X := hX.2
  inferInstance

/-- Every Priestley space is totally disconnected. -/
theorem PriestleySpace.totallyDisconnectedSpace (hX : PriestleySpace X) :
    TotallyDisconnectedSpace X :=
  let _ : _root_.PriestleySpace X := hX.2
  inferInstance

/-- Principal upper cones `Set.Ici x` are closed in every Priestley space. -/
theorem PriestleySpace.isClosed_Ici (hX : PriestleySpace X) (x : X) :
    IsClosed (Set.Ici x) :=
  let _ : _root_.PriestleySpace X := hX.2
  _root_.PriestleySpace.isClosed_Ici x

/-- Principal lower cones `Set.Iic x` are closed in every Priestley space. -/
theorem PriestleySpace.isClosed_Iic (hX : PriestleySpace X) (x : X) :
    IsClosed (Set.Iic x) :=
  let _ : _root_.PriestleySpace X := hX.2
  _root_.PriestleySpace.isClosed_Iic x

/-- Total order-disconnectedness in `ClopenUpperSet` form: whenever `¬ x ≤ y`, there is a clopen
upper set containing `x` and omitting `y`. -/
theorem PriestleySpace.exists_clopenUpper_separating (hX : PriestleySpace X)
    {x y : X} (hxy : ¬ x ≤ y) :
    ∃ U : ClopenUpperSet X, x ∈ U ∧ y ∉ U := by
  let _ : _root_.PriestleySpace X := hX.2
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := _root_.PriestleySpace.priestley hxy
  exact ⟨ClopenUpperSet.ofIsClopen U hUcl hUup, hxU, hyU⟩

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

variable (L) in
/-- The prime-filter spectrum `LatticePrimeFilter L` equipped with inclusion and the Priestley
topology is a Priestley space. -/
theorem priestleySpace_latticePrimeFilter :
    PriestleySpace (LatticePrimeFilter L) :=
  ⟨inferInstance, inferInstance⟩

/-- The basic clopen upper set $\widehat{a} = \{P \in \mathrm{Spec}_{\mathrm{P}}(L) \mid a \in P\}$
attached to an element `a : L`. -/
noncomputable def priestleyBasicClopenUpper (a : L) : ClopenUpperSet (LatticePrimeFilter L) :=
  Order.PriestleySpectrum.basicClopenUpper a

/-- A prime filter `P` lies in `priestleyBasicClopenUpper a` iff `a ∈ P`. -/
@[simp] theorem mem_priestleyBasicClopenUpper {a : L} {P : LatticePrimeFilter L} :
    P ∈ priestleyBasicClopenUpper a ↔ a ∈ P :=
  Order.PriestleySpectrum.mem_basicClopenUpper_iff

/-- The basic clopen upper set of `⊥` is `⊥`. -/
@[simp] theorem priestleyBasicClopenUpper_bot :
    priestleyBasicClopenUpper (⊥ : L) = ⊥ :=
  Order.PriestleySpectrum.basicClopenUpper_bot

/-- The basic clopen upper set of `⊤` is `⊤`. -/
@[simp] theorem priestleyBasicClopenUpper_top :
    priestleyBasicClopenUpper (⊤ : L) = ⊤ :=
  Order.PriestleySpectrum.basicClopenUpper_top

/-- Basic clopen upper sets preserve binary joins. -/
@[simp] theorem priestleyBasicClopenUpper_sup (a b : L) :
    priestleyBasicClopenUpper (a ⊔ b) =
      priestleyBasicClopenUpper a ⊔ priestleyBasicClopenUpper b :=
  Order.PriestleySpectrum.basicClopenUpper_sup a b

/-- Basic clopen upper sets preserve binary meets. -/
@[simp] theorem priestleyBasicClopenUpper_inf (a b : L) :
    priestleyBasicClopenUpper (a ⊓ b) =
      priestleyBasicClopenUpper a ⊓ priestleyBasicClopenUpper b :=
  Order.PriestleySpectrum.basicClopenUpper_inf a b

/-- Basic clopen upper sets reflect and preserve the lattice order. -/
@[simp] theorem priestleyBasicClopenUpper_le_iff {a b : L} :
    priestleyBasicClopenUpper a ≤ priestleyBasicClopenUpper b ↔ a ≤ b :=
  Order.PriestleySpectrum.basicClopenUpper_le_iff

end PriestleySpaceSection

/-! ### Section 3: Priestley Representation Isomorphism and Contravariant Functoriality -/

section RepresentationAndFunctoriality

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

variable (L) in
/-- **Priestley's Representation Theorem**: every bounded distributive lattice `L` is order- and
lattice-isomorphic to the lattice `ClopenUpperSet (LatticePrimeFilter L)` of clopen upper sets of
its Priestley space. -/
noncomputable def priestleyClopenUpsetLatticeIso :
    L ≃o ClopenUpperSet (LatticePrimeFilter L) :=
  Order.PriestleySpectrum.clopenUpperSetOrderIso L

/-- Evaluation of `priestleyClopenUpsetLatticeIso L` on `a : L`. -/
@[simp] theorem priestleyClopenUpsetLatticeIso_apply (a : L) :
    priestleyClopenUpsetLatticeIso L a = priestleyBasicClopenUpper a := by
  rfl

/-- Membership characterization for `priestleyClopenUpsetLatticeIso L`. -/
theorem mem_priestleyClopenUpsetLatticeIso {a : L} {P : LatticePrimeFilter L} :
    P ∈ priestleyClopenUpsetLatticeIso L a ↔ a ∈ P :=
  Iff.rfl

/-- `priestleyClopenUpsetLatticeIso L` preserves binary joins. -/
theorem priestleyClopenUpsetLatticeIso_map_sup (a b : L) :
    priestleyClopenUpsetLatticeIso L (a ⊔ b) =
      priestleyClopenUpsetLatticeIso L a ⊔ priestleyClopenUpsetLatticeIso L b :=
  priestleyBasicClopenUpper_sup a b

/-- `priestleyClopenUpsetLatticeIso L` preserves binary meets. -/
theorem priestleyClopenUpsetLatticeIso_map_inf (a b : L) :
    priestleyClopenUpsetLatticeIso L (a ⊓ b) =
      priestleyClopenUpsetLatticeIso L a ⊓ priestleyClopenUpsetLatticeIso L b :=
  priestleyBasicClopenUpper_inf a b

/-- `priestleyClopenUpsetLatticeIso L` preserves `⊤`. -/
theorem priestleyClopenUpsetLatticeIso_map_top :
    priestleyClopenUpsetLatticeIso L ⊤ = ⊤ :=
  priestleyBasicClopenUpper_top

/-- `priestleyClopenUpsetLatticeIso L` preserves `⊥`. -/
theorem priestleyClopenUpsetLatticeIso_map_bot :
    priestleyClopenUpsetLatticeIso L ⊥ = ⊥ :=
  priestleyBasicClopenUpper_bot

variable (L) in
/-- The Priestley representation isomorphism packaged as a `BoundedLatticeHom`. -/
noncomputable def priestleyClopenUpsetBoundedLatticeHom :
    BoundedLatticeHom L (ClopenUpperSet (LatticePrimeFilter L)) :=
  (priestleyClopenUpsetLatticeIso L : BoundedLatticeHom L (ClopenUpperSet (LatticePrimeFilter L)))

/-- Evaluation of `priestleyClopenUpsetBoundedLatticeHom L` on `a : L`. -/
@[simp] theorem priestleyClopenUpsetBoundedLatticeHom_apply (a : L) :
    priestleyClopenUpsetBoundedLatticeHom L a = priestleyBasicClopenUpper a := by
  rfl

/-- Space-side Priestley duality (order isomorphism): a Priestley space `X` is order-isomorphic to
the prime-filter spectrum of `ClopenUpperSet X` via point evaluation. -/
noncomputable def priestleyEvalOrderIso {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : PriestleySpace X) :
    X ≃o LatticePrimeFilter (ClopenUpperSet X) :=
  let : CompactSpace X := hX.1
  let : _root_.PriestleySpace X := hX.2
  PaperLib.PriestleySpace.evalOrderIso X

/-- Membership characterization for `priestleyEvalOrderIso`. -/
@[simp] theorem mem_priestleyEvalOrderIso_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : PriestleySpace X) {x : X} {U : ClopenUpperSet X} :
    U ∈ priestleyEvalOrderIso hX x ↔ x ∈ U :=
  Iff.rfl

/-- Space-side Priestley duality (homeomorphism): a Priestley space `X` is homeomorphic to the
prime-filter spectrum of `ClopenUpperSet X` via point evaluation. -/
noncomputable def priestleyEvalHomeomorph {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : PriestleySpace X) :
    X ≃ₜ LatticePrimeFilter (ClopenUpperSet X) :=
  let : CompactSpace X := hX.1
  let : _root_.PriestleySpace X := hX.2
  PaperLib.PriestleySpace.evalHomeomorph X

/-- Pointwise agreement between `priestleyEvalHomeomorph` and `priestleyEvalOrderIso`. -/
@[simp] theorem priestleyEvalHomeomorph_eq_evalOrderIso {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hX : PriestleySpace X) (x : X) :
    priestleyEvalHomeomorph hX x = priestleyEvalOrderIso hX x := by
  rfl

/-- Membership characterization for `priestleyEvalHomeomorph`. -/
theorem mem_priestleyEvalHomeomorph_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : PriestleySpace X) {x : X} {U : ClopenUpperSet X} :
    U ∈ priestleyEvalHomeomorph hX x ↔ x ∈ U :=
  Iff.rfl

/-- Contravariant action on clopen upper sets: pulling back along a continuous monotone map
`f : X →Co Y` yields a bounded lattice homomorphism `ClopenUpperSet Y → ClopenUpperSet X`. -/
def priestleyComapClopenUpperSet {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] (f : X →Co Y) :
    BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) :=
  PaperLib.ContinuousOrderHom.comapClopenUpperSet f

/-- Pointwise action of `priestleyComapClopenUpperSet f` on a clopen upper set. -/
theorem priestleyComapClopenUpperSet_apply {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] (f : X →Co Y) (U : ClopenUpperSet Y) :
    priestleyComapClopenUpperSet f U = ClopenUpperSet.comap f U := by
  rfl

/-- Membership in `priestleyComapClopenUpperSet f U` is equivalent to `f x ∈ U`. -/
@[simp] theorem mem_priestleyComapClopenUpperSet_iff {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
    {f : X →Co Y} {U : ClopenUpperSet Y} {x : X} :
    x ∈ priestleyComapClopenUpperSet f U ↔ f x ∈ U :=
  Iff.rfl

/-- `priestleyComapClopenUpperSet` preserves identity morphisms. -/
@[simp] theorem priestleyComapClopenUpperSet_id (X : Type*) [Preorder X] [TopologicalSpace X] :
    priestleyComapClopenUpperSet (ContinuousOrderHom.id X) =
      BoundedLatticeHom.id (ClopenUpperSet X) :=
  PaperLib.ContinuousOrderHom.comapClopenUpperSet_id

/-- `priestleyComapClopenUpperSet` is contravariantly functorial on compositions. -/
@[simp] theorem priestleyComapClopenUpperSet_comp {X Y Z : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z]
    (g : Y →Co Z) (f : X →Co Y) :
    priestleyComapClopenUpperSet (g.comp f) =
      (priestleyComapClopenUpperSet f).comp (priestleyComapClopenUpperSet g) :=
  PaperLib.ContinuousOrderHom.comapClopenUpperSet_comp g f

/-- Contravariant action on Priestley spectra: a bounded lattice homomorphism `h : D → E` induces
a continuous monotone map `LatticePrimeFilter E →Co LatticePrimeFilter D` by preimage. -/
def priestleySpectrumComap {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] (h : BoundedLatticeHom D E) :
    LatticePrimeFilter E →Co LatticePrimeFilter D :=
  Order.PriestleySpectrum.comap h

/-- Carrier characterization of `priestleySpectrumComap h P`. -/
theorem priestleySpectrumComap_apply {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] (h : BoundedLatticeHom D E) (P : LatticePrimeFilter E) :
    ((priestleySpectrumComap h P : LatticePrimeFilter D) : Set D) = h ⁻¹' (P : Set E) :=
  Order.PriestleySpectrum.comap_def h P

/-- Membership in `priestleySpectrumComap h P` is equivalent to `h a ∈ P`. -/
@[simp] theorem mem_priestleySpectrumComap_iff {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] {h : BoundedLatticeHom D E} {P : LatticePrimeFilter E}
    {a : D} :
    a ∈ priestleySpectrumComap h P ↔ h a ∈ P :=
  Iff.rfl

/-- `priestleySpectrumComap` preserves identity homomorphisms. -/
@[simp] theorem priestleySpectrumComap_id (D : Type*) [DistribLattice D] [BoundedOrder D] :
    priestleySpectrumComap (BoundedLatticeHom.id D) =
      ContinuousOrderHom.id (LatticePrimeFilter D) :=
  Order.PriestleySpectrum.comap_id

/-- `priestleySpectrumComap` is contravariantly functorial on compositions. -/
@[simp] theorem priestleySpectrumComap_comp {D E F : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] [DistribLattice F] [BoundedOrder F]
    (g : BoundedLatticeHom E F) (f : BoundedLatticeHom D E) :
    priestleySpectrumComap (g.comp f) =
      (priestleySpectrumComap f).comp (priestleySpectrumComap g) :=
  Order.PriestleySpectrum.comap_comp g f

/-- Naturality of the Priestley representation isomorphism with respect to bounded lattice
homomorphisms. -/
theorem priestleyClopenUpset_naturality {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] (h : BoundedLatticeHom D E) (a : D) :
    priestleyComapClopenUpperSet (priestleySpectrumComap h)
        (priestleyClopenUpsetLatticeIso D a) =
      priestleyClopenUpsetLatticeIso E (h a) :=
  Order.PriestleySpectrum.comapClopenUpperSet_comap_clopenUpperSetOrderIso h a

/-- Full contravariant morphism bijection of Priestley duality: for any ordered topological space
`X` and Priestley space `Y`, continuous monotone maps `X →Co Y` correspond bijectively to bounded
lattice homomorphisms `ClopenUpperSet Y → ClopenUpperSet X`. -/
noncomputable def priestleyHomEquiv {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (hY : PriestleySpace Y) :
    (X →Co Y) ≃ BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) :=
  let : CompactSpace Y := hY.1
  let : _root_.PriestleySpace Y := hY.2
  PaperLib.ContinuousOrderHom.comapEquiv X Y

/-- Forward evaluation of `priestleyHomEquiv` is `priestleyComapClopenUpperSet`. -/
@[simp] theorem priestleyHomEquiv_apply {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (hY : PriestleySpace Y) (f : X →Co Y) :
    priestleyHomEquiv hY f = priestleyComapClopenUpperSet f := by
  rfl

end RepresentationAndFunctoriality

/-! ### Section 4: Recovery of Stone Boolean Duality for Discrete Orders -/

section StoneRecovery

/-- In a Boolean algebra `B`, prime filters are pairwise incomparable, so the Priestley order on
`LatticePrimeFilter B` is discrete. -/
theorem latticePrimeFilter_discrete_of_booleanAlgebra {B : Type*} [BooleanAlgebra B]
    {P Q : LatticePrimeFilter B} : P ≤ Q ↔ P = Q :=
  Order.PriestleySpectrum.le_iff_eq

/-- When the partial order on `X` is discrete, every clopen subset is an upper set, yielding an
order isomorphism `ClopenUpperSet X ≃o TopologicalSpace.Clopens X`. -/
def clopenUpperSetOrderIsoClopensOfDiscrete {X : Type*} [Preorder X] [TopologicalSpace X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ClopenUpperSet X ≃o TopologicalSpace.Clopens X :=
  ClopenUpperSet.orderIsoClopensOfDiscreteOrder hdisc

/-- Definitional characterization of `clopenUpperSetOrderIsoClopensOfDiscrete`. -/
theorem clopenUpperSetOrderIsoClopensOfDiscrete_def {X : Type*} [Preorder X] [TopologicalSpace X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    clopenUpperSetOrderIsoClopensOfDiscrete hdisc =
      ClopenUpperSet.orderIsoClopensOfDiscreteOrder hdisc := by
  rfl

/-- Forward carrier preservation for `clopenUpperSetOrderIsoClopensOfDiscrete`. -/
@[simp] theorem coe_clopenUpperSetOrderIsoClopensOfDiscrete_apply {X : Type*} [Preorder X]
    [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y) (U : ClopenUpperSet X) :
    (clopenUpperSetOrderIsoClopensOfDiscrete hdisc U : Set X) = U := by
  rfl

/-- Inverse carrier preservation for `clopenUpperSetOrderIsoClopensOfDiscrete`. -/
@[simp] theorem coe_clopenUpperSetOrderIsoClopensOfDiscrete_symm_apply {X : Type*} [Preorder X]
    [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y)
    (K : TopologicalSpace.Clopens X) :
    ((clopenUpperSetOrderIsoClopensOfDiscrete hdisc).symm K : Set X) = K := by
  rfl

/-- **Stone Duality for Boolean Algebras** recovered from Priestley duality: every Boolean
algebra `B` is order-isomorphic to the clopen subsets of its prime-filter (ultrafilter) space. -/
noncomputable def stoneDualityClopensIso (B : Type*) [BooleanAlgebra B] :
    B ≃o TopologicalSpace.Clopens (LatticePrimeFilter B) :=
  Order.PriestleySpectrum.clopensOrderIso B

/-- Membership characterization for `stoneDualityClopensIso B`. -/
@[simp] theorem mem_stoneDualityClopensIso_iff {B : Type*} [BooleanAlgebra B]
    {a : B} {P : LatticePrimeFilter B} :
    P ∈ stoneDualityClopensIso B a ↔ a ∈ P :=
  Order.PriestleySpectrum.mem_clopensOrderIso_iff B

/-- Converse to Stone specialization: if the Priestley order on `LatticePrimeFilter L` is
discrete, then the bounded distributive lattice `L` is complemented. -/
theorem complementedLattice_of_discrete_latticePrimeFilter {L : Type*}
    [DistribLattice L] [BoundedOrder L]
    (hdisc : ∀ P Q : LatticePrimeFilter L, P ≤ Q ↔ P = Q) :
    ComplementedLattice L := by
  refine ⟨fun a ↦ ?_⟩
  let U : ClopenUpperSet (LatticePrimeFilter L) := priestleyBasicClopenUpper a
  have hV_clopen : IsClopen (U : Set (LatticePrimeFilter L))ᶜ := U.isClopen.compl
  have hV_upper : IsUpperSet (U : Set (LatticePrimeFilter L))ᶜ := by
    intro P Q hPQ hP
    rw [(hdisc P Q).mp hPQ] at hP
    exact hP
  let V : ClopenUpperSet (LatticePrimeFilter L) :=
    ClopenUpperSet.ofIsClopen (U : Set (LatticePrimeFilter L))ᶜ hV_clopen hV_upper
  let b : L := (priestleyClopenUpsetLatticeIso L).symm V
  have hb : priestleyClopenUpsetLatticeIso L b = V :=
    (priestleyClopenUpsetLatticeIso L).apply_symm_apply V
  refine ⟨b, ?_, ?_⟩
  · rw [disjoint_iff]
    apply (priestleyClopenUpsetLatticeIso L).injective
    rw [priestleyClopenUpsetLatticeIso_map_inf, priestleyClopenUpsetLatticeIso_map_bot, hb]
    ext P
    simp only [ClopenUpperSet.mem_inf_iff, ClopenUpperSet.mem_ofIsClopen_iff, Set.mem_compl_iff,
      SetLike.mem_coe, priestleyClopenUpsetLatticeIso_apply, ClopenUpperSet.notMem_bot,
      and_not_self, V, U]
  · rw [codisjoint_iff]
    apply (priestleyClopenUpsetLatticeIso L).injective
    rw [priestleyClopenUpsetLatticeIso_map_sup, priestleyClopenUpsetLatticeIso_map_top, hb]
    ext P
    simp only [ClopenUpperSet.mem_sup_iff, ClopenUpperSet.mem_ofIsClopen_iff, Set.mem_compl_iff,
      SetLike.mem_coe, priestleyClopenUpsetLatticeIso_apply, ClopenUpperSet.mem_top, em, V, U]

/-- A bounded distributive lattice `L` is complemented if and only if the inclusion order on its
Priestley space `LatticePrimeFilter L` is discrete. -/
theorem complementedLattice_iff_discrete_latticePrimeFilter {L : Type*}
    [DistribLattice L] [BoundedOrder L] :
    ComplementedLattice L ↔ ∀ P Q : LatticePrimeFilter L, P ≤ Q ↔ P = Q := by
  refine ⟨fun hcomp P Q ↦ ⟨fun hle ↦ ?_, fun heq ↦ heq.le⟩,
    complementedLattice_of_discrete_latticePrimeFilter⟩
  apply latticePrimeFilter_ext
  intro a
  refine ⟨fun haP ↦ hle haP, fun haQ ↦ ?_⟩
  obtain ⟨b, hdisj, hcodisj⟩ := hcomp.exists_isCompl a
  have htop : a ⊔ b ∈ P := by
    rw [codisjoint_iff.mp hcodisj]
    exact P.top_mem
  rcases P.sup_mem_iff.mp htop with haP | hbP
  · exact haP
  · have hbQ : b ∈ Q := hle hbP
    have hbot : (⊥ : L) ∈ Q := by
      rw [← disjoint_iff.mp hdisj]
      exact Q.inf_mem_iff.mpr ⟨haQ, hbQ⟩
    exact (Q.bot_notMem hbot).elim

end StoneRecovery

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `Bool` with its standard order and discrete topology is a Priestley space. -/
theorem priestleySpace_bool : PriestleySpace Bool :=
  ⟨inferInstance, inferInstance⟩

/-- Positive witness: the Priestley order on `LatticePrimeFilter Bool` is discrete. -/
theorem discrete_latticePrimeFilter_bool :
    ∀ P Q : LatticePrimeFilter Bool, P ≤ Q ↔ P = Q :=
  fun _ _ ↦ latticePrimeFilter_discrete_of_booleanAlgebra

/-- Positive non-Boolean witness: the 3-element chain `Fin 3` admits strictly comparable prime
filters `P₁ < P₂`, witnessing that the Priestley order is non-discrete in general. -/
theorem exists_lt_latticePrimeFilter_fin3 :
    ∃ P₁ P₂ : LatticePrimeFilter (Fin 3), P₁ < P₂ :=
  Order.PriestleySpectrum.exists_lt_fin3

/-- Sharpness witness: `Fin 3` is not complemented, directly reflecting the non-discreteness of
its Priestley space. -/
theorem not_complementedLattice_fin3 : ¬ ComplementedLattice (Fin 3) := by
  rw [complementedLattice_iff_discrete_latticePrimeFilter]
  intro hdisc
  obtain ⟨P₁, P₂, hlt⟩ := exists_lt_latticePrimeFilter_fin3
  exact hlt.ne ((hdisc P₁ P₂).mp hlt.le)

/-- Negative sharpness witness: `Bool` equipped with the indiscrete topology `⊤` is not a
Priestley space, demonstrating that compactness alone does not suffice. -/
theorem not_priestleySpace_indiscrete_bool : ¬ @PriestleySpace Bool _ ⊤ := by
  intro hP
  have hnotle : ¬ (true : Bool) ≤ false := by decide
  obtain ⟨U, hUcl, -, htrue, hfalse⟩ :=
    @_root_.PriestleySpace.priestley Bool _ ⊤ hP.2 true false hnotle
  rcases (TopologicalSpace.isOpen_top_iff U).mp (@IsClopen.isOpen Bool ⊤ U hUcl) with hemp | huniv
  · rw [hemp] at htrue
    exact htrue
  · rw [huniv] at hfalse
    exact hfalse (Set.mem_univ false)

end Witnesses

end PaperLib.Order.DistributiveLattice
