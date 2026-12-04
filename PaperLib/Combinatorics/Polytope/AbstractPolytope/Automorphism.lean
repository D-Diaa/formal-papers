/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Automorphism Groups, Orbits, Stabilizers, and Transitivity for Abstract Polytopes

This module develops the automorphism theory of abstract polytopes following McMullen and Schulte
(*Abstract Regular Polytopes*, Ch. 2B). An automorphism of a poset `P` is an order isomorphism
`P ≃o P`, equipped with **right-action** multiplication `(g * h) x = h (g x)` so that
`actFlag Φ (g * h) = actFlag (actFlag Φ g) h` and flag adjacencies commute with the action.

## Main definitions

- `PaperLib.AbstractPolytope.Aut`: automorphism group of a poset `P` with right-action
  multiplication.
- `PaperLib.AbstractPolytope.actFace`, `PaperLib.AbstractPolytope.actFlag`: right actions of
  `Aut P` on faces and flags, preserving rank and commuting with `Flag.adj` and `Flag.adjWord`.
- `PaperLib.AbstractPolytope.chainStab`, `PaperLib.AbstractPolytope.faceStab`: stabilizers of
  chains and faces.
- `PaperLib.AbstractPolytope.SameFlagOrbit`, `PaperLib.AbstractPolytope.flagOrbitSetoid`,
  `PaperLib.AbstractPolytope.IsRegular`, `PaperLib.AbstractPolytope.IsTwoOrbit`: flag orbits,
  regularity, and two-orbit polytopes.
- `PaperLib.AbstractPolytope.IsFaceTransitive`, `PaperLib.AbstractPolytope.IsFullyTransitive`:
  transitivity on faces of a given rank or all proper ranks.

## Main results

- `PaperLib.AbstractPolytope.eq_of_actFlag_eq`,
  `PaperLib.AbstractPolytope.eq_one_of_actFlag_eq_self`: freeness (semi-regularity) of the
  automorphism action on flags.
- `PaperLib.AbstractPolytope.isTwoOrbit_iff_exists_flags`: characterization of two-orbit
  polytopes via two inequivalent flags.
- `PaperLib.AbstractPolytope.actFlag_prod_reverse`,
  `PaperLib.AbstractPolytope.closure_rho_transitive_on_flags_containing_subchain`,
  `PaperLib.AbstractPolytope.isRegular_of_forall_adj_sameFlagOrbit`: subgroup transitivity on
  flags fixing a subchain and the regularity criterion via base-flag adjacencies.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 2B.
-/

public section

namespace PaperLib.AbstractPolytope

/-- The automorphism group of a poset `P`, equipped with right-action multiplication
`(g * h).toOrderIso x = h.toOrderIso (g.toOrderIso x)`. -/
@[ext]
structure Aut (P : Type*) [PartialOrder P] where
  /-- The underlying order isomorphism `P ≃o P`. -/
  toOrderIso : P ≃o P

/-- Equivalence between `Aut P` and `P ≃o P`. -/
@[expose]
def Aut.equivOrderIso (P : Type*) [PartialOrder P] : Aut P ≃ (P ≃o P) where
  toFun := Aut.toOrderIso
  invFun := Aut.mk
  left_inv _ := rfl
  right_inv _ := rfl

section AutGroup

variable {P : Type*} [PartialOrder P]

@[simp]
theorem Aut.equivOrderIso_apply (g : Aut P) : Aut.equivOrderIso P g = g.toOrderIso :=
  rfl

@[simp]
theorem Aut.equivOrderIso_symm_apply (e : P ≃o P) : (Aut.equivOrderIso P).symm e = ⟨e⟩ :=
  rfl

instance : Group (Aut P) where
  one := ⟨OrderIso.refl P⟩
  mul g h := ⟨g.toOrderIso.trans h.toOrderIso⟩
  inv g := ⟨g.toOrderIso.symm⟩
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel g := by ext x; exact g.toOrderIso.apply_symm_apply x

@[simp]
theorem Aut.toOrderIso_one (x : P) : (1 : Aut P).toOrderIso x = x :=
  rfl

@[simp]
theorem Aut.toOrderIso_mul (g h : Aut P) (x : P) :
    (g * h).toOrderIso x = h.toOrderIso (g.toOrderIso x) :=
  rfl

@[simp]
theorem Aut.toOrderIso_inv (g : Aut P) (x : P) :
    g⁻¹.toOrderIso x = g.toOrderIso.symm x :=
  rfl

/-- Right action of `Aut P` on faces of `P`. -/
@[expose]
def actFace (x : P) (g : Aut P) : P :=
  g.toOrderIso x

theorem actFace_def (x : P) (g : Aut P) : actFace x g = g.toOrderIso x :=
  rfl

@[simp]
theorem actFace_one (x : P) : actFace x (1 : Aut P) = x :=
  rfl

@[simp]
theorem actFace_mul (x : P) (g h : Aut P) :
    actFace x (g * h) = actFace (actFace x g) h :=
  rfl

@[simp]
theorem actFace_inv (x : P) (g : Aut P) :
    actFace (actFace x g) g⁻¹ = x :=
  g.toOrderIso.symm_apply_apply x

@[simp]
theorem actFace_inv_right (x : P) (g : Aut P) :
    actFace (actFace x g⁻¹) g = x :=
  g.toOrderIso.apply_symm_apply x

@[simp]
theorem actFace_le_iff {x y : P} (g : Aut P) :
    actFace x g ≤ actFace y g ↔ x ≤ y :=
  g.toOrderIso.le_iff_le

@[simp]
theorem actFace_lt_iff {x y : P} (g : Aut P) :
    actFace x g < actFace y g ↔ x < y :=
  g.toOrderIso.lt_iff_lt

theorem actFace_injective (g : Aut P) : Function.Injective (fun x : P ↦ actFace x g) :=
  g.toOrderIso.injective

/-- Right action of `Aut P` on flags of `P` via image of maximal chains. -/
@[expose]
def actFlag (Φ : Flag P) (g : Aut P) : Flag P :=
  ⟨g.toOrderIso '' Φ.1, Φ.2.image g.toOrderIso⟩

@[simp]
theorem mem_actFlag_iff {Φ : Flag P} {g : Aut P} {x : P} :
    x ∈ (actFlag Φ g).1 ↔ actFace x g⁻¹ ∈ Φ.1 := by
  change x ∈ g.toOrderIso '' Φ.1 ↔ g.toOrderIso.symm x ∈ Φ.1
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨g.toOrderIso.symm x, h, g.toOrderIso.apply_symm_apply x⟩

theorem actFace_mem_actFlag {Φ : Flag P} {x : P} (hx : x ∈ Φ.1) (g : Aut P) :
    actFace x g ∈ (actFlag Φ g).1 :=
  ⟨x, hx, rfl⟩

@[simp]
theorem actFlag_one (Φ : Flag P) : actFlag Φ (1 : Aut P) = Φ := by
  ext x
  simp [actFlag]

@[simp]
theorem actFlag_mul (Φ : Flag P) (g h : Aut P) :
    actFlag Φ (g * h) = actFlag (actFlag Φ g) h := by
  ext x
  simp [actFlag, Set.image_image]

@[simp]
theorem actFlag_inv (Φ : Flag P) (g : Aut P) :
    actFlag (actFlag Φ g) g⁻¹ = Φ := by
  rw [← actFlag_mul, mul_inv_cancel, actFlag_one]

@[simp]
theorem actFlag_inv_right (Φ : Flag P) (g : Aut P) :
    actFlag (actFlag Φ g⁻¹) g = Φ := by
  rw [← actFlag_mul, inv_mul_cancel, actFlag_one]

/-- The pointwise stabilizer in `Aut P` of a set of faces `S : Set P`. -/
@[expose]
def chainStab (S : Set P) : Subgroup (Aut P) where
  carrier := {g : Aut P | ∀ x ∈ S, actFace x g = x}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x hx := by rw [actFace_mul, hg x hx, hh x hx]
  inv_mem' {g} hg x hx := by
    have h1 := hg x hx
    calc actFace x g⁻¹ = actFace (actFace x g) g⁻¹ := by rw [h1]
      _ = x := actFace_inv x g

/-- Membership in a chain stabilizer `chainStab S`. -/
theorem mem_chainStab_iff {S : Set P} {g : Aut P} :
    g ∈ chainStab S ↔ ∀ x ∈ S, actFace x g = x :=
  Iff.rfl

/-- Stabilizer of a union of sets of faces is the intersection of their stabilizers. -/
theorem chainStab_union (S T : Set P) :
    chainStab (S ∪ T) = chainStab S ⊓ chainStab T := by
  ext g
  simp only [mem_chainStab_iff, Subgroup.mem_inf, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩
  · rintro ⟨hS, hT⟩ x (hx | hx)
    · exact hS x hx
    · exact hT x hx

@[simp]
theorem chainStab_empty : chainStab (∅ : Set P) = ⊤ := by
  ext g
  simp [mem_chainStab_iff]

/-- Stabilizers are antitone with respect to inclusion of face sets. -/
theorem chainStab_mono {S T : Set P} (hST : S ⊆ T) : chainStab T ≤ chainStab S :=
  fun _ hg x hx ↦ hg x (hST hx)

/-- The stabilizer of a single face `F : P` in `Aut P`. -/
@[expose]
def faceStab (F : P) : Subgroup (Aut P) :=
  chainStab {F}

@[simp]
theorem mem_faceStab_iff {F : P} {g : Aut P} :
    g ∈ faceStab F ↔ actFace F g = F := by
  simp [faceStab, mem_chainStab_iff]

theorem faceStab_eq_chainStab_singleton (F : P) :
    faceStab F = chainStab {F} :=
  rfl

end AutGroup

section PolytopeAut

variable {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ} [IsAbstractPolytope P n]

@[simp]
theorem actFace_bot (g : Aut P) : actFace (⊥ : P) g = ⊥ :=
  map_bot g.toOrderIso

@[simp]
theorem actFace_top (g : Aut P) : actFace (⊤ : P) g = ⊤ :=
  map_top g.toOrderIso

/-- Every automorphism of an abstract polytope preserves the rank of every face. -/
@[simp]
theorem rank_actFace (x : P) (g : Aut P) : rank P (actFace x g) = rank P x := by
  have huniq : (fun y : P ↦ rank P (actFace y g)) = rank P := by
    apply rank_unique (P := P) (n := n)
    · intro a b hab
      exact rank_strictMono (g.toOrderIso.strictMono hab)
    · intro y
      exact ⟨neg_one_le_rank _, rank_le _⟩
    · intro C hC k hk1 hk2
      have himg : IsMaxChain (· ≤ ·) (g.toOrderIso '' C) := hC.image g.toOrderIso
      obtain ⟨y, ⟨z, hz, rfl⟩, hry⟩ := exists_mem_rank_eq_of_isMaxChain himg hk1 hk2
      exact ⟨z, hz, hry⟩
  exact congrFun huniq x

/-- Automorphisms commute with taking the face of a given rank in a flag. -/
@[simp]
theorem faceOfRank_actFlag (Φ : Flag P) (g : Aut P) (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n) :
    (actFlag Φ g).faceOfRank k hk1 hk2 = actFace (Φ.faceOfRank k hk1 hk2) g := by
  apply (actFlag Φ g).faceOfRank_eq_of_mem
  · exact actFace_mem_actFlag (Φ.faceOfRank_mem k hk1 hk2) g
  · rw [rank_actFace, Φ.rank_faceOfRank]

/-- Automorphisms commute with taking the proper face of rank `i : Fin n` in a flag. -/
@[simp]
theorem face_actFlag (Φ : Flag P) (g : Aut P) (i : Fin n) :
    (actFlag Φ g).face i = actFace (Φ.face i) g := by
  apply (actFlag Φ g).face_eq_of_mem
  · exact actFace_mem_actFlag (Φ.face_mem i) g
  · rw [rank_actFace, Φ.rank_face]

/-- Automorphisms commute with `i`-adjacency of flags. -/
@[simp]
theorem actFlag_adj (Φ : Flag P) (i : Fin n) (g : Aut P) :
    actFlag (Φ.adj i) g = (actFlag Φ g).adj i := by
  apply Flag.adj_unique
  · intro j hji
    rw [face_actFlag, face_actFlag, Φ.face_adj_of_ne hji]
  · rw [face_actFlag, face_actFlag]
    intro heq
    exact Φ.face_adj_self_ne i (actFace_injective g heq)

/-- Automorphisms commute with iterated flag adjacency along words. -/
@[simp]
theorem actFlag_adjWord (Φ : Flag P) (w : List (Fin n)) (g : Aut P) :
    actFlag (Φ.adjWord w) g = (actFlag Φ g).adjWord w := by
  induction w generalizing Φ with
  | nil => simp
  | cons i w ih => simp [ih]

end PolytopeAut

section FreenessAndOrbits

/-- An automorphism fixing a single flag must be the identity. -/
theorem eq_one_of_actFlag_eq_self {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [IsAbstractPolytope P n] {Φ : Flag P} {g : Aut P} (h : actFlag Φ g = Φ) : g = 1 := by
  have hfix : ∀ Ψ : Flag P, actFlag Ψ g = Ψ := by
    intro Ψ
    obtain ⟨w, rfl, _, _⟩ := exists_adjWord_of_stronglyFlagConnected (n := n) Φ Ψ
    rw [actFlag_adjWord, h]
  ext x
  obtain ⟨Ψ, hxΨ⟩ := exists_flag_mem x
  have hx_eq : x = Ψ.faceOfRank (rank P x) (neg_one_le_rank x) (rank_le x) :=
    (Ψ.faceOfRank_eq_of_mem hxΨ _ _ rfl).symm
  change actFace x g = x
  rw [hx_eq, ← faceOfRank_actFlag (n := n), hfix Ψ]

/-- Freeness (semi-regularity): the action of `Aut P` on flags is free. -/
theorem eq_of_actFlag_eq {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [IsAbstractPolytope P n] {Φ : Flag P} {g h : Aut P} (hgh : actFlag Φ g = actFlag Φ h) :
    g = h := by
  have h1 : actFlag Φ (g * h⁻¹) = Φ := by
    rw [actFlag_mul, hgh, actFlag_inv]
  have h2 : g * h⁻¹ = 1 := eq_one_of_actFlag_eq_self (n := n) h1
  exact mul_inv_eq_one.mp h2

/-! ### Flag Orbits, Regularity, and Transitivity -/

/-- Two flags lie in the same orbit under `Aut P`. -/
@[expose]
def SameFlagOrbit {P : Type*} [PartialOrder P] (Φ Ψ : Flag P) : Prop :=
  ∃ g : Aut P, actFlag Φ g = Ψ

theorem sameFlagOrbit_equivalence (P : Type*) [PartialOrder P] :
    Equivalence (SameFlagOrbit (P := P)) where
  refl Φ := ⟨1, actFlag_one Φ⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, actFlag_inv]⟩
  trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, by rw [actFlag_mul, hg, hh]⟩

/-- The setoid of flags modulo the action of `Aut P`. -/
@[expose]
def flagOrbitSetoid (P : Type*) [PartialOrder P] : Setoid (Flag P) where
  r := SameFlagOrbit
  iseqv := sameFlagOrbit_equivalence P

/-- A poset `P` (in particular, an abstract polytope) is regular if `Aut P` acts transitively on
its flags. -/
@[expose]
def IsRegular (P : Type*) [PartialOrder P] : Prop :=
  ∀ Φ Ψ : Flag P, SameFlagOrbit Φ Ψ

/-- Definitional unfolding of `PaperLib.AbstractPolytope.IsRegular`. -/
theorem isRegular_def (P : Type*) [PartialOrder P] :
    IsRegular P = (∀ Φ Ψ : Flag P, SameFlagOrbit Φ Ψ) := rfl

/-- A poset `P` (in particular, an abstract polytope) is a two-orbit polytope if `Aut P` has
exactly two flag orbits. -/
@[expose]
def IsTwoOrbit (P : Type*) [PartialOrder P] : Prop :=
  Nat.card (Quotient (flagOrbitSetoid P)) = 2

/-- Definitional unfolding of `PaperLib.AbstractPolytope.IsTwoOrbit`. -/
theorem isTwoOrbit_def (P : Type*) [PartialOrder P] :
    IsTwoOrbit P = (Nat.card (Quotient (flagOrbitSetoid P)) = 2) := rfl

/-- An abstract $n$-polytope is `i`-face-transitive if `Aut P` acts transitively on its faces of
rank `i`. -/
@[expose]
def IsFaceTransitive (P : Type*) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [IsAbstractPolytope P n] (i : Fin n) : Prop :=
  ∀ F G : P, rank P F = (i : ℤ) → rank P G = (i : ℤ) → ∃ g : Aut P, actFace F g = G

/-- An abstract $n$-polytope is fully transitive if it is `i`-face-transitive for every proper
rank `i : Fin n`. -/
@[expose]
def IsFullyTransitive (P : Type*) [PartialOrder P] [BoundedOrder P] (n : ℕ)
    [IsAbstractPolytope P n] : Prop :=
  ∀ i : Fin n, IsFaceTransitive P i

end FreenessAndOrbits

/-- Characterization of two-orbit polytopes via two inequivalent representative flags. -/
theorem isTwoOrbit_iff_exists_flags {P : Type*} [PartialOrder P] :
    IsTwoOrbit P ↔
      ∃ Φ₁ Φ₂ : Flag P, ¬ SameFlagOrbit Φ₁ Φ₂ ∧
        ∀ Ψ : Flag P, SameFlagOrbit Φ₁ Ψ ∨ SameFlagOrbit Φ₂ Ψ := by
  let Q := Quotient (flagOrbitSetoid P)
  constructor
  · intro hcard
    unfold IsTwoOrbit at hcard
    obtain ⟨q₁, q₂, hne, huniv⟩ := Nat.card_eq_two_iff.mp hcard
    obtain ⟨Φ₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨Φ₂, rfl⟩ := Quotient.exists_rep q₂
    refine ⟨Φ₁, Φ₂, ?_, ?_⟩
    · intro hsame
      exact hne (Quotient.sound hsame)
    · intro Ψ
      have hmem : Quotient.mk (flagOrbitSetoid P) Ψ ∈ ({⟦Φ₁⟧, ⟦Φ₂⟧} : Set Q) := by
        rw [huniv]; exact Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl ((sameFlagOrbit_equivalence P).symm (Quotient.exact h1))
      · exact Or.inr ((sameFlagOrbit_equivalence P).symm (Quotient.exact h2))
  · rintro ⟨Φ₁, Φ₂, hne, hcov⟩
    let q₁ : Q := ⟦Φ₁⟧
    let q₂ : Q := ⟦Φ₂⟧
    have hqne : q₁ ≠ q₂ := fun h ↦ hne (Quotient.exact h)
    unfold IsTwoOrbit
    rw [Nat.card_eq_two_iff]
    refine ⟨q₁, q₂, hqne, Set.eq_univ_iff_forall.mpr fun q ↦ ?_⟩
    obtain ⟨Ψ, rfl⟩ := Quotient.exists_rep q
    rcases hcov Ψ with h1 | h2
    · left; exact Quotient.sound ((sameFlagOrbit_equivalence P).symm h1)
    · right; exact Quotient.sound ((sameFlagOrbit_equivalence P).symm h2)

section OrbitAndTransitivity

variable {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ} [IsAbstractPolytope P n]

/-! ### Subgroup Transitivity on Flags Fixing a Subchain -/

/-- Applying the reversed product of distinguished generators `ρ i` (where `Φ · (ρ i) = Φ^i`)
maps `Φ` to `Φ.adjWord w`. -/
theorem actFlag_prod_reverse (Φ : Flag P) (ρ : Fin n → Aut P) (w : List (Fin n))
    (hρ : ∀ i ∈ w, actFlag Φ (ρ i) = Φ.adj i) :
    actFlag Φ ((w.map ρ).reverse.prod) = Φ.adjWord w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    have hρw : ∀ j ∈ w, actFlag Φ (ρ j) = Φ.adj j :=
      fun j hj ↦ hρ j (List.mem_append_left [i] hj)
    have hρi : actFlag Φ (ρ i) = Φ.adj i :=
      hρ i (List.mem_append_right w (List.mem_singleton_self i))
    rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, actFlag_mul, hρi, actFlag_adj,
      ih hρw, Flag.adjWord_append, Flag.adjWord_singleton]

/-- Subgroup transitivity lemma: if for every `i ∉ K` there is an automorphism sending `Φ` to
`Φ.adj i`, then the subgroup generated by all such automorphisms acts transitively on the set of
flags containing `Φ.subchain K`. -/
theorem closure_rho_transitive_on_flags_containing_subchain (Φ : Flag P) (K : Set (Fin n))
    (hgen : ∀ i : Fin n, i ∉ K → ∃ g : Aut P, actFlag Φ g = Φ.adj i)
    {Ψ : Flag P} (hK : Φ.subchain K ⊆ Ψ.1) :
    ∃ g ∈ Subgroup.closure {h : Aut P | ∃ i : Fin n, i ∉ K ∧ actFlag Φ h = Φ.adj i},
      actFlag Φ g = Ψ := by
  classical
  obtain ⟨w, hw_eq, _, hw_mem⟩ := exists_adjWord_of_stronglyFlagConnected Φ Ψ
  let ρ : Fin n → Aut P := fun i ↦
    if h : i ∉ K then (hgen i h).choose else 1
  have hw_notK : ∀ i ∈ w, i ∉ K := by
    intro i hi hiK
    have hmemΨ : Φ.face i ∈ Ψ.1 := hK ⟨i, hiK, rfl⟩
    exact hw_mem i hi hmemΨ
  have hρ : ∀ i ∈ w, actFlag Φ (ρ i) = Φ.adj i := by
    intro i hi
    have hiK : i ∉ K := hw_notK i hi
    dsimp only [ρ]
    rw [dite_eq_left_of_eq_true (eq_true hiK)]
    exact (hgen i hiK).choose_spec
  refine ⟨(w.map ρ).reverse.prod, ?_, ?_⟩
  · have hmem_list : ∀ l : List (Aut P), (∀ g ∈ l, g ∈
        Subgroup.closure {h : Aut P | ∃ i : Fin n, i ∉ K ∧ actFlag Φ h = Φ.adj i}) →
        l.prod ∈ Subgroup.closure
          {h : Aut P | ∃ i : Fin n, i ∉ K ∧ actFlag Φ h = Φ.adj i} := by
      intro l hl
      induction l with
      | nil => exact Subgroup.one_mem _
      | cons a l ih =>
        rw [List.prod_cons]
        exact Subgroup.mul_mem _ (hl a (List.mem_cons_self))
          (ih fun g hg ↦ hl g (List.mem_cons_of_mem a hg))
    refine hmem_list _ fun g hg ↦ ?_
    rw [List.mem_reverse, List.mem_map] at hg
    rcases hg with ⟨i, hiw, rfl⟩
    apply Subgroup.subset_closure
    exact ⟨i, hw_notK i hiw, hρ i hiw⟩
  · rw [actFlag_prod_reverse Φ ρ w hρ, hw_eq]

/-- Regularity criterion: if every flag adjacent to a base flag `Φ` lies in the same `Aut P`-orbit
as `Φ`, then `P` is regular. -/
theorem isRegular_of_forall_adj_sameFlagOrbit (Φ : Flag P)
    (hadj : ∀ i : Fin n, SameFlagOrbit Φ (Φ.adj i)) :
    IsRegular P := by
  intro Ψ₁ Ψ₂
  have hΦ : ∀ Ψ : Flag P, SameFlagOrbit Φ Ψ := by
    intro Ψ
    obtain ⟨g, _, hg⟩ := closure_rho_transitive_on_flags_containing_subchain Φ ∅
      (fun i _ ↦ hadj i) (by simp)
    exact ⟨g, hg⟩
  exact (sameFlagOrbit_equivalence P).trans
    ((sameFlagOrbit_equivalence P).symm (hΦ Ψ₁)) (hΦ Ψ₂)

end OrbitAndTransitivity

end PaperLib.AbstractPolytope
