/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Quotients
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Order.Atoms

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-!
# Maltsev Varieties, Congruences, Rectangularity, and Subdirect Products

This module develops universal-algebraic congruences, quotient structures, operation identities
(idempotent, Maltsev, majority, semilattice, and Taylor operations), absorbing subuniverses, and
the structure theory of subdirect products in Maltsev varieties over Mathlib's
`FirstOrder.Language` carrier under standard Lean axioms.

## Main definitions

* `PaperLib.UniversalAlgebra.Congruence`: congruences of a first-order structure `M` over a
  language `L`, forming a complete lattice with quotient carrier `Congruence.Quotient` and
  canonical projection `Congruence.mkHom`.
* `PaperLib.UniversalAlgebra.IsSimpleAlgebra`: simple algebraic structures (`Nontrivial M` and
  every congruence is `⊥` or `⊤`).
* `PaperLib.UniversalAlgebra.SubdirectProduct`: binary subdirect products `C ≤_{sp} A × B` of two
  `L`-structures.
* `PaperLib.UniversalAlgebra.PiAlgebra`, `PaperLib.UniversalAlgebra.PiSubdirectProduct`: indexed
  Cartesian products of `L`-structures and subdirect products `B ≤_{sp} ∏ i, A i`.
* `PaperLib.UniversalAlgebra.IsIdempotentOp`, `PaperLib.UniversalAlgebra.IsMaltsevOp`,
  `PaperLib.UniversalAlgebra.IsMajorityOp`, `PaperLib.UniversalAlgebra.IsSemilatticeOp`,
  `PaperLib.UniversalAlgebra.IsTaylorOp`, `PaperLib.UniversalAlgebra.IsMaltsevTerm`: standard
  universal-algebraic operation and term identities.
* `PaperLib.UniversalAlgebra.Absorbs`, `PaperLib.UniversalAlgebra.IsProperAbsorbing`,
  `PaperLib.UniversalAlgebra.IsAbsorptionFree`: absorbing subuniverses witnessed by an `m`-ary
  term (`m ≥ 2`).

## Main results

* `PaperLib.UniversalAlgebra.Congruence.kerLiftEquiv`: First Isomorphism Theorem for surjective
  homomorphisms of algebraic `L`-structures.
* `PaperLib.UniversalAlgebra.Congruence.isCoatom_of_surjective_of_isSimpleAlgebra`: the kernel
  congruence of a surjective homomorphism onto a simple algebra is a maximal congruence (coatom).
* `PaperLib.UniversalAlgebra.SubdirectProduct.mem_of_maltsev_rect`: rectangularity of binary
  subdirect products in a Maltsev variety (`(a, b), (a, b'), (a', b') ∈ C → (a', b) ∈ C`).
* `PaperLib.UniversalAlgebra.SubdirectProduct.eq_univ_or_exists_isCoatom_equiv`: Goursat-Fleischer
  dichotomy for a Maltsev subdirect product `C ≤_{sp} A × B` with `B` simple: either
  `C = Set.univ` or `C` is the graph of an isomorphism `A / θ ≃[L] B` for the maximal fiber
  congruence `θ`.
* `PaperLib.UniversalAlgebra.SubdirectProduct.eq_univ_or_exists_equiv`: binary subdirect product of
  two simple algebras sharing a Maltsev term is either `Set.univ` or the graph of an isomorphism.
* `PaperLib.UniversalAlgebra.PiSubdirectProduct.exists_finset_nonempty_equiv`: Fleischer's theorem
  that any subdirect product of finitely many simple algebras sharing a Maltsev term is isomorphic
  to a direct product of a subset of the factors.
* `PaperLib.UniversalAlgebra.Congruence.classSubstructure`,
  `PaperLib.UniversalAlgebra.absorbs_singleton_of_majority`,
  `PaperLib.UniversalAlgebra.absorbs_singleton_of_semilattice`: congruence blocks of idempotent
  algebras are subuniverses, and majority / semilattice-absorbing elements yield absorbing
  subuniverses.

## References

* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, vol. 78, Springer-Verlag, New York, 1981, ISBN 978-0-387-90578-5.
* I. Fleischer, "A note on subdirect products", *Acta Mathematica Academiae Scientiarum Hungaricae*
  **6** (1955), 463-465.
* L. Barto and M. Kozik, "Constraint satisfaction problems solvable by local consistency methods",
  *Journal of the ACM* **61** (2014), no. 1, Art. 3, `doi:10.1145/2556646`.
-/

public section

namespace PaperLib

namespace UniversalAlgebra

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section Congruences

variable (L : Language) (M : Type*) [L.Structure M]

/-- A congruence on an `L`-structure `M` is an equivalence relation (`Setoid M`) preserved by the
interpretation of every function symbol of `L`. -/
@[ext]
structure Congruence extends Setoid M where
  /-- Every function symbol preserves the equivalence relation coordinatewise. -/
  fun_equiv' : ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → M},
    (∀ i, r (x i) (y i)) → r (funMap f x) (funMap f y)

variable {L M}

namespace Congruence

/-- Binary relation view `θ.Rel a b` of a congruence `θ`. -/
@[expose]
def Rel (θ : Congruence L M) (a b : M) : Prop :=
  θ.toSetoid.r a b

/-- Two congruences are equal when they relate the same pairs. -/
theorem ext_rel {θ ψ : Congruence L M} (h : ∀ a b, θ.Rel a b ↔ ψ.Rel a b) : θ = ψ := by
  ext a b
  exact h a b

/-- Reflexivity of a congruence relation. -/
theorem refl (θ : Congruence L M) (a : M) : θ.Rel a a :=
  θ.iseqv.refl a

/-- Symmetry of a congruence relation. -/
theorem symm {θ : Congruence L M} {a b : M} (h : θ.Rel a b) : θ.Rel b a :=
  θ.iseqv.symm h

/-- Transitivity of a congruence relation. -/
theorem trans {θ : Congruence L M} {a b c : M} (h₁ : θ.Rel a b) (h₂ : θ.Rel b c) :
    θ.Rel a c :=
  θ.iseqv.trans h₁ h₂

/-- Function symbols preserve a congruence coordinatewise. -/
theorem map_fun (θ : Congruence L M) {n : ℕ} (f : L.Functions n) {x y : Fin n → M}
    (h : ∀ i, θ.Rel (x i) (y i)) : θ.Rel (funMap f x) (funMap f y) :=
  θ.fun_equiv' f h

/-- Every first-order `L`-term preserves a congruence coordinatewise. -/
theorem realize_term (θ : Congruence L M) {α : Type*} (t : L.Term α) {x y : α → M}
    (h : ∀ a, θ.Rel (x a) (y a)) : θ.Rel (t.realize x) (t.realize y) := by
  induction t with
  | var a => exact h a
  | func f ts ih => exact θ.map_fun f ih

instance instLE : LE (Congruence L M) where
  le θ ψ := ∀ ⦃a b⦄, θ.Rel a b → ψ.Rel a b

instance instPartialOrder : PartialOrder (Congruence L M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext_rel fun a b ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Characterization of the congruence order by pairwise implication. -/
theorem le_iff {θ ψ : Congruence L M} : θ ≤ ψ ↔ ∀ a b, θ.Rel a b → ψ.Rel a b :=
  Iff.rfl

instance instBot : Bot (Congruence L M) where
  bot :=
    { r := Eq
      iseqv := eq_equivalence
      fun_equiv' := fun {_} f {_ _} h ↦ congrArg (funMap f) (funext h) }

instance instTop : Top (Congruence L M) where
  top :=
    { r := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun h ↦ h, fun h _ ↦ h⟩
      fun_equiv' := fun {_} _ {_ _} _ ↦ trivial }

instance instInhabited : Inhabited (Congruence L M) :=
  ⟨⊥⟩

@[simp]
theorem bot_rel (a b : M) : (⊥ : Congruence L M).Rel a b ↔ a = b :=
  Iff.rfl

@[simp]
theorem top_rel (a b : M) : (⊤ : Congruence L M).Rel a b ↔ True :=
  Iff.rfl

instance instInf : Min (Congruence L M) where
  min θ ψ :=
    { r := fun a b ↦ θ.Rel a b ∧ ψ.Rel a b
      iseqv :=
        ⟨fun a ↦ ⟨θ.refl a, ψ.refl a⟩,
         fun h ↦ ⟨θ.symm h.1, ψ.symm h.2⟩,
         fun h₁ h₂ ↦ ⟨θ.trans h₁.1 h₂.1, ψ.trans h₁.2 h₂.2⟩⟩
      fun_equiv' := fun {_} f {_ _} h ↦
        ⟨θ.map_fun f fun i ↦ (h i).1, ψ.map_fun f fun i ↦ (h i).2⟩ }

instance instInfSet : InfSet (Congruence L M) where
  sInf S :=
    { r := fun a b ↦ ∀ θ ∈ S, θ.Rel a b
      iseqv :=
        ⟨fun a θ _ ↦ θ.refl a,
         fun h θ hθ ↦ θ.symm (h θ hθ),
         fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)⟩
      fun_equiv' := fun {_} f {_ _} h θ hθ ↦ θ.map_fun f fun i ↦ h i θ hθ }

/-- Characterization of `sInf` relation membership as universal quantification over `S`. -/
theorem sInf_rel (S : Set (Congruence L M)) (a b : M) :
    (sInf S).Rel a b ↔ ∀ θ ∈ S, θ.Rel a b :=
  Iff.rfl

instance instCompleteLattice : CompleteLattice (Congruence L M) :=
  { completeLatticeOfInf (Congruence L M) fun _ ↦
      ⟨fun _ hθ _ _ h ↦ h _ hθ, fun _ hψ _ _ h _ hθ ↦ hψ hθ h⟩ with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun θ _ _ h ↦ h ▸ θ.refl _
    top := ⊤
    le_top := fun _ _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    le_inf := fun _ _ _ h₁ h₂ _ _ h ↦ ⟨h₁ h, h₂ h⟩
    inf_le_left := fun _ _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ _ h ↦ h.2 }

/-- The quotient carrier `M / θ` of a congruence `θ : Congruence L M`. -/
@[expose]
def Quotient (θ : Congruence L M) : Type _ :=
  _root_.Quotient θ.toSetoid

/-- Prestructure instance equipping `θ.toSetoid` with quotient structure operations on algebraic
languages. -/
instance instPrestructure [L.IsAlgebraic] (θ : Congruence L M) : L.Prestructure θ.toSetoid where
  toStructure := inferInstance
  fun_equiv _ _ h := θ.map_fun _ h
  rel_equiv {_} r := isEmptyElim r

/-- Algebraic `L`-structure on the quotient `θ.Quotient`. -/
instance instStructureQuotient [L.IsAlgebraic] (θ : Congruence L M) : L.Structure θ.Quotient :=
  inferInstanceAs (L.Structure (_root_.Quotient θ.toSetoid))

/-- Canonical quotient homomorphism `M →[L] θ.Quotient`. -/
def mkHom [L.IsAlgebraic] (θ : Congruence L M) : M →[L] θ.Quotient where
  toFun a := _root_.Quotient.mk θ.toSetoid a
  map_fun' f x := (funMap_quotient_mk' θ.toSetoid f x).symm
  map_rel' r := isEmptyElim r

/-- Surjectivity of the quotient homomorphism `θ.mkHom`. -/
theorem mkHom_surjective [L.IsAlgebraic] (θ : Congruence L M) : Function.Surjective θ.mkHom :=
  _root_.Quotient.mk_surjective

/-- Two elements have the same image under `θ.mkHom` if and only if they are `θ`-congruent. -/
theorem mkHom_eq_mkHom_iff [L.IsAlgebraic] (θ : Congruence L M) {a b : M} :
    θ.mkHom a = θ.mkHom b ↔ θ.Rel a b :=
  _root_.Quotient.eq (r := θ.toSetoid)

/-- Term realization commutes with the quotient homomorphism `θ.mkHom`. -/
theorem mkHom_realize_term [L.IsAlgebraic] (θ : Congruence L M) {α : Type*} (t : L.Term α)
    (x : α → M) : θ.mkHom (t.realize x) = t.realize (θ.mkHom ∘ x) :=
  (Term.realize_quotient_mk' θ.toSetoid t x).symm

/-- Kernel congruence of an `L`-homomorphism `φ : M →[L] N`. -/
def ker {N : Type*} [L.Structure N] (φ : M →[L] N) : Congruence L M where
  r a b := φ a = φ b
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  fun_equiv' {_} f {x y} h := by
    rw [φ.map_fun, φ.map_fun]
    exact congrArg (funMap f) (funext h)

@[simp]
theorem ker_rel {N : Type*} [L.Structure N] (φ : M →[L] N) (a b : M) :
    (ker φ).Rel a b ↔ φ a = φ b :=
  Iff.rfl

/-- Pullback of a congruence along an `L`-homomorphism `φ : M →[L] N`. -/
def comap {N : Type*} [L.Structure N] (φ : M →[L] N) (ψ : Congruence L N) : Congruence L M where
  r a b := ψ.Rel (φ a) (φ b)
  iseqv :=
    ⟨fun a ↦ ψ.refl (φ a),
     fun h ↦ ψ.symm h,
     fun h₁ h₂ ↦ ψ.trans h₁ h₂⟩
  fun_equiv' {_} f {x y} h := by
    rw [φ.map_fun, φ.map_fun]
    exact ψ.map_fun f h

@[simp]
theorem comap_rel {N : Type*} [L.Structure N] (φ : M →[L] N) (ψ : Congruence L N) (a b : M) :
    (comap φ ψ).Rel a b ↔ ψ.Rel (φ a) (φ b) :=
  Iff.rfl

/-- Pushforward of a congruence `η ≥ ker φ` along a surjective homomorphism `φ : M →[L] N`. -/
def mapOfSurjective {N : Type*} [L.Structure N] (φ : M →[L] N) (hφ : Function.Surjective φ)
    (η : Congruence L M) (hker : ker φ ≤ η) : Congruence L N where
  r u v := ∀ a b, φ a = u → φ b = v → η.Rel a b
  iseqv :=
    { refl := fun u a b ha hb ↦ hker (ha.trans hb.symm)
      symm := fun h a b ha hb ↦ η.symm (h b a hb ha)
      trans := fun {u v w} h₁ h₂ a c ha hc ↦ by
        obtain ⟨b, rfl⟩ := hφ v
        exact η.trans (h₁ a b ha rfl) (h₂ b c rfl hc) }
  fun_equiv' {n} f {u v} huv a b ha hb := by
    choose x hx using fun i ↦ hφ (u i)
    choose y hy using fun i ↦ hφ (v i)
    have hfx : φ (funMap f x) = funMap f u := by
      rw [φ.map_fun]
      exact congrArg (funMap f) (funext hx)
    have hfy : φ (funMap f y) = funMap f v := by
      rw [φ.map_fun]
      exact congrArg (funMap f) (funext hy)
    have hxy : η.Rel (funMap f x) (funMap f y) :=
      η.map_fun f fun i ↦ huv i (x i) (y i) (hx i) (hy i)
    exact η.trans (hker (ha.trans hfx.symm)) (η.trans hxy (hker (hfy.trans hb.symm)))

/-- **First Isomorphism Theorem** for algebraic `L`-structures: a surjective homomorphism
`φ : M →[L] N` whose kernel equals `θ` induces an isomorphism `θ.Quotient ≃[L] N`. -/
noncomputable def kerLiftEquiv [L.IsAlgebraic] {N : Type*} [L.Structure N] (θ : Congruence L M)
    (φ : M →[L] N) (hφ : Function.Surjective φ) (hker : ∀ a b, θ.Rel a b ↔ φ a = φ b) :
    θ.Quotient ≃[L] N where
  toFun := _root_.Quotient.lift φ fun _ _ h ↦ (hker _ _).mp h
  invFun y := θ.mkHom (hφ y).choose
  left_inv q := by
    induction q using _root_.Quotient.ind with
    | _ a =>
      change θ.mkHom (hφ (φ a)).choose = θ.mkHom a
      rw [mkHom_eq_mkHom_iff, hker]
      exact (hφ (φ a)).choose_spec
  right_inv y := (hφ y).choose_spec
  map_fun' {n} f x := by
    choose rep hrep using fun i ↦ θ.mkHom_surjective (x i)
    have hx : x = fun i ↦ θ.mkHom (rep i) := funext fun i ↦ (hrep i).symm
    subst hx
    change _root_.Quotient.lift φ _
      (funMap f fun i ↦ (⟦rep i⟧ : _root_.Quotient θ.toSetoid)) =
        funMap f fun i ↦ φ (rep i)
    rw [funMap_quotient_mk']
    exact φ.map_fun f rep
  map_rel' r := isEmptyElim r

@[simp]
theorem kerLiftEquiv_mkHom [L.IsAlgebraic] {N : Type*} [L.Structure N] (θ : Congruence L M)
    (φ : M →[L] N) (hφ : Function.Surjective φ) (hker : ∀ a b, θ.Rel a b ↔ φ a = φ b) (a : M) :
    θ.kerLiftEquiv φ hφ hker (θ.mkHom a) = φ a := by
  simp only [kerLiftEquiv, mkHom]
  rfl

end Congruence

variable (L M) in
/-- An `L`-structure `M` is a **simple algebra** when `M` has at least two elements and its only
congruences are `⊥` (equality) and `⊤` (the full relation). -/
@[expose]
def IsSimpleAlgebra : Prop :=
  Nontrivial M ∧ ∀ θ : Congruence L M, θ = ⊥ ∨ θ = ⊤

/-- Characterization of `IsSimpleAlgebra` by `Nontrivial` and the `⊥`/`⊤` congruence dichotomy. -/
theorem isSimpleAlgebra_iff :
    IsSimpleAlgebra L M ↔ Nontrivial M ∧ ∀ θ : Congruence L M, θ = ⊥ ∨ θ = ⊤ :=
  Iff.rfl

/-- Simple algebras are transferred across `L`-isomorphisms. -/
theorem IsSimpleAlgebra.of_equiv {N : Type*} [L.Structure N] (e : M ≃[L] N)
    (hN : IsSimpleAlgebra L N) : IsSimpleAlgebra L M := by
  have : Nontrivial N := hN.1
  refine ⟨e.toEquiv.nontrivial, fun θ ↦ ?_⟩
  let ψ : Congruence L N := θ.comap e.symm.toHom
  rcases hN.2 ψ with hbot | htop
  · left
    apply Congruence.ext_rel
    intro a b
    have hψ : ψ.Rel (e a) (e b) ↔ e a = e b := by
      rw [hbot, Congruence.bot_rel]
    simpa [ψ, Congruence.comap_rel, e.injective.eq_iff] using hψ
  · right
    apply Congruence.ext_rel
    intro a b
    have hψ : ψ.Rel (e a) (e b) := by
      rw [htop]
      trivial
    simpa [ψ, Congruence.comap_rel] using hψ

/-- Any two-element `L`-structure (for instance `Bool` or `ZMod 2`) is automatically simple: an
equivalence relation on a set of cardinality `2` is either equality or the full relation. -/
theorem isSimpleAlgebra_of_card_eq_two [Fintype M] (hcard : Fintype.card M = 2) :
    IsSimpleAlgebra L M := by
  have hnt : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨hnt, fun θ ↦ ?_⟩
  by_cases hne : ∃ a b : M, a ≠ b ∧ θ.Rel a b
  · right
    obtain ⟨a, b, hab, hθab⟩ := hne
    have huniv : ∀ x : M, x = a ∨ x = b := by
      classical
      have hpair : ({a, b} : Finset M).card = 2 := Finset.card_pair hab
      have heq : ({a, b} : Finset M) = Finset.univ :=
        Finset.eq_univ_of_card _ (hpair.trans hcard.symm)
      intro x
      have hx : x ∈ ({a, b} : Finset M) := heq.symm ▸ Finset.mem_univ x
      simpa using hx
    apply Congruence.ext_rel
    intro x y
    simp only [Congruence.top_rel, iff_true]
    rcases huniv x with hx | hx <;> rcases huniv y with hy | hy <;> rw [hx, hy]
    · exact θ.refl a
    · exact hθab
    · exact θ.symm hθab
    · exact θ.refl b
  · left
    push Not at hne
    apply Congruence.ext_rel
    intro x y
    simp only [Congruence.bot_rel]
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ θ.refl x⟩
    by_contra h
    exact hne x y h hxy

/-- The kernel congruence of a surjective homomorphism onto a simple algebra is maximal (a coatom
in `Congruence L M`). -/
theorem Congruence.isCoatom_of_surjective_of_isSimpleAlgebra {N : Type*} [L.Structure N]
    {θ : Congruence L M} (φ : M →[L] N) (hφ : Function.Surjective φ)
    (hker : ∀ a b, θ.Rel a b ↔ φ a = φ b) (hN : IsSimpleAlgebra L N) :
    IsCoatom θ := by
  have hle : Congruence.ker φ ≤ θ := fun a b h ↦ (hker a b).mpr h
  refine ⟨fun htop ↦ ?_, fun η hlt ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := hN.1
    obtain ⟨a, rfl⟩ := hφ u
    obtain ⟨b, rfl⟩ := hφ v
    have hrel : θ.Rel a b := by
      rw [htop]
      trivial
    exact huv ((hker a b).mp hrel)
  · have hkerη : Congruence.ker φ ≤ η := hle.trans hlt.le
    let ψ : Congruence L N := Congruence.mapOfSurjective φ hφ η hkerη
    rcases hN.2 ψ with hbot | htop
    · exfalso
      apply hlt.not_ge
      intro a b hab
      have hψ : ψ.Rel (φ a) (φ b) := fun a' b' ha' hb' ↦
        η.trans (hkerη ha') (η.trans hab (hkerη hb'.symm))
      rw [hbot, Congruence.bot_rel] at hψ
      exact (hker a b).mpr hψ
    · apply Congruence.ext_rel
      intro a b
      simp only [Congruence.top_rel, iff_true]
      have hψ : ψ.Rel (φ a) (φ b) := by
        rw [htop]
        trivial
      exact hψ a b rfl rfl

end Congruences

section OperationsAndAbsorption

/-- Term realization on a substructure `S : L.Substructure M` agrees with realization in the
ambient `L`-structure `M`. -/
theorem realize_term_substructure_coe {L : Language} {M : Type*} [L.Structure M]
    (S : L.Substructure M) {α : Type*} (t : L.Term α) (v : α → S) :
    (t.realize v : S).1 = t.realize (fun a ↦ (v a).1) := by
  induction t with
  | var _ => rfl
  | func f _ ih => exact congrArg (funMap f) (funext ih)

/-- An `n`-ary operation `f : (Fin n → A) → A` is **idempotent** when `f(a, …, a) = a` for all
`a : A`. -/
@[expose]
def IsIdempotentOp {A : Type*} {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  ∀ a : A, f (fun _ ↦ a) = a

/-- An `L`-structure `M` is an **idempotent algebra** when every basic operation of `L` is
idempotent on `M`. -/
@[expose]
def IsIdempotentAlgebra (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), IsIdempotentOp (funMap (M := M) f)

/-- Every term of an idempotent algebra is idempotent on constant valuations. -/
theorem IsIdempotentAlgebra.realize_const {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    (hM : IsIdempotentAlgebra L M) (t : L.Term α) (a : M) : t.realize (fun _ ↦ a) = a := by
  induction t with
  | var _ => rfl
  | func f _ ih =>
    simp only [Term.realize, ih]
    exact hM f a

/-- In an idempotent algebra, every congruence block `a / θ` forms a substructure (subuniverse). -/
def Congruence.classSubstructure {L : Language} {M : Type*} [L.Structure M]
    (hM : IsIdempotentAlgebra L M) (θ : Congruence L M) (a : M) : L.Substructure M where
  carrier := {x : M | θ.Rel x a}
  fun_mem {_} f x hx := by
    have h₁ : θ.Rel (funMap f x) (funMap f fun _ ↦ a) := θ.map_fun f hx
    rwa [hM f a] at h₁

@[simp]
theorem Congruence.mem_classSubstructure {L : Language} {M : Type*} [L.Structure M]
    {hM : IsIdempotentAlgebra L M} {θ : Congruence L M} {a x : M} :
    x ∈ θ.classSubstructure hM a ↔ θ.Rel x a :=
  Iff.rfl

/-- A ternary operation `m : A → A → A → A` is **Maltsev** when `m(x, x, y) = y` and
`m(y, x, x) = y` for all `x, y : A`. -/
@[expose]
def IsMaltsevOp {A : Type*} (m : A → A → A → A) : Prop :=
  ∀ x y : A, m x x y = y ∧ m y x x = y

/-- Every Maltsev operation is idempotent: `m(x, x, x) = x`. -/
theorem IsMaltsevOp.idempotent {A : Type*} {m : A → A → A → A} (hm : IsMaltsevOp m) (x : A) :
    m x x x = x :=
  (hm x x).1

/-- A ternary `L`-term `t : L.Term (Fin 3)` is a **Maltsev term** on `M` when its term operation
satisfies the Maltsev identities `t(x, x, y) = y` and `t(y, x, x) = y` on `M`. -/
@[expose]
def IsMaltsevTerm {L : Language} (t : L.Term (Fin 3)) (M : Type*) [L.Structure M] : Prop :=
  IsMaltsevOp (fun x y z : M ↦ t.realize ![x, y, z])

section WithStructure

variable {L : Language} {M : Type*} [L.Structure M]

/-- Left Maltsev cancellation `t(x, x, y) = y` for a Maltsev term `t`. -/
theorem IsMaltsevTerm.realize_left {t : L.Term (Fin 3)} (ht : IsMaltsevTerm t M) (x y : M) :
    t.realize ![x, x, y] = y :=
  (ht x y).1

/-- Right Maltsev cancellation `t(y, x, x) = y` for a Maltsev term `t`. -/
theorem IsMaltsevTerm.realize_right {t : L.Term (Fin 3)} (ht : IsMaltsevTerm t M) (x y : M) :
    t.realize ![y, x, x] = y :=
  (ht x y).2

/-- A Maltsev term passes to every substructure `S : L.Substructure M`. -/
theorem IsMaltsevTerm.substructure {t : L.Term (Fin 3)} (ht : IsMaltsevTerm t M)
    (S : L.Substructure M) : IsMaltsevTerm t S := by
  intro x y
  constructor <;> apply Subtype.ext
  · rw [realize_term_substructure_coe]
    have heq : (fun i : Fin 3 ↦ (![x, x, y] i).1) = ![x.1, x.1, y.1] := by
      ext i; fin_cases i <;> rfl
    rw [heq, ht.realize_left]
  · rw [realize_term_substructure_coe]
    have heq : (fun i : Fin 3 ↦ (![y, x, x] i).1) = ![y.1, x.1, x.1] := by
      ext i; fin_cases i <;> rfl
    rw [heq, ht.realize_right]

/-- A Maltsev term passes to every congruence quotient `θ.Quotient`. -/
theorem IsMaltsevTerm.quotient [L.IsAlgebraic] {t : L.Term (Fin 3)} (ht : IsMaltsevTerm t M)
    (θ : Congruence L M) : IsMaltsevTerm t θ.Quotient := by
  intro x y
  obtain ⟨a, rfl⟩ := θ.mkHom_surjective x
  obtain ⟨b, rfl⟩ := θ.mkHom_surjective y
  have heq₁ : (![θ.mkHom a, θ.mkHom a, θ.mkHom b] : Fin 3 → θ.Quotient) =
      θ.mkHom ∘ ![a, a, b] := by
    ext i
    fin_cases i <;> rfl
  have heq₂ : (![θ.mkHom b, θ.mkHom a, θ.mkHom a] : Fin 3 → θ.Quotient) =
      θ.mkHom ∘ ![b, a, a] := by
    ext i
    fin_cases i <;> rfl
  constructor
  · dsimp only
    rw [heq₁, ← θ.mkHom_realize_term, ht.realize_left]
  · dsimp only
    rw [heq₂, ← θ.mkHom_realize_term, ht.realize_right]

/-- A ternary operation `g : A → A → A → A` is a **majority operation** when
`g(x, x, y) = g(x, y, x) = g(y, x, x) = x` for all `x, y : A`. -/
@[expose]
def IsMajorityOp {A : Type*} (g : A → A → A → A) : Prop :=
  ∀ x y : A, g x x y = x ∧ g x y x = x ∧ g y x x = x

/-- A binary operation `f : A → A → A` is a **semilattice operation** when it is idempotent,
commutative, and associative. -/
@[expose]
def IsSemilatticeOp {A : Type*} (f : A → A → A) : Prop :=
  (∀ x : A, f x x = x) ∧ (∀ x y : A, f x y = f y x) ∧ (∀ x y z : A, f x (f y z) = f (f x y) z)

/-- An `n`-ary operation `t : (Fin n → A) → A` (`n ≥ 2`) is a **Taylor operation** when it is
idempotent and satisfies at every coordinate `i : Fin n` a two-variable identity of the form
`t(u) = t(v)` with `u i = x` and `v i = y` for all `x, y : A`. -/
@[expose]
def IsTaylorOp {A : Type*} {n : ℕ} (t : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ IsIdempotentOp t ∧
    ∀ i : Fin n, ∃ u v : Fin n → Bool, u i = false ∧ v i = true ∧
      ∀ x y : A, t (fun j ↦ if u j then y else x) = t (fun j ↦ if v j then y else x)

/-- Every Maltsev operation yields a ternary Taylor operation. -/
theorem IsMaltsevOp.isTaylorOp {A : Type*} {m : A → A → A → A} (hm : IsMaltsevOp m) :
    IsTaylorOp (fun v : Fin 3 → A ↦ m (v 0) (v 1) (v 2)) := by
  refine ⟨by decide, fun a ↦ hm.idempotent a, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨![false, false, true], ![true, false, false], rfl, rfl, fun x y ↦ ?_⟩
    exact (hm x y).1.trans (hm x y).2.symm
  · refine ⟨![false, false, false], ![true, true, false], rfl, rfl, fun x y ↦ ?_⟩
    exact (hm.idempotent x).trans (hm y x).1.symm
  · refine ⟨![true, false, false], ![false, false, true], rfl, rfl, fun x y ↦ ?_⟩
    exact (hm x y).2.trans (hm x y).1.symm

/-- Substructure `C` **absorbs** substructure `B` via the `m`-ary term `t` (`m ≥ 2`) when
`2 ≤ m`, `C ≤ B`, `t` is idempotent on `B` (`∀ x ∈ B, t.realize (fun _ ↦ x) = x`), and
evaluating `t` on any `m`-tuple with at most one coordinate in `B` and all remaining coordinates
in `C` always lands in `C`. -/
@[expose]
def AbsorbsWith {m : ℕ} (t : L.Term (Fin m)) (C B : L.Substructure M) : Prop :=
  2 ≤ m ∧ C ≤ B ∧ (∀ x ∈ B, t.realize (fun _ ↦ x) = x) ∧
    ∀ i : Fin m, ∀ v : Fin m → M, (∀ j, j ≠ i → v j ∈ C) → v i ∈ B → t.realize v ∈ C

/-- Substructure `C` is an **absorbing subuniverse** of `B` (`C ◁ B`) when `C` absorbs `B` via
some `m`-ary `L`-term with `m ≥ 2`. -/
@[expose]
def Absorbs (C B : L.Substructure M) : Prop :=
  ∃ (m : ℕ) (t : L.Term (Fin m)), AbsorbsWith t C B

/-- Substructure `C` is a **proper absorbing subuniverse** of `B` when `C < B` and `C` absorbs
`B`. -/
@[expose]
def IsProperAbsorbing (C B : L.Substructure M) : Prop :=
  C < B ∧ Absorbs C B

/-- A substructure `B` is **absorption-free** when it has no nonempty proper absorbing
subuniverses. -/
@[expose]
def IsAbsorptionFree (B : L.Substructure M) : Prop :=
  ∀ C : L.Substructure M, (C : Set M).Nonempty → ¬ IsProperAbsorbing C B

/-- If `M` is idempotent and `t : L.Term (Fin 3)` induces a majority operation on `B / θ` for a
congruence `θ` on `B`, then every congruence block `{x ∈ B | θ.Rel x c}` absorbs `B` via `t`. -/
theorem absorbsWith_of_majority_quotient (hM : IsIdempotentAlgebra L M) (B : L.Substructure M)
    (θ : Congruence L B) (t : L.Term (Fin 3))
    (hmaj : ∀ x y : B,
      θ.Rel ⟨t.realize ![x.1, x.1, y.1],
        Term.realize_mem t _ fun | ⟨0, _⟩ => x.2 | ⟨1, _⟩ => x.2 | ⟨2, _⟩ => y.2⟩ x ∧
      θ.Rel ⟨t.realize ![x.1, y.1, x.1],
        Term.realize_mem t _ fun | ⟨0, _⟩ => x.2 | ⟨1, _⟩ => y.2 | ⟨2, _⟩ => x.2⟩ x ∧
      θ.Rel ⟨t.realize ![y.1, x.1, x.1],
        Term.realize_mem t _ fun | ⟨0, _⟩ => y.2 | ⟨1, _⟩ => x.2 | ⟨2, _⟩ => x.2⟩ x)
    (c : B) :
    ∃ C : L.Substructure M, c.1 ∈ C ∧ (∀ x : B, x.1 ∈ C ↔ θ.Rel x c) ∧
      AbsorbsWith t C B := by
  let C : L.Substructure M :=
    { carrier := {z : M | ∃ hz : z ∈ B, θ.Rel ⟨z, hz⟩ c}
      fun_mem := fun {n} f x hx ↦ by
        have hxB : ∀ i, x i ∈ B := fun i ↦ (hx i).1
        refine ⟨B.fun_mem f x hxB, ?_⟩
        have hcong : θ.Rel (funMap f fun i ↦ (⟨x i, hxB i⟩ : B))
            (funMap f fun _ : Fin n ↦ c) := θ.map_fun f fun i ↦ (hx i).2
        have hc : (funMap f fun _ : Fin n ↦ c) = c := by
          apply Subtype.ext
          exact hM f c.1
        rwa [hc] at hcong }
  refine ⟨C, ⟨c.2, θ.refl c⟩, fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩,
    by decide, fun z hz ↦ hz.1, fun x _ ↦ hM.realize_const t x, fun i v hv hvi ↦ ?_⟩
  have hvB : ∀ j : Fin 3, v j ∈ B := fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact hvi
    · exact (hv j hji).1
  let v' : Fin 3 → B := fun j ↦ ⟨v j, hvB j⟩
  have hmem : t.realize v ∈ B := Term.realize_mem t v hvB
  have hreal : (⟨t.realize v, hmem⟩ : B) = t.realize v' := by
    apply Subtype.ext
    exact (realize_term_substructure_coe B t v').symm
  refine ⟨hmem, ?_⟩
  rw [hreal]
  have hvc : ∀ j : Fin 3, j ≠ i → θ.Rel (v' j) c := fun j hj ↦ (hv j hj).2
  fin_cases i
  · let b' : B := v' 0
    have h1 : θ.Rel (t.realize v') (t.realize ![b', c, c]) :=
      θ.realize_term t fun j ↦ by
        fin_cases j
        · exact θ.refl b'
        · exact hvc 1 (by decide)
        · exact hvc 2 (by decide)
    have hr : t.realize ![b', c, c] =
        ⟨t.realize ![b'.1, c.1, c.1],
          Term.realize_mem t _ fun | ⟨0, _⟩ => b'.2 | ⟨1, _⟩ => c.2 | ⟨2, _⟩ => c.2⟩ := by
      apply Subtype.ext
      rw [realize_term_substructure_coe]
      exact congrArg (fun w : Fin 3 → M ↦ t.realize w) (by ext j; fin_cases j <;> rfl)
    rw [hr] at h1
    exact θ.trans h1 (hmaj c b').2.2
  · let b' : B := v' 1
    have h1 : θ.Rel (t.realize v') (t.realize ![c, b', c]) :=
      θ.realize_term t fun j ↦ by
        fin_cases j
        · exact hvc 0 (by decide)
        · exact θ.refl b'
        · exact hvc 2 (by decide)
    have hr : t.realize ![c, b', c] =
        ⟨t.realize ![c.1, b'.1, c.1],
          Term.realize_mem t _ fun | ⟨0, _⟩ => c.2 | ⟨1, _⟩ => b'.2 | ⟨2, _⟩ => c.2⟩ := by
      apply Subtype.ext
      rw [realize_term_substructure_coe]
      exact congrArg (fun w : Fin 3 → M ↦ t.realize w) (by ext j; fin_cases j <;> rfl)
    rw [hr] at h1
    exact θ.trans h1 (hmaj c b').2.1
  · let b' : B := v' 2
    have h1 : θ.Rel (t.realize v') (t.realize ![c, c, b']) :=
      θ.realize_term t fun j ↦ by
        fin_cases j
        · exact hvc 0 (by decide)
        · exact hvc 1 (by decide)
        · exact θ.refl b'
    have hr : t.realize ![c, c, b'] =
        ⟨t.realize ![c.1, c.1, b'.1],
          Term.realize_mem t _ fun | ⟨0, _⟩ => c.2 | ⟨1, _⟩ => c.2 | ⟨2, _⟩ => b'.2⟩ := by
      apply Subtype.ext
      rw [realize_term_substructure_coe]
      exact congrArg (fun w : Fin 3 → M ↦ t.realize w) (by ext j; fin_cases j <;> rfl)
    rw [hr] at h1
    exact θ.trans h1 (hmaj c b').1

/-- In particular, if `t : L.Term (Fin 3)` is a majority operation on an idempotent algebra `M`,
every singleton `{c}` absorbs `⊤` via `t`. -/
theorem absorbs_singleton_of_majority (hM : IsIdempotentAlgebra L M) (t : L.Term (Fin 3))
    (hmaj : IsMajorityOp (fun x y z : M ↦ t.realize ![x, y, z])) (c : M) :
    ∃ C : L.Substructure M, (C : Set M) = {c} ∧ AbsorbsWith t C ⊤ := by
  let C : L.Substructure M :=
    { carrier := {c}
      fun_mem := fun {_} f x hx ↦ by
        have hxc : x = fun _ ↦ c := funext fun i ↦ hx i
        rw [hxc]
        exact hM f c }
  refine ⟨C, rfl, by decide, le_top, fun x _ ↦ hM.realize_const t x, fun i v hv _ ↦ ?_⟩
  fin_cases i
  · have heq : v = ![v 0, c, c] := by
      ext j; fin_cases j
      · rfl
      · exact hv 1 (by decide)
      · exact hv 2 (by decide)
    rw [heq]
    exact (hmaj c (v 0)).2.2
  · have heq : v = ![c, v 1, c] := by
      ext j; fin_cases j
      · exact hv 0 (by decide)
      · rfl
      · exact hv 2 (by decide)
    rw [heq]
    exact (hmaj c (v 1)).2.1
  · have heq : v = ![c, c, v 2] := by
      ext j; fin_cases j
      · exact hv 0 (by decide)
      · exact hv 1 (by decide)
      · rfl
    rw [heq]
    exact (hmaj c (v 2)).1

/-- If `M` is idempotent and a binary term `f : L.Term (Fin 2)` has `c ∈ B` as an absorbing
(minimum) element modulo a congruence `θ` on `B` (`f(c, b) ≡ f(b, c) ≡ c mod θ` for all `b ∈ B`),
then the congruence block of `c` in `B` absorbs `B` via `f`. -/
theorem absorbsWith_of_semilattice_min_quotient (hM : IsIdempotentAlgebra L M)
    (B : L.Substructure M) (θ : Congruence L B) (f : L.Term (Fin 2)) (c : B)
    (hmin : ∀ b : B,
      θ.Rel ⟨f.realize ![c.1, b.1],
        Term.realize_mem f _ fun | ⟨0, _⟩ => c.2 | ⟨1, _⟩ => b.2⟩ c ∧
      θ.Rel ⟨f.realize ![b.1, c.1],
        Term.realize_mem f _ fun | ⟨0, _⟩ => b.2 | ⟨1, _⟩ => c.2⟩ c) :
    ∃ C : L.Substructure M, c.1 ∈ C ∧ (∀ x : B, x.1 ∈ C ↔ θ.Rel x c) ∧
      AbsorbsWith f C B := by
  let C : L.Substructure M :=
    { carrier := {z : M | ∃ hz : z ∈ B, θ.Rel ⟨z, hz⟩ c}
      fun_mem := fun {n} g x hx ↦ by
        have hxB : ∀ i, x i ∈ B := fun i ↦ (hx i).1
        refine ⟨B.fun_mem g x hxB, ?_⟩
        have hcong : θ.Rel (funMap g fun i ↦ (⟨x i, hxB i⟩ : B))
            (funMap g fun _ : Fin n ↦ c) := θ.map_fun g fun i ↦ (hx i).2
        have hc : (funMap g fun _ : Fin n ↦ c) = c := by
          apply Subtype.ext
          exact hM g c.1
        rwa [hc] at hcong }
  refine ⟨C, ⟨c.2, θ.refl c⟩, fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩,
    by decide, fun z hz ↦ hz.1, fun x _ ↦ hM.realize_const f x, fun i v hv hvi ↦ ?_⟩
  have hvB : ∀ j : Fin 2, v j ∈ B := fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact hvi
    · exact (hv j hji).1
  let v' : Fin 2 → B := fun j ↦ ⟨v j, hvB j⟩
  have hmem : f.realize v ∈ B := Term.realize_mem f v hvB
  have hreal : (⟨f.realize v, hmem⟩ : B) = f.realize v' := by
    apply Subtype.ext
    exact (realize_term_substructure_coe B f v').symm
  refine ⟨hmem, ?_⟩
  rw [hreal]
  have hvc : ∀ j : Fin 2, j ≠ i → θ.Rel (v' j) c := fun j hj ↦ (hv j hj).2
  fin_cases i
  · let b' : B := v' 0
    have h1 : θ.Rel (f.realize v') (f.realize ![b', c]) :=
      θ.realize_term f fun j ↦ by
        fin_cases j
        · exact θ.refl b'
        · exact hvc 1 (by decide)
    have hr : f.realize ![b', c] =
        ⟨f.realize ![b'.1, c.1],
          Term.realize_mem f _ fun | ⟨0, _⟩ => b'.2 | ⟨1, _⟩ => c.2⟩ := by
      apply Subtype.ext
      rw [realize_term_substructure_coe]
      exact congrArg (fun w : Fin 2 → M ↦ f.realize w) (by ext j; fin_cases j <;> rfl)
    rw [hr] at h1
    exact θ.trans h1 (hmin b').2
  · let b' : B := v' 1
    have h1 : θ.Rel (f.realize v') (f.realize ![c, b']) :=
      θ.realize_term f fun j ↦ by
        fin_cases j
        · exact hvc 0 (by decide)
        · exact θ.refl b'
    have hr : f.realize ![c, b'] =
        ⟨f.realize ![c.1, b'.1],
          Term.realize_mem f _ fun | ⟨0, _⟩ => c.2 | ⟨1, _⟩ => b'.2⟩ := by
      apply Subtype.ext
      rw [realize_term_substructure_coe]
      exact congrArg (fun w : Fin 2 → M ↦ f.realize w) (by ext j; fin_cases j <;> rfl)
    rw [hr] at h1
    exact θ.trans h1 (hmin b').1

/-- Simpler specialization: if `f : L.Term (Fin 2)` has `c : M` as an absorbing element on an
idempotent algebra `M`, then `{c}` absorbs `⊤` via `f`. -/
theorem absorbs_singleton_of_semilattice (hM : IsIdempotentAlgebra L M) (f : L.Term (Fin 2))
    (c : M) (hmin : ∀ b : M, f.realize ![c, b] = c ∧ f.realize ![b, c] = c) :
    ∃ C : L.Substructure M, (C : Set M) = {c} ∧ AbsorbsWith f C ⊤ := by
  let C : L.Substructure M :=
    { carrier := {c}
      fun_mem := fun {_} g x hx ↦ by
        have hxc : x = fun _ ↦ c := funext fun i ↦ hx i
        rw [hxc]
        exact hM g c }
  refine ⟨C, rfl, by decide, le_top, fun x _ ↦ hM.realize_const f x, fun i v hv _ ↦ ?_⟩
  fin_cases i
  · have heq : v = ![v 0, c] := by
      ext j; fin_cases j
      · rfl
      · exact hv 1 (by decide)
    rw [heq]
    exact (hmin (v 0)).2
  · have heq : v = ![c, v 1] := by
      ext j; fin_cases j
      · exact hv 0 (by decide)
      · rfl
    rw [heq]
    exact (hmin (v 1)).1

end WithStructure

end OperationsAndAbsorption

section BinarySubdirect

variable (L : Language) (A B : Type*) [L.Structure A] [L.Structure B]

/-- A binary **subdirect product** `C ≤_{sp} A × B` of two `L`-structures `A` and `B` is a subset
of `A × B` closed under coordinatewise basic operations whose projections onto `A` and `B` are both
surjective. -/
@[ext]
structure SubdirectProduct where
  /-- The underlying carrier `C ⊆ A × B`. -/
  carrier : Set (A × B)
  /-- Closure under every function symbol of `L` applied coordinatewise. -/
  fun_mem' : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → A × B),
    (∀ i, x i ∈ carrier) → (funMap f (Prod.fst ∘ x), funMap f (Prod.snd ∘ x)) ∈ carrier
  /-- Surjectivity of the first projection `C → A`. -/
  fst_surj' : ∀ a : A, ∃ b : B, (a, b) ∈ carrier
  /-- Surjectivity of the second projection `C → B`. -/
  snd_surj' : ∀ b : B, ∃ a : A, (a, b) ∈ carrier

variable {L A B}

namespace SubdirectProduct

instance instSetLike : SetLike (SubdirectProduct L A B) (A × B) where
  coe := SubdirectProduct.carrier
  coe_injective C D h := by cases C; cases D; congr

@[simp]
theorem mem_carrier {C : SubdirectProduct L A B} {p : A × B} : p ∈ C.carrier ↔ p ∈ C :=
  Iff.rfl

/-- The full direct product `A × B` as a subdirect product `⊤` (when `A` and `B` are nonempty). -/
def full [Nonempty A] [Nonempty B] : SubdirectProduct L A B where
  carrier := Set.univ
  fun_mem' _ _ _ := Set.mem_univ _
  fst_surj' _ := ⟨Classical.arbitrary B, Set.mem_univ _⟩
  snd_surj' _ := ⟨Classical.arbitrary A, Set.mem_univ _⟩

@[simp]
theorem mem_full [Nonempty A] [Nonempty B] (p : A × B) : p ∈ (full : SubdirectProduct L A B) :=
  Set.mem_univ p

/-- Every `L`-term preserves membership in a binary subdirect product coordinatewise. -/
theorem realize_term_mem (C : SubdirectProduct L A B) {α : Type*} (t : L.Term α)
    (x : α → A × B) (hx : ∀ i, x i ∈ C) :
    (t.realize (Prod.fst ∘ x), t.realize (Prod.snd ∘ x)) ∈ C := by
  induction t with
  | var i => exact hx i
  | func f ts ih => exact C.fun_mem' f _ ih

/-- Algebraic `L`-structure on the subtype `↥C` of a binary subdirect product `C`. -/
instance instStructure [L.IsAlgebraic] (C : SubdirectProduct L A B) : L.Structure C where
  funMap f x := ⟨(funMap f (fun i ↦ (x i).1.1), funMap f (fun i ↦ (x i).1.2)),
    C.fun_mem' f (fun i ↦ (x i).1) (fun i ↦ (x i).2)⟩
  RelMap r := isEmptyElim r

private theorem fst_funMap [L.IsAlgebraic] (C : SubdirectProduct L A B) {n : ℕ}
    (f : L.Functions n) (x : Fin n → C) :
    (funMap f x : C).1.1 = funMap f (fun i ↦ (x i).1.1) := by
  unfold instStructure
  rfl

/-- First coordinate projection homomorphism `C →[L] A`. -/
def fstHom [L.IsAlgebraic] (C : SubdirectProduct L A B) : C →[L] A where
  toFun x := x.1.1
  map_fun' _ _ := rfl
  map_rel' r := isEmptyElim r

/-- Second coordinate projection homomorphism `C →[L] B`. -/
def sndHom [L.IsAlgebraic] (C : SubdirectProduct L A B) : C →[L] B where
  toFun x := x.1.2
  map_fun' _ _ := rfl
  map_rel' r := isEmptyElim r

/-- **Rectangularity of Maltsev Subdirect Products**: if `A` and `B` share a Maltsev term `t` and
`C ≤_{sp} A × B`, then `(a, b) ∈ C`, `(a, b') ∈ C`, and `(a', b') ∈ C` imply `(a', b) ∈ C`. -/
theorem mem_of_maltsev_rect (C : SubdirectProduct L A B) (t : L.Term (Fin 3))
    (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B) {a a' : A} {b b' : B}
    (h₁ : (a, b) ∈ C) (h₂ : (a, b') ∈ C) (h₃ : (a', b') ∈ C) :
    (a', b) ∈ C := by
  let x : Fin 3 → A × B := ![(a, b), (a, b'), (a', b')]
  have hx : ∀ i, x i ∈ C := fun | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂ | ⟨2, _⟩ => h₃
  have hmem := C.realize_term_mem t x hx
  have hfst : (Prod.fst ∘ x) = ![a, a, a'] := by ext i; fin_cases i <;> rfl
  have hsnd : (Prod.snd ∘ x) = ![b, b', b'] := by ext i; fin_cases i <;> rfl
  rw [hfst, hsnd, htA.realize_left, htB.realize_right] at hmem
  exact hmem

/-- Left fiber congruence on `A` induced by a Maltsev subdirect product `C ≤_{sp} A × B`:
`(a, a') ∈ leftCongruence` iff there exists `b ∈ B` with `(a, b) ∈ C` and `(a', b) ∈ C`. -/
def leftCongruence (C : SubdirectProduct L A B) (t : L.Term (Fin 3))
    (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B) : Congruence L A where
  r a a' := ∃ b : B, (a, b) ∈ C ∧ (a', b) ∈ C
  iseqv :=
    { refl := fun a ↦
        let ⟨b, hb⟩ := C.fst_surj' a
        ⟨b, hb, hb⟩
      symm := fun ⟨b, h₁, h₂⟩ ↦ ⟨b, h₂, h₁⟩
      trans := fun {_ _ _} ⟨b, h₁, h₂⟩ ⟨_, h₃, h₄⟩ ↦
        ⟨b, h₁, C.mem_of_maltsev_rect t htA htB h₂ h₃ h₄⟩ }
  fun_equiv' {_} f {x y} h := by
    choose b hb₁ hb₂ using h
    exact ⟨funMap f b, C.fun_mem' f (fun i ↦ (x i, b i)) hb₁,
      C.fun_mem' f (fun i ↦ (y i, b i)) hb₂⟩

/-- Characterization of relation membership in `C.leftCongruence`. -/
theorem leftCongruence_rel (C : SubdirectProduct L A B) (t : L.Term (Fin 3))
    (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B) (a a' : A) :
    (C.leftCongruence t htA htB).Rel a a' ↔ ∃ b : B, (a, b) ∈ C ∧ (a', b) ∈ C :=
  Iff.rfl

/-- Right fiber congruence on `B` induced by a Maltsev subdirect product `C ≤_{sp} A × B`:
`(b, b') ∈ rightCongruence` iff there exists `a ∈ A` with `(a, b) ∈ C` and `(a, b') ∈ C`. -/
def rightCongruence (C : SubdirectProduct L A B) (t : L.Term (Fin 3))
    (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B) : Congruence L B where
  r b b' := ∃ a : A, (a, b) ∈ C ∧ (a, b') ∈ C
  iseqv :=
    { refl := fun b ↦
        let ⟨a, ha⟩ := C.snd_surj' b
        ⟨a, ha, ha⟩
      symm := fun ⟨a, h₁, h₂⟩ ↦ ⟨a, h₂, h₁⟩
      trans := fun {_ _ _} ⟨_, h₁, h₂⟩ ⟨a', h₃, h₄⟩ ↦
        ⟨a', C.mem_of_maltsev_rect t htA htB h₁ h₂ h₃, h₄⟩ }
  fun_equiv' {_} f {x y} h := by
    choose a ha₁ ha₂ using h
    exact ⟨funMap f a, C.fun_mem' f (fun i ↦ (a i, x i)) ha₁,
      C.fun_mem' f (fun i ↦ (a i, y i)) ha₂⟩

/-- Characterization of relation membership in `C.rightCongruence`. -/
theorem rightCongruence_rel (C : SubdirectProduct L A B) (t : L.Term (Fin 3))
    (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B) (b b' : B) :
    (C.rightCongruence t htA htB).Rel b b' ↔ ∃ a : A, (a, b) ∈ C ∧ (a, b') ∈ C :=
  Iff.rfl

/-- **Goursat-Fleischer Linked/Unlinked Dichotomy**: if `A` and `B` are algebraic `L`-structures
sharing a Maltsev term `t`, `B` is simple, and `C ≤_{sp} A × B` is a subdirect product, then either
`C` is the full direct product `(C : Set (A × B)) = Set.univ`, or the fiber congruence
`θ = C.leftCongruence t htA htB` is maximal (`IsCoatom θ`) and `C` is the graph of an isomorphism
`f : θ.Quotient ≃[L] B`. -/
theorem eq_univ_or_exists_isCoatom_equiv [L.IsAlgebraic] (C : SubdirectProduct L A B)
    (t : L.Term (Fin 3)) (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B)
    (hB : IsSimpleAlgebra L B) :
    (C : Set (A × B)) = Set.univ ∨
      ∃ θ : Congruence L A, IsCoatom θ ∧
        (∀ a a' : A, θ.Rel a a' ↔ ∃ b : B, (a, b) ∈ C ∧ (a', b) ∈ C) ∧
        ∃ f : θ.Quotient ≃[L] B, ∀ a : A, ∀ b : B, (a, b) ∈ C ↔ f (θ.mkHom a) = b := by
  let ψ := C.rightCongruence t htA htB
  rcases hB.2 ψ with hbot | htop
  · right
    have huniq : ∀ a : A, ∀ b b' : B, (a, b) ∈ C → (a, b') ∈ C → b = b' := by
      intro a b b' hb hb'
      have hψ : ψ.Rel b b' := (C.rightCongruence_rel t htA htB b b').mpr ⟨a, hb, hb'⟩
      rwa [hbot, Congruence.bot_rel] at hψ
    let φFun : A → B := fun a ↦ (C.fst_surj' a).choose
    have hφ_mem : ∀ a : A, (a, φFun a) ∈ C := fun a ↦ (C.fst_surj' a).choose_spec
    have hmem_iff : ∀ a : A, ∀ b : B, (a, b) ∈ C ↔ φFun a = b := fun a b ↦
      ⟨fun h ↦ huniq a _ _ (hφ_mem a) h, fun h ↦ h ▸ hφ_mem a⟩
    let φ : A →[L] B :=
      { toFun := φFun
        map_fun' := fun {_} f x ↦
          (hmem_iff (funMap f x) (funMap f (φFun ∘ x))).mp
            (C.fun_mem' f (fun i ↦ (x i, φFun (x i))) fun i ↦ hφ_mem (x i))
        map_rel' := fun r ↦ isEmptyElim r }
    have hφ_surj : Function.Surjective φ := fun b ↦
      let ⟨a, ha⟩ := C.snd_surj' b
      ⟨a, (hmem_iff a b).mp ha⟩
    let θ := C.leftCongruence t htA htB
    have hker : ∀ a a' : A, θ.Rel a a' ↔ φ a = φ a' := fun a a' ↦ by
      simp only [θ, leftCongruence_rel]
      exact ⟨fun ⟨b, h₁, h₂⟩ ↦ ((hmem_iff a b).mp h₁).trans ((hmem_iff a' b).mp h₂).symm,
        fun h ↦ ⟨φ a, hφ_mem a, h ▸ hφ_mem a'⟩⟩
    have hcoatom : IsCoatom θ :=
      Congruence.isCoatom_of_surjective_of_isSimpleAlgebra φ hφ_surj hker hB
    refine ⟨θ, hcoatom, fun a a' ↦ Iff.rfl, θ.kerLiftEquiv φ hφ_surj hker, fun a b ↦ ?_⟩
    rw [Congruence.kerLiftEquiv_mkHom]
    exact hmem_iff a b
  · left
    ext ⟨a, b⟩
    simp only [Set.mem_univ, iff_true]
    obtain ⟨b₀, hb₀⟩ := C.fst_surj' a
    have hψ : ψ.Rel b₀ b := by
      rw [htop]
      trivial
    obtain ⟨a₀, ha₀b₀, ha₀b⟩ := (C.rightCongruence_rel t htA htB b₀ b).mp hψ
    exact C.mem_of_maltsev_rect t htA htB ha₀b ha₀b₀ hb₀

/-- If `C ≤_{sp} A × B` is the graph of a homomorphism `g : A →[L] B`, then `fstHom : C →[L] A`
lifts to an `L`-isomorphism `C ≃[L] A`. -/
def equivLeftOfGraph [L.IsAlgebraic] (C : SubdirectProduct L A B) (g : A →[L] B)
    (hgraph : ∀ a : A, ∀ b : B, (a, b) ∈ C ↔ g a = b) : C ≃[L] A where
  toFun x := x.1.1
  invFun a := ⟨(a, g a), (hgraph a (g a)).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((hgraph x.1.1 x.1.2).mp x.2))
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' r := isEmptyElim r

private def equivTrans {L : Language} [L.IsAlgebraic] {X Y Z : Type*} [L.Structure X]
    [L.Structure Y] [L.Structure Z] (e₁ : X ≃[L] Y) (e₂ : Y ≃[L] Z) : X ≃[L] Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_fun' {_} f x := by
    change e₂ (e₁ (funMap f x)) = funMap f fun i ↦ e₂ (e₁ (x i))
    rw [e₁.map_fun, e₂.map_fun]
    rfl
  map_rel' r := isEmptyElim r

/-- **Binary Simple Maltsev Subdirect Dichotomy**: if `A` and `B` are simple algebraic
`L`-structures sharing a Maltsev term `t`, then any subdirect product `C ≤_{sp} A × B` is either
the full direct product `Set.univ` or the graph of an isomorphism `f : A ≃[L] B`. -/
theorem eq_univ_or_exists_equiv [L.IsAlgebraic] (C : SubdirectProduct L A B)
    (t : L.Term (Fin 3)) (htA : IsMaltsevTerm t A) (htB : IsMaltsevTerm t B)
    (hA : IsSimpleAlgebra L A) (hB : IsSimpleAlgebra L B) :
    (C : Set (A × B)) = Set.univ ∨
      ∃ f : A ≃[L] B, ∀ a : A, ∀ b : B, (a, b) ∈ C ↔ f a = b := by
  rcases C.eq_univ_or_exists_isCoatom_equiv t htA htB hB with huniv | ⟨θ, hcoatom, _, f, hf⟩
  · exact Or.inl huniv
  · rcases hA.2 θ with hbot | htop
    · right
      have hmk_inj : Function.Injective θ.mkHom := fun a a' h ↦ by
        have hrel := (θ.mkHom_eq_mkHom_iff).mp h
        rwa [hbot, Congruence.bot_rel] at hrel
      let eQuot : A ≃[L] θ.Quotient :=
        { toEquiv := _root_.Equiv.ofBijective θ.mkHom ⟨hmk_inj, θ.mkHom_surjective⟩
          map_fun' := θ.mkHom.map_fun'
          map_rel' := fun r ↦ isEmptyElim r }
      refine ⟨equivTrans eQuot f, fun a b ↦ ?_⟩
      change (a, b) ∈ C ↔ f (θ.mkHom a) = b
      exact hf a b
    · exact absurd htop hcoatom.1

end SubdirectProduct

end BinarySubdirect

section PiSubdirectAndFleischer

/-- Indexed Cartesian product carrier `∏ i : ι, A i` equipped with coordinatewise algebraic
operations. -/
structure PiAlgebra {ι : Type*} (A : ι → Type*) where
  /-- Underlying dependent function `(i : ι) → A i`. -/
  toFun : (i : ι) → A i

namespace PiAlgebra

instance instDFunLike {ι : Type*} (A : ι → Type*) : DFunLike (PiAlgebra A) ι A where
  coe := PiAlgebra.toFun
  coe_injective x y h := by cases x; cases y; congr

@[ext]
theorem ext {ι : Type*} {A : ι → Type*} {x y : PiAlgebra A} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk {ι : Type*} {A : ι → Type*} (f : (i : ι) → A i) (i : ι) :
    (⟨f⟩ : PiAlgebra A) i = f i :=
  rfl

instance instStructure {L : Language} {ι : Type*} (A : ι → Type*) [∀ i, L.Structure (A i)] :
    L.Structure (PiAlgebra A) where
  funMap f x := ⟨fun i ↦ funMap f fun j ↦ x j i⟩
  RelMap r x := ∀ i, RelMap r fun j ↦ x j i

@[simp]
theorem funMap_apply {L : Language} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]
    {n : ℕ} (f : L.Functions n) (x : Fin n → PiAlgebra A) (i : ι) :
    (funMap f x : PiAlgebra A) i = funMap f fun j ↦ x j i :=
  rfl

theorem realize_term_apply {L : Language} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]
    {α : Type*} (t : L.Term α) (x : α → PiAlgebra A) (i : ι) :
    (t.realize x : PiAlgebra A) i = t.realize fun a ↦ x a i := by
  induction t with
  | var _ => rfl
  | func f _ ih => simp only [Term.realize, funMap_apply, ih]

/-- A Maltsev term shared by all factors `A i` is a Maltsev term on `PiAlgebra A`. -/
theorem isMaltsevTerm {L : Language} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]
    {t : L.Term (Fin 3)} (ht : ∀ i, IsMaltsevTerm t (A i)) :
    IsMaltsevTerm t (PiAlgebra A) := by
  intro x y
  constructor <;> ext i
  · change ((t.realize ![x, x, y] : PiAlgebra A) i) = y i
    rw [realize_term_apply]
    have heq : (fun j : Fin 3 ↦ (![x, x, y] : Fin 3 → PiAlgebra A) j i) = ![x i, x i, y i] := by
      ext j; fin_cases j <;> rfl
    rw [heq, (ht i).realize_left]
  · change ((t.realize ![y, x, x] : PiAlgebra A) i) = y i
    rw [realize_term_apply]
    have heq : (fun j : Fin 3 ↦ (![y, x, x] : Fin 3 → PiAlgebra A) j i) = ![y i, x i, x i] := by
      ext j; fin_cases j <;> rfl
    rw [heq, (ht i).realize_right]

private def castCoord {ι : Type*} {A : ι → Type*} {i j : ι} (h : i = j) (a : A i) : A j :=
  Eq.recOn h a

@[simp]
private theorem castCoord_rfl {ι : Type*} {A : ι → Type*} {i : ι} (a : A i) :
    castCoord (A := A) rfl a = a :=
  rfl

/-- Isomorphism `(P × Q) ≃[L] PiAlgebra ...` between the full binary subdirect product of two
`L`-structures and their two-factor product, used to adjoin a new coordinate in Fleischer's
induction. -/
noncomputable def insertEquiv {L : Language} [L.IsAlgebraic] {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, L.Structure (A i)] (S : Finset ι) {i₀ : ι} (hi₀ : i₀ ∉ S)
    {P : Type*} [L.Structure P] [Nonempty P] [Nonempty (A i₀)]
    (eP : P ≃[L] PiAlgebra (fun j : S ↦ A j.1)) :
    (SubdirectProduct.full : SubdirectProduct L P (A i₀)) ≃[L]
      PiAlgebra (fun j : (insert i₀ S : Finset ι) ↦ A j.1) where
  toFun x := ⟨fun j ↦
    if h : j.1 = i₀ then castCoord h.symm x.1.2
    else eP x.1.1 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 h⟩⟩
  invFun y := ⟨(eP.symm ⟨fun j ↦ y ⟨j.1, Finset.mem_insert_of_mem j.2⟩⟩,
    y ⟨i₀, Finset.mem_insert_self i₀ S⟩), Set.mem_univ _⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · apply eP.injective
      ext j
      have hjne : j.1 ≠ i₀ := fun h ↦ hi₀ (h ▸ j.2)
      simp [hjne]
    · simp
  right_inv y := by
    ext j
    cases j with
    | mk jval hjmem =>
      by_cases h : jval = i₀
      · subst h
        simp
      · simp [h, eP.apply_symm_apply]
  map_fun' {_} f x := by
    ext j
    cases j with
    | mk jval hjmem =>
      by_cases h : jval = i₀
      · subst h
        simp only [Function.comp_apply, coe_mk, funMap_apply, ↓reduceDIte, castCoord_rfl]
        rfl
      · simp only [Function.comp_apply, coe_mk, funMap_apply, h, ↓reduceDIte]
        rw [SubdirectProduct.fst_funMap]
        have hmap := congrArg (fun z : PiAlgebra (fun k : S ↦ A k.1) ↦
          z ⟨jval, Finset.mem_of_mem_insert_of_ne hjmem h⟩)
          (eP.map_fun f fun m ↦ (x m).1.1)
        simpa only [Function.comp_apply, funMap_apply] using hmap
  map_rel' r := isEmptyElim r

/-- Restriction homomorphism from `PiAlgebra A` onto the coordinates in a subset `J : Finset ι`. -/
def projFinsetHom {L : Language} [L.IsAlgebraic] {ι : Type*} (A : ι → Type*)
    [∀ i, L.Structure (A i)] (J : Finset ι) :
    PiAlgebra A →[L] PiAlgebra (fun j : J ↦ A j.1) where
  toFun x := ⟨fun j ↦ x j.1⟩
  map_fun' _ _ := rfl
  map_rel' r := isEmptyElim r

@[simp]
theorem projFinsetHom_apply {L : Language} [L.IsAlgebraic] {ι : Type*} (A : ι → Type*)
    [∀ i, L.Structure (A i)] (J : Finset ι) (x : PiAlgebra A) (j : J) :
    projFinsetHom (L := L) A J x j = x j.1 := by
  unfold projFinsetHom
  rfl

end PiAlgebra

/-- An indexed **subdirect product** `B ≤_{sp} ∏ i : ι, A i` of a family of `L`-structures `A i` is
a nonempty substructure of `PiAlgebra A` whose coordinate projection onto every `A i` is
surjective. -/
structure PiSubdirectProduct (L : Language) {ι : Type*} (A : ι → Type*)
    [∀ i, L.Structure (A i)] where
  /-- Underlying substructure of `PiAlgebra A`. -/
  subalgebra : L.Substructure (PiAlgebra A)
  /-- Nonemptiness of the subuniverse `B`. -/
  nonempty' : (subalgebra : Set (PiAlgebra A)).Nonempty
  /-- Surjectivity of every coordinate projection `B → A i`. -/
  proj_surj : ∀ i : ι, Function.Surjective (fun x : subalgebra ↦ x.1 i)

namespace PiSubdirectProduct

/-- Projection of a subdirect product `B` onto a finite subset `J : Finset ι` of coordinates. -/
@[expose]
def restrictFinset {L : Language} [L.IsAlgebraic] {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] (B : PiSubdirectProduct L A) (J : Finset ι) :
    L.Substructure (PiAlgebra (fun j : J ↦ A j.1)) :=
  B.subalgebra.map (PiAlgebra.projFinsetHom A J)

private noncomputable def equivRestrictUniv {L : Language} [L.IsAlgebraic] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, L.Structure (A i)] (B : PiSubdirectProduct L A) :
    B.subalgebra ≃[L] B.restrictFinset Finset.univ where
  toFun x := ⟨⟨fun j ↦ x.1 j.1⟩, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨fun i ↦ y.1 ⟨i, Finset.mem_univ i⟩⟩, by
    obtain ⟨x, hx, hxy⟩ := y.2
    have heq : (⟨fun i ↦ y.1 ⟨i, Finset.mem_univ i⟩⟩ : PiAlgebra A) = x := by
      ext i
      exact (congrArg (fun z : PiAlgebra (fun j : (Finset.univ : Finset ι) ↦ A j.1) ↦
        z ⟨i, Finset.mem_univ i⟩) hxy).symm
    rwa [heq]⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    rfl
  right_inv y := by
    apply Subtype.ext
    ext j
    rfl
  map_fun' _ _ := by
    apply Subtype.ext
    ext j
    rfl
  map_rel' r := isEmptyElim r

private noncomputable def equivEmpty {L : Language} [L.IsAlgebraic] {ι : Type*}
    {A : ι → Type*} [∀ i, L.Structure (A i)] (B : PiSubdirectProduct L A) :
    B.restrictFinset ∅ ≃[L] PiAlgebra (fun j : (∅ : Finset ι) ↦ A j.1) := by
  have hne : Nonempty (B.restrictFinset ∅) := by
    obtain ⟨x, hx⟩ := B.nonempty'
    exact ⟨⟨PiAlgebra.projFinsetHom A ∅ x, ⟨x, hx, rfl⟩⟩⟩
  refine
    { toFun := fun _ ↦ ⟨fun j ↦ (Finset.notMem_empty j.1 j.2).elim⟩
      invFun := fun _ ↦ Classical.choice hne
      left_inv := fun _ ↦ by
        apply Subtype.ext
        ext j
        exact (Finset.notMem_empty j.1 j.2).elim
      right_inv := fun _ ↦ by
        ext j
        exact (Finset.notMem_empty j.1 j.2).elim
      map_fun' := fun _ _ ↦ by
        ext j
        exact (Finset.notMem_empty j.1 j.2).elim
      map_rel' := fun r ↦ isEmptyElim r }

/-- **Fleischer's Subdirect Product Theorem**: let `{A i}_{i ∈ ι}` be a finite family of simple
algebraic `L`-structures sharing a common Maltsev term `t`. Every subdirect product
`B ≤_{sp} ∏ i : ι, A i` is isomorphic as an `L`-structure to `∏ i : S, A i.1` for some subset
`S : Finset ι`. -/
theorem exists_finset_nonempty_equiv {L : Language} [L.IsAlgebraic] {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, L.Structure (A i)] (t : L.Term (Fin 3))
    (ht : ∀ i, IsMaltsevTerm t (A i)) (hsimple : ∀ i, IsSimpleAlgebra L (A i))
    (B : PiSubdirectProduct L A) :
    ∃ S : Finset ι, Nonempty (B.subalgebra ≃[L] PiAlgebra (fun i : S ↦ A i.1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ J : Finset ι,
      ∃ S : Finset ι, S ⊆ J ∧
        Nonempty (B.restrictFinset J ≃[L] PiAlgebra (fun i : S ↦ A i.1)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨∅, Finset.Subset.refl _, ⟨B.equivEmpty⟩⟩
    | @insert i₀ J hi₀ ih =>
      obtain ⟨S, hSJ, ⟨eJ⟩⟩ := ih
      have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (hSJ h)
      have hneJ : Nonempty (B.restrictFinset J) := by
        obtain ⟨x, hx⟩ := B.nonempty'
        exact ⟨⟨PiAlgebra.projFinsetHom A J x, ⟨x, hx, rfl⟩⟩⟩
      have hnei₀ : Nonempty (A i₀) := (hsimple i₀).1.to_nonempty
      let C : SubdirectProduct L (B.restrictFinset J) (A i₀) :=
        { carrier := {p | ∃ x ∈ B.subalgebra, PiAlgebra.projFinsetHom A J x = p.1.1 ∧ x i₀ = p.2}
          fun_mem' := fun {_} f p hp ↦ by
            choose x hx hJ hi using hp
            refine ⟨funMap f x, B.subalgebra.fun_mem f x hx, ?_, ?_⟩
            · rw [(PiAlgebra.projFinsetHom A J).map_fun f x]
              exact congrArg (funMap f) (funext hJ)
            · change (funMap f fun k ↦ x k i₀) = funMap f (Prod.snd ∘ p)
              exact congrArg (funMap f) (funext hi)
          fst_surj' := fun u ↦ by
            obtain ⟨x, hx, hux⟩ := u.2
            exact ⟨x i₀, x, hx, hux, rfl⟩
          snd_surj' := fun a ↦ by
            obtain ⟨x, hx⟩ := B.proj_surj i₀ a
            exact ⟨⟨PiAlgebra.projFinsetHom A J x.1, ⟨x.1, x.2, rfl⟩⟩, x.1, x.2, rfl, hx⟩ }
      let eBC : B.restrictFinset (insert i₀ J) ≃[L] C :=
        { toFun := fun y ↦
            ⟨(⟨⟨fun j ↦ y.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩⟩, by
                obtain ⟨x, hx, hxy⟩ := y.2
                refine ⟨x, hx, ?_⟩
                ext j
                exact congrArg (fun z : PiAlgebra (fun r : (insert i₀ J : Finset ι) ↦ A r.1) ↦
                  z ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hxy⟩,
              y.1 ⟨i₀, Finset.mem_insert_self i₀ J⟩), by
                obtain ⟨x, hx, hxy⟩ := y.2
                refine ⟨x, hx, ?_, ?_⟩
                · ext j
                  exact congrArg (fun z : PiAlgebra (fun r : (insert i₀ J : Finset ι) ↦ A r.1) ↦
                    z ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hxy
                · exact congrArg (fun z : PiAlgebra (fun r : (insert i₀ J : Finset ι) ↦ A r.1) ↦
                    z ⟨i₀, Finset.mem_insert_self i₀ J⟩) hxy⟩
          invFun := fun q ↦
            ⟨⟨fun j ↦
                if h : j.1 = i₀ then PiAlgebra.castCoord h.symm q.1.2
                else q.1.1.1 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 h⟩⟩, by
              obtain ⟨x, hx, hJ, hi⟩ := q.2
              refine ⟨x, hx, ?_⟩
              ext j
              cases j with
              | mk jval hjmem =>
                by_cases h : jval = i₀
                · subst h
                  simpa [PiAlgebra.projFinsetHom_apply] using hi
                · simp only [PiAlgebra.projFinsetHom_apply, PiAlgebra.coe_mk, h, ↓reduceDIte]
                  exact congrArg (fun z : PiAlgebra (fun r : J ↦ A r.1) ↦
                    z ⟨jval, Finset.mem_of_mem_insert_of_ne hjmem h⟩) hJ⟩
          left_inv := fun y ↦ by
            apply Subtype.ext
            ext j
            cases j with
            | mk jval hjmem =>
              by_cases h : jval = i₀
              · subst h
                simp
              · simp [h]
          right_inv := fun q ↦ by
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext
              ext j
              have hjne : j.1 ≠ i₀ := fun h ↦ hi₀ (h ▸ j.2)
              simp [hjne]
            · simp
          map_fun' := fun _ _ ↦ by
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext
              ext j
              rfl
            · rfl
          map_rel' := fun r ↦ isEmptyElim r }
      have htBJ : IsMaltsevTerm t (B.restrictFinset J) :=
        (PiAlgebra.isMaltsevTerm fun j : J ↦ ht j.1).substructure _
      rcases C.eq_univ_or_exists_isCoatom_equiv t htBJ (ht i₀) (hsimple i₀) with
        huniv | ⟨θ, _, _, f, hf⟩
      · let eFull : C ≃[L]
          (SubdirectProduct.full : SubdirectProduct L (B.restrictFinset J) (A i₀)) :=
          { toFun := fun q ↦ ⟨q.1, Set.mem_univ _⟩
            invFun := fun q ↦ ⟨q.1, by
              change q.1 ∈ (C : Set _)
              rw [huniv]
              exact Set.mem_univ _⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            map_fun' := fun _ _ ↦ Subtype.ext rfl
            map_rel' := fun r ↦ isEmptyElim r }
        refine ⟨insert i₀ S, Finset.insert_subset_insert i₀ hSJ,
          ⟨SubdirectProduct.equivTrans eBC
            (SubdirectProduct.equivTrans eFull (PiAlgebra.insertEquiv A S hi₀S eJ))⟩⟩
      · let g : B.restrictFinset J →[L] A i₀ := f.toHom.comp θ.mkHom
        have hgraph : ∀ u a, (u, a) ∈ C ↔ g u = a := fun u a ↦ hf u a
        exact ⟨S, hSJ.trans (Finset.subset_insert i₀ J),
          ⟨SubdirectProduct.equivTrans eBC
            (SubdirectProduct.equivTrans (C.equivLeftOfGraph g hgraph) eJ)⟩⟩
  obtain ⟨S, _, ⟨eUniv⟩⟩ := hstep Finset.univ
  exact ⟨S, ⟨SubdirectProduct.equivTrans B.equivRestrictUniv eUniv⟩⟩

end PiSubdirectProduct

end PiSubdirectAndFleischer

section PrivateWitnesses

/-- Algebraic signature with a single ternary operation symbol, used for non-vacuity
verification. -/
private def singleTernaryLang : Language where
  Functions
    | 3 => Unit
    | _ => Empty
  Relations _ := Empty

private local instance instSingleTernaryIsAlgebraic : singleTernaryLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private noncomputable local instance instZModTwoMaltsev :
    singleTernaryLang.Structure (ZMod 2) where
  funMap {n} f x :=
    match n, f with
    | 3, () => x 0 - x 1 + x 2

private noncomputable def singleTernaryTerm : singleTernaryLang.Term (Fin 3) :=
  Term.func (l := 3) () Term.var

private theorem nonvacuity_zmodTwo_simple_maltsev :
    IsSimpleAlgebra singleTernaryLang (ZMod 2) ∧
      IsMaltsevTerm singleTernaryTerm (ZMod 2) := by
  refine ⟨isSimpleAlgebra_of_card_eq_two (ZMod.card 2), fun x y ↦ ?_⟩
  simp only [singleTernaryTerm, Term.realize]
  change (x - x + y = y) ∧ (y - x + x = y)
  exact ⟨by simp, sub_add_cancel y x⟩

private noncomputable local instance instFinThreeMajority :
    singleTernaryLang.Structure (Fin 3) where
  funMap {n} f x :=
    match n, f with
    | 3, () =>
      if x 0 = x 1 then x 0
      else if x 0 = x 2 then x 0
      else if x 1 = x 2 then x 1
      else 2

private theorem sharpness_majority_pair_not_absorbs :
    ∃ C : singleTernaryLang.Substructure (Fin 3),
      (C : Set (Fin 3)) = {0, 1} ∧ ¬ AbsorbsWith singleTernaryTerm C ⊤ := by
  let C : singleTernaryLang.Substructure (Fin 3) :=
    { carrier := {0, 1}
      fun_mem := fun {n} f x hx ↦ by
        match n, f with
        | 3, () =>
          have h0 := hx 0
          have h1 := hx 1
          have h2 := hx 2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2 ⊢
          change (if x 0 = x 1 then x 0 else if x 0 = x 2 then x 0
            else if x 1 = x 2 then x 1 else 2) = 0 ∨
            (if x 0 = x 1 then x 0 else if x 0 = x 2 then x 0
            else if x 1 = x 2 then x 1 else 2) = 1
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            simp [h0, h1, h2] }
  refine ⟨C, rfl, fun ⟨_, _, _, habs⟩ ↦ ?_⟩
  have hmem := habs 2 ![0, 1, 2] (fun j hj ↦ by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hj) trivial
  have hval : singleTernaryTerm.realize ![0, 1, 2] = (2 : Fin 3) := by
    simp only [singleTernaryTerm, Term.realize]
    decide
  rw [hval] at hmem
  rcases hmem with h | h <;> exact absurd h (by decide)

private def singleConstLang : Language where
  Functions
    | 0 => Unit
    | _ => Empty
  Relations _ := Empty

private local instance instSingleConstIsAlgebraic : singleConstLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private noncomputable local instance instBoolConst : singleConstLang.Structure Bool where
  funMap {n} f _ :=
    match n, f with
    | 0, () => false

private theorem sharpness_const_not_absorbs :
    let t : singleConstLang.Term (Fin 2) := Term.func (l := 0) () Fin.elim0
    ∃ C : singleConstLang.Substructure Bool, (C : Set Bool) = {false} ∧ ¬ AbsorbsWith t C ⊤ := by
  let t : singleConstLang.Term (Fin 2) := Term.func (l := 0) () Fin.elim0
  let C : singleConstLang.Substructure Bool :=
    { carrier := {false}
      fun_mem := fun {n} f _ _ ↦ by
        match n, f with
        | 0, () => rfl }
  refine ⟨C, rfl, fun ⟨_, _, hidem, _⟩ ↦ ?_⟩
  have htrue : t.realize (fun _ : Fin 2 ↦ true) = true := hidem true trivial
  have hval : t.realize (fun _ : Fin 2 ↦ true) = false := rfl
  rw [hval] at htrue
  exact Bool.false_ne_true htrue

end PrivateWitnesses

end UniversalAlgebra

end PaperLib
