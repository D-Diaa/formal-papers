/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Divisibility.Lcm
public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma

/-!
# Homogeneous Monoid Presentations, Additive Length, and Left Cancellation

Foundations of homogeneous monoid presentations on `FreeMonoid`, canonical additive length on
homogeneously finitely generated monoids, divisibility covering atoms, and Hopkins–Lewis
unique-initial-letter left cancellation inside `PaperLib.FreeMonoid`, `PaperLib.PresentedMonoid`,
and `PaperLib.Monoid`, proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.FreeMonoid.IsHomogeneousRel`, `PaperLib.FreeMonoid.RewriteStep.length_eq`,
  `PaperLib.FreeMonoid.RewritesTo.length_eq`, `PaperLib.FreeMonoid.ThueEquiv.length_eq`,
  `PaperLib.FreeMonoid.conGen_length_eq`: homogeneous relations and length invariance.
* `PaperLib.PresentedMonoid.homogLength`, `PaperLib.PresentedMonoid.homogLength_eq_zero_iff`,
  `PaperLib.PresentedMonoid.hasNoNontrivialUnit_of_isHomogeneousRel`,
  `PaperLib.PresentedMonoid.homogLength_eq_wordLength`,
  `PaperLib.PresentedMonoid.finite_homogLength_eq`,
  `PaperLib.PresentedMonoid.finite_homogLength_le`: presented length and finite degree balls.
* `PaperLib.Monoid.IsHomogeneouslyFG`,
  `PaperLib.Monoid.isHomogeneouslyFG_iff_exists_finset_length`,
  `PaperLib.Monoid.homogLength`, `PaperLib.Monoid.homogLength_eq_of_additive_length`,
  `PaperLib.MulEquiv.map_homogLength`, `PaperLib.Monoid.IsHomogeneouslyFG.hasNoNontrivialUnit`,
  `PaperLib.Monoid.homogAtoms`: homogeneously FG monoids, presentation-independent length, and
  canonical finite atom generators.
* `PaperLib.Monoid.LeftCovBy`, `PaperLib.Monoid.IsLeftAtom`,
  `PaperLib.Monoid.leftCovBy_iff_exists_homogLength_eq_one`,
  `PaperLib.Monoid.homogLength_eq_one_iff_isLeftAtom`,
  `PaperLib.Monoid.leftCovBy_mul_left_iff`: divisibility covering relations and atoms.
* `PaperLib.PresentedMonoid.isLeftCancelMul_of_unique_head_rel`,
  `PaperLib.FreeMonoid.commFin2Rel`, `PaperLib.FreeMonoid.nonCancelFin2Rel`:
  unique-initial-letter left cancellation and concrete examples.

## References

* P. Dehornoy, F. Digne, E. Godelle, D. Krammer, and J. Michel, *Foundations of Garside Theory*,
  European Mathematical Society, 2015, doi:10.4171/139.
* P. Cartier and D. Foata, *Problèmes combinatoires de commutation et réarrangements*,
  Lecture Notes in Mathematics 85, Springer-Verlag, Berlin, 1969, doi:10.1007/bfb0079468.
* P. Dehornoy and L. Paris, *Gaussian Groups and Garside Groups, Two Generalisations of Artin
  Groups*, Proc. London Math. Soc. 79 (1999), 569–604, doi:10.1112/s0024611599012071.
-/

public section

section HomogeneousRelations
namespace PaperLib.FreeMonoid
open _root_.FreeMonoid
variable {α β : Type*}

/-- A presentation relation `rels` on `FreeMonoid α` is homogeneous if every relating pair of
words has equal length. -/
@[expose] def IsHomogeneousRel (rels : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  ∀ ⦃u v : FreeMonoid α⦄, rels u v → u.toList.length = v.toList.length

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsHomogeneousRel`. -/
theorem isHomogeneousRel_def (rels : FreeMonoid α → FreeMonoid α → Prop) :
    IsHomogeneousRel rels =
      ∀ ⦃u v : FreeMonoid α⦄, rels u v → u.toList.length = v.toList.length := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsHomogeneousRel`. -/
@[grind =] theorem isHomogeneousRel_iff (rels : FreeMonoid α → FreeMonoid α → Prop) :
    IsHomogeneousRel rels ↔
      ∀ ⦃u v : FreeMonoid α⦄, rels u v → u.toList.length = v.toList.length := Iff.rfl

/-- The empty relation on `FreeMonoid α` is homogeneous. -/
theorem isHomogeneousRel_bot : IsHomogeneousRel (α := α) (fun _ _ ↦ False) := fun _ _ h ↦ h.elim

/-- Pushforward of a homogeneous relation along `f : α → β` remains homogeneous. -/
theorem IsHomogeneousRel.mapRel {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : IsHomogeneousRel rels) (f : α → β) : IsHomogeneousRel (mapRel f rels) := by
  rintro _ _ ⟨l, r, hlr, rfl, rfl⟩; simpa only [toList_map, List.length_map] using h hlr

/-- A single rewrite step under a homogeneous relation preserves word length. -/
theorem RewriteStep.length_eq {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (hstep : RewriteStep R u v) (h : IsHomogeneousRel R) :
    u.toList.length = v.toList.length := by
  rcases (rewriteStep_iff.mp hstep) with ⟨p, q, l, r, hlr, rfl, rfl⟩
  simp only [toList_mul, List.length_append, h hlr]

/-- A multi-step rewrite derivation under a homogeneous relation preserves word length. -/
theorem RewritesTo.length_eq {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (hrew : RewritesTo R u v) (h : IsHomogeneousRel R) :
    u.toList.length = v.toList.length := by
  rw [rewritesTo_iff_reflTransGen] at hrew
  induction hrew with | refl => rfl | tail _ hs ih => exact ih.trans (RewriteStep.length_eq hs h)

/-- Symmetric Thue equivalence under a homogeneous relation preserves word length. -/
theorem ThueEquiv.length_eq {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (heqv : ThueEquiv R u v) (h : IsHomogeneousRel R) :
    u.toList.length = v.toList.length := by
  rw [thueEquiv_iff_eqvGen] at heqv
  induction heqv with
  | rel _ _ hs => exact RewriteStep.length_eq hs h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The congruence closure `conGen rels` of a homogeneous relation preserves word length. -/
theorem conGen_length_eq {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : IsHomogeneousRel rels) {u v : FreeMonoid α} (hc : conGen rels u v) :
    u.toList.length = v.toList.length :=
  ThueEquiv.length_eq (thueEquiv_iff_conGen.mpr hc) h

/-- If every word appearing in a homogeneous relation `rels` has length at least `k`, then words
of length strictly less than `k` are rigid under `ThueEquiv rels`. -/
theorem ThueEquiv.eq_of_length_lt {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : IsHomogeneousRel rels) (k : ℕ)
    (hk : ∀ ⦃l r : FreeMonoid α⦄, rels l r → k ≤ l.toList.length)
    {u v : FreeMonoid α} (huv : ThueEquiv rels u v) (hu : u.toList.length < k) : u = v := by
  have hstep : ∀ x y : FreeMonoid α, RewriteStep rels x y → x.toList.length < k → False := by
    intro x y hs hx; rcases (rewriteStep_iff.mp hs) with ⟨p, q, l, r, hlr, rfl, _⟩
    have hl := hk hlr; simp only [toList_mul, List.length_append] at hx; omega
  rw [thueEquiv_iff_eqvGen] at huv; revert hu
  induction huv with
  | rel x y hs => intro hx; exact (hstep x y hs hx).elim
  | refl _ => intro _; rfl
  | symm x y hxy ih =>
    intro hy
    exact (ih (by
      simpa only [ThueEquiv.length_eq (thueEquiv_iff_eqvGen.mpr hxy) h] using hy)).symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    intro hx; have hxy_eq := ih₁ hx; exact hxy_eq.trans (ih₂ (hxy_eq ▸ hx))
end PaperLib.FreeMonoid
end HomogeneousRelations

section PresentedMonoidLength
namespace PaperLib.PresentedMonoid
open _root_.PresentedMonoid
variable {α β : Type*}

/-- Canonical additive length on `PresentedMonoid rels` induced by a homogeneous relation
`rels`. -/
@[expose] def homogLength {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x : PresentedMonoid rels) : ℕ :=
  Quotient.lift (fun w : FreeMonoid α ↦ w.toList.length)
    (fun _ _ hc ↦ PaperLib.FreeMonoid.conGen_length_eq h hc) x

/-- Definitional unfolding of `PaperLib.PresentedMonoid.homogLength`. -/
theorem homogLength_def {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x : PresentedMonoid rels) :
    homogLength h x = Quotient.lift (fun w : FreeMonoid α ↦ w.toList.length)
      (fun _ _ hc ↦ PaperLib.FreeMonoid.conGen_length_eq h hc) x := rfl

/-- Evaluation of `PaperLib.PresentedMonoid.homogLength` on `PresentedMonoid.mk rels w`. -/
@[simp, grind =] theorem homogLength_mk {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (w : FreeMonoid α) :
    homogLength h (mk rels w) = w.toList.length := rfl

/-- Every generator `PresentedMonoid.of rels a` has homogeneous length `1`. -/
@[simp, grind =] theorem homogLength_of {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (a : α) : homogLength h (of rels a) = 1 := rfl

/-- The identity element `1` in `PresentedMonoid rels` has homogeneous length `0`. -/
@[simp, grind =] theorem homogLength_one {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) :
    homogLength h (1 : PresentedMonoid rels) = 0 := by
  rw [← map_one (mk rels), homogLength_mk, FreeMonoid.toList_one, List.length_nil]

/-- Homogeneous length in `PresentedMonoid rels` is additive under multiplication. -/
@[simp, grind =] theorem homogLength_mul {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x y : PresentedMonoid rels) :
    homogLength h (x * y) = homogLength h x + homogLength h y :=
  _root_.PresentedMonoid.inductionOn₂ x y fun _ _ ↦ by
    simp only [← map_mul, homogLength_mk, FreeMonoid.toList_mul, List.length_append]

/-- Homogeneous length of a power `x ^ n` in `PresentedMonoid rels`. -/
@[simp, grind =] theorem homogLength_pow {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x : PresentedMonoid rels) (n : ℕ) :
    homogLength h (x ^ n) = n * homogLength h x := by
  induction n with | zero => simp | succ k ih => rw [pow_succ, homogLength_mul, ih, Nat.succ_mul]

/-- An element of a homogeneously presented monoid has length `0` iff it equals `1`. -/
theorem homogLength_eq_zero_iff {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x : PresentedMonoid rels) :
    homogLength h x = 0 ↔ x = 1 := by
  induction x using _root_.PresentedMonoid.inductionOn with | _ w =>
  rw [homogLength_mk, List.length_eq_zero_iff]
  refine ⟨fun hw ↦ ?_, fun hx ↦ ?_⟩
  · have hw1 : w = 1 := FreeMonoid.ext hw; rw [hw1, map_one]
  · have h0 : homogLength h (mk rels w) = 0 := by rw [hx, homogLength_one]
    simpa [homogLength_mk] using h0

/-- Any homogeneously presented monoid has no nontrivial units. -/
theorem hasNoNontrivialUnit_of_isHomogeneousRel {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) :
    _root_.Monoid.HasNoNontrivialUnit (PresentedMonoid rels) :=
  _root_.Monoid.hasNoNontrivialUnit_of_length (homogLength h) (homogLength_mul h)
    (homogLength_eq_zero_iff h)

/-- Homogeneous length agrees with minimal generator word length `Monoid.wordLength`. -/
theorem homogLength_eq_wordLength {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (x : PresentedMonoid rels) :
    _root_.Monoid.wordLength (of rels) x = homogLength h x := by
  have hrep : ∃ w : List α, _root_.Monoid.IsWordRep (of rels) w x :=
    (_root_.Monoid.mem_closure_range_iff_exists_isWordRep (of rels) x).mp
      (closure_range_of rels ▸ Submonoid.mem_top x)
  exact _root_.Monoid.wordLength_eq_of_additive_length hrep (homogLength h)
    (homogLength_one h) (homogLength_mul h) (homogLength_of h)

/-- In a homogeneously presented monoid on a finite alphabet, each homogeneous degree is
finite. -/
theorem finite_homogLength_eq [Finite α] {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (n : ℕ) :
    Finite {x : PresentedMonoid rels // homogLength h x = n} := by
  let g : (Fin n → α) → {x : PresentedMonoid rels // homogLength h x = n} :=
    fun f ↦ ⟨mk rels (FreeMonoid.ofList (List.ofFn f)), by simp⟩
  refine Finite.of_surjective g ?_; rintro ⟨x, hx⟩
  induction x using _root_.PresentedMonoid.inductionOn with | _ u =>
  have hu : u.toList.length = n := by simpa using hx
  refine ⟨fun i ↦ u.toList[i.1]'(hu.symm ▸ i.2), Subtype.ext ?_⟩; simp only [g]; congr 1
  exact FreeMonoid.ext (List.ext_getElem (by simp [hu]) fun _ _ _ ↦ by simp)

/-- In a homogeneously presented monoid on a finite alphabet, every word-length ball is
finite. -/
theorem finite_homogLength_le [Finite α] {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) (n : ℕ) :
    Finite {x : PresentedMonoid rels // homogLength h x ≤ n} := by
  have : ∀ k : Fin (n + 1), Finite {x : PresentedMonoid rels // homogLength h x = k.1} :=
    fun k ↦ finite_homogLength_eq h k.1
  let g : (Σ k : Fin (n + 1), {x : PresentedMonoid rels // homogLength h x = k.1}) →
      {x : PresentedMonoid rels // homogLength h x ≤ n} :=
    fun ⟨k, x, hx⟩ ↦ ⟨x, hx ▸ Nat.le_of_lt_succ k.2⟩
  exact Finite.of_surjective g fun ⟨x, hx⟩ ↦
    ⟨⟨⟨homogLength h x, Nat.lt_succ_of_le hx⟩, ⟨x, rfl⟩⟩, rfl⟩

/-- Transport of a presented monoid along a bijection `e : α ≃ β` of its generator alphabet. -/
@[expose] def mapRelMulEquiv (rels : FreeMonoid α → FreeMonoid α → Prop) (e : α ≃ β) :
    PresentedMonoid rels ≃* PresentedMonoid (PaperLib.FreeMonoid.mapRel e rels) :=
  let φ : PresentedMonoid rels →* PresentedMonoid (PaperLib.FreeMonoid.mapRel e rels) :=
    lift (fun a ↦ of _ (e a)) fun l r hlr ↦ by
      rw [(FreeMonoid.hom_eq fun _ ↦ rfl : FreeMonoid.lift (fun a ↦ of _ (e a)) =
        (mk (PaperLib.FreeMonoid.mapRel e rels)).comp (FreeMonoid.map e))]
      exact mk_eq_mk_of_rel ⟨l, r, hlr, rfl, rfl⟩
  let ψ : PresentedMonoid (PaperLib.FreeMonoid.mapRel e rels) →* PresentedMonoid rels :=
    lift (fun b ↦ of rels (e.symm b)) fun u v huv ↦ by
      rcases (PaperLib.FreeMonoid.mapRel_iff.mp huv) with ⟨l, r, hlr, rfl, rfl⟩
      have hcomp : (FreeMonoid.lift (fun b ↦ of rels (e.symm b))).comp (FreeMonoid.map e) =
          mk rels := FreeMonoid.hom_eq fun a ↦ by simp [of]
      change ((FreeMonoid.lift fun b ↦ of rels (e.symm b)).comp (FreeMonoid.map e)) l =
        ((FreeMonoid.lift fun b ↦ of rels (e.symm b)).comp (FreeMonoid.map e)) r
      rw [hcomp]; exact mk_eq_mk_of_rel hlr
  { toFun := φ, invFun := ψ
    left_inv := fun x ↦ DFunLike.congr_fun
      (ext rels fun a ↦ by simp [φ, ψ, lift_of] : ψ.comp φ = MonoidHom.id _) x
    right_inv := fun y ↦ DFunLike.congr_fun
      (ext _ fun b ↦ by simp [φ, ψ, lift_of] : φ.comp ψ = MonoidHom.id _) y
    map_mul' := φ.map_mul }

/-- Action of `PaperLib.PresentedMonoid.mapRelMulEquiv` on a generator. -/
@[simp, grind =] theorem mapRelMulEquiv_of (rels : FreeMonoid α → FreeMonoid α → Prop)
    (e : α ≃ β) (a : α) :
    mapRelMulEquiv rels e (of rels a) = of (PaperLib.FreeMonoid.mapRel e rels) (e a) := rfl
end PaperLib.PresentedMonoid
end PresentedMonoidLength

section HomogeneouslyFG
namespace PaperLib.Monoid

/-- A monoid `M` is homogeneously finitely generated if it is isomorphic to `PresentedMonoid rels`
for a finite alphabet `S` and a homogeneous presentation relation `rels`. -/
class IsHomogeneouslyFG (M : Type*) [Monoid M] : Prop where
  exists_presentation :
    ∃ (S : Type) (_ : Finite S) (rels : FreeMonoid S → FreeMonoid S → Prop),
      PaperLib.FreeMonoid.IsHomogeneousRel rels ∧ Nonempty (M ≃* PresentedMonoid rels)

/-- Unfolding characterization of `PaperLib.Monoid.IsHomogeneouslyFG`. -/
theorem isHomogeneouslyFG_iff {M : Type*} [Monoid M] :
    IsHomogeneouslyFG M ↔
      ∃ (S : Type) (_ : Finite S) (rels : FreeMonoid S → FreeMonoid S → Prop),
        PaperLib.FreeMonoid.IsHomogeneousRel rels ∧ Nonempty (M ≃* PresentedMonoid rels) :=
  ⟨fun h ↦ h.exists_presentation, fun h ↦ ⟨h⟩⟩

/-- Transport of `PaperLib.Monoid.IsHomogeneouslyFG` along a monoid isomorphism. -/
theorem IsHomogeneouslyFG.of_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    [IsHomogeneouslyFG M] (e : M ≃* N) : IsHomogeneouslyFG N := by
  rcases (isHomogeneouslyFG_iff.mp ‹IsHomogeneouslyFG M›) with ⟨S, hfin, rels, hrel, ⟨eM⟩⟩
  exact ⟨S, hfin, rels, hrel, ⟨e.symm.trans eM⟩⟩

/-- Equivalence of `PaperLib.Monoid.IsHomogeneouslyFG` across a monoid isomorphism. -/
theorem IsHomogeneouslyFG.iff_of_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) : IsHomogeneouslyFG M ↔ IsHomogeneouslyFG N :=
  ⟨fun _ ↦ IsHomogeneouslyFG.of_mulEquiv e, fun _ ↦ IsHomogeneouslyFG.of_mulEquiv e.symm⟩
end PaperLib.Monoid

namespace PaperLib.PresentedMonoid

/-- Every homogeneously presented monoid on a finite alphabet is homogeneously finitely
generated. -/
theorem isHomogeneouslyFG {α : Type*} [Finite α]
    {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels) :
    PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid rels) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨Fin n, inferInstance, PaperLib.FreeMonoid.mapRel e rels, h.mapRel e,
    ⟨PaperLib.PresentedMonoid.mapRelMulEquiv rels e⟩⟩

end PaperLib.PresentedMonoid

namespace PaperLib.Monoid

private lemma additive_length_eq_zero_iff {M : Type*} [Monoid M] {S : Set M}
    (hgen : Submonoid.closure S = ⊤) (ℓ : M → ℕ) (h_one : ℓ 1 = 0)
    (h_add : ∀ a b : M, ℓ (a * b) = ℓ a + ℓ b) (h_gen : ∀ s ∈ S, ℓ s = 1) (x : M) :
    ℓ x = 0 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h_one⟩
  have hmem : x ∈ Submonoid.closure S := hgen ▸ Submonoid.mem_top x
  induction hmem using Submonoid.closure_induction with
  | mem s hs => have h1 := h_gen s hs; omega
  | one => rfl
  | mul _ _ _ _ iha ihb =>
    rw [h_add] at hx
    rw [iha (Nat.eq_zero_of_add_eq_zero_right hx), ihb (Nat.eq_zero_of_add_eq_zero_left hx),
      mul_one]

private lemma additive_length_eq_of_isGenerating {M : Type*} [Monoid M]
    {S₁ S₂ : Set M} (hgen₁ : Submonoid.closure S₁ = ⊤) (hgen₂ : Submonoid.closure S₂ = ⊤)
    (ℓ₁ ℓ₂ : M → ℕ) (h₁_one : ℓ₁ 1 = 0) (h₂_one : ℓ₂ 1 = 0)
    (h₁_add : ∀ a b : M, ℓ₁ (a * b) = ℓ₁ a + ℓ₁ b)
    (h₂_add : ∀ a b : M, ℓ₂ (a * b) = ℓ₂ a + ℓ₂ b)
    (h₁_gen : ∀ s ∈ S₁, ℓ₁ s = 1) (h₂_gen : ∀ s ∈ S₂, ℓ₂ s = 1) (x : M) :
    ℓ₁ x = ℓ₂ x := by
  have step : ∀ y ∈ Submonoid.closure S₁, ℓ₂ y = 1 → ℓ₁ y = 1 := by
    intro y hy h2y; induction hy using Submonoid.closure_induction with
    | mem s hs => exact h₁_gen s hs
    | one => rw [h₂_one] at h2y; omega
    | mul a b _ _ iha ihb =>
      rw [h₂_add] at h2y
      rcases (by omega : (ℓ₂ a = 0 ∧ ℓ₂ b = 1) ∨ (ℓ₂ a = 1 ∧ ℓ₂ b = 0)) with
        ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · rw [(additive_length_eq_zero_iff hgen₂ ℓ₂ h₂_one h₂_add h₂_gen a).mp ha0, one_mul]
        exact ihb hb1
      · rw [(additive_length_eq_zero_iff hgen₂ ℓ₂ h₂_one h₂_add h₂_gen b).mp hb0, mul_one]
        exact iha ha1
  have hmem : x ∈ Submonoid.closure S₂ := hgen₂ ▸ Submonoid.mem_top x
  induction hmem using Submonoid.closure_induction with
  | mem s hs => rw [h₂_gen s hs]; exact step s (hgen₁ ▸ Submonoid.mem_top s) (h₂_gen s hs)
  | one => exact h₁_one.trans h₂_one.symm
  | mul _ _ _ _ iha ihb => rw [h₁_add, h₂_add, iha, ihb]

/-- Intrinsic characterization of `PaperLib.Monoid.IsHomogeneouslyFG`: existence of a finite
generating subset and an additive `ℕ`-valued length function taking value `1` on every
generator. -/
theorem isHomogeneouslyFG_iff_exists_finset_length {M : Type*} [Monoid M] :
    IsHomogeneouslyFG M ↔
      ∃ (S : Finset M) (ℓ : M → ℕ), Submonoid.closure (S : Set M) = ⊤ ∧
        ℓ 1 = 0 ∧ (∀ a b : M, ℓ (a * b) = ℓ a + ℓ b) ∧ (∀ s ∈ S, ℓ s = 1) := by
  classical
  constructor
  · rintro ⟨⟨S, hfin, rels, hrel, ⟨e⟩⟩⟩; cases nonempty_fintype S
    refine ⟨Finset.univ.image (fun s ↦ e.symm (_root_.PresentedMonoid.of rels s)),
      fun x ↦ PaperLib.PresentedMonoid.homogLength hrel (e x), ?_, by simp, fun _ _ ↦ by simp, ?_⟩
    · have hset :
          ((Finset.univ.image (fun s : S ↦ e.symm (_root_.PresentedMonoid.of rels s)) : Finset M) :
            Set M) = e.symm.toMonoidHom '' Set.range (_root_.PresentedMonoid.of rels) := by
        ext x; simp
      rw [hset, ← MonoidHom.map_mclosure, _root_.PresentedMonoid.closure_range_of,
        Submonoid.eq_top_iff']
      intro x; obtain ⟨y, rfl⟩ := e.symm.surjective x; exact ⟨y, trivial, rfl⟩
    · intro s hs; rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; simp
  · rintro ⟨S, ℓ, hgen, h₁, hadd, hS⟩
    let α := Fin (Fintype.card ↥S)
    let eS : α ≃ ↥S := (Fintype.equivFin ↥S).symm
    let f : α → M := fun i ↦ (eS i).1
    let φ : FreeMonoid α →* M := FreeMonoid.lift f
    let rels : FreeMonoid α → FreeMonoid α → Prop := fun u v ↦ φ u = φ v
    have hlen : ∀ w : FreeMonoid α, ℓ (φ w) = w.toList.length := by
      intro w; induction w using FreeMonoid.inductionOn' with
      | one => simp [φ, h₁]
      | of_mul i w' ih =>
        have hfi : ℓ (f i) = 1 := hS (eS i).1 (eS i).2
        simp only [φ, map_mul, FreeMonoid.lift_eval_of, hadd, hfi, ih, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.length_append, List.length_singleton, Nat.add_comm]
    have hrel : PaperLib.FreeMonoid.IsHomogeneousRel rels :=
      fun u v huv ↦ by rw [← hlen u, ← hlen v, huv]
    let ψ : PresentedMonoid rels →* M := _root_.PresentedMonoid.lift f fun _ _ huv ↦ huv
    have hψ_mk : ∀ u : FreeMonoid α, ψ (_root_.PresentedMonoid.mk rels u) = φ u :=
      DFunLike.congr_fun
        (FreeMonoid.hom_eq fun _ ↦ rfl : ψ.comp (_root_.PresentedMonoid.mk rels) = φ)
    have hrange : Set.range f = (S : Set M) := by
      ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eS i).2, fun hx ↦ ⟨eS.symm ⟨x, hx⟩, by simp [f]⟩⟩
    have hbij : Function.Bijective ψ := by
      refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · induction x using _root_.PresentedMonoid.inductionOn with | _ u =>
        induction y using _root_.PresentedMonoid.inductionOn with | _ v =>
        rw [hψ_mk, hψ_mk] at hxy; exact _root_.PresentedMonoid.mk_eq_mk_of_rel hxy
      · obtain ⟨w, hw⟩ := (_root_.Monoid.mem_closure_range_iff_exists_isWordRep f x).mp
          (by rw [hrange, hgen]; exact Submonoid.mem_top x)
        refine ⟨_root_.PresentedMonoid.mk rels (FreeMonoid.ofList w), ?_⟩
        rw [hψ_mk]; simpa [φ, _root_.Monoid.isWordRep_iff] using hw
    exact ⟨α, inferInstance, rels, hrel, ⟨(MulEquiv.ofBijective ψ hbij).symm⟩⟩

/-- Any subsingleton (trivial) monoid is homogeneously finitely generated. -/
theorem IsHomogeneouslyFG.of_subsingleton {M : Type*} [Monoid M] [Subsingleton M] :
    IsHomogeneouslyFG M :=
  isHomogeneouslyFG_iff_exists_finset_length.mpr
    ⟨∅, fun _ ↦ 0, Subsingleton.elim _ _, rfl, fun _ _ ↦ rfl, fun _ h ↦ by simp at h⟩

private lemma mem_closure_map {K L : Type*} [Monoid K] [Monoid L]
    (g : K →* L) (S₀ : Finset K) (hS₀ : Submonoid.closure (S₀ : Set K) = ⊤)
    (T : Finset L) (hg : ∀ s ∈ S₀, g s ∈ T) (k : K) :
    g k ∈ Submonoid.closure (T : Set L) := by
  have hk : k ∈ Submonoid.closure (S₀ : Set K) := hS₀ ▸ Submonoid.mem_top k
  induction hk using Submonoid.closure_induction with
  | mem s hs => exact Submonoid.subset_closure (hg s hs)
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact Submonoid.mul_mem _ ihx ihy

/-- The direct product of two homogeneously finitely generated monoids is homogeneously finitely
generated. -/
instance IsHomogeneouslyFG.prod {M N : Type*} [Monoid M] [Monoid N]
    [IsHomogeneouslyFG M] [IsHomogeneouslyFG N] : IsHomogeneouslyFG (M × N) := by
  classical
  obtain ⟨SM, ℓM, hgenM, h1M, haddM, hSM⟩ :=
    isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›
  obtain ⟨SN, ℓN, hgenN, h1N, haddN, hSN⟩ :=
    isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG N›
  let T : Finset (M × N) := SM.image (·, (1 : N)) ∪ SN.image ((1 : M), ·)
  refine isHomogeneouslyFG_iff_exists_finset_length.mpr
    ⟨T, fun p ↦ ℓM p.1 + ℓN p.2, ?_, by simp [h1M, h1N], fun _ _ ↦ by simp [haddM, haddN]; omega,
      fun s hs ↦ ?_⟩
  · rw [Submonoid.eq_top_iff']; rintro ⟨a, b⟩
    have ha := mem_closure_map (MonoidHom.inl M N) SM hgenM T
      (fun s hs ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)) a
    have hb := mem_closure_map (MonoidHom.inr M N) SN hgenN T
      (fun t ht ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) b
    simpa using Submonoid.mul_mem _ ha hb
  · rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩; simp [hSM a ha, h1N]
    · rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩; simp [h1M, hSN b hb]

end PaperLib.Monoid

namespace PaperLib.FreeMonoid

/-- Any free monoid on a finite alphabet is homogeneously finitely generated. -/
instance instIsHomogeneouslyFG {α : Type*} [Finite α] :
    PaperLib.Monoid.IsHomogeneouslyFG (FreeMonoid α) := by
  classical
  cases nonempty_fintype α
  refine PaperLib.Monoid.isHomogeneouslyFG_iff_exists_finset_length.mpr
    ⟨Finset.univ.image _root_.FreeMonoid.of, fun w ↦ w.toList.length, ?_, by simp,
      fun _ _ ↦ by simp, fun s hs ↦ ?_⟩
  · rw [Submonoid.eq_top_iff']; intro w; induction w using _root_.FreeMonoid.inductionOn' with
    | one => exact Submonoid.one_mem _
    | of_mul _ _ ih => exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp)) ih
  · rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; simp

end PaperLib.FreeMonoid
end HomogeneouslyFG

section CanonicalHomogLength
namespace PaperLib.Monoid

/-- Canonical presentation-independent additive length function on a homogeneously finitely
generated monoid. -/
@[expose] noncomputable def homogLength {M : Type*} [Monoid M] [IsHomogeneouslyFG M] (x : M) : ℕ :=
  (isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›).choose_spec.choose x

/-- Definitional unfolding of `PaperLib.Monoid.homogLength`. -/
theorem homogLength_def {M : Type*} [Monoid M] [IsHomogeneouslyFG M] (x : M) :
    homogLength x =
      (isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›).choose_spec.choose
        x := rfl

/-- Uniqueness of the canonical additive length function: any additive function taking value `1` on
a generating set equals `PaperLib.Monoid.homogLength`. -/
theorem homogLength_eq_of_additive_length {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    {S : Set M} (hgen : Submonoid.closure S = ⊤) (ℓ : M → ℕ)
    (h_one : ℓ 1 = 0) (h_add : ∀ a b : M, ℓ (a * b) = ℓ a + ℓ b)
    (h_gen : ∀ s ∈ S, ℓ s = 1) (x : M) : homogLength x = ℓ x := by
  have hex := isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›
  rcases hex.choose_spec.choose_spec with ⟨hgen₀, h1₀, hadd₀, hS₀⟩
  exact additive_length_eq_of_isGenerating hgen₀ hgen _ ℓ h1₀ h_one hadd₀ h_add
    (fun s hs ↦ hS₀ s hs) h_gen x

/-- The identity element of a homogeneously finitely generated monoid has length `0`. -/
@[simp, grind =] theorem homogLength_one {M : Type*} [Monoid M] [IsHomogeneouslyFG M] :
    homogLength (1 : M) = 0 :=
  (isHomogeneouslyFG_iff_exists_finset_length.mp
    ‹IsHomogeneouslyFG M›).choose_spec.choose_spec.2.1

/-- The canonical length function on a homogeneously finitely generated monoid is additive under
multiplication. -/
@[simp, grind =] theorem homogLength_mul {M : Type*} [Monoid M] [IsHomogeneouslyFG M] (a b : M) :
    homogLength (a * b) = homogLength a + homogLength b :=
  (isHomogeneouslyFG_iff_exists_finset_length.mp
    ‹IsHomogeneouslyFG M›).choose_spec.choose_spec.2.2.1 a b

/-- Canonical length of a power `a ^ n` in a homogeneously finitely generated monoid. -/
@[simp, grind =] theorem homogLength_pow {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    (a : M) (n : ℕ) : homogLength (a ^ n) = n * homogLength a := by
  induction n with | zero => simp | succ k ih => rw [pow_succ, homogLength_mul, ih, Nat.succ_mul]

/-- An element of a homogeneously finitely generated monoid has length `0` iff it equals `1`. -/
theorem homogLength_eq_zero_iff {M : Type*} [Monoid M] [IsHomogeneouslyFG M] (x : M) :
    homogLength x = 0 ↔ x = 1 := by
  have hex := isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›
  rcases hex.choose_spec.choose_spec with ⟨hgen₀, h1₀, hadd₀, hS₀⟩
  exact additive_length_eq_zero_iff hgen₀ _ h1₀ hadd₀ (fun s hs ↦ hS₀ s hs) x

/-- Every homogeneously finitely generated monoid has no nontrivial unit. -/
theorem IsHomogeneouslyFG.hasNoNontrivialUnit {M : Type*} [Monoid M] [IsHomogeneouslyFG M] :
    _root_.Monoid.HasNoNontrivialUnit M :=
  _root_.Monoid.hasNoNontrivialUnit_of_length homogLength homogLength_mul homogLength_eq_zero_iff

end PaperLib.Monoid

namespace PaperLib.MulEquiv

/-- Monoid isomorphisms preserve the canonical additive length. -/
@[simp, grind =] theorem map_homogLength {M N : Type*} [Monoid M] [Monoid N]
    [PaperLib.Monoid.IsHomogeneouslyFG M] [PaperLib.Monoid.IsHomogeneouslyFG N]
    (e : M ≃* N) (x : M) :
    PaperLib.Monoid.homogLength (e x) = PaperLib.Monoid.homogLength x := by
  have hex := PaperLib.Monoid.isHomogeneouslyFG_iff_exists_finset_length.mp
    ‹PaperLib.Monoid.IsHomogeneouslyFG M›
  rcases hex.choose_spec.choose_spec with ⟨hgenM, h1M, haddM, hSM⟩
  have hℓ : ∀ t : M, PaperLib.Monoid.homogLength t = hex.choose_spec.choose t :=
    PaperLib.Monoid.homogLength_eq_of_additive_length hgenM _ h1M haddM (fun s hs ↦ hSM s hs)
  have hgenN : Submonoid.closure (e '' (hex.choose : Set M)) = ⊤ := by
    rw [← MonoidHom.map_mclosure, hgenM, Submonoid.eq_top_iff']
    intro y; obtain ⟨z, rfl⟩ := e.surjective y; exact ⟨z, trivial, rfl⟩
  have heq : ∀ y : N, PaperLib.Monoid.homogLength y = PaperLib.Monoid.homogLength (e.symm y) :=
    PaperLib.Monoid.homogLength_eq_of_additive_length hgenN
      (fun y ↦ PaperLib.Monoid.homogLength (e.symm y))
      (by simp) (fun _ _ ↦ by simp) fun s hs ↦ by
        rcases hs with ⟨t, ht, rfl⟩; rw [e.symm_apply_apply, hℓ t]; exact hSM t ht
  simpa using heq (e x)

end PaperLib.MulEquiv

namespace PaperLib.PresentedMonoid

/-- On a homogeneously presented monoid satisfying `PaperLib.Monoid.IsHomogeneouslyFG`,
`PaperLib.Monoid.homogLength` agrees with `PaperLib.PresentedMonoid.homogLength`. -/
theorem monoidHomogLength_eq {α : Type*}
    {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h : PaperLib.FreeMonoid.IsHomogeneousRel rels)
    [PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid rels)] (x : PresentedMonoid rels) :
    PaperLib.Monoid.homogLength x = PaperLib.PresentedMonoid.homogLength h x :=
  PaperLib.Monoid.homogLength_eq_of_additive_length (_root_.PresentedMonoid.closure_range_of rels)
    (PaperLib.PresentedMonoid.homogLength h) (PaperLib.PresentedMonoid.homogLength_one h)
    (PaperLib.PresentedMonoid.homogLength_mul h)
    (fun _ hs ↦ by rcases hs with ⟨a, rfl⟩; exact PaperLib.PresentedMonoid.homogLength_of h a) x

end PaperLib.PresentedMonoid

namespace PaperLib.Monoid

/-- Each homogeneous degree `{x : M // homogLength x = n}` in a homogeneously finitely generated
monoid is finite. -/
theorem IsHomogeneouslyFG.finite_homogLength_eq {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    (n : ℕ) : Finite {x : M // homogLength x = n} := by
  rcases (isHomogeneouslyFG_iff.mp ‹IsHomogeneouslyFG M›) with ⟨S, _, rels, hrel, ⟨e⟩⟩
  have : IsHomogeneouslyFG (PresentedMonoid rels) :=
    PaperLib.PresentedMonoid.isHomogeneouslyFG hrel
  have : Finite {y : PresentedMonoid rels // PaperLib.PresentedMonoid.homogLength hrel y = n} :=
    PaperLib.PresentedMonoid.finite_homogLength_eq hrel n
  let eqv : {x : M // homogLength x = n} ≃
      {y : PresentedMonoid rels // PaperLib.PresentedMonoid.homogLength hrel y = n} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
        rw [← PaperLib.PresentedMonoid.monoidHomogLength_eq hrel,
          PaperLib.MulEquiv.map_homogLength e x, hx]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        rw [← PaperLib.MulEquiv.map_homogLength e (e.symm y), e.apply_symm_apply,
          PaperLib.PresentedMonoid.monoidHomogLength_eq hrel, hy]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  exact Finite.of_equiv _ eqv.symm

/-- Every length ball `{x : M // homogLength x ≤ n}` in a homogeneously finitely generated monoid
is finite. -/
theorem IsHomogeneouslyFG.finite_homogLength_le {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    (n : ℕ) : Finite {x : M // homogLength x ≤ n} := by
  have : ∀ k : Fin (n + 1), Finite {x : M // homogLength x = k.1} :=
    fun k ↦ IsHomogeneouslyFG.finite_homogLength_eq k.1
  let g : (Σ k : Fin (n + 1), {x : M // homogLength x = k.1}) →
      {x : M // homogLength x ≤ n} :=
    fun ⟨k, x, hx⟩ ↦ ⟨x, hx ▸ Nat.le_of_lt_succ k.2⟩
  exact Finite.of_surjective g fun ⟨x, hx⟩ ↦
    ⟨⟨⟨homogLength x, Nat.lt_succ_of_le hx⟩, ⟨x, rfl⟩⟩, rfl⟩

/-- The canonical finite generating set of atoms `{x : M | homogLength x = 1}` of a homogeneously
finitely generated monoid. -/
@[expose] noncomputable def homogAtoms (M : Type*) [Monoid M] [IsHomogeneouslyFG M] : Finset M :=
  (@Set.toFinite M {x : M | homogLength x = 1}
    (IsHomogeneouslyFG.finite_homogLength_eq (M := M) 1)).toFinset

/-- Definitional unfolding of `PaperLib.Monoid.homogAtoms`. -/
theorem homogAtoms_def (M : Type*) [Monoid M] [IsHomogeneouslyFG M] :
    homogAtoms M = (@Set.toFinite M {x : M | homogLength x = 1}
      (IsHomogeneouslyFG.finite_homogLength_eq (M := M) 1)).toFinset := rfl

/-- Membership characterization for `PaperLib.Monoid.homogAtoms`. -/
@[simp, grind =] theorem mem_homogAtoms_iff {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    (x : M) : x ∈ homogAtoms M ↔ homogLength x = 1 := Set.Finite.mem_toFinset _

/-- Every generating set of length-`1` elements in a homogeneously finitely generated monoid
coincides with `PaperLib.Monoid.homogAtoms M`. -/
theorem homogAtoms_eq_of_isGenerating {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    {S : Finset M} (hgen : Submonoid.closure (S : Set M) = ⊤)
    (h1 : ∀ s ∈ S, homogLength s = 1) : S = homogAtoms M := by
  ext x; rw [mem_homogAtoms_iff]; refine ⟨fun hx ↦ h1 x hx, fun hx ↦ ?_⟩
  have hmem : x ∈ Submonoid.closure (S : Set M) := hgen ▸ Submonoid.mem_top x
  induction hmem using Submonoid.closure_induction with
  | mem s hs => exact hs
  | one => simp at hx
  | mul a b _ _ iha ihb =>
    rw [homogLength_mul] at hx
    rcases (by omega : (homogLength a = 0 ∧ homogLength b = 1) ∨
        (homogLength a = 1 ∧ homogLength b = 0)) with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · rw [(homogLength_eq_zero_iff a).mp ha0, one_mul]; exact ihb hb1
    · rw [(homogLength_eq_zero_iff b).mp hb0, mul_one]; exact iha ha1

/-- The finite set `PaperLib.Monoid.homogAtoms M` generates `M` as a submonoid. -/
@[simp] theorem closure_homogAtoms_eq_top {M : Type*} [Monoid M] [IsHomogeneouslyFG M] :
    Submonoid.closure (homogAtoms M : Set M) = ⊤ := by
  have hex := isHomogeneouslyFG_iff_exists_finset_length.mp ‹IsHomogeneouslyFG M›
  rcases hex.choose_spec.choose_spec with ⟨hgen₀, h1₀, hadd₀, hS₀⟩
  have heq : hex.choose = homogAtoms M := homogAtoms_eq_of_isGenerating hgen₀ fun s hs ↦ by
    rw [homogLength_eq_of_additive_length hgen₀ _ h1₀ hadd₀ (fun t ht ↦ hS₀ t ht)]; exact hS₀ s hs
  rwa [← heq]

/-- Canonical homogeneous length coincides with `Monoid.wordLength` over
`PaperLib.Monoid.homogAtoms M`. -/
theorem homogLength_eq_wordLength_homogAtoms {M : Type*} [Monoid M] [IsHomogeneouslyFG M]
    (x : M) : _root_.Monoid.wordLength (Subtype.val : homogAtoms M → M) x = homogLength x := by
  have hrep : ∃ w : List (homogAtoms M),
      _root_.Monoid.IsWordRep (Subtype.val : homogAtoms M → M) w x :=
    (_root_.Monoid.mem_closure_range_iff_exists_isWordRep _ x).mp
      (by rw [Subtype.range_coe, closure_homogAtoms_eq_top]; exact Submonoid.mem_top x)
  exact _root_.Monoid.wordLength_eq_of_additive_length hrep homogLength homogLength_one
    homogLength_mul (fun s ↦ (mem_homogAtoms_iff s.1).mp s.2)
end PaperLib.Monoid
end CanonicalHomogLength

section DivisibilityCovers
namespace PaperLib.Monoid
open _root_.Monoid
variable {M : Type*} [Monoid M]

/-- Left-divisibility covering relation `x ⋖_L y`: `x` strictly left-divides `y` with no
intermediate element strictly between `x` and `y` in `LeftDvd`. -/
@[expose] def LeftCovBy (x y : M) : Prop :=
  LeftDvd x y ∧ x ≠ y ∧ ∀ z : M, LeftDvd x z → LeftDvd z y → z = x ∨ z = y

/-- Unfolding characterization of `PaperLib.Monoid.LeftCovBy`. -/
@[grind =] theorem leftCovBy_iff (x y : M) :
    LeftCovBy x y ↔ LeftDvd x y ∧ x ≠ y ∧ ∀ z : M, LeftDvd x z → LeftDvd z y → z = x ∨ z = y :=
  Iff.rfl

/-- An element `x` of a monoid is a left atom if `x ≠ 1` and its only left divisors are `1` and
`x`. -/
@[expose] def IsLeftAtom (x : M) : Prop := x ≠ 1 ∧ ∀ z : M, LeftDvd z x → z = 1 ∨ z = x

/-- Unfolding characterization of `PaperLib.Monoid.IsLeftAtom`. -/
@[grind =] theorem isLeftAtom_iff (x : M) :
    IsLeftAtom x ↔ x ≠ 1 ∧ ∀ z : M, LeftDvd z x → z = 1 ∨ z = x := Iff.rfl

/-- `1` is covered by `x` in left divisibility if and only if `x` is a left atom. -/
theorem leftCovBy_one_iff_isLeftAtom (x : M) : LeftCovBy (1 : M) x ↔ IsLeftAtom x := by
  simp only [leftCovBy_iff, isLeftAtom_iff, one_leftDvd, true_and, ne_comm]
  exact ⟨fun ⟨hx, hz⟩ ↦ ⟨hx, fun z hzx ↦ hz z trivial hzx⟩,
    fun ⟨hx, hz⟩ ↦ ⟨hx, fun z _ hzx ↦ hz z hzx⟩⟩

/-- In a homogeneously finitely generated monoid, left divisibility is antisymmetric. -/
theorem leftDvd_antisymm_of_isHomogeneouslyFG [IsHomogeneouslyFG M] {x y : M}
    (hxy : LeftDvd x y) (hyx : LeftDvd y x) : x = y := by
  rcases hxy with ⟨u, rfl⟩; rcases hyx with ⟨v, hv⟩
  have hlen : homogLength x = homogLength x + homogLength u + homogLength v := by
    conv_lhs => rw [hv, homogLength_mul, homogLength_mul]
  rw [(homogLength_eq_zero_iff u).mp (by omega), mul_one]

/-- Every non-identity element of a homogeneously finitely generated monoid has a length-`1`
left divisor. -/
theorem exists_homogLength_one_leftDvd [IsHomogeneouslyFG M] {x : M} (hx : x ≠ 1) :
    ∃ s : M, homogLength s = 1 ∧ LeftDvd s x := by
  have hmem : x ∈ Submonoid.closure (homogAtoms M : Set M) :=
    closure_homogAtoms_eq_top (M := M) ▸ Submonoid.mem_top x
  induction hmem using Submonoid.closure_induction with
  | mem s hs => exact ⟨s, (mem_homogAtoms_iff s).mp hs, leftDvd_refl s⟩
  | one => exact (hx rfl).elim
  | mul a b _ _ iha ihb =>
    by_cases ha1 : a = 1
    · subst ha1; rw [one_mul] at hx ⊢; exact ihb hx
    · rcases iha ha1 with ⟨s, hs1, hsa⟩; exact ⟨s, hs1, hsa.mul_right b⟩

/-- In a homogeneously finitely generated monoid, `y` covers `x` in `LeftDvd` if and only if
`y = x * s` for some element `s` of homogeneous length `1`. -/
theorem leftCovBy_iff_exists_homogLength_eq_one [IsHomogeneouslyFG M] (x y : M) :
    LeftCovBy x y ↔ ∃ s : M, homogLength s = 1 ∧ y = x * s := by
  constructor
  · rintro ⟨⟨w, rfl⟩, hne, hcov⟩
    obtain ⟨s, hs1, v, hw⟩ :=
      exists_homogLength_one_leftDvd (x := w) fun h ↦ hne (by rw [h, mul_one])
    subst hw; refine ⟨s, hs1, ?_⟩
    rcases hcov (x * s) (leftDvd_mul_right x s) ⟨v, (mul_assoc x s v).symm⟩ with h | h
    · have hlen := congr_arg homogLength h; rw [homogLength_mul, hs1] at hlen; omega
    · exact h.symm
  · rintro ⟨s, hs1, rfl⟩
    refine ⟨leftDvd_mul_right x s, fun h ↦ ?_, fun z hxz hzy ↦ ?_⟩
    · have hlen := congr_arg homogLength h; rw [homogLength_mul, hs1] at hlen; omega
    · rcases hxz with ⟨u, rfl⟩; rcases hzy with ⟨v, hv⟩
      have hlen := congr_arg homogLength hv; simp only [homogLength_mul, hs1] at hlen
      rcases (by omega : homogLength u = 0 ∨ homogLength v = 0) with hu0 | hv0
      · exact Or.inl (by rw [(homogLength_eq_zero_iff u).mp hu0, mul_one])
      · exact Or.inr (by rw [hv, (homogLength_eq_zero_iff v).mp hv0, mul_one])

/-- Covering in `LeftDvd` in terms of `PaperLib.Monoid.homogAtoms M`. -/
theorem leftCovBy_iff_exists_mem_homogAtoms [IsHomogeneouslyFG M] (x y : M) :
    LeftCovBy x y ↔ ∃ s ∈ homogAtoms M, y = x * s := by
  simp only [leftCovBy_iff_exists_homogLength_eq_one, mem_homogAtoms_iff]

/-- In a homogeneously finitely generated monoid, `x` has homogeneous length `1` if and only if
`x` is a left atom in `LeftDvd`. -/
theorem homogLength_eq_one_iff_isLeftAtom [IsHomogeneouslyFG M] (x : M) :
    homogLength x = 1 ↔ IsLeftAtom x := by
  rw [← leftCovBy_one_iff_isLeftAtom, leftCovBy_iff_exists_homogLength_eq_one]
  exact ⟨fun hx ↦ ⟨x, hx, (one_mul x).symm⟩, fun ⟨_, hs1, h⟩ ↦ by simpa [h] using hs1⟩

/-- In a homogeneously finitely generated monoid, left atoms coincide with multiplicative
irreducible non-identity elements. -/
theorem isLeftAtom_iff_irreducible [IsHomogeneouslyFG M] (x : M) :
    IsLeftAtom x ↔ x ≠ 1 ∧ ∀ a b : M, x = a * b → a = 1 ∨ b = 1 := by
  rw [← homogLength_eq_one_iff_isLeftAtom]
  refine ⟨fun hx ↦ ⟨fun h1 ↦ by simp [h1] at hx, fun a b hab ↦ ?_⟩, fun ⟨hx1, hirr⟩ ↦ ?_⟩
  · have hlen := congr_arg homogLength hab; rw [hx, homogLength_mul] at hlen
    rcases (by omega : homogLength a = 0 ∨ homogLength b = 0) with h | h
    · exact Or.inl ((homogLength_eq_zero_iff a).mp h)
    · exact Or.inr ((homogLength_eq_zero_iff b).mp h)
  · obtain ⟨s, hs1, b, rfl⟩ := exists_homogLength_one_leftDvd hx1
    rcases hirr s b rfl with rfl | rfl
    · simp at hs1
    · simpa [mul_one] using hs1

/-- In a homogeneously finitely generated monoid, left atoms coincide with minimal non-identity
elements under `LeftDvd`. -/
theorem isLeftAtom_iff_minimal [IsHomogeneouslyFG M] (x : M) :
    IsLeftAtom x ↔ x ≠ 1 ∧ ∀ z : M, z ≠ 1 → LeftDvd z x → LeftDvd x z := by
  refine ⟨fun ⟨hx1, hz⟩ ↦ ⟨hx1, fun z hz1 hzx ↦ ?_⟩, fun ⟨hx1, hmin⟩ ↦ ⟨hx1, fun z hzx ↦ ?_⟩⟩
  · rcases hz z hzx with rfl | rfl
    · exact (hz1 rfl).elim
    · exact leftDvd_refl z
  · by_cases hz1 : z = 1
    · exact Or.inl hz1
    · exact Or.inr (leftDvd_antisymm_of_isHomogeneouslyFG hzx (hmin z hz1 hzx))

/-- In a left-cancellative homogeneously finitely generated monoid, left multiplication reflects
and preserves left-divisibility covers. -/
theorem leftCovBy_mul_left_iff [IsHomogeneouslyFG M] [IsLeftCancelMul M] (x y z : M) :
    LeftCovBy (x * y) (x * z) ↔ LeftCovBy y z := by
  simp only [leftCovBy_iff_exists_homogLength_eq_one, mul_assoc, mul_left_cancel_iff]
end PaperLib.Monoid
end DivisibilityCovers

section UniqueHeadLeftCancel
namespace PaperLib.PresentedMonoid
open _root_.PresentedMonoid

private def HasHeadRel {α : Type*} (rels : FreeMonoid α → FreeMonoid α → Prop)
    (s : α) (w : FreeMonoid α) : Prop :=
  ∃ u : FreeMonoid α, rels (FreeMonoid.of s * w) u ∨ rels u (FreeMonoid.of s * w)

private lemma eq_of_of_mul_eq_of_mul {α : Type*} {s₁ s₂ : α} {t₁ t₂ : FreeMonoid α}
    (h : FreeMonoid.of s₁ * t₁ = FreeMonoid.of s₂ * t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have hl := congr_arg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at hl
  exact ⟨hl.1, FreeMonoid.ext hl.2⟩

private def CancelInv {α : Type*} (rels : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) : Prop :=
  ∀ s t s' t', u = FreeMonoid.of s * t → v = FreeMonoid.of s' * t' →
    (s = s' ∧ PaperLib.FreeMonoid.ThueEquiv rels t t') ∨
      (∃ w₁ w₂ q₁ q₂, HasHeadRel rels s w₁ ∧ HasHeadRel rels s' w₂ ∧
        PaperLib.FreeMonoid.ThueEquiv rels t (w₁ * q₁) ∧
        PaperLib.FreeMonoid.ThueEquiv rels q₁ q₂ ∧
        PaperLib.FreeMonoid.ThueEquiv rels (w₂ * q₂) t')

private lemma cancelInv_refl {α : Type*} (rels : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : CancelInv rels u u := by
  intro s t s' t' h₁ h₂
  rcases eq_of_of_mul_eq_of_mul (h₁.symm.trans h₂) with ⟨rfl, rfl⟩
  exact Or.inl ⟨rfl, PaperLib.FreeMonoid.ThueEquiv.refl t⟩

private lemma cancelInv_symm {α : Type*} {rels : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : CancelInv rels u v) : CancelInv rels v u := by
  intro s t s' t' h₁ h₂
  rcases h s' t' s t h₂ h₁ with ⟨rfl, hts⟩ | ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, h1, hq, h2⟩
  · exact Or.inl ⟨rfl, hts.symm⟩
  · exact Or.inr ⟨w₂, w₁, q₂, q₁, hw₂, hw₁, h2.symm, hq.symm, h1.symm⟩

private lemma cancelInv_of_rewriteStep {α : Type*}
    {rels : FreeMonoid α → FreeMonoid α → Prop} (h_hom : PaperLib.FreeMonoid.IsHomogeneousRel rels)
    {u v : FreeMonoid α} (hstep : PaperLib.FreeMonoid.RewriteStep rels u v) :
    CancelInv rels u v := by
  intro s t s' t' hu hv
  rcases (PaperLib.FreeMonoid.rewriteStep_iff.mp hstep) with ⟨p, q, l, r, hlr, rfl, rfl⟩
  cases p using FreeMonoid.mulCasesOn with
  | one =>
    rw [one_mul] at hu hv
    cases l using FreeMonoid.mulCasesOn with
    | one =>
      have hr0 : r.toList.length = 0 := by simpa using (h_hom hlr).symm
      have hr1 : r = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hr0)
      rw [hr1, one_mul] at hv; rw [one_mul] at hu
      rcases eq_of_of_mul_eq_of_mul (hu.symm.trans hv) with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, PaperLib.FreeMonoid.ThueEquiv.refl t⟩
    | of_mul a w =>
      cases r using FreeMonoid.mulCasesOn with
      | one =>
        have hl0 := h_hom hlr
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_one,
          List.length_nil, List.length_append, List.length_singleton] at hl0; omega
      | of_mul b w' =>
        rw [mul_assoc] at hu hv
        rcases eq_of_of_mul_eq_of_mul hu with ⟨rfl, rfl⟩
        rcases eq_of_of_mul_eq_of_mul hv with ⟨rfl, rfl⟩
        exact Or.inr ⟨w, w', q, q, ⟨_, Or.inl hlr⟩, ⟨_, Or.inr hlr⟩,
          PaperLib.FreeMonoid.ThueEquiv.refl _, PaperLib.FreeMonoid.ThueEquiv.refl _,
          PaperLib.FreeMonoid.ThueEquiv.refl _⟩
  | of_mul a p' =>
    simp only [mul_assoc] at hu hv
    rcases eq_of_of_mul_eq_of_mul hu with ⟨rfl, rfl⟩
    rcases eq_of_of_mul_eq_of_mul hv with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, PaperLib.FreeMonoid.ThueEquiv.of_rewriteStep
      (PaperLib.FreeMonoid.rewriteStep_iff.mpr ⟨p', q, l, r, hlr, by simp only [mul_assoc],
        by simp only [mul_assoc]⟩)⟩

private lemma cancelInv_trans {α : Type*}
    {rels : FreeMonoid α → FreeMonoid α → Prop} (h_hom : PaperLib.FreeMonoid.IsHomogeneousRel rels)
    (h_uniq : ∀ s : α, ∀ w₁ w₂ : FreeMonoid α,
      HasHeadRel rels s w₁ → HasHeadRel rels s w₂ → w₁ = w₂)
    {n : ℕ}
    (ih : ∀ {a b c : FreeMonoid α}, (a * b).toList.length < n →
      PaperLib.FreeMonoid.ThueEquiv rels (a * b) (a * c) →
      PaperLib.FreeMonoid.ThueEquiv rels b c)
    {x y z : FreeMonoid α} (hy_len : y.toList.length = n) (hn : 1 ≤ n)
    (hxy : CancelInv rels x y) (hyz : CancelInv rels y z) : CancelInv rels x z := by
  intro sx tx sz tz hx hz
  cases y using FreeMonoid.mulCasesOn with
  | one => simp only [FreeMonoid.toList_one, List.length_nil] at hy_len; omega
  | of_mul sy ty =>
    have hty_len : ty.toList.length + 1 = n := by
      simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of, Nat.add_comm] using hy_len
    rcases hxy sx tx sy ty hx rfl with ⟨rfl, htxy⟩ | ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, ht1, hq12, ht2⟩
    · rcases hyz sx ty sz tz rfl hz with
        ⟨rfl, htyz⟩ | ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, ht1, hq12, ht2⟩
      · exact Or.inl ⟨rfl, htxy.trans htyz⟩
      · exact Or.inr ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, htxy.trans ht1, hq12, ht2⟩
    · rcases hyz sy ty sz tz rfl hz with
        ⟨rfl, htyz⟩ | ⟨w₂', w₃, q₃, q₄, hw₂', hw₃, ht3, hq34, ht4⟩
      · exact Or.inr ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, ht1, hq12, ht2.trans htyz⟩
      · have hw_eq : w₂' = w₂ := h_uniq sy w₂' w₂ hw₂' hw₂; rw [hw_eq] at ht3
        have hlen_wq : (w₂ * q₂).toList.length < n := by
          have hl := PaperLib.FreeMonoid.ThueEquiv.length_eq ht2 h_hom; omega
        exact Or.inr ⟨w₁, w₃, q₁, q₄, hw₁, hw₃, ht1,
          hq12.trans ((ih hlen_wq (ht2.trans ht3)).trans hq34), ht4⟩

private lemma thueEquiv_left_cancel_aux {α : Type*}
    {rels : FreeMonoid α → FreeMonoid α → Prop} (h_hom : PaperLib.FreeMonoid.IsHomogeneousRel rels)
    (h_uniq : ∀ s : α, ∀ w₁ w₂ : FreeMonoid α,
      HasHeadRel rels s w₁ → HasHeadRel rels s w₂ → w₁ = w₂) :
    ∀ n : ℕ, ∀ {a b c : FreeMonoid α}, (a * b).toList.length = n →
      PaperLib.FreeMonoid.ThueEquiv rels (a * b) (a * c) →
      PaperLib.FreeMonoid.ThueEquiv rels b c := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c hlen heqv; cases a using FreeMonoid.mulCasesOn with
    | one => simpa only [one_mul] using heqv
    | of_mul s a' =>
      have hn : 1 ≤ n := by
        simp only [← hlen, mul_assoc, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.length_append, List.length_singleton]; omega
      have hsub : ∀ {u v : FreeMonoid α}, PaperLib.FreeMonoid.ThueEquiv rels u v →
          u.toList.length = n → CancelInv rels u v := by
        intro u v huv hu; rw [PaperLib.FreeMonoid.thueEquiv_iff_eqvGen] at huv; revert hu
        induction huv with
        | rel _ _ hs => intro _; exact cancelInv_of_rewriteStep h_hom hs
        | refl x => intro _; exact cancelInv_refl rels x
        | symm x y hxy ihs =>
          intro hy
          exact cancelInv_symm (ihs (by
            rw [← hy, PaperLib.FreeMonoid.ThueEquiv.length_eq
              (PaperLib.FreeMonoid.thueEquiv_iff_eqvGen.mpr hxy) h_hom]))
        | trans x y z hxy _ ih₁ ih₂ =>
          intro hx
          have hy : y.toList.length = n := by
            rw [← hx, PaperLib.FreeMonoid.ThueEquiv.length_eq
              (PaperLib.FreeMonoid.thueEquiv_iff_eqvGen.mpr hxy) h_hom]
          exact cancelInv_trans h_hom h_uniq (fun {a₀ b₀ c₀} hm ↦ ih _ hm rfl)
            hy hn (ih₁ hx) (ih₂ hy)
      have hbc' : PaperLib.FreeMonoid.ThueEquiv rels (a' * b) (a' * c) := by
        rcases hsub heqv hlen s (a' * b) s (a' * c) (mul_assoc _ _ _) (mul_assoc _ _ _) with
          ⟨_, h⟩ | ⟨w₁, w₂, q₁, q₂, hw₁, hw₂, h1, hq, h2⟩
        · exact h
        · have hw_eq : w₂ = w₁ := h_uniq s w₂ w₁ hw₂ hw₁; rw [hw_eq] at h2
          exact h1.trans (((PaperLib.FreeMonoid.ThueEquiv.refl w₁).mul hq).trans h2)
      have hlen' : (a' * b).toList.length < n := by
        simp only [← hlen, mul_assoc, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.length_append, List.length_singleton]; omega
      exact ih _ hlen' rfl hbc'

/-- **Hopkins–Lewis unique-initial-letter left-cancellation criterion**: if `rels` is homogeneous
and each letter `s : α` appears as the initial letter of at most one word `FreeMonoid.of s * w`
involved in `rels`, then `PresentedMonoid rels` is left cancellative. -/
theorem isLeftCancelMul_of_unique_head_rel {α : Type*}
    {rels : FreeMonoid α → FreeMonoid α → Prop}
    (h_hom : PaperLib.FreeMonoid.IsHomogeneousRel rels)
    (h_uniq : ∀ s : α, ∀ w₁ w₂ : FreeMonoid α,
      (∃ u, rels (FreeMonoid.of s * w₁) u ∨ rels u (FreeMonoid.of s * w₁)) →
      (∃ v, rels (FreeMonoid.of s * w₂) v ∨ rels v (FreeMonoid.of s * w₂)) → w₁ = w₂) :
    IsLeftCancelMul (PresentedMonoid rels) := by
  refine ⟨fun x y z hxyz ↦ ?_⟩
  induction x using _root_.PresentedMonoid.inductionOn with | _ a =>
  induction y using _root_.PresentedMonoid.inductionOn with | _ b =>
  induction z using _root_.PresentedMonoid.inductionOn with | _ c =>
  change mk rels a * mk rels b = mk rels a * mk rels c at hxyz
  rw [← map_mul, ← map_mul, PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv] at hxyz
  exact PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mpr
    (thueEquiv_left_cancel_aux h_hom h_uniq _ rfl hxyz)

end PaperLib.PresentedMonoid
end UniqueHeadLeftCancel

section Witnesses
namespace PaperLib.FreeMonoid
open _root_.FreeMonoid

/-- Commutation relation `s₀ s₁ = s₁ s₀` on `FreeMonoid (Fin 2)`. -/
@[expose] def commFin2Rel (u v : FreeMonoid (Fin 2)) : Prop :=
  u = of 0 * of 1 ∧ v = of 1 * of 0

/-- Definitional unfolding of `PaperLib.FreeMonoid.commFin2Rel`. -/
theorem commFin2Rel_def (u v : FreeMonoid (Fin 2)) :
    commFin2Rel u v = (u = of 0 * of 1 ∧ v = of 1 * of 0) := rfl

/-- Characterization of `PaperLib.FreeMonoid.commFin2Rel`. -/
@[grind =] theorem commFin2Rel_iff {u v : FreeMonoid (Fin 2)} :
    commFin2Rel u v ↔ u = of 0 * of 1 ∧ v = of 1 * of 0 := Iff.rfl

/-- `PaperLib.FreeMonoid.commFin2Rel` is homogeneous of word length `2`. -/
theorem isHomogeneousRel_commFin2Rel : IsHomogeneousRel commFin2Rel := by
  rintro _ _ ⟨rfl, rfl⟩; simp

/-- Non-cancellative homogeneous relation `a² = b a`, `a b = b a` on `FreeMonoid (Fin 2)`. -/
@[expose] def nonCancelFin2Rel (u v : FreeMonoid (Fin 2)) : Prop :=
  (u = of 0 * of 0 ∧ v = of 1 * of 0) ∨ (u = of 0 * of 1 ∧ v = of 1 * of 0)

/-- Definitional unfolding of `PaperLib.FreeMonoid.nonCancelFin2Rel`. -/
theorem nonCancelFin2Rel_def (u v : FreeMonoid (Fin 2)) :
    nonCancelFin2Rel u v =
      ((u = of 0 * of 0 ∧ v = of 1 * of 0) ∨ (u = of 0 * of 1 ∧ v = of 1 * of 0)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.nonCancelFin2Rel`. -/
@[grind =] theorem nonCancelFin2Rel_iff {u v : FreeMonoid (Fin 2)} :
    nonCancelFin2Rel u v ↔
      (u = of 0 * of 0 ∧ v = of 1 * of 0) ∨ (u = of 0 * of 1 ∧ v = of 1 * of 0) := Iff.rfl

/-- `PaperLib.FreeMonoid.nonCancelFin2Rel` is homogeneous of word length `2`. -/
theorem isHomogeneousRel_nonCancelFin2Rel : IsHomogeneousRel nonCancelFin2Rel := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end PaperLib.FreeMonoid

namespace PaperLib.PresentedMonoid
open _root_.PresentedMonoid

private theorem freeMonoid_fin2_witness :
    PaperLib.Monoid.IsHomogeneouslyFG (FreeMonoid (Fin 2)) ∧
      IsLeftCancelMul (FreeMonoid (Fin 2)) ∧ Nontrivial (FreeMonoid (Fin 2)) :=
  ⟨inferInstance, inferInstance, ⟨⟨1, FreeMonoid.of 0, FreeMonoid.one_ne_of 0⟩⟩⟩

private theorem presentedMonoid_bot_fin2_witness :
    PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid (α := Fin 2) (fun _ _ ↦ False)) ∧
      IsLeftCancelMul (PresentedMonoid (α := Fin 2) (fun _ _ ↦ False)) ∧
      Nontrivial (PresentedMonoid (α := Fin 2) (fun _ _ ↦ False)) := by
  refine ⟨isHomogeneouslyFG PaperLib.FreeMonoid.isHomogeneousRel_bot,
    isLeftCancelMul_of_unique_head_rel PaperLib.FreeMonoid.isHomogeneousRel_bot ?_, ?_⟩
  · rintro _ _ _ ⟨_, h | h⟩ <;> exact h.elim
  · refine ⟨1, of _ 0, fun h ↦ ?_⟩
    have hlen := congr_arg (homogLength PaperLib.FreeMonoid.isHomogeneousRel_bot) h; simp at hlen

private lemma commFin2Rel_head_eq {s : Fin 2} {w : FreeMonoid (Fin 2)}
    (h : ∃ u, PaperLib.FreeMonoid.commFin2Rel (FreeMonoid.of s * w) u ∨
      PaperLib.FreeMonoid.commFin2Rel u (FreeMonoid.of s * w)) :
    (s = 0 ∧ w = FreeMonoid.of 1) ∨ (s = 1 ∧ w = FreeMonoid.of 0) := by
  rcases h with ⟨u, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · have hl := congr_arg FreeMonoid.toList h1
    match s with
    | ⟨0, _⟩ =>
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl; exact Or.inl ⟨rfl, FreeMonoid.ext hl.2⟩
    | ⟨1, _⟩ => simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
  · have hl := congr_arg FreeMonoid.toList h2
    match s with
    | ⟨0, _⟩ => simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
    | ⟨1, _⟩ =>
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl; exact Or.inr ⟨rfl, FreeMonoid.ext hl.2⟩

/-- Positive witness: the commutative presentation `⟨s₀, s₁ | s₀ s₁ = s₁ s₀⟩` is left-cancellative
by the unique-initial-letter criterion. -/
theorem isLeftCancelMul_commFin2Rel :
    IsLeftCancelMul (PresentedMonoid PaperLib.FreeMonoid.commFin2Rel) := by
  refine isLeftCancelMul_of_unique_head_rel PaperLib.FreeMonoid.isHomogeneousRel_commFin2Rel ?_
  intro s w₁ w₂ hw₁ hw₂
  rcases commFin2Rel_head_eq hw₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases commFin2Rel_head_eq hw₂ with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;>
    first | rfl | exact absurd hs (by decide)

private theorem commFin2Rel_witness :
    PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid PaperLib.FreeMonoid.commFin2Rel) ∧
      IsLeftCancelMul (PresentedMonoid PaperLib.FreeMonoid.commFin2Rel) ∧
      Nontrivial (PresentedMonoid PaperLib.FreeMonoid.commFin2Rel) ∧
      of PaperLib.FreeMonoid.commFin2Rel 0 ≠ of PaperLib.FreeMonoid.commFin2Rel 1 := by
  refine ⟨isHomogeneouslyFG PaperLib.FreeMonoid.isHomogeneousRel_commFin2Rel,
    isLeftCancelMul_commFin2Rel, ⟨⟨1, of _ 0, fun h ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · have hlen := congr_arg (homogLength PaperLib.FreeMonoid.isHomogeneousRel_commFin2Rel) h
    simp at hlen
  · let φ : PresentedMonoid PaperLib.FreeMonoid.commFin2Rel →*
        Multiplicative ℕ × Multiplicative ℕ :=
      lift _root_.Monoid.natProdGen fun u v huv ↦ by
        rcases (PaperLib.FreeMonoid.commFin2Rel_iff.mp huv) with ⟨rfl, rfl⟩
        simp only [map_mul, FreeMonoid.lift_eval_of, _root_.Monoid.natProdGen_zero,
          _root_.Monoid.natProdGen_one]
        ext <;> simp
    have h01 := congr_arg φ h
    simp only [φ, lift_of, _root_.Monoid.natProdGen_zero, _root_.Monoid.natProdGen_one] at h01
    have hf := congr_arg (Multiplicative.toAdd ∘ Prod.fst) h01; simp at hf

/-- Negative example: `PresentedMonoid PaperLib.FreeMonoid.nonCancelFin2Rel` is homogeneously
finitely generated and nontrivial, yet fails left cancellation (`of 0 * of 0 = of 0 * of 1` while
`of 0 ≠ of 1`). -/
theorem not_isLeftCancelMul_nonCancelFin2Rel :
    PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid PaperLib.FreeMonoid.nonCancelFin2Rel) ∧
      Nontrivial (PresentedMonoid PaperLib.FreeMonoid.nonCancelFin2Rel) ∧
      of PaperLib.FreeMonoid.nonCancelFin2Rel 0 ≠ of PaperLib.FreeMonoid.nonCancelFin2Rel 1 ∧
      ¬ IsLeftCancelMul (PresentedMonoid PaperLib.FreeMonoid.nonCancelFin2Rel) := by
  have h01_ne :
      of PaperLib.FreeMonoid.nonCancelFin2Rel 0 ≠ of PaperLib.FreeMonoid.nonCancelFin2Rel 1 := by
    intro heq
    have hk : ∀ ⦃l r : FreeMonoid (Fin 2)⦄, PaperLib.FreeMonoid.nonCancelFin2Rel l r →
        2 ≤ l.toList.length := by rintro l r (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
    have hword := PaperLib.FreeMonoid.ThueEquiv.eq_of_length_lt
      PaperLib.FreeMonoid.isHomogeneousRel_nonCancelFin2Rel 2 hk
      (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mp heq) (by simp)
    have h01 : (0 : Fin 2) = 1 := FreeMonoid.of_injective hword; omega
  refine ⟨isHomogeneouslyFG PaperLib.FreeMonoid.isHomogeneousRel_nonCancelFin2Rel,
    ⟨⟨of _ 0, of _ 1, h01_ne⟩⟩, h01_ne, fun hcancel ↦ ?_⟩
  have hrel1 : of PaperLib.FreeMonoid.nonCancelFin2Rel 0 *
        of PaperLib.FreeMonoid.nonCancelFin2Rel 0 =
      of PaperLib.FreeMonoid.nonCancelFin2Rel 1 * of PaperLib.FreeMonoid.nonCancelFin2Rel 0 := by
    simpa only [of, ← map_mul] using
      mk_eq_mk_of_rel (PaperLib.FreeMonoid.nonCancelFin2Rel_iff.mpr (Or.inl ⟨rfl, rfl⟩))
  have hrel2 : of PaperLib.FreeMonoid.nonCancelFin2Rel 0 *
        of PaperLib.FreeMonoid.nonCancelFin2Rel 1 =
      of PaperLib.FreeMonoid.nonCancelFin2Rel 1 * of PaperLib.FreeMonoid.nonCancelFin2Rel 0 := by
    simpa only [of, ← map_mul] using
      mk_eq_mk_of_rel (PaperLib.FreeMonoid.nonCancelFin2Rel_iff.mpr (Or.inr ⟨rfl, rfl⟩))
  exact h01_ne (mul_left_cancel (hrel1.trans hrel2.symm))

/-- Negative example: `PresentedMonoid (α := Empty) (fun _ _ ↦ False)` is homogeneously finitely
generated and left-cancellative, yet `Subsingleton` (`¬ Nontrivial`). -/
theorem subsingleton_presentedMonoid_empty :
    PaperLib.Monoid.IsHomogeneouslyFG (PresentedMonoid (α := Empty) (fun _ _ ↦ False)) ∧
      IsLeftCancelMul (PresentedMonoid (α := Empty) (fun _ _ ↦ False)) ∧
      Subsingleton (PresentedMonoid (α := Empty) (fun _ _ ↦ False)) ∧
      ¬ Nontrivial (PresentedMonoid (α := Empty) (fun _ _ ↦ False)) := by
  have hsub : Subsingleton (PresentedMonoid (α := Empty) (fun _ _ ↦ False)) := by
    refine ⟨fun x y ↦ ?_⟩
    induction x using _root_.PresentedMonoid.inductionOn with | _ u =>
    induction y using _root_.PresentedMonoid.inductionOn with | _ v => rw [Subsingleton.elim u v]
  refine ⟨isHomogeneouslyFG PaperLib.FreeMonoid.isHomogeneousRel_bot,
    isLeftCancelMul_of_unique_head_rel PaperLib.FreeMonoid.isHomogeneousRel_bot (fun s ↦ s.elim),
    hsub, not_nontrivial_iff_subsingleton.mpr hsub⟩
end PaperLib.PresentedMonoid
end Witnesses
