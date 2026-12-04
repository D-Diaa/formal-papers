module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import PaperLib.Combinatorics.Quiver.Subpath
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Idempotents

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Cuntz–Krieger Quiver Families and Path Contraction

This module develops Cuntz–Krieger quiver families in arbitrary semirings, partial-isometry and
orthogonal tail-projection identities, the Cuntz–Krieger path contraction law governed by initial
path prefixes, and the concrete `2 × 2` matrix Cuntz–Krieger model of the oriented `A₂` quiver:

1. **Cuntz–Krieger quiver families and path evaluations**: `Quiver.IsCuntzKriegerFamily`,
   `Quiver.IsUnitalCuntzKriegerFamily`, homomorphism pushforward, opposite-semiring arrow reversal,
   `Quiver.ckTailProj`, `Quiver.ckRealPath`, and `Quiver.ckGhostPath`.
2. **Partial-isometry identities and path contraction**: corner laws, idempotence and orthogonality
   of tail projections, path multiplicativity, `Quiver.totalPath_isPrefix_mk_iff`, and the
   prefix-governed contraction laws
   `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_of_source_ne`,
   `Quiver.IsCuntzKriegerFamily.ckRealPath_comp_mul_ckGhostPath`,
   `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_self`,
   `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_comp`, and
   `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_eq_zero_of_not_isPrefix`.
3. **Oriented-`A₂` quiver and concrete matrix Cuntz–Krieger witnesses**: `Quiver.OrientedA2`,
   `Quiver.OrientedA2.matVertex`, `Quiver.OrientedA2.matArrow`, `Quiver.OrientedA2.matGhostArrow`,
   `Quiver.OrientedA2.isUnitalCuntzKriegerFamily_mat`, and nontrivial positive and separating
   witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `Quiver.IsCuntzKriegerFamily`, `Quiver.IsUnitalCuntzKriegerFamily`, `Quiver.ckTailProj`,
  `Quiver.ckRealPath`, `Quiver.ckGhostPath`.
* `Quiver.IsCuntzKriegerFamily.arrow_mul_ghostArrow_mul_arrow`,
  `Quiver.IsCuntzKriegerFamily.ghostArrow_mul_arrow_mul_ghostArrow`,
  `Quiver.IsCuntzKriegerFamily.ckTailProj_mul_self`,
  `Quiver.IsCuntzKriegerFamily.ckTailProj_mul_ckTailProj_of_star_ne`,
  `Quiver.IsCuntzKriegerFamily.arrow_mul_ghostArrow_of_source_ne`.
* `Quiver.totalPath_isPrefix_mk_iff`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_comp`,
  `Quiver.IsCuntzKriegerFamily.ckGhostPath_comp`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_of_source_ne`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_comp_mul_ckGhostPath`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_self`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_comp`,
  `Quiver.IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_eq_zero_of_not_isPrefix`.
* `Quiver.OrientedA2`, `Quiver.OrientedA2.matVertex`, `Quiver.OrientedA2.matArrow`,
  `Quiver.OrientedA2.matGhostArrow`, `Quiver.OrientedA2.isUnitalCuntzKriegerFamily_mat`,
  `Quiver.exists_isUnitalCuntzKriegerFamily_matrix_int`,
  `Quiver.exists_not_isCuntzKriegerFamily_and_not_unital_matrix_int`.
-/

@[expose] public section

universe u v w

namespace Quiver

/-! ### 1. Cuntz–Krieger quiver families, tail projections, and path evaluations -/

section Families

variable {V : Type u} [Quiver.{v} V] {A : Type w} [Semiring A]

/-- A **Cuntz–Krieger quiver family** `(p, s, t)` for a quiver `V` in a semiring `A` consists of
pairwise orthogonal vertex idempotents `p : V → A` together with real arrow elements
`s : (u ⟶ v) → A` and reverse ghost arrow elements `t : (u ⟶ v) → A` satisfying corner
compatibility, the first Cuntz–Krieger relation `s e * t e = p v` and `s e * t f = 0` for distinct
outgoing arrows in `Quiver.Star u`, and the second Cuntz–Krieger relation
`p u = ∑ᶠ x : Quiver.Star u, t x.2 * s x.2` at every regular vertex `u`. -/
def IsCuntzKriegerFamily (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) : Prop :=
  (∀ u : V, p u * p u = p u) ∧
  (∀ {u v : V}, u ≠ v → p u * p v = 0) ∧
  (∀ {u v : V} (e : u ⟶ v), p v * s e = s e ∧ s e * p u = s e ∧
    p u * t e = t e ∧ t e * p v = t e) ∧
  (∀ {u v : V} (e : u ⟶ v), s e * t e = p v) ∧
  (∀ {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂),
    (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ → s e * t f = 0) ∧
  (∀ u : V, IsRegularVertex u → p u = ∑ᶠ x : Star u, t x.2 * s x.2)

/-- Definitional unfolding of `Quiver.IsCuntzKriegerFamily`. -/
theorem isCuntzKriegerFamily_def (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) :
    IsCuntzKriegerFamily p s t =
      ((∀ u : V, p u * p u = p u) ∧
      (∀ {u v : V}, u ≠ v → p u * p v = 0) ∧
      (∀ {u v : V} (e : u ⟶ v), p v * s e = s e ∧ s e * p u = s e ∧
        p u * t e = t e ∧ t e * p v = t e) ∧
      (∀ {u v : V} (e : u ⟶ v), s e * t e = p v) ∧
      (∀ {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂),
        (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ → s e * t f = 0) ∧
      (∀ u : V, IsRegularVertex u → p u = ∑ᶠ x : Star u, t x.2 * s x.2)) := rfl

/-- Characterization of `Quiver.IsCuntzKriegerFamily` by its six defining relations. -/
@[simp, grind =]
theorem isCuntzKriegerFamily_iff {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} :
    IsCuntzKriegerFamily p s t ↔
      (∀ u : V, p u * p u = p u) ∧
      (∀ {u v : V}, u ≠ v → p u * p v = 0) ∧
      (∀ {u v : V} (e : u ⟶ v), p v * s e = s e ∧ s e * p u = s e ∧
        p u * t e = t e ∧ t e * p v = t e) ∧
      (∀ {u v : V} (e : u ⟶ v), s e * t e = p v) ∧
      (∀ {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂),
        (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ → s e * t f = 0) ∧
      (∀ u : V, IsRegularVertex u → p u = ∑ᶠ x : Star u, t x.2 * s x.2) := Iff.rfl

/-- Each vertex element `p u` of a Cuntz–Krieger family is idempotent. -/
theorem IsCuntzKriegerFamily.vertex_mul_self {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) (u : V) : p u * p u = p u := hF.1 u

/-- Distinct vertex idempotents `p u` and `p v` of a Cuntz–Krieger family are orthogonal. -/
theorem IsCuntzKriegerFamily.vertex_mul_of_ne {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (h : u ≠ v) : p u * p v = 0 := hF.2.1 h

/-- The vertex elements `p` of a Cuntz–Krieger family form a family of `OrthogonalIdempotents`. -/
theorem IsCuntzKriegerFamily.orthogonalIdempotents {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) : OrthogonalIdempotents p :=
  ⟨fun u ↦ hF.vertex_mul_self u, fun _ _ h ↦ hF.vertex_mul_of_ne h⟩

/-- Left corner compatibility `p v * s e = s e` for an arrow `e : u ⟶ v`. -/
theorem IsCuntzKriegerFamily.vertex_mul_arrow {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) : p v * s e = s e := (hF.2.2.1 e).1

/-- Right corner compatibility `s e * p u = s e` for an arrow `e : u ⟶ v`. -/
theorem IsCuntzKriegerFamily.arrow_mul_vertex {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) : s e * p u = s e := (hF.2.2.1 e).2.1

/-- Left corner compatibility `p u * t e = t e` for a ghost arrow `e : u ⟶ v`. -/
theorem IsCuntzKriegerFamily.vertex_mul_ghostArrow {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) : p u * t e = t e :=
  (hF.2.2.1 e).2.2.1

/-- Right corner compatibility `t e * p v = t e` for a ghost arrow `e : u ⟶ v`. -/
theorem IsCuntzKriegerFamily.ghostArrow_mul_vertex {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) : t e * p v = t e :=
  (hF.2.2.1 e).2.2.2

/-- First Cuntz–Krieger diagonal relation `s e * t e = p v` for `e : u ⟶ v`. -/
theorem IsCuntzKriegerFamily.arrow_mul_ghostArrow_self {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    s e * t e = p v := hF.2.2.2.1 e

/-- First Cuntz–Krieger off-diagonal relation `s e * t f = 0` for distinct arrows in `Star u`. -/
theorem IsCuntzKriegerFamily.arrow_mul_ghostArrow_of_star_ne {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsCuntzKriegerFamily p s t) {u v₁ v₂ : V}
    (e : u ⟶ v₁) (f : u ⟶ v₂) (h : (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩) : s e * t f = 0 :=
  hF.2.2.2.2.1 e f h

/-- Second Cuntz–Krieger relation `p u = ∑ᶠ x : Star u, t x.2 * s x.2` at a regular vertex `u`. -/
theorem IsCuntzKriegerFamily.vertex_eq_finsum_star {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u : V} (hu : IsRegularVertex u) :
    p u = ∑ᶠ x : Star u, t x.2 * s x.2 := hF.2.2.2.2.2 u hu

/-- `Fintype`-sum form of the second Cuntz–Krieger relation at a regular vertex `u`. -/
theorem IsCuntzKriegerFamily.vertex_eq_sum_star {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) {u : V} [Fintype (Star u)] (hu : IsRegularVertex u) :
    p u = ∑ x : Star u, t x.2 * s x.2 := by
  rw [hF.vertex_eq_finsum_star hu, finsum_eq_sum_of_fintype]

/-- Pushforward of a Cuntz–Krieger family along any non-unital ring homomorphism. -/
theorem IsCuntzKriegerFamily.map {B F : Type*} [Semiring B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) (φ : F) :
    IsCuntzKriegerFamily (fun u ↦ φ (p u)) (fun _ _ e ↦ φ (s e)) (fun _ _ e ↦ φ (t e)) := by
  refine ⟨fun u ↦ ?_, fun h ↦ ?_, fun e ↦ ⟨?_, ?_, ?_, ?_⟩, fun e ↦ ?_, fun e f h ↦ ?_,
    fun u hu ↦ ?_⟩
  · rw [← map_mul, hF.vertex_mul_self]
  · rw [← map_mul, hF.vertex_mul_of_ne h, map_zero]
  · rw [← map_mul, hF.vertex_mul_arrow]
  · rw [← map_mul, hF.arrow_mul_vertex]
  · rw [← map_mul, hF.vertex_mul_ghostArrow]
  · rw [← map_mul, hF.ghostArrow_mul_vertex]
  · rw [← map_mul, hF.arrow_mul_ghostArrow_self]
  · rw [← map_mul, hF.arrow_mul_ghostArrow_of_star_ne e f h, map_zero]
  · have hfin : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    change φ (p u) = ∑ᶠ x : Star u, φ (t x.2) * φ (s x.2)
    rw [hF.vertex_eq_sum_star hu, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ map_mul φ (t x.2) (s x.2)

/-- Swapping `s` and `t` produces a Cuntz–Krieger family in the opposite semiring `Aᵐᵒᵖ`. -/
theorem IsCuntzKriegerFamily.mulOpposite {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsCuntzKriegerFamily p s t) :
    IsCuntzKriegerFamily (fun u ↦ MulOpposite.op (p u))
      (fun _ _ e ↦ MulOpposite.op (t e)) (fun _ _ e ↦ MulOpposite.op (s e)) := by
  refine ⟨fun u ↦ ?_, fun h ↦ ?_, fun e ↦ ⟨?_, ?_, ?_, ?_⟩, fun e ↦ ?_, fun e f h ↦ ?_,
    fun u hu ↦ ?_⟩
  · rw [← MulOpposite.op_mul, hF.vertex_mul_self]
  · rw [← MulOpposite.op_mul, hF.vertex_mul_of_ne h.symm, MulOpposite.op_zero]
  · rw [← MulOpposite.op_mul, hF.ghostArrow_mul_vertex]
  · rw [← MulOpposite.op_mul, hF.vertex_mul_ghostArrow]
  · rw [← MulOpposite.op_mul, hF.arrow_mul_vertex]
  · rw [← MulOpposite.op_mul, hF.vertex_mul_arrow]
  · rw [← MulOpposite.op_mul, hF.arrow_mul_ghostArrow_self]
  · rw [← MulOpposite.op_mul, hF.arrow_mul_ghostArrow_of_star_ne f e h.symm, MulOpposite.op_zero]
  · have hfin : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    change MulOpposite.op (p u) = ∑ᶠ x : Star u, MulOpposite.op (s x.2) * MulOpposite.op (t x.2)
    rw [hF.vertex_eq_sum_star hu, finsum_eq_sum_of_fintype]
    have hop := map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) (fun x : Star u ↦ t x.2 * s x.2)
      Finset.univ
    simpa only [MulOpposite.opAddEquiv_apply, MulOpposite.op_mul] using hop

/-- The **tail projection** `q_e = t e * s e` of an arrow `e : u ⟶ v`. -/
def ckTailProj (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u v : V} (e : u ⟶ v) : A := t e * s e

/-- Definitional unfolding of `Quiver.ckTailProj`. -/
theorem ckTailProj_def (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u v : V} (e : u ⟶ v) :
    ckTailProj s t e = t e * s e := rfl

/-- **Real path evaluation** `σ(α)` along a directed path `α : Path u w`: evaluates `.nil` to
`p u` and `.cons α' e` to `s e * ckRealPath p s α'`. -/
def ckRealPath (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u : V} : ∀ {w : V}, Path u w → A
  | _, .nil => p u
  | _, .cons α' e => s e * ckRealPath p s α'

/-- Definitional unfolding of `Quiver.ckRealPath`. -/
theorem ckRealPath_def (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u w : V} (α : Path u w) :
    ckRealPath p s α =
      match α with
      | .nil => p u
      | .cons α' e => s e * ckRealPath p s α' := by
  cases α <;> rfl

/-- Real path evaluation on the trivial path at `u` equals `p u`. -/
@[simp, grind =]
theorem ckRealPath_nil (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (u : V) :
    ckRealPath p s (.nil : Path u u) = p u := (rfl)

/-- Real path evaluation along `α.cons e` multiplies on the left by `s e`. -/
@[simp, grind =]
theorem ckRealPath_cons (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u x w : V}
    (α : Path u x) (e : x ⟶ w) :
    ckRealPath p s (α.cons e) = s e * ckRealPath p s α := (rfl)

/-- **Ghost path evaluation** `τ(α)` along a directed path `α : Path u w`: evaluates `.nil` to
`p u` and `.cons α' e` to `ckGhostPath p t α' * t e`. -/
def ckGhostPath (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u : V} : ∀ {w : V}, Path u w → A
  | _, .nil => p u
  | _, .cons α' e => ckGhostPath p t α' * t e

/-- Definitional unfolding of `Quiver.ckGhostPath`. -/
theorem ckGhostPath_def (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u w : V} (α : Path u w) :
    ckGhostPath p t α =
      match α with
      | .nil => p u
      | .cons α' e => ckGhostPath p t α' * t e := by
  cases α <;> rfl

/-- Ghost path evaluation on the trivial path at `u` equals `p u`. -/
@[simp, grind =]
theorem ckGhostPath_nil (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (u : V) :
    ckGhostPath p t (.nil : Path u u) = p u := (rfl)

/-- Ghost path evaluation along `α.cons e` multiplies on the right by `t e`. -/
@[simp, grind =]
theorem ckGhostPath_cons (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u x w : V}
    (α : Path u x) (e : x ⟶ w) :
    ckGhostPath p t (α.cons e) = ckGhostPath p t α * t e := (rfl)

/-- Non-unital ring homomorphisms commute with `Quiver.ckTailProj`. -/
@[simp, grind =]
theorem map_ckTailProj {B F : Type*} [Semiring B] [FunLike F A B] [NonUnitalRingHomClass F A B]
    (φ : F) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u v : V} (e : u ⟶ v) :
    φ (ckTailProj s t e) = ckTailProj (fun _ _ f ↦ φ (s f)) (fun _ _ f ↦ φ (t f)) e :=
  map_mul φ (t e) (s e)

/-- Non-unital ring homomorphisms commute with `Quiver.ckRealPath`. -/
@[simp, grind =]
theorem map_ckRealPath {B F : Type*} [Semiring B] [FunLike F A B] [NonUnitalRingHomClass F A B]
    (φ : F) (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u w : V} (α : Path u w) :
    φ (ckRealPath p s α) = ckRealPath (fun x ↦ φ (p x)) (fun _ _ f ↦ φ (s f)) α := by
  induction α with
  | nil => simp only [ckRealPath_nil]
  | cons α' e ih => simp only [ckRealPath_cons, map_mul, ih]

/-- Non-unital ring homomorphisms commute with `Quiver.ckGhostPath`. -/
@[simp, grind =]
theorem map_ckGhostPath {B F : Type*} [Semiring B] [FunLike F A B] [NonUnitalRingHomClass F A B]
    (φ : F) (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u w : V} (α : Path u w) :
    φ (ckGhostPath p t α) = ckGhostPath (fun x ↦ φ (p x)) (fun _ _ f ↦ φ (t f)) α := by
  induction α with
  | nil => simp only [ckGhostPath_nil]
  | cons α' e ih => simp only [ckGhostPath_cons, map_mul, ih]

end Families

section UnitalFamilies

variable {V : Type u} [Quiver.{v} V] {A : Type w} [Semiring A]

/-- On a quiver with finite vertex type `V`, a Cuntz–Krieger family `(p, s, t)` in `A` is
**unital** if its vertex idempotents sum to `1`. -/
def IsUnitalCuntzKriegerFamily [Finite V] (p : V → A)
    (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) : Prop :=
  let _ := Fintype.ofFinite V
  IsCuntzKriegerFamily p s t ∧ ∑ u : V, p u = 1

/-- Definitional characterization of `Quiver.IsUnitalCuntzKriegerFamily` using `finsum`. -/
theorem isUnitalCuntzKriegerFamily_def [Finite V] (p : V → A)
    (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) :
    IsUnitalCuntzKriegerFamily p s t = (IsCuntzKriegerFamily p s t ∧ ∑ᶠ u : V, p u = 1) := by
  let _ := Fintype.ofFinite V
  exact propext (and_congr_right' ⟨fun h ↦ by rwa [finsum_eq_sum_of_fintype],
    fun h ↦ by rwa [← finsum_eq_sum_of_fintype]⟩)

/-- A family `(p, s, t)` is a unital Cuntz–Krieger family iff it is a Cuntz–Krieger family with
`∑ᶠ u : V, p u = 1`. -/
@[simp, grind =]
theorem isUnitalCuntzKriegerFamily_iff [Finite V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} :
    IsUnitalCuntzKriegerFamily p s t ↔ IsCuntzKriegerFamily p s t ∧ ∑ᶠ u : V, p u = 1 :=
  (isUnitalCuntzKriegerFamily_def p s t).to_iff

/-- Every unital Cuntz–Krieger family is a Cuntz–Krieger family. -/
theorem IsUnitalCuntzKriegerFamily.isCuntzKriegerFamily [Finite V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    IsCuntzKriegerFamily p s t := hF.1

/-- The vertex idempotents of a unital Cuntz–Krieger family satisfy `∑ᶠ u : V, p u = 1`. -/
theorem IsUnitalCuntzKriegerFamily.finsum_vertex_eq_one [Finite V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    ∑ᶠ u : V, p u = 1 := (isUnitalCuntzKriegerFamily_iff.mp hF).2

/-- `Fintype`-sum characterization of `Quiver.IsUnitalCuntzKriegerFamily`. -/
theorem isUnitalCuntzKriegerFamily_iff_sum [Fintype V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} :
    IsUnitalCuntzKriegerFamily p s t ↔ IsCuntzKriegerFamily p s t ∧ ∑ u : V, p u = 1 := by
  rw [isUnitalCuntzKriegerFamily_iff, finsum_eq_sum_of_fintype]

/-- The vertex idempotents of a unital Cuntz–Krieger family sum to `1` over `[Fintype V]`. -/
theorem IsUnitalCuntzKriegerFamily.sum_vertex_eq_one [Fintype V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    ∑ u : V, p u = 1 := (isUnitalCuntzKriegerFamily_iff_sum.mp hF).2

/-- The vertex idempotents of a unital Cuntz–Krieger family form
`CompleteOrthogonalIdempotents`. -/
theorem IsUnitalCuntzKriegerFamily.completeOrthogonalIdempotents [Fintype V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    CompleteOrthogonalIdempotents p where
  __ := hF.1.orthogonalIdempotents
  complete := hF.sum_vertex_eq_one

/-- Pushforward of a unital Cuntz–Krieger family along any unital ring homomorphism. -/
theorem IsUnitalCuntzKriegerFamily.map [Finite V] {B F : Type*} [Semiring B] [FunLike F A B]
    [RingHomClass F A B] {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsUnitalCuntzKriegerFamily p s t) (φ : F) :
    IsUnitalCuntzKriegerFamily (fun u ↦ φ (p u)) (fun _ _ e ↦ φ (s e)) (fun _ _ e ↦ φ (t e)) := by
  let _ := Fintype.ofFinite V
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  exact ⟨hF.1.map φ, by rw [← map_sum, hF.sum_vertex_eq_one, map_one]⟩

/-- Swapping `s` and `t` produces a unital Cuntz–Krieger family in `Aᵐᵒᵖ`. -/
theorem IsUnitalCuntzKriegerFamily.mulOpposite [Finite V] {p : V → A}
    {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    IsUnitalCuntzKriegerFamily (fun u ↦ MulOpposite.op (p u))
      (fun _ _ e ↦ MulOpposite.op (t e)) (fun _ _ e ↦ MulOpposite.op (s e)) := by
  let _ := Fintype.ofFinite V
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨hF.1.mulOpposite, ?_⟩
  have hop := (map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) p Finset.univ).symm
  simpa only [MulOpposite.opAddEquiv_apply, hF.sum_vertex_eq_one, MulOpposite.op_one] using hop

end UnitalFamilies

/-! ### 2. Partial-isometry identities and Cuntz–Krieger path contraction -/

section Contraction

variable {V : Type u} [Quiver.{v} V] {A : Type w} [Semiring A]
variable {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}

/-- Partial-isometry law `s e * t e * s e = s e` for a Cuntz–Krieger arrow. -/
theorem IsCuntzKriegerFamily.arrow_mul_ghostArrow_mul_arrow
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    s e * t e * s e = s e := by
  rw [hF.arrow_mul_ghostArrow_self, hF.vertex_mul_arrow]

/-- Partial-isometry law `t e * s e * t e = t e` for a Cuntz–Krieger ghost arrow. -/
theorem IsCuntzKriegerFamily.ghostArrow_mul_arrow_mul_ghostArrow
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    t e * s e * t e = t e := by
  rw [mul_assoc, hF.arrow_mul_ghostArrow_self, hF.ghostArrow_mul_vertex]

/-- Left corner compatibility `p u * q_e = q_e` for a tail projection `q_e`. -/
theorem IsCuntzKriegerFamily.vertex_mul_ckTailProj
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    p u * ckTailProj s t e = ckTailProj s t e := by
  rw [ckTailProj_def, ← mul_assoc, hF.vertex_mul_ghostArrow]

/-- Right corner compatibility `q_e * p u = q_e` for a tail projection `q_e`. -/
theorem IsCuntzKriegerFamily.ckTailProj_mul_vertex
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    ckTailProj s t e * p u = ckTailProj s t e := by
  rw [ckTailProj_def, mul_assoc, hF.arrow_mul_vertex]

/-- Every tail projection `q_e = t e * s e` is idempotent. -/
theorem IsCuntzKriegerFamily.ckTailProj_mul_self
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    ckTailProj s t e * ckTailProj s t e = ckTailProj s t e := by
  calc ckTailProj s t e * ckTailProj s t e
    _ = (t e * s e * t e) * s e := by simp only [ckTailProj_def, mul_assoc]
    _ = ckTailProj s t e := by rw [hF.ghostArrow_mul_arrow_mul_ghostArrow, ckTailProj_def]

/-- Distinct outgoing arrows in `Quiver.Star u` have mutually orthogonal tail projections. -/
theorem IsCuntzKriegerFamily.ckTailProj_mul_ckTailProj_of_star_ne
    (hF : IsCuntzKriegerFamily p s t) {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂)
    (h : (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩) :
    ckTailProj s t e * ckTailProj s t f = 0 := by
  calc ckTailProj s t e * ckTailProj s t f
    _ = t e * (s e * t f) * s f := by simp only [ckTailProj_def, mul_assoc]
    _ = 0 := by rw [hF.arrow_mul_ghostArrow_of_star_ne e f h, mul_zero, zero_mul]

/-- If `e : u₁ ⟶ v₁` and `f : u₂ ⟶ v₂` have distinct sources `u₁ ≠ u₂`, then `s e * t f = 0`. -/
theorem IsCuntzKriegerFamily.arrow_mul_ghostArrow_of_source_ne
    (hF : IsCuntzKriegerFamily p s t) {u₁ v₁ u₂ v₂ : V} (e : u₁ ⟶ v₁) (f : u₂ ⟶ v₂)
    (h : u₁ ≠ u₂) : s e * t f = 0 := by
  calc s e * t f
    _ = (s e * p u₁) * (p u₂ * t f) := by rw [hF.arrow_mul_vertex, hF.vertex_mul_ghostArrow]
    _ = s e * (p u₁ * p u₂) * t f := by simp only [mul_assoc]
    _ = 0 := by rw [hF.vertex_mul_of_ne h, mul_zero, zero_mul]

/-- Real path evaluation on a single-arrow path `e.toPath` recovers `s e`. -/
theorem IsCuntzKriegerFamily.ckRealPath_toPath
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    ckRealPath p s e.toPath = s e := by
  rw [Hom.toPath, ckRealPath_cons, ckRealPath_nil, hF.arrow_mul_vertex]

/-- Ghost path evaluation on a single-arrow path `e.toPath` recovers `t e`. -/
theorem IsCuntzKriegerFamily.ckGhostPath_toPath
    (hF : IsCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    ckGhostPath p t e.toPath = t e := by
  rw [Hom.toPath, ckGhostPath_cons, ckGhostPath_nil, hF.vertex_mul_ghostArrow]

/-- Left corner identity `p w * σ(α) = σ(α)` for real path evaluation. -/
theorem IsCuntzKriegerFamily.vertex_mul_ckRealPath
    (hF : IsCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    p w * ckRealPath p s α = ckRealPath p s α := by
  induction α with
  | nil => rw [ckRealPath_nil, hF.vertex_mul_self]
  | cons α' e _ => rw [ckRealPath_cons, ← mul_assoc, hF.vertex_mul_arrow]

/-- Right corner identity `σ(α) * p u = σ(α)` for real path evaluation. -/
theorem IsCuntzKriegerFamily.ckRealPath_mul_vertex
    (hF : IsCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    ckRealPath p s α * p u = ckRealPath p s α := by
  induction α with
  | nil => rw [ckRealPath_nil, hF.vertex_mul_self]
  | cons α' e ih => rw [ckRealPath_cons, mul_assoc, ih]

/-- Left corner identity `p u * τ(α) = τ(α)` for ghost path evaluation. -/
theorem IsCuntzKriegerFamily.vertex_mul_ckGhostPath
    (hF : IsCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    p u * ckGhostPath p t α = ckGhostPath p t α := by
  induction α with
  | nil => rw [ckGhostPath_nil, hF.vertex_mul_self]
  | cons α' e ih => rw [ckGhostPath_cons, ← mul_assoc, ih]

/-- Right corner identity `τ(α) * p w = τ(α)` for ghost path evaluation. -/
theorem IsCuntzKriegerFamily.ckGhostPath_mul_vertex
    (hF : IsCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    ckGhostPath p t α * p w = ckGhostPath p t α := by
  induction α with
  | nil => rw [ckGhostPath_nil, hF.vertex_mul_self]
  | cons α' e _ => rw [ckGhostPath_cons, mul_assoc, hF.ghostArrow_mul_vertex]

/-- Real path evaluation reverses concatenation order: `σ(α₁.comp α₂) = σ(α₂) * σ(α₁)`. -/
theorem IsCuntzKriegerFamily.ckRealPath_comp
    (hF : IsCuntzKriegerFamily p s t) {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    ckRealPath p s (α₁.comp α₂) = ckRealPath p s α₂ * ckRealPath p s α₁ := by
  induction α₂ with
  | nil => rw [Path.comp_nil, ckRealPath_nil, hF.vertex_mul_ckRealPath]
  | cons α₂' e ih => rw [Path.comp_cons, ckRealPath_cons, ckRealPath_cons, ih, mul_assoc]

/-- Ghost path evaluation preserves concatenation order: `τ(α₁.comp α₂) = τ(α₁) * τ(α₂)`. -/
theorem IsCuntzKriegerFamily.ckGhostPath_comp
    (hF : IsCuntzKriegerFamily p s t) {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    ckGhostPath p t (α₁.comp α₂) = ckGhostPath p t α₁ * ckGhostPath p t α₂ := by
  induction α₂ with
  | nil => rw [Path.comp_nil, ckGhostPath_nil, hF.ckGhostPath_mul_vertex]
  | cons α₂' e ih => rw [Path.comp_cons, ckGhostPath_cons, ckGhostPath_cons, ih, mul_assoc]

/-- Paths `α : Path u₁ w₁` and `β : Path u₂ w₂` with distinct sources satisfy `σ(α) * τ(β) = 0`. -/
theorem IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_of_source_ne
    (hF : IsCuntzKriegerFamily p s t) {u₁ w₁ u₂ w₂ : V} (α : Path u₁ w₁) (β : Path u₂ w₂)
    (h : u₁ ≠ u₂) : ckRealPath p s α * ckGhostPath p t β = 0 := by
  calc ckRealPath p s α * ckGhostPath p t β
    _ = (ckRealPath p s α * p u₁) * (p u₂ * ckGhostPath p t β) := by
      rw [hF.ckRealPath_mul_vertex, hF.vertex_mul_ckGhostPath]
    _ = ckRealPath p s α * (p u₁ * p u₂) * ckGhostPath p t β := by simp only [mul_assoc]
    _ = 0 := by rw [hF.vertex_mul_of_ne h, mul_zero, zero_mul]

/-- **First Cuntz–Krieger path contraction identity**: `σ(β.comp γ) * τ(β) = σ(γ)`. -/
theorem IsCuntzKriegerFamily.ckRealPath_comp_mul_ckGhostPath
    (hF : IsCuntzKriegerFamily p s t) {u w₂ w₁ : V} (β : Path u w₂) (γ : Path w₂ w₁) :
    ckRealPath p s (β.comp γ) * ckGhostPath p t β = ckRealPath p s γ := by
  induction β with
  | nil => rw [Path.nil_comp, ckGhostPath_nil, hF.ckRealPath_mul_vertex]
  | @cons x y β' e ih =>
    have hcomp : (β'.cons e).comp γ = β'.comp (e.toPath.comp γ) := by
      rw [← Path.comp_toPath_eq_cons, Path.comp_assoc]
    calc ckRealPath p s ((β'.cons e).comp γ) * ckGhostPath p t (β'.cons e)
      _ = (ckRealPath p s (β'.comp (e.toPath.comp γ)) * ckGhostPath p t β') * t e := by
        rw [hcomp, ckGhostPath_cons, mul_assoc]
      _ = ckRealPath p s γ * (s e * t e) := by
        rw [ih (e.toPath.comp γ), hF.ckRealPath_comp, hF.ckRealPath_toPath, mul_assoc]
      _ = ckRealPath p s γ := by rw [hF.arrow_mul_ghostArrow_self, hF.ckRealPath_mul_vertex]

/-- Self-contraction `σ(α) * τ(α) = p w` along any directed path `α : Path u w`. -/
theorem IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_self
    (hF : IsCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    ckRealPath p s α * ckGhostPath p t α = p w := by
  simpa only [Path.comp_nil, ckRealPath_nil] using
    hF.ckRealPath_comp_mul_ckGhostPath α (.nil : Path w w)

/-- **Second Cuntz–Krieger path contraction identity**: `σ(α) * τ(α.comp δ) = τ(δ)`. -/
theorem IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_comp
    (hF : IsCuntzKriegerFamily p s t) {u w₁ w₂ : V} (α : Path u w₁) (δ : Path w₁ w₂) :
    ckRealPath p s α * ckGhostPath p t (α.comp δ) = ckGhostPath p t δ := by
  rw [hF.ckGhostPath_comp, ← mul_assoc, hF.ckRealPath_mul_ckGhostPath_self,
    hF.vertex_mul_ckGhostPath]

/-- Two common-source paths `⟨u, w₁, α⟩` and `⟨u, w₂, β⟩` satisfy `IsPrefix` iff `β = α.comp δ`. -/
theorem totalPath_isPrefix_mk_iff {u w₁ w₂ : V} {α : Path u w₁} {β : Path u w₂} :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩ ↔
      ∃ δ : Path w₁ w₂, β = α.comp δ := by
  rw [TauCeti.Quiver.TotalPath.isPrefix_iff]
  constructor
  · rintro ⟨⟨a, b, δ⟩, hmul⟩
    obtain ⟨hw, heq⟩ := TauCeti.Quiver.TotalPath.mul?_eq_some_iff.mp hmul
    simp only at hw heq
    subst hw
    obtain ⟨-, heq'⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, hβ⟩ := Sigma.mk.inj (eq_of_heq heq')
    exact ⟨δ, eq_of_heq hβ⟩
  · rintro ⟨δ, rfl⟩
    exact ⟨⟨w₁, w₂, δ⟩, TauCeti.Quiver.TotalPath.mul?_mk δ α⟩

private theorem ckRealPath_mul_ckGhostPath_eq_zero_aux
    (hF : IsCuntzKriegerFamily p s t) :
    ∀ (n : ℕ) {u w₁ w₂ : V} (α : Path u w₁) (β : Path u w₂),
      α.length = n →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩ →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, β⟩ ⟨u, w₁, α⟩ →
      ckRealPath p s α * ckGhostPath p t β = 0
  | n, u, w₁, w₂, α, β, hlen, hαβ, hβα => by
    cases hα : TauCeti.pathFirstArrowEquiv u w₁ α with
    | inl h =>
      obtain ⟨rfl⟩ := h
      have hnil : α = .nil := by
        simpa [hα] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply α).symm
      subst hnil
      exact absurd (totalPath_isPrefix_mk_iff.mpr ⟨β, (Path.nil_comp β).symm⟩) hαβ
    | inr yα =>
      obtain ⟨x₁, e, α'⟩ := yα
      have hα_eq : α = e.toPath.comp α' := by
        simpa [hα] using ((TauCeti.pathFirstArrowEquiv u w₁).symm_apply_apply α).symm
      cases hβ : TauCeti.pathFirstArrowEquiv u w₂ β with
      | inl h =>
        obtain ⟨rfl⟩ := h
        have hnil : β = .nil := by
          simpa [hβ] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply β).symm
        subst hnil
        exact absurd (totalPath_isPrefix_mk_iff.mpr ⟨α, (Path.nil_comp α).symm⟩) hβα
      | inr yβ =>
        obtain ⟨x₂, f, β'⟩ := yβ
        have hβ_eq : β = f.toPath.comp β' := by
          simpa [hβ] using ((TauCeti.pathFirstArrowEquiv u w₂).symm_apply_apply β).symm
        have hn : n = α'.length + 1 := by
          rw [← hlen, hα_eq, Path.length_comp, Path.length_toPath]
          omega
        subst hn
        rw [hα_eq, hβ_eq, hF.ckRealPath_comp, hF.ckGhostPath_comp, hF.ckRealPath_toPath,
          hF.ckGhostPath_toPath]
        classical
        by_cases hstar : (⟨x₁, e⟩ : Star u) = ⟨x₂, f⟩
        · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar
          obtain rfl := eq_of_heq he
          have hmid : (ckRealPath p s α' * s e) * (t e * ckGhostPath p t β') =
              ckRealPath p s α' * ckGhostPath p t β' := by
            calc (ckRealPath p s α' * s e) * (t e * ckGhostPath p t β')
              _ = (ckRealPath p s α' * (s e * t e)) * ckGhostPath p t β' := by
                simp only [mul_assoc]
              _ = ckRealPath p s α' * ckGhostPath p t β' := by
                rw [hF.arrow_mul_ghostArrow_self, hF.ckRealPath_mul_vertex]
          rw [hmid]
          refine ckRealPath_mul_ckGhostPath_eq_zero_aux hF α'.length α' β' rfl ?_ ?_
          · intro h1
            obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
            exact hαβ (totalPath_isPrefix_mk_iff.mpr ⟨δ, by rw [hα_eq, hβ_eq, Path.comp_assoc]⟩)
          · intro h2
            obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
            exact hβα (totalPath_isPrefix_mk_iff.mpr ⟨γ, by rw [hα_eq, hβ_eq, Path.comp_assoc]⟩)
        · calc (ckRealPath p s α' * s e) * (t f * ckGhostPath p t β')
            _ = ckRealPath p s α' * (s e * t f) * ckGhostPath p t β' := by simp only [mul_assoc]
            _ = 0 := by rw [hF.arrow_mul_ghostArrow_of_star_ne e f hstar, mul_zero, zero_mul]

/-- **Third Cuntz–Krieger path contraction identity**: if neither `⟨u, w₁, α⟩` nor `⟨u, w₂, β⟩`
is an initial prefix of the other in `TotalPath V`, then `σ(α) * τ(β) = 0`. -/
theorem IsCuntzKriegerFamily.ckRealPath_mul_ckGhostPath_eq_zero_of_not_isPrefix
    (hF : IsCuntzKriegerFamily p s t) {u w₁ w₂ : V} (α : Path u w₁) (β : Path u w₂)
    (hαβ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩)
    (hβα : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, β⟩ ⟨u, w₁, α⟩) :
    ckRealPath p s α * ckGhostPath p t β = 0 :=
  ckRealPath_mul_ckGhostPath_eq_zero_aux hF α.length α β rfl hαβ hβα

end Contraction

/-! ### 3. Oriented-`A₂` quiver and concrete matrix Cuntz–Krieger witnesses -/

/-- Two-vertex carrier of the oriented `A₂` quiver (`v₀ ⟶ v₁`). -/
def OrientedA2 : Type := Fin 2

namespace OrientedA2

/-- `Fintype` instance on `Quiver.OrientedA2` inherited from `Fin 2`. -/
instance instFintypeOrientedA2 : Fintype OrientedA2 := inferInstanceAs (Fintype (Fin 2))

/-- Decidable equality on `Quiver.OrientedA2` inherited from `Fin 2`. -/
instance instDecidableEqOrientedA2 : DecidableEq OrientedA2 :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- `Quiver.OrientedA2` is nontrivial, having two distinct vertices `v₀` and `v₁`. -/
instance instNontrivialOrientedA2 : Nontrivial OrientedA2 := inferInstanceAs (Nontrivial (Fin 2))

/-- Source vertex `0` of `Quiver.OrientedA2`. -/
def v₀ : OrientedA2 := (0 : Fin 2)

/-- Sink vertex `1` of `Quiver.OrientedA2`. -/
def v₁ : OrientedA2 := (1 : Fin 2)

/-- Canonical identification `Quiver.OrientedA2 ≃ Fin 2`. -/
def toFin : OrientedA2 ≃ Fin 2 := Equiv.refl (Fin 2)

/-- `toFin` sends the source vertex `v₀` to `0 : Fin 2`. -/
@[simp, grind =]
theorem toFin_v₀ : toFin v₀ = 0 := rfl

/-- `toFin` sends the sink vertex `v₁` to `1 : Fin 2`. -/
@[simp, grind =]
theorem toFin_v₁ : toFin v₁ = 1 := rfl

/-- The two vertices `v₀` and `v₁` of `Quiver.OrientedA2` are distinct. -/
@[simp] theorem v₀_ne_v₁ : v₀ ≠ v₁ := by decide

/-- Morphism family of `Quiver.OrientedA2`, generated by a single arrow `edge : v₀ ⟶ v₁`. -/
inductive Hom : OrientedA2 → OrientedA2 → Type
  /-- The unique directed arrow from `v₀` to `v₁`. -/
  | edge : Hom v₀ v₁
  deriving DecidableEq

/-- Quiver structure on `Quiver.OrientedA2` with arrow family `OrientedA2.Hom`. -/
instance instQuiverOrientedA2 : Quiver.{0} OrientedA2 := ⟨Hom⟩

/-- The unique arrow `v₀ ⟶ v₁` of `Quiver.OrientedA2`. -/
def edge : v₀ ⟶ v₁ := Hom.edge

/-- The outgoing star `Star v₀` of `v₀` has a unique arrow `⟨v₁, edge⟩`. -/
instance instUniqueStarV0 : Unique (Star v₀) where
  default := ⟨v₁, edge⟩
  uniq := by rintro ⟨_, ⟨⟩⟩; rfl

/-- The outgoing star `Star v₁` of the sink `v₁` is empty. -/
instance instIsEmptyStarV1 : IsEmpty (Star v₁) := ⟨by rintro ⟨_, e⟩; cases e⟩

/-- The source vertex `v₀` of `Quiver.OrientedA2` is regular. -/
theorem isRegularVertex_v₀ : IsRegularVertex v₀ :=
  isRegularVertex_iff_nonempty_star.mpr ⟨inferInstance, inferInstance⟩

/-- The sink vertex `v₁` of `Quiver.OrientedA2` is not regular. -/
theorem not_isRegularVertex_v₁ : ¬ IsRegularVertex v₁ :=
  fun h ↦ isEmptyElim (isRegularVertex_iff_nonempty_star.mp h).1.some

section MatrixModel

variable (k : Type w) [Semiring k]

/-- Vertex assignment `v₀ ↦ E_{0,0}`, `v₁ ↦ E_{1,1}` of the `2 × 2` matrix Cuntz–Krieger model of
`Quiver.OrientedA2`. -/
def matVertex (u : OrientedA2) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.single (toFin u) (toFin u) 1

/-- Definitional unfolding of `OrientedA2.matVertex`. -/
theorem matVertex_def (u : OrientedA2) :
    matVertex k u = Matrix.single (toFin u) (toFin u) 1 := rfl

/-- `matVertex k v₀` equals the diagonal matrix unit `E_{0,0}`. -/
@[simp, grind =]
theorem matVertex_v₀ : matVertex k v₀ = Matrix.single 0 0 1 := rfl

/-- `matVertex k v₁` equals the diagonal matrix unit `E_{1,1}`. -/
@[simp, grind =]
theorem matVertex_v₁ : matVertex k v₁ = Matrix.single 1 1 1 := rfl

/-- Real arrow assignment `edge ↦ E_{1,0}` of the `2 × 2` matrix Cuntz–Krieger model of
`Quiver.OrientedA2`. -/
def matArrow ⦃u v : OrientedA2⦄ (_ : u ⟶ v) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.single 1 0 1

/-- Definitional unfolding of `OrientedA2.matArrow`. -/
theorem matArrow_def ⦃u v : OrientedA2⦄ (e : u ⟶ v) :
    matArrow k e = Matrix.single 1 0 1 := rfl

/-- Evaluating `matArrow k` on any arrow of `OrientedA2` yields `E_{1,0}`. -/
@[simp, grind =]
theorem matArrow_apply {u v : OrientedA2} (e : u ⟶ v) :
    matArrow k e = Matrix.single 1 0 1 := rfl

/-- Ghost arrow assignment `edge ↦ E_{0,1}` of the `2 × 2` matrix Cuntz–Krieger model of
`Quiver.OrientedA2`. -/
def matGhostArrow ⦃u v : OrientedA2⦄ (_ : u ⟶ v) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.single 0 1 1

/-- Definitional unfolding of `OrientedA2.matGhostArrow`. -/
theorem matGhostArrow_def ⦃u v : OrientedA2⦄ (e : u ⟶ v) :
    matGhostArrow k e = Matrix.single 0 1 1 := rfl

/-- Evaluating `matGhostArrow k` on any arrow of `OrientedA2` yields `E_{0,1}`. -/
@[simp, grind =]
theorem matGhostArrow_apply {u v : OrientedA2} (e : u ⟶ v) :
    matGhostArrow k e = Matrix.single 0 1 1 := rfl

/-- The matrix units `(matVertex k, matArrow k, matGhostArrow k)` form a unital Cuntz–Krieger
`OrientedA2`-family in `Matrix (Fin 2) (Fin 2) k` over any semiring `k`. -/
theorem isUnitalCuntzKriegerFamily_mat :
    IsUnitalCuntzKriegerFamily (matVertex k) (matArrow k) (matGhostArrow k) := by
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ ?_, fun {u v} h ↦ ?_, fun {u v} e ↦ ?_, fun {u v} e ↦ ?_,
    fun {u v₁ v₂} e f h ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
  · rw [matVertex_def, Matrix.single_mul_single_same, mul_one]
  · rw [matVertex_def, matVertex_def]
    exact Matrix.single_mul_single_of_ne (1 : k) (toFin u) (toFin u) (toFin v)
      (toFin.injective.ne h) (1 : k)
  · cases e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [matVertex_v₁, matArrow_apply, Matrix.single_mul_single_same, mul_one]
    · rw [matArrow_apply, matVertex_v₀, Matrix.single_mul_single_same, mul_one]
    · rw [matVertex_v₀, matGhostArrow_apply, Matrix.single_mul_single_same, mul_one]
    · rw [matGhostArrow_apply, matVertex_v₁, Matrix.single_mul_single_same, mul_one]
  · cases e
    rw [matArrow_apply, matGhostArrow_apply, matVertex_v₁, Matrix.single_mul_single_same, mul_one]
  · cases e; cases f; exact absurd rfl h
  · fin_cases u
    · change matVertex k v₀ = ∑ᶠ x : Star v₀, matGhostArrow k x.2 * matArrow k x.2
      rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton, matVertex_v₀,
        matGhostArrow_apply, matArrow_apply, Matrix.single_mul_single_same, mul_one]
    · exact absurd hu not_isRegularVertex_v₁
  · have hsum : (∑ u : OrientedA2, matVertex k u) = ∑ x : Fin 2, matVertex k (toFin.symm x) :=
      Fintype.sum_equiv toFin _ _ fun _ ↦ rfl
    rw [hsum, Fin.sum_univ_two]
    change matVertex k v₀ + matVertex k v₁ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end MatrixModel

end OrientedA2

/-- Nontrivial positive witness: `Matrix (Fin 2) (Fin 2) ℤ` carries a unital Cuntz–Krieger
`OrientedA2`-family. -/
theorem exists_isUnitalCuntzKriegerFamily_matrix_int :
    ∃ (p : OrientedA2 → Matrix (Fin 2) (Fin 2) ℤ)
      (s t : ∀ ⦃u v : OrientedA2⦄, (u ⟶ v) → Matrix (Fin 2) (Fin 2) ℤ),
      IsUnitalCuntzKriegerFamily p s t :=
  ⟨OrientedA2.matVertex ℤ, OrientedA2.matArrow ℤ, OrientedA2.matGhostArrow ℤ,
    OrientedA2.isUnitalCuntzKriegerFamily_mat ℤ⟩

/-- Nontrivial separating witness: the zero family in `Matrix (Fin 2) (Fin 2) ℤ` satisfies
`IsCuntzKriegerFamily` but fails `IsUnitalCuntzKriegerFamily`, while the constant-one vertex family
fails `IsCuntzKriegerFamily`. -/
theorem exists_not_isCuntzKriegerFamily_and_not_unital_matrix_int :
    (∃ (p : OrientedA2 → Matrix (Fin 2) (Fin 2) ℤ)
      (s t : ∀ ⦃u v : OrientedA2⦄, (u ⟶ v) → Matrix (Fin 2) (Fin 2) ℤ),
      ¬ IsCuntzKriegerFamily p s t) ∧
    (∃ (p : OrientedA2 → Matrix (Fin 2) (Fin 2) ℤ)
      (s t : ∀ ⦃u v : OrientedA2⦄, (u ⟶ v) → Matrix (Fin 2) (Fin 2) ℤ),
      IsCuntzKriegerFamily p s t ∧ ¬ IsUnitalCuntzKriegerFamily p s t) := by
  refine ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun hF ↦ ?_⟩,
    ⟨fun _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, ?_, fun hU ↦ ?_⟩⟩
  · have h0 := hF.vertex_mul_of_ne OrientedA2.v₀_ne_v₁
    rw [mul_one] at h0
    exact one_ne_zero h0
  · refine ⟨fun _ ↦ zero_mul 0, fun _ ↦ zero_mul 0,
      fun _ ↦ ⟨zero_mul 0, zero_mul 0, zero_mul 0, zero_mul 0⟩,
      fun _ ↦ zero_mul 0, fun _ _ _ ↦ zero_mul 0, fun u hu ↦ ?_⟩
    have hfin : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    simp [finsum_eq_sum_of_fintype]
  · have hsum := hU.sum_vertex_eq_one
    simp only [Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum

end Quiver
