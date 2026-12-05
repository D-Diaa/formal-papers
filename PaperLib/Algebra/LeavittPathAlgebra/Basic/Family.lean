module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import Mathlib.RingTheory.Idempotents

/-!
# Cuntz--Krieger Families and Algebraic Consequences

For a quiver `E` with finite vertex set (permitting arbitrary, possibly infinite arrow types and
infinite emitters) and a unital semiring `A`, this module defines Cuntz--Krieger `E`-families
`TauCeti.CuntzKriegerFamily E A`, establishes their basic algebraic consequences (corner
orthogonality, partial-isometry absorption, range idempotents, positive and reversed path
evaluation, ring-homomorphism pushforward, and completeness of the vertex idempotents), and
provides nontrivial positive and negative witnesses on `Quiver.DisjointTwoLoopsQuiver`.

## Main declarations

* `TauCeti.CuntzKriegerFamily`, `TauCeti.CuntzKriegerFamily.ext_data`,
  `TauCeti.CuntzKriegerFamily.completeOrthogonalIdempotents`: Cuntz--Krieger `E`-families in unital
  semirings and completeness of their vertex idempotents.
* `TauCeti.CuntzKriegerFamily.realArrow_mul_ghostArrow_of_source_ne`,
  `TauCeti.CuntzKriegerFamily.realArrow_mul_ghostArrow_mul_realArrow`,
  `TauCeti.CuntzKriegerFamily.ghostArrow_mul_realArrow_mul_ghostArrow`,
  `TauCeti.CuntzKriegerFamily.isIdempotentElem_ghostArrow_mul_realArrow`,
  `TauCeti.CuntzKriegerFamily.rangeIdempotent_mul_of_ne`: partial-isometry and orthogonal
  range-idempotent laws.
* `TauCeti.CuntzKriegerFamily.realPath`, `TauCeti.CuntzKriegerFamily.ghostPath`,
  `TauCeti.CuntzKriegerFamily.map`: path evaluation and ring-homomorphism pushforward.
* `TauCeti.disjointTwoLoopsProdCKFamily`,
  `TauCeti.exists_cuntzKriegerFamily_disjointTwoLoopsQuiver`,
  `TauCeti.exists_not_cuntzKriegerFamily_disjointTwoLoopsQuiver`: nontrivial positive and negative
  witnesses.
-/

public section

namespace TauCeti

open _root_.Quiver

universe u v w z

/-! ### 1. Cuntz--Krieger families and their algebraic consequences -/

/-- A *Cuntz--Krieger `E`-family* in a unital semiring `A` for a quiver `E` with finite vertex set
consists of complete pairwise orthogonal vertex idempotents `vertex : E → A` together with
corner-compatible real-arrow elements `realArrow e` and ghost-arrow elements `ghostArrow e` (for
`e : u ⟶ v` under later-factor-first multiplication) satisfying CK1 and CK2, with no finiteness
assumption on the arrow types of `E`. -/
@[ext]
structure CuntzKriegerFamily (E : Type u) [Quiver.{v} E] [Finite E]
    (A : Type w) [Semiring A] where
  /-- Assigned vertex idempotent `P_v` at each vertex `v : E`. -/
  vertex : E → A
  /-- Assigned real-arrow generator `X_e` for each arrow `e : u ⟶ v` of `E`. -/
  realArrow : ∀ {u v : E}, (u ⟶ v) → A
  /-- Assigned ghost-arrow generator `Y_e` for each arrow `e : u ⟶ v` of `E`. -/
  ghostArrow : ∀ {u v : E}, (u ⟶ v) → A
  /-- Each vertex element `vertex v` is idempotent. -/
  vertex_idem : ∀ v : E, IsIdempotentElem (vertex v)
  /-- Distinct vertex elements are pairwise orthogonal. -/
  vertex_ortho : ∀ {u v : E}, u ≠ v → vertex u * vertex v = 0
  /-- The vertex idempotents sum to `1` under any finite enumeration of `E`. -/
  sum_vertex : ∀ [Fintype E], ∑ v : E, vertex v = 1
  /-- Left target-corner compatibility `P_v X_e = X_e` for `e : u ⟶ v`. -/
  vertex_mul_realArrow : ∀ {u v : E} (e : u ⟶ v), vertex v * realArrow e = realArrow e
  /-- Right source-corner compatibility `X_e P_u = X_e` for `e : u ⟶ v`. -/
  realArrow_mul_vertex : ∀ {u v : E} (e : u ⟶ v), realArrow e * vertex u = realArrow e
  /-- Left source-corner compatibility `P_u Y_e = Y_e` for `e : u ⟶ v`. -/
  vertex_mul_ghostArrow : ∀ {u v : E} (e : u ⟶ v), vertex u * ghostArrow e = ghostArrow e
  /-- Right target-corner compatibility `Y_e P_v = Y_e` for `e : u ⟶ v`. -/
  ghostArrow_mul_vertex : ∀ {u v : E} (e : u ⟶ v), ghostArrow e * vertex v = ghostArrow e
  /-- Diagonal first Cuntz--Krieger relation `X_e Y_e = P_v` for `e : u ⟶ v`. -/
  ck_one_diag : ∀ {u v : E} (e : u ⟶ v), realArrow e * ghostArrow e = vertex v
  /-- Off-diagonal first Cuntz--Krieger relation `X_e Y_f = 0` for distinct outgoing arrows. -/
  ck_one_offDiag : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
    (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩ → realArrow e * ghostArrow f = 0
  /-- Second Cuntz--Krieger relation `P_u = ∑_{(v, e) ∈ Star(u)} Y_e X_e` at regular `u : E`. -/
  ck_two : ∀ (u : E), Quiver.IsRegularVertex u → ∀ [Fintype (Quiver.Star u)],
    vertex u = ∑ s : Quiver.Star u, ghostArrow s.2 * realArrow s.2

attribute [simp, grind =] CuntzKriegerFamily.vertex_mul_realArrow
  CuntzKriegerFamily.realArrow_mul_vertex CuntzKriegerFamily.vertex_mul_ghostArrow
  CuntzKriegerFamily.ghostArrow_mul_vertex CuntzKriegerFamily.ck_one_diag

namespace CuntzKriegerFamily

section Semiring

variable {E : Type u} [Quiver.{v} E] [Finite E] {A : Type w} [Semiring A]

@[simp, grind =] theorem vertex_mul_self (C : CuntzKriegerFamily E A) (v : E) :
    C.vertex v * C.vertex v = C.vertex v := (C.vertex_idem v).eq

/-- Pointwise extensionality criterion for Cuntz--Krieger `E`-families. -/
theorem ext_data {C C' : CuntzKriegerFamily E A} (hv : ∀ v : E, C.vertex v = C'.vertex v)
    (hx : ∀ {u v : E} (e : u ⟶ v), C.realArrow e = C'.realArrow e)
    (hy : ∀ {u v : E} (e : u ⟶ v), C.ghostArrow e = C'.ghostArrow e) : C = C' :=
  CuntzKriegerFamily.ext (funext hv) (funext fun _ ↦ funext fun _ ↦ funext hx)
    (funext fun _ ↦ funext fun _ ↦ funext hy)

@[simp, grind =] theorem vertex_mul_realArrow_of_ne (C : CuntzKriegerFamily E A) {u v u' : E}
    (e : u ⟶ v) (h : u' ≠ v) : C.vertex u' * C.realArrow e = 0 := by
  rw [← C.vertex_mul_realArrow e, ← mul_assoc, C.vertex_ortho h, zero_mul]

@[simp, grind =] theorem realArrow_mul_vertex_of_ne (C : CuntzKriegerFamily E A) {u v u' : E}
    (e : u ⟶ v) (h : u ≠ u') : C.realArrow e * C.vertex u' = 0 := by
  rw [← C.realArrow_mul_vertex e, mul_assoc, C.vertex_ortho h, mul_zero]

@[simp, grind =] theorem vertex_mul_ghostArrow_of_ne (C : CuntzKriegerFamily E A) {u v u' : E}
    (e : u ⟶ v) (h : u' ≠ u) : C.vertex u' * C.ghostArrow e = 0 := by
  rw [← C.vertex_mul_ghostArrow e, ← mul_assoc, C.vertex_ortho h, zero_mul]

@[simp, grind =] theorem ghostArrow_mul_vertex_of_ne (C : CuntzKriegerFamily E A) {u v u' : E}
    (e : u ⟶ v) (h : v ≠ u') : C.ghostArrow e * C.vertex u' = 0 := by
  rw [← C.ghostArrow_mul_vertex e, mul_assoc, C.vertex_ortho h, mul_zero]

/-- Arrows with distinct source vertices satisfy `X_e Y_f = 0` from corner orthogonality. -/
theorem realArrow_mul_ghostArrow_of_source_ne (C : CuntzKriegerFamily E A)
    {u v u' v' : E} (e : u ⟶ v) (f : u' ⟶ v') (h : u ≠ u') :
    C.realArrow e * C.ghostArrow f = 0 := by
  rw [← C.realArrow_mul_vertex e, ← C.vertex_mul_ghostArrow f, mul_assoc,
    ← mul_assoc (C.vertex u), C.vertex_ortho h, zero_mul, mul_zero]

/-- Partial-isometry absorption `X_e Y_e X_e = X_e` for every arrow `e`. -/
theorem realArrow_mul_ghostArrow_mul_realArrow (C : CuntzKriegerFamily E A)
    {u v : E} (e : u ⟶ v) : C.realArrow e * C.ghostArrow e * C.realArrow e = C.realArrow e := by
  rw [C.ck_one_diag, C.vertex_mul_realArrow]

/-- Partial-isometry absorption `Y_e X_e Y_e = Y_e` for every arrow `e`. -/
theorem ghostArrow_mul_realArrow_mul_ghostArrow (C : CuntzKriegerFamily E A)
    {u v : E} (e : u ⟶ v) : C.ghostArrow e * C.realArrow e * C.ghostArrow e = C.ghostArrow e := by
  rw [mul_assoc, C.ck_one_diag, C.ghostArrow_mul_vertex]

/-- For every arrow `e : u ⟶ v`, the range element `Y_e X_e` at `u` is idempotent. -/
theorem isIdempotentElem_ghostArrow_mul_realArrow (C : CuntzKriegerFamily E A)
    {u v : E} (e : u ⟶ v) : IsIdempotentElem (C.ghostArrow e * C.realArrow e) := by
  change (C.ghostArrow e * C.realArrow e) * (C.ghostArrow e * C.realArrow e) = _
  rw [← mul_assoc, C.ghostArrow_mul_realArrow_mul_ghostArrow]

/-- Range idempotents `Y_e X_e` and `Y_f X_f` of distinct outgoing arrows in `Quiver.Star u` are
orthogonal. -/
theorem rangeIdempotent_mul_of_ne (C : CuntzKriegerFamily E A)
    {u v v' : E} (e : u ⟶ v) (f : u ⟶ v') (h : (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩) :
    (C.ghostArrow e * C.realArrow e) * (C.ghostArrow f * C.realArrow f) = 0 := by
  rw [mul_assoc (C.ghostArrow e), ← mul_assoc (C.realArrow e), C.ck_one_offDiag e f h,
    zero_mul, mul_zero]

/-- Positive path evaluation in `A` attached to a Cuntz--Krieger family `C`. -/
def realPath (C : CuntzKriegerFamily E A) {u v : E} : Path u v → A
  | .nil => C.vertex u
  | .cons p e => C.realArrow e * C.realPath p

/-- Reversed ghost-path evaluation in `A` attached to a Cuntz--Krieger family `C`. -/
def ghostPath (C : CuntzKriegerFamily E A) {u v : E} : Path u v → A
  | .nil => C.vertex u
  | .cons p e => C.ghostPath p * C.ghostArrow e

@[simp, grind =] theorem realPath_nil (C : CuntzKriegerFamily E A) (v : E) :
    C.realPath (Path.nil : Path v v) = C.vertex v := by rw [realPath]

@[simp, grind =] theorem ghostPath_nil (C : CuntzKriegerFamily E A) (v : E) :
    C.ghostPath (Path.nil : Path v v) = C.vertex v := by rw [ghostPath]

@[simp, grind =] theorem realPath_cons (C : CuntzKriegerFamily E A) {u v u' : E}
    (p : Path u v) (e : v ⟶ u') : C.realPath (p.cons e) = C.realArrow e * C.realPath p := by
  rw [realPath]

@[simp, grind =] theorem ghostPath_cons (C : CuntzKriegerFamily E A) {u v u' : E}
    (p : Path u v) (e : v ⟶ u') : C.ghostPath (p.cons e) = C.ghostPath p * C.ghostArrow e := by
  rw [ghostPath]

@[simp, grind =] theorem realPath_toPath (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    C.realPath e.toPath = C.realArrow e := by
  change C.realPath (Path.nil.cons e) = _; rw [realPath_cons, realPath_nil, C.realArrow_mul_vertex]

@[simp, grind =] theorem ghostPath_toPath (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    C.ghostPath e.toPath = C.ghostArrow e := by
  change C.ghostPath (Path.nil.cons e) = _
  rw [ghostPath_cons, ghostPath_nil, C.vertex_mul_ghostArrow]

/-- Pushforward of a Cuntz--Krieger `E`-family along any unital ring homomorphism `φ : A → B`. -/
def map {B : Type z} [Semiring B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (C : CuntzKriegerFamily E A) : CuntzKriegerFamily E B where
  vertex v := φ (C.vertex v)
  realArrow e := φ (C.realArrow e)
  ghostArrow e := φ (C.ghostArrow e)
  vertex_idem v := by
    change φ (C.vertex v) * φ (C.vertex v) = φ (C.vertex v); rw [← map_mul, C.vertex_mul_self]
  vertex_ortho h := by rw [← map_mul, C.vertex_ortho h, map_zero]
  sum_vertex := by intro _; rw [← map_sum, C.sum_vertex, map_one]
  vertex_mul_realArrow e := by rw [← map_mul, C.vertex_mul_realArrow]
  realArrow_mul_vertex e := by rw [← map_mul, C.realArrow_mul_vertex]
  vertex_mul_ghostArrow e := by rw [← map_mul, C.vertex_mul_ghostArrow]
  ghostArrow_mul_vertex e := by rw [← map_mul, C.ghostArrow_mul_vertex]
  ck_one_diag e := by rw [← map_mul, C.ck_one_diag]
  ck_one_offDiag e f h := by rw [← map_mul, C.ck_one_offDiag e f h, map_zero]
  ck_two u hu := by
    intro _; rw [C.ck_two u hu, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_mul φ _ _

@[simp, grind =] theorem map_vertex {B : Type z} [Semiring B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (φ : F) (C : CuntzKriegerFamily E A) (v : E) :
    (C.map φ).vertex v = φ (C.vertex v) := by rw [map]

@[simp, grind =] theorem map_realArrow {B : Type z} [Semiring B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (φ : F) (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    (C.map φ).realArrow e = φ (C.realArrow e) := by rw [map]

@[simp, grind =] theorem map_ghostArrow {B : Type z} [Semiring B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (φ : F) (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    (C.map φ).ghostArrow e = φ (C.ghostArrow e) := by rw [map]

@[simp] theorem map_id (C : CuntzKriegerFamily E A) : C.map (RingHom.id A) = C :=
  ext_data (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp] theorem map_comp {B C₀ : Type*} [Semiring B] [Semiring C₀]
    (ψ : B →+* C₀) (φ : A →+* B) (C : CuntzKriegerFamily E A) :
    C.map (ψ.comp φ) = (C.map φ).map ψ :=
  ext_data (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

end Semiring

section Fintype

variable {E : Type u} [Quiver.{v} E] [Fintype E] {A : Type w} [Semiring A]

/-- The vertex assignment of a Cuntz--Krieger family on a `Fintype` quiver forms a
`CompleteOrthogonalIdempotents` family. -/
theorem completeOrthogonalIdempotents (C : CuntzKriegerFamily E A) :
    CompleteOrthogonalIdempotents C.vertex :=
  ⟨⟨C.vertex_mul_self, fun _ _ h ↦ C.vertex_ortho h⟩, C.sum_vertex⟩

end Fintype

end CuntzKriegerFamily

section Witnesses

private def boolPair : DisjointTwoLoopsQuiver → ℤ × ℤ | false => (1, 0) | true => (0, 1)

/-- Concrete Cuntz--Krieger family on `ℤ × ℤ` for `Quiver.DisjointTwoLoopsQuiver`. -/
def disjointTwoLoopsProdCKFamily : CuntzKriegerFamily DisjointTwoLoopsQuiver (ℤ × ℤ) where
  vertex := boolPair
  realArrow {u _} _ := boolPair u
  ghostArrow {u _} _ := boolPair u
  vertex_idem v := by change Bool at v; cases v <;> rfl
  vertex_ortho {u v} huv := by
    change Bool at u v; cases u <;> cases v <;> first | exact absurd rfl huv | rfl
  sum_vertex := by
    intro inst; obtain rfl : inst = instFintypeDisjointTwoLoopsQuiver := Subsingleton.elim _ _; rfl
  vertex_mul_realArrow {u _} e := by obtain ⟨rfl⟩ := e; change Bool at u; cases u <;> rfl
  realArrow_mul_vertex {u _} _ := by change Bool at u; cases u <;> rfl
  vertex_mul_ghostArrow {u _} _ := by change Bool at u; cases u <;> rfl
  ghostArrow_mul_vertex {u _} e := by obtain ⟨rfl⟩ := e; change Bool at u; cases u <;> rfl
  ck_one_diag {u _} e := by obtain ⟨rfl⟩ := e; change Bool at u; cases u <;> rfl
  ck_one_offDiag {_ _ _} e f h := by obtain ⟨rfl⟩ := e; obtain ⟨rfl⟩ := f; exact absurd rfl h
  ck_two u _ := by
    intro _
    have _ : Unique (Quiver.Star u) := ⟨⟨u, ⟨rfl⟩⟩, fun ⟨_, ⟨hw⟩⟩ ↦ by subst hw; rfl⟩
    rw [Fintype.sum_unique]; change Bool at u; cases u <;> rfl

/-- Positive non-vacuity witness: `Quiver.DisjointTwoLoopsQuiver` admits a Cuntz--Krieger family in
`ℤ × ℤ` with distinct nonzero vertex idempotents. -/
theorem exists_cuntzKriegerFamily_disjointTwoLoopsQuiver :
    ∃ C : CuntzKriegerFamily DisjointTwoLoopsQuiver (ℤ × ℤ), C.vertex false ≠ C.vertex true :=
  ⟨disjointTwoLoopsProdCKFamily, fun h ↦ one_ne_zero (congrArg Prod.fst h : (1 : ℤ) = 0)⟩

/-- Negative non-tautology witness: the constant unit assignment on `Quiver.DisjointTwoLoopsQuiver`
in `ℤ` does not form a Cuntz--Krieger family. -/
theorem exists_not_cuntzKriegerFamily_disjointTwoLoopsQuiver :
    ∃ (P : DisjointTwoLoopsQuiver → ℤ) (X Y : ∀ {u v : DisjointTwoLoopsQuiver}, (u ⟶ v) → ℤ),
      ¬ ∃ C : CuntzKriegerFamily DisjointTwoLoopsQuiver ℤ,
          C.vertex = P ∧ (∀ {u v} (e : u ⟶ v), C.realArrow e = X e) ∧
            (∀ {u v} (e : u ⟶ v), C.ghostArrow e = Y e) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun ⟨C, hP, _, _⟩ ↦ ?_⟩
  have hortho := C.vertex_ortho (u := (false : DisjointTwoLoopsQuiver))
    (v := (true : DisjointTwoLoopsQuiver)) Bool.false_ne_true
  rw [hP] at hortho; simp at hortho

end Witnesses

end TauCeti
