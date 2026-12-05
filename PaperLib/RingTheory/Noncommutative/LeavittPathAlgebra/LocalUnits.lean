module

public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

/-!
# Local-Units Leavitt Path Algebras over Arbitrary Quivers

For an arbitrary commutative ring `k` and an arbitrary quiver `V` (whose vertex set `V` and arrow
types `u ⟶ v` may both be infinite), the two-sided Cuntz–Krieger ideal `cuntzKriegerIdeal k V` in
`TauCeti.pathAlgebra k (Symmetrify V)` is already defined without finiteness hypotheses on `V`.
Forming the ring-congruence quotient
`PaperLib.Quiver.NonUnitalLeavittPathAlgebra k V := (cuntzKriegerIdeal k V).ringCon.Quotient` yields
the universal Leavitt path algebra $L_k(V)$ in full vertex-infinite generality:
1. **Finite-sum vertex local units on path algebras (`namespace PaperLib.PathAlgebra`)**:
   every finite family of elements in `TauCeti.pathAlgebra k Q` admits a finite set of vertices
   `F : Finset Q` whose idempotent sum `∑ v ∈ F, vertexIdempotent k v` acts as a two-sided identity
   on every member of the family (`exists_finset_sum_vertexIdempotent_mul_eq_self`), forcing every
   `TwoSidedIdeal` of `TauCeti.pathAlgebra k Q` to be closed under `k`-scalar multiplication
   (`smul_mem_twoSidedIdeal`).
2. **Non-unital Cuntz–Krieger families and universal quotient (`namespace PaperLib.Quiver`)**:
   `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily`, path evaluations
   `PaperLib.Quiver.nuRealPath` and `PaperLib.Quiver.nuGhostPath` with self-contraction
   `nuRealPath_mul_nuGhostPath_self`, the quotient algebra
   `PaperLib.Quiver.NonUnitalLeavittPathAlgebra k V`, canonical generators (`vertex`, `arrow`,
   `ghostArrow`, `realPath`, `ghostPath`), universal `NonUnitalAlgHom` factorization
   `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.lift`, and finite-sum vertex local units
   (`exists_finset_sum_vertex_mul_eq_self`).
3. **Unital specialization, faithful scalar non-degeneracy, and infinite non-unitality**:
   when `[Finite V]`, `NonUnitalLeavittPathAlgebra k V` carries canonical `Ring` and `Algebra k`
   instances (`1 = ∑ v : V, vertex k v`) together with the canonical `k`-algebra isomorphism
   `algEquivLeavittPathAlgebra :
   NonUnitalLeavittPathAlgebra k V ≃ₐ[k] LeavittPathAlgebra k V`. Over any commutative ring `k`
   and arbitrary `V`, base-changing the integral faithful representation proves
   `smul_vertex_eq_zero_iff` (`c • vertex k u = 0 ↔ c = 0`), generator nonvanishing
   (`vertex_ne_zero`, `arrow_ne_zero`, `ghostArrow_ne_zero`, `realPath_ne_zero`,
   `ghostPath_ne_zero`), `instNontrivial`, and infinite-vertex non-unitality
   (`not_exists_two_sided_one_of_infinite`). All theorems are proved under standard Lean axioms.

## Main declarations
* `PaperLib.PathAlgebra.exists_finset_sum_vertexIdempotent_mul_eq_self`,
  `PaperLib.PathAlgebra.smul_mem_twoSidedIdeal`.
* `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily`, `PaperLib.Quiver.nuRealPath`,
  `PaperLib.Quiver.nuGhostPath`, `PaperLib.Quiver.NonUnitalLeavittPathAlgebra`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.mk`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.vertex`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.arrow`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostArrow`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.realPath`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostPath`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.lift`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_finset_sum_vertex_mul_eq_self`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.smul_mem_twoSidedIdeal`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.eq_top_of_forall_vertex_mem`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.algEquivLeavittPathAlgebra`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.smul_vertex_eq_zero_iff`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.not_exists_two_sided_one_of_infinite`.

## References
* Gene D. Abrams, *Morita equivalence for rings with local units*, Communications in Algebra
  (1983), doi:10.1080/00927878308822881.
* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
* T. Y. Lam, *Lectures on Modules and Rings*, Springer New York, NY (1999),
  doi:10.1007/978-1-4612-0525-8.
-/
public section
open scoped BigOperators TensorProduct
universe u v w w'

/-! ### 1. Finite-sum vertex local units on path algebras -/
namespace PaperLib.PathAlgebra
open TauCeti.PathAlgebra
section PathLocalUnits
variable {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
/-- For any single element `a : pathAlgebra k Q`, there exists a finite vertex subset `F : Finset Q`
such that for every `F' : Finset Q` with `F ⊆ F'`, `∑ v ∈ F', vertexIdempotent k v` acts as a
two-sided identity on `a`. -/
theorem exists_finset_vertexIdempotent_mul_eq_self_of_subset (a : TauCeti.pathAlgebra k Q) :
    ∃ F : Finset Q, ∀ {F' : Finset Q}, F ⊆ F' →
      (∑ v ∈ F', vertexIdempotent k v) * a = a ∧
        a * (∑ v ∈ F', vertexIdempotent k v) = a := by
  classical
  induction a using induction_linear with
  | zero => exact ⟨∅, fun _ ↦ ⟨mul_zero _, zero_mul _⟩⟩
  | add f g ihf ihg =>
    obtain ⟨Ff, hFf⟩ := ihf; obtain ⟨Fg, hFg⟩ := ihg
    refine ⟨Ff ∪ Fg, fun {F'} hsub ↦ ?_⟩
    obtain ⟨hfL, hfR⟩ := hFf (Finset.union_subset_iff.mp hsub).1
    obtain ⟨hgL, hgR⟩ := hFg (Finset.union_subset_iff.mp hsub).2
    exact ⟨by rw [mul_add, hfL, hgL], by rw [add_mul, hfR, hgR]⟩
  | single x c =>
    refine ⟨{x.1, x.2.1}, fun {F'} hsub ↦ ?_⟩
    have hx1 : x.1 ∈ F' := hsub (by simp)
    have hx2 : x.2.1 ∈ F' := hsub (by simp)
    constructor
    · rw [Finset.sum_mul, Finset.sum_eq_single x.2.1]
      · rw [single_eq_smul_ofPath, mul_smul_comm]
        rcases x with ⟨u, w, p⟩; rw [vertexIdempotent_mul_ofPath]
      · intro v _ hvw
        rw [single_eq_smul_ofPath, mul_smul_comm, vertexIdempotent_mul_ofPath_of_ne x hvw,
          smul_zero]
      · intro habs; exact absurd hx2 habs
    · rw [Finset.mul_sum, Finset.sum_eq_single x.1]
      · rw [single_eq_smul_ofPath, smul_mul_assoc]
        rcases x with ⟨u, w, p⟩; rw [ofPath_mul_vertexIdempotent]
      · intro v _ hvu
        rw [single_eq_smul_ofPath, smul_mul_assoc]
        rcases x with ⟨u, w, p⟩
        have hnot : (⟨v, v, Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath Q).2.1 ≠ u := hvu
        rw [vertexIdempotent_eq_ofPath, ofPath_mul_ofPath_of_not_composable hnot, smul_zero]
      · intro habs; exact absurd hx1 habs

private theorem exists_finset_sum_vertexIdempotent_mul_eq_self_aux
    (s : Finset (TauCeti.pathAlgebra k Q)) :
    ∃ F : Finset Q, ∀ {F' : Finset Q}, F ⊆ F' → ∀ a ∈ s,
      (∑ v ∈ F', vertexIdempotent k v) * a = a ∧
        a * (∑ v ∈ F', vertexIdempotent k v) = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a s' _ ih =>
    obtain ⟨Fa, hFa⟩ := exists_finset_vertexIdempotent_mul_eq_self_of_subset a
    obtain ⟨Fs, hFs⟩ := ih
    refine ⟨Fa ∪ Fs, fun {F'} hsub b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hFa (Finset.union_subset_iff.mp hsub).1
    · exact hFs (Finset.union_subset_iff.mp hsub).2 b hbs

/-- **Local units of a path algebra**: every finite subset `s : Finset (pathAlgebra k Q)` admits a
finite set of vertices `F : Finset Q` whose idempotent sum `∑ v ∈ F, vertexIdempotent k v` acts as a
two-sided identity on every element of `s`. -/
theorem exists_finset_sum_vertexIdempotent_mul_eq_self (s : Finset (TauCeti.pathAlgebra k Q)) :
    ∃ F : Finset Q, ∀ a ∈ s,
      (∑ v ∈ F, vertexIdempotent k v) * a = a ∧
        a * (∑ v ∈ F, vertexIdempotent k v) = a := by
  obtain ⟨F, hF⟩ := exists_finset_sum_vertexIdempotent_mul_eq_self_aux s
  exact ⟨F, fun a ha ↦ hF Finset.Subset.rfl a ha⟩
end PathLocalUnits
section PathIdealSMul
variable {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q]
/-- Every two-sided ideal `I` of `TauCeti.pathAlgebra k Q` is automatically closed under `k`-scalar
multiplication, via finite-sum vertex local units (`r • a = (r • u) * a ∈ I`). -/
theorem smul_mem_twoSidedIdeal (I : TwoSidedIdeal (TauCeti.pathAlgebra k Q)) (r : k)
    {a : TauCeti.pathAlgebra k Q} (ha : a ∈ I) : r • a ∈ I := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_sum_vertexIdempotent_mul_eq_self ({a} : Finset _)
  obtain ⟨hL, -⟩ := hF a (Finset.mem_singleton_self a)
  rw [← hL, ← smul_mul_assoc]
  exact I.mul_mem_left _ _ ha

/-- Ring congruences coming from `TwoSidedIdeal`s of `TauCeti.pathAlgebra k Q` respect `k`-scalar
multiplication. -/
theorem ringCon_smul (I : TwoSidedIdeal (TauCeti.pathAlgebra k Q)) (r : k)
    {x y : TauCeti.pathAlgebra k Q} (hxy : I.ringCon x y) :
    I.ringCon (r • x) (r • y) := by
  rw [I.rel_iff] at hxy ⊢
  rw [← smul_sub]
  exact smul_mem_twoSidedIdeal I r hxy
end PathIdealSMul
end PaperLib.PathAlgebra

/-! ### 2. Non-unital Cuntz–Krieger families and universal quotient `NonUnitalLeavittPathAlgebra` -/
namespace PaperLib.Quiver
open _root_.Quiver
section NonUnitalCuntzKrieger
variable {V : Type u} [_root_.Quiver.{v} V] {A : Type w} [NonUnitalSemiring A]
/-- A **non-unital Cuntz–Krieger quiver family** `(p, s, t)` in an arbitrary `NonUnitalSemiring A`:
pairwise orthogonal vertex idempotents `p : V → A` together with real and ghost arrow elements
`s, t : (u ⟶ v) → A` satisfying corner compatibility, `(CK1)` `s e * t e = p v` and `s e * t f = 0`
for distinct outgoing arrows, and `(CK2)` `p u = ∑ᶠ x : Star u, t x.2 * s x.2` at regular vertices.
No multiplicative identity `1 ∈ A` is required. -/
@[expose] def IsNonUnitalCuntzKriegerFamily (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) : Prop :=
  (∀ u : V, p u * p u = p u) ∧
  (∀ {u v : V}, u ≠ v → p u * p v = 0) ∧
  (∀ {u v : V} (e : u ⟶ v), p v * s e = s e ∧ s e * p u = s e ∧
    p u * t e = t e ∧ t e * p v = t e) ∧
  (∀ {u v : V} (e : u ⟶ v), s e * t e = p v) ∧
  (∀ {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂),
    (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ → s e * t f = 0) ∧
  (∀ u : V, IsRegularVertex u → p u = ∑ᶠ x : Star u, t x.2 * s x.2)

/-- On a unital semiring `B`, `IsNonUnitalCuntzKriegerFamily` agrees identically with
`IsCuntzKriegerFamily`. -/
@[simp]
theorem isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily {B : Type w'} [Semiring B]
    {p : V → B} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → B} :
    IsNonUnitalCuntzKriegerFamily p s t ↔ IsCuntzKriegerFamily p s t := Iff.rfl

/-- Real path evaluation `σ(α)` in a `NonUnitalSemiring A`. -/
@[expose] def nuRealPath (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u : V} :
    ∀ {w : V}, Path u w → A
  | _, .nil => p u
  | _, .cons α e => s e * nuRealPath p s α

/-- Ghost path evaluation `τ(α)` in a `NonUnitalSemiring A`. -/
@[expose] def nuGhostPath (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {u : V} :
    ∀ {w : V}, Path u w → A
  | _, .nil => p u
  | _, .cons α e => nuGhostPath p t α * t e

/-- Real path evaluation at the trivial path `Path.nil` equals `p u`. -/
@[simp] theorem nuRealPath_nil (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (u : V) :
    nuRealPath p s (.nil : Path u u) = p u := rfl

/-- Real path evaluation at `α.cons e` multiplies `s e` on the left of `nuRealPath p s α`. -/
@[simp] theorem nuRealPath_cons (p : V → A) (s : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    {u x w : V} (α : Path u x) (e : x ⟶ w) :
    nuRealPath p s (α.cons e) = s e * nuRealPath p s α := rfl

/-- Ghost path evaluation at the trivial path `Path.nil` equals `p u`. -/
@[simp] theorem nuGhostPath_nil (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (u : V) :
    nuGhostPath p t (.nil : Path u u) = p u := rfl

/-- Ghost path evaluation at `α.cons e` multiplies `t e` on the right of `nuGhostPath p t α`. -/
@[simp] theorem nuGhostPath_cons (p : V → A) (t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    {u x w : V} (α : Path u x) (e : x ⟶ w) :
    nuGhostPath p t (α.cons e) = nuGhostPath p t α * t e := rfl

/-- Target vertex idempotent absorbs `nuRealPath` on the left. -/
theorem IsNonUnitalCuntzKriegerFamily.vertex_mul_nuRealPath
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    p w * nuRealPath p s α = nuRealPath p s α := by
  cases α with
  | nil => exact hF.1 u
  | cons α' e => rw [nuRealPath_cons, ← mul_assoc, (hF.2.2.1 e).1]

/-- Source vertex idempotent absorbs `nuRealPath` on the right. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_vertex
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    nuRealPath p s α * p u = nuRealPath p s α := by
  induction α with
  | nil => exact hF.1 u
  | cons α' e ih =>
    cases α' with
    | nil => rw [nuRealPath_cons, nuRealPath_nil, mul_assoc, hF.1 u, (hF.2.2.1 e).2.1]
    | cons α'' f => rw [nuRealPath_cons, mul_assoc, ih]

/-- Source vertex idempotent absorbs `nuGhostPath` on the left. -/
theorem IsNonUnitalCuntzKriegerFamily.vertex_mul_nuGhostPath
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    p u * nuGhostPath p t α = nuGhostPath p t α := by
  induction α with
  | nil => exact hF.1 u
  | cons α' e ih =>
    cases α' with
    | nil => rw [nuGhostPath_cons, nuGhostPath_nil, ← mul_assoc, hF.1 u, (hF.2.2.1 e).2.2.1]
    | cons α'' f => rw [nuGhostPath_cons, ← mul_assoc, ih]

/-- Target vertex idempotent absorbs `nuGhostPath` on the right. -/
theorem IsNonUnitalCuntzKriegerFamily.nuGhostPath_mul_vertex
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    nuGhostPath p t α * p w = nuGhostPath p t α := by
  cases α with
  | nil => exact hF.1 u
  | cons α' e => rw [nuGhostPath_cons, mul_assoc, (hF.2.2.1 e).2.2.2]

/-- Self-contraction identity `σ(α) τ(α) = p_w` for any path `α : Path u w` in a non-unital
Cuntz–Krieger family. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_self
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    nuRealPath p s α * nuGhostPath p t α = p w := by
  induction α with
  | nil => exact hF.1 u
  | @cons x y α' e ih =>
    calc (s e * nuRealPath p s α') * (nuGhostPath p t α' * t e)
      _ = s e * ((nuRealPath p s α' * nuGhostPath p t α') * t e) := by simp only [mul_assoc]
      _ = s e * (p x * t e) := by rw [ih]
      _ = s e * t e := by rw [(hF.2.2.1 e).2.2.1]
      _ = p y := hF.2.2.2.1 e

/-- Pushing a non-unital Cuntz–Krieger family forward along a `NonUnitalRingHom` `φ : A →ₙ+* B`. -/
theorem IsNonUnitalCuntzKriegerFamily.map {B : Type w'} [NonUnitalSemiring B]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) (φ : A →ₙ+* B) :
    IsNonUnitalCuntzKriegerFamily (fun u ↦ φ (p u)) (fun _ _ e ↦ φ (s e))
      (fun _ _ e ↦ φ (t e)) := by
  refine ⟨fun u ↦ by rw [← map_mul, hF.1 u],
    fun {u v} h ↦ by rw [← map_mul, hF.2.1 h, map_zero],
    fun {u v} e ↦ ⟨by rw [← map_mul, (hF.2.2.1 e).1],
      by rw [← map_mul, (hF.2.2.1 e).2.1],
      by rw [← map_mul, (hF.2.2.1 e).2.2.1],
      by rw [← map_mul, (hF.2.2.1 e).2.2.2]⟩,
    fun {u v} e ↦ by rw [← map_mul, hF.2.2.2.1 e],
    fun {u v₁ v₂} e f h ↦ by rw [← map_mul, hF.2.2.2.2.1 e f h, map_zero],
    fun u hu ↦ ?_⟩
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  change φ (p u) = ∑ᶠ x : Star u, φ (t x.2) * φ (s x.2)
  have hsum := hF.2.2.2.2.2 u hu
  rw [finsum_eq_sum_of_fintype] at hsum ⊢
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_mul φ _ _
end NonUnitalCuntzKrieger
/-- The **universal (possibly non-unital) Leavitt path algebra** `L_k(V)` of an arbitrary quiver
`V` over a commutative ring `k`, defined as `(cuntzKriegerIdeal k V).ringCon.Quotient`. -/
@[expose] def NonUnitalLeavittPathAlgebra (k : Type w) [CommRing k] (V : Type u)
    [_root_.Quiver.{v} V] : Type (max u v w) :=
  (cuntzKriegerIdeal k V).ringCon.Quotient
namespace NonUnitalLeavittPathAlgebra
section InstancesAndGenerators
variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V]
/-- Non-unital associative ring structure on `NonUnitalLeavittPathAlgebra k V`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (NonUnitalLeavittPathAlgebra k V) :=
  inferInstanceAs (NonUnitalRing (cuntzKriegerIdeal k V).ringCon.Quotient)

/-- Default `0` inhabitant on `NonUnitalLeavittPathAlgebra k V`. -/
noncomputable instance instInhabited : Inhabited (NonUnitalLeavittPathAlgebra k V) := ⟨0⟩

/-- Scalar multiplication by `k` on `NonUnitalLeavittPathAlgebra k V`. -/
noncomputable instance instSMul : SMul k (NonUnitalLeavittPathAlgebra k V) where
  smul r := Quotient.map' (r • ·) fun _ _ hxy ↦
    PaperLib.PathAlgebra.ringCon_smul (cuntzKriegerIdeal k V) r hxy

/-- `k`-module structure on `NonUnitalLeavittPathAlgebra k V`. -/
noncomputable instance instModule : Module k (NonUnitalLeavittPathAlgebra k V) where
  one_smul := Quotient.ind' fun x ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (one_smul k x)
  mul_smul r s := Quotient.ind' fun x ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (mul_smul r s x)
  smul_zero _ := congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (smul_zero _)
  smul_add r := Quotient.ind₂' fun x y ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (smul_add r x y)
  add_smul r s := Quotient.ind' fun x ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (add_smul r s x)
  zero_smul := Quotient.ind' fun x ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (zero_smul k x)

/-- Left scalar-tower compatibility `r • (x * y) = (r • x) * y` on `NonUnitalLeavittPathAlgebra`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower k (NonUnitalLeavittPathAlgebra k V) (NonUnitalLeavittPathAlgebra k V) where
  smul_assoc r := Quotient.ind₂' fun x y ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (smul_mul_assoc r x y)

/-- Right scalar-multiplication commutativity `r • (x * y) = x * (r • y)` on
`NonUnitalLeavittPathAlgebra`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass k (NonUnitalLeavittPathAlgebra k V) (NonUnitalLeavittPathAlgebra k V) where
  smul_comm r := Quotient.ind₂' fun x y ↦
    congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (mul_smul_comm r x y).symm

/-- Canonical surjective non-unital `k`-algebra quotient map
`TauCeti.pathAlgebra k (Symmetrify V) →ₙₐ[k] NonUnitalLeavittPathAlgebra k V`. -/
@[expose] noncomputable def mk :
    TauCeti.pathAlgebra k (Symmetrify V) →ₙₐ[k] NonUnitalLeavittPathAlgebra k V where
  toFun := (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Surjectivity of `NonUnitalLeavittPathAlgebra.mk`. -/
theorem mk_surjective : Function.Surjective (mk k V) :=
  fun z ↦ @Quotient.exists_rep _ (cuntzKriegerIdeal k V).ringCon.toSetoid z

/-- An element of the doubled path algebra maps to `0` under `mk k V` iff it lies in
`cuntzKriegerIdeal k V`. -/
@[simp]
theorem mk_eq_zero_iff {x : TauCeti.pathAlgebra k (Symmetrify V)} :
    mk k V x = 0 ↔ x ∈ cuntzKriegerIdeal k V := by
  change @Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid x =
    @Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid 0 ↔ _
  rw [Quotient.eq'']
  exact (((cuntzKriegerIdeal k V).rel_iff x 0).trans (by rw [sub_zero]))

/-- Equality of images under `mk k V` iff the difference lies in `cuntzKriegerIdeal k V`. -/
theorem mk_eq_mk_iff {x y : TauCeti.pathAlgebra k (Symmetrify V)} :
    mk k V x = mk k V y ↔ x - y ∈ cuntzKriegerIdeal k V := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
variable {V}
/-- Canonical vertex idempotent `p_u` in `NonUnitalLeavittPathAlgebra k V`. -/
@[expose] noncomputable def vertex (u : V) : NonUnitalLeavittPathAlgebra k V :=
  mk k V (TauCeti.doubledVertexIdempotent k u)

/-- Canonical real arrow generator `s_e` in `NonUnitalLeavittPathAlgebra k V` for `e : u ⟶ v`. -/
@[expose] noncomputable def arrow ⦃u v : V⦄ (e : u ⟶ v) : NonUnitalLeavittPathAlgebra k V :=
  mk k V (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e))

/-- Canonical ghost arrow generator `t_e` in `NonUnitalLeavittPathAlgebra k V` for `e : u ⟶ v`. -/
@[expose] noncomputable def ghostArrow ⦃u v : V⦄ (e : u ⟶ v) : NonUnitalLeavittPathAlgebra k V :=
  mk k V (TauCeti.PathAlgebra.ofArrow (_root_.Quiver.reverse (Symmetrify.of.map e)))

/-- Canonical real path evaluation `σ(α)` in `NonUnitalLeavittPathAlgebra k V`. -/
@[expose] noncomputable def realPath {u w : V} (α : Path u w) : NonUnitalLeavittPathAlgebra k V :=
  nuRealPath (vertex k (V := V)) (arrow k) α

/-- Canonical ghost path evaluation `τ(α)` in `NonUnitalLeavittPathAlgebra k V`. -/
@[expose] noncomputable def ghostPath {u w : V} (α : Path u w) : NonUnitalLeavittPathAlgebra k V :=
  nuGhostPath (vertex k (V := V)) (ghostArrow k) α

/-- Definitional quotient-image formula for `vertex k u`. -/
theorem vertex_def (u : V) : vertex k u = mk k V (TauCeti.doubledVertexIdempotent k u) := rfl

/-- Definitional quotient-image formula for `arrow k e`. -/
theorem arrow_def {u v : V} (e : u ⟶ v) :
    arrow k e = mk k V (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e)) := rfl

/-- Definitional quotient-image formula for `ghostArrow k e`. -/
theorem ghostArrow_def {u v : V} (e : u ⟶ v) : ghostArrow k e =
    mk k V (TauCeti.PathAlgebra.ofArrow (_root_.Quiver.reverse (Symmetrify.of.map e))) := rfl

/-- Definitional evaluation formula for `realPath k α`. -/
theorem realPath_def {u w : V} (α : Path u w) :
    realPath k α = nuRealPath (vertex k (V := V)) (arrow k) α := rfl

/-- Definitional evaluation formula for `ghostPath k α`. -/
theorem ghostPath_def {u w : V} (α : Path u w) :
    ghostPath k α = nuGhostPath (vertex k (V := V)) (ghostArrow k) α := rfl

/-- `realPath` on `Path.nil` equals `vertex k u`. -/
@[simp] theorem realPath_nil (u : V) : realPath k (.nil : Path u u) = vertex k u := rfl

/-- `realPath` on `α.cons e` equals `arrow k e * realPath k α`. -/
@[simp] theorem realPath_cons {u x w : V} (α : Path u x) (e : x ⟶ w) :
    realPath k (α.cons e) = arrow k e * realPath k α := rfl

/-- `ghostPath` on `Path.nil` equals `vertex k u`. -/
@[simp] theorem ghostPath_nil (u : V) : ghostPath k (.nil : Path u u) = vertex k u := rfl

/-- `ghostPath` on `α.cons e` equals `ghostPath k α * ghostArrow k e`. -/
@[simp] theorem ghostPath_cons {u x w : V} (α : Path u x) (e : x ⟶ w) :
    ghostPath k (α.cons e) = ghostPath k α * ghostArrow k e := rfl

variable (V) in
/-- The canonical generators `(vertex, arrow, ghostArrow)` form a non-unital Cuntz–Krieger
`V`-family in `NonUnitalLeavittPathAlgebra k V` for any quiver `V`. -/
theorem isNonUnitalCuntzKriegerFamily_universal :
    IsNonUnitalCuntzKriegerFamily (vertex k (V := V)) (arrow k) (ghostArrow k) := by
  refine ⟨fun u ↦ ?_, fun {u v} h ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f h ↦ ?_, fun u hu ↦ ?_⟩
  · rw [vertex, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_self]
  · rw [vertex, vertex, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne
        (TauCeti.symmetrify_of_obj_bijective.1.ne h), map_zero]
  · rw [vertex, arrow, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_ofArrow_self]
  · rw [arrow, vertex, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.ofArrow_mul_vertexIdempotent_self]
  · rw [vertex, ghostArrow, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_ofArrow_self]
  · rw [ghostArrow, vertex, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.ofArrow_mul_vertexIdempotent_self]
  · rw [arrow, ghostArrow, ← map_mul,
      TauCeti.ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, vertex, mk_eq_mk_iff]
    exact headBacktrack_sub_mem_cuntzKriegerIdeal k e
  · rw [arrow, ghostArrow, ← map_mul, mk_eq_zero_iff, cuntzKriegerIdeal_eq_span]
    apply TwoSidedIdeal.subset_span
    rw [cuntzKriegerRelatorSet_def]
    exact Or.inr (Or.inl ⟨u, v₁, v₂, e, f, h, rfl⟩)
  · have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype, vertex]
    have hsum : ∑ x : Star u, ghostArrow k x.2 * arrow k x.2 =
        mk k V (∑ x : Star u, TauCeti.tailBacktrackElem k x.2) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [ghostArrow, arrow, ← map_mul,
          TauCeti.ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem]
    rw [hsum, mk_eq_mk_iff]
    have hrel := regularVertex_sub_mem_cuntzKriegerIdeal k hu
    rwa [finsum_eq_sum_of_fintype] at hrel

/-- Idempotency `vertex k u * vertex k u = vertex k u`. -/
@[simp] theorem vertex_mul_self (u : V) : vertex k u * vertex k u = vertex k u :=
  (isNonUnitalCuntzKriegerFamily_universal k V).1 u

/-- Mutual orthogonality `vertex k u * vertex k v = 0` for `u ≠ v`. -/
theorem vertex_mul_of_ne {u v : V} (h : u ≠ v) : vertex k u * vertex k v = 0 :=
  (isNonUnitalCuntzKriegerFamily_universal k V).2.1 h

/-- Left target absorption `vertex k v * arrow k e = arrow k e`. -/
@[simp] theorem vertex_mul_arrow {u v : V} (e : u ⟶ v) : vertex k v * arrow k e = arrow k e :=
  ((isNonUnitalCuntzKriegerFamily_universal k V).2.2.1 e).1

/-- Right source absorption `arrow k e * vertex k u = arrow k e`. -/
@[simp] theorem arrow_mul_vertex {u v : V} (e : u ⟶ v) : arrow k e * vertex k u = arrow k e :=
  ((isNonUnitalCuntzKriegerFamily_universal k V).2.2.1 e).2.1

/-- Left source absorption `vertex k u * ghostArrow k e = ghostArrow k e`. -/
@[simp] theorem vertex_mul_ghostArrow {u v : V} (e : u ⟶ v) :
    vertex k u * ghostArrow k e = ghostArrow k e :=
  ((isNonUnitalCuntzKriegerFamily_universal k V).2.2.1 e).2.2.1

/-- Right target absorption `ghostArrow k e * vertex k v = ghostArrow k e`. -/
@[simp] theorem ghostArrow_mul_vertex {u v : V} (e : u ⟶ v) :
    ghostArrow k e * vertex k v = ghostArrow k e :=
  ((isNonUnitalCuntzKriegerFamily_universal k V).2.2.1 e).2.2.2

/-- Diagonal Cuntz–Krieger relation `(CK1)` `arrow k e * ghostArrow k e = vertex k v`. -/
@[simp] theorem arrow_mul_ghostArrow_self {u v : V} (e : u ⟶ v) :
    arrow k e * ghostArrow k e = vertex k v :=
  (isNonUnitalCuntzKriegerFamily_universal k V).2.2.2.1 e

/-- Off-diagonal Cuntz–Krieger relation `(CK1)` `arrow k e * ghostArrow k f = 0` for distinct
arrows in `Star u`. -/
theorem arrow_mul_ghostArrow_of_star_ne {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂)
    (h : (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩) : arrow k e * ghostArrow k f = 0 :=
  (isNonUnitalCuntzKriegerFamily_universal k V).2.2.2.2.1 e f h

/-- Arrows with distinct source vertices satisfy `arrow k e * ghostArrow k f = 0`. -/
theorem arrow_mul_ghostArrow_of_source_ne {u₁ v₁ u₂ v₂ : V} (e : u₁ ⟶ v₁) (f : u₂ ⟶ v₂)
    (h : u₁ ≠ u₂) : arrow k e * ghostArrow k f = 0 := by
  rw [← arrow_mul_vertex k e, ← vertex_mul_ghostArrow k f, mul_assoc,
    ← mul_assoc (vertex k u₁), vertex_mul_of_ne k h, zero_mul, mul_zero]

/-- Regular-vertex Cuntz–Krieger relation `(CK2)` expressed as a finsum over `Star u`. -/
theorem vertex_eq_finsum_star {u : V} (hu : IsRegularVertex u) :
    vertex k u = ∑ᶠ x : Star u, ghostArrow k x.2 * arrow k x.2 :=
  (isNonUnitalCuntzKriegerFamily_universal k V).2.2.2.2.2 u hu

/-- Regular-vertex Cuntz–Krieger relation `(CK2)` expressed as a finite sum over `Star u`. -/
theorem vertex_eq_sum_star {u : V} (hu : IsRegularVertex u) [Fintype (Star u)] :
    vertex k u = ∑ x : Star u, ghostArrow k x.2 * arrow k x.2 := by
  rw [vertex_eq_finsum_star k hu, finsum_eq_sum_of_fintype]

/-- Path self-contraction `realPath k α * ghostPath k α = vertex k w` for `α : Path u w`. -/
@[simp] theorem realPath_mul_ghostPath_self {u w : V} (α : Path u w) :
    realPath k α * ghostPath k α = vertex k w :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_mul_nuGhostPath_self α

/-! ### 3. Universal `NonUnitalAlgHom` factorization and local units -/
private def evalDoubledArrow {A : Type*} (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    {x y : Symmetrify V} (b : x ⟶ y) : A := Sum.elim (@s x y) (@t y x) b

private theorem evalDoubledArrow_left {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsNonUnitalCuntzKriegerFamily p s t)
    {x y : Symmetrify V} (b : x ⟶ y) :
    p y * evalDoubledArrow s t b = evalDoubledArrow s t b := by
  rcases b with e | e; exacts [(hF.2.2.1 e).1, (hF.2.2.1 e).2.2.1]

private theorem evalDoubledArrow_right {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsNonUnitalCuntzKriegerFamily p s t)
    {x y : Symmetrify V} (b : x ⟶ y) :
    evalDoubledArrow s t b * p x = evalDoubledArrow s t b := by
  rcases b with e | e; exacts [(hF.2.2.1 e).2.1, (hF.2.2.1 e).2.2.2]

private def evalDoubledPath {A : Type*} [NonUnitalSemiring A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) {x : Symmetrify V} :
    ∀ {y : Symmetrify V}, Path x y → A
  | _, .nil => p x
  | _, .cons q b => evalDoubledArrow s t b * evalDoubledPath p s t q

private theorem evalDoubledPath_mul_source {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {x y : Symmetrify V} (q : Path x y) :
    evalDoubledPath p s t q * p x = evalDoubledPath p s t q := by
  induction q with
  | nil => exact hF.1 x
  | cons q' b ih =>
    rcases q' with _ | ⟨q'', b'⟩
    · dsimp only [evalDoubledPath]; rw [mul_assoc, hF.1 x, evalDoubledArrow_right hF b]
    · dsimp only [evalDoubledPath] at ih ⊢; rw [mul_assoc, ih]

private theorem target_mul_evalDoubledPath {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {x y : Symmetrify V} (q : Path x y) :
    p y * evalDoubledPath p s t q = evalDoubledPath p s t q := by
  cases q with
  | nil => exact hF.1 x
  | cons q' b => dsimp only [evalDoubledPath]; rw [← mul_assoc, evalDoubledArrow_left hF b]

private theorem evalDoubledPath_comp {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t)
    {a b c : Symmetrify V} (q₁ : Path a b) (q₂ : Path c a) :
    evalDoubledPath p s t q₁ * evalDoubledPath p s t q₂ =
      evalDoubledPath p s t (q₂.comp q₁) := by
  induction q₁ with
  | nil => exact target_mul_evalDoubledPath hF q₂
  | cons q₁' b ih => dsimp only [evalDoubledPath, Path.comp_cons]; rw [mul_assoc, ih]

private theorem evalDoubledPath_mul_of_ne {A : Type*} [NonUnitalSemiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t)
    {x y : TauCeti.Quiver.TotalPath (Symmetrify V)} (hne : y.2.1 ≠ x.1) :
    evalDoubledPath p s t x.2.2 * evalDoubledPath p s t y.2.2 = 0 := by
  rw [← evalDoubledPath_mul_source hF x.2.2, ← target_mul_evalDoubledPath hF y.2.2,
    mul_assoc, ← mul_assoc (p x.1), hF.2.1 hne.symm, zero_mul, mul_zero]

private noncomputable def liftDoubledNonUnitalAlgHom
    {A : Type*} [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) :
    TauCeti.pathAlgebra k (Symmetrify V) →ₙₐ[k] A :=
  TauCeti.PathAlgebra.liftNonUnitalAlgHom k
    (fun x : TauCeti.Quiver.TotalPath (Symmetrify V) ↦ evalDoubledPath p s t x.2.2)
    (fun q₁ q₂ ↦ evalDoubledPath_comp hF q₁ q₂)
    (fun hne ↦ evalDoubledPath_mul_of_ne hF hne)

private theorem liftDoubledNonUnitalAlgHom_vertex
    {A : Type*} [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) (u : V) :
    liftDoubledNonUnitalAlgHom k p s t hF (TauCeti.doubledVertexIdempotent k u) = p u := by
  rw [liftDoubledNonUnitalAlgHom, TauCeti.doubledVertexIdempotent_def,
    TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]; rfl

private theorem liftDoubledNonUnitalAlgHom_inl
    {A : Type*} [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    liftDoubledNonUnitalAlgHom k p s t hF
      (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e)) = s e := by
  rw [liftDoubledNonUnitalAlgHom, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]
  exact (hF.2.2.1 e).2.1

private theorem liftDoubledNonUnitalAlgHom_inr
    {A : Type*} [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    liftDoubledNonUnitalAlgHom k p s t hF
      (TauCeti.PathAlgebra.ofArrow (_root_.Quiver.reverse (Symmetrify.of.map e))) = t e := by
  rw [liftDoubledNonUnitalAlgHom, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]
  exact (hF.2.2.1 e).2.2.2

private theorem cuntzKriegerIdeal_le_ker_liftDoubledNonUnital
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) :
    cuntzKriegerIdeal k V ≤
      TwoSidedIdeal.ker (liftDoubledNonUnitalAlgHom k p s t hF :
        TauCeti.pathAlgebra k (Symmetrify V) →ₙ+* A) := by
  rw [cuntzKriegerIdeal_eq_span, TwoSidedIdeal.span_le, cuntzKriegerRelatorSet_subset_iff]
  refine ⟨fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hne ↦ ?_, fun {u} hu ↦ ?_⟩
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]
    change liftDoubledNonUnitalAlgHom k p s t hF (TauCeti.headBacktrackElem k e) =
      liftDoubledNonUnitalAlgHom k p s t hF (TauCeti.doubledVertexIdempotent k v)
    rw [← TauCeti.ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul,
      liftDoubledNonUnitalAlgHom_inl, liftDoubledNonUnitalAlgHom_inr,
      liftDoubledNonUnitalAlgHom_vertex, hF.2.2.2.1 e]
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change liftDoubledNonUnitalAlgHom k p s t hF _ = 0
    rw [map_mul, liftDoubledNonUnitalAlgHom_inl, liftDoubledNonUnitalAlgHom_inr,
      hF.2.2.2.2.1 e f hne]
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]
    have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype]
    change liftDoubledNonUnitalAlgHom k p s t hF (TauCeti.doubledVertexIdempotent k u) =
      liftDoubledNonUnitalAlgHom k p s t hF (∑ x : Star u, TauCeti.tailBacktrackElem k x.2)
    have hck2 := hF.2.2.2.2.2 u hu
    rw [finsum_eq_sum_of_fintype] at hck2
    rw [liftDoubledNonUnitalAlgHom_vertex, map_sum, hck2]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← TauCeti.ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul,
        liftDoubledNonUnitalAlgHom_inr, liftDoubledNonUnitalAlgHom_inl]

/-- **Universal property of `NonUnitalLeavittPathAlgebra k V`**: any non-unital Cuntz–Krieger
`V`-family `(p, s, t)` in a non-unital `k`-algebra `A` lifts to a `NonUnitalAlgHom`
`NonUnitalLeavittPathAlgebra k V →ₙₐ[k] A`, with no finiteness restriction on `V`. -/
noncomputable def lift
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) :
    NonUnitalLeavittPathAlgebra k V →ₙₐ[k] A where
  toFun := @Quotient.lift _ _ (cuntzKriegerIdeal k V).ringCon.toSetoid
    (liftDoubledNonUnitalAlgHom k p s t hF) fun x y hxy ↦ by
      have hmem : x - y ∈ cuntzKriegerIdeal k V := ((cuntzKriegerIdeal k V).rel_iff x y).mp hxy
      have hker := cuntzKriegerIdeal_le_ker_liftDoubledNonUnital k p s t hF hmem
      rw [TwoSidedIdeal.mem_ker] at hker
      change liftDoubledNonUnitalAlgHom k p s t hF (x - y) = 0 at hker
      rwa [map_sub, sub_eq_zero] at hker
  map_smul' r := Quotient.ind' fun x ↦ map_smul (liftDoubledNonUnitalAlgHom k p s t hF) r x
  map_zero' := map_zero (liftDoubledNonUnitalAlgHom k p s t hF)
  map_add' := Quotient.ind₂' fun x y ↦ map_add (liftDoubledNonUnitalAlgHom k p s t hF) x y
  map_mul' := Quotient.ind₂' fun x y ↦ map_mul (liftDoubledNonUnitalAlgHom k p s t hF) x y

private theorem lift_mk
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t)
    (x : TauCeti.pathAlgebra k (Symmetrify V)) :
    lift k p s t hF (mk k V x) = liftDoubledNonUnitalAlgHom k p s t hF x := rfl

/-- `lift` sends `vertex k u` to `p u`. -/
@[simp] theorem lift_vertex
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) (u : V) :
    lift k p s t hF (vertex k u) = p u := by
  rw [vertex, lift_mk]; exact liftDoubledNonUnitalAlgHom_vertex k p s t hF u

/-- `lift` sends `arrow k e` to `s e`. -/
@[simp] theorem lift_arrow
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    lift k p s t hF (arrow k e) = s e := by
  rw [arrow, lift_mk]; exact liftDoubledNonUnitalAlgHom_inl k p s t hF e

/-- `lift` sends `ghostArrow k e` to `t e`. -/
@[simp] theorem lift_ghostArrow
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    lift k p s t hF (ghostArrow k e) = t e := by
  rw [ghostArrow, lift_mk]; exact liftDoubledNonUnitalAlgHom_inr k p s t hF e

/-- `lift` sends `realPath k α` to `nuRealPath p s α`. -/
@[simp] theorem lift_realPath
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    lift k p s t hF (realPath k α) = nuRealPath p s α := by
  induction α with
  | nil => simp
  | cons α' e ih => simp [ih]

/-- `lift` sends `ghostPath k α` to `nuGhostPath p t α`. -/
@[simp] theorem lift_ghostPath
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w : V} (α : Path u w) :
    lift k p s t hF (ghostPath k α) = nuGhostPath p t α := by
  induction α with
  | nil => simp
  | cons α' e ih => simp [ih]

variable {k} in
/-- Two `NonUnitalAlgHom`s out of `NonUnitalLeavittPathAlgebra k V` coincide iff they agree on all
vertex idempotents, real arrows, and ghost arrows. -/
@[ext] theorem nonUnitalAlgHom_ext
    {A : Type*} [NonUnitalNonAssocSemiring A] [Module k A]
    {φ ψ : NonUnitalLeavittPathAlgebra k V →ₙₐ[k] A}
    (hv : ∀ u : V, φ (vertex k u) = ψ (vertex k u))
    (hs : ∀ {u v : V} (e : u ⟶ v), φ (arrow k e) = ψ (arrow k e))
    (ht : ∀ {u v : V} (e : u ⟶ v), φ (ghostArrow k e) = ψ (ghostArrow k e)) : φ = ψ := by
  have hpath : ∀ x : TauCeti.Quiver.TotalPath (Symmetrify V),
      φ (mk k V (TauCeti.PathAlgebra.ofPath x)) = ψ (mk k V (TauCeti.PathAlgebra.ofPath x)) := by
    rintro ⟨a, b, q⟩
    induction q with
    | nil =>
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 a
      rw [← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath, ← TauCeti.doubledVertexIdempotent_def]
      exact hv u
    | @cons x y q' b' ih =>
      have hcons : (⟨a, y, q'.cons b'⟩ : TauCeti.Quiver.TotalPath (Symmetrify V)) =
          ⟨a, y, q'.comp b'.toPath⟩ := rfl
      rw [hcons, ← TauCeti.PathAlgebra.ofPath_mul_ofPath_of_comp b'.toPath q',
        ← TauCeti.PathAlgebra.ofArrow_eq_ofPath, map_mul, map_mul, map_mul, ih]
      congr 1
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      obtain ⟨v, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 y
      rcases b' with e | e
      · exact hs e
      · exact ht e
  have hcomp : φ.comp (mk k V) = ψ.comp (mk k V) :=
    TauCeti.PathAlgebra.nonUnitalAlgHom_ext k hpath
  ext z; obtain ⟨x, rfl⟩ := mk_surjective k V z
  exact DFunLike.congr_fun hcomp x

/-- **Local units of `NonUnitalLeavittPathAlgebra k V`**: for any finite subset
`s : Finset (NonUnitalLeavittPathAlgebra k V)`, there exists a finite vertex subset `F : Finset V`
whose idempotent sum `∑ v ∈ F, vertex k v` acts as a two-sided identity on every `a ∈ s`. -/
theorem exists_finset_sum_vertex_mul_eq_self (s : Finset (NonUnitalLeavittPathAlgebra k V)) :
    ∃ F : Finset V, ∀ a ∈ s,
      (∑ v ∈ F, vertex k v) * a = a ∧ a * (∑ v ∈ F, vertex k v) = a := by
  classical
  let liftElem : NonUnitalLeavittPathAlgebra k V → TauCeti.pathAlgebra k (Symmetrify V) :=
    fun a ↦ Classical.choose (mk_surjective k V a)
  have hlift : ∀ a, mk k V (liftElem a) = a :=
    fun a ↦ Classical.choose_spec (mk_surjective k V a)
  obtain ⟨FQ, hFQ⟩ := PaperLib.PathAlgebra.exists_finset_sum_vertexIdempotent_mul_eq_self
    (s.image liftElem)
  let invObj : Symmetrify V → V := Function.surjInv TauCeti.symmetrify_of_obj_bijective.2
  have hbij : Function.Bijective (Symmetrify.of.obj : V → Symmetrify V) :=
    TauCeti.symmetrify_of_obj_bijective
  have hinv_right : ∀ x : Symmetrify V, Symmetrify.of.obj (invObj x) = x :=
    Function.surjInv_eq hbij.2
  have hinv_inj : Function.Injective invObj :=
    Function.RightInverse.injective hinv_right
  refine ⟨FQ.image invObj, fun a ha ↦ ?_⟩
  obtain ⟨hL, hR⟩ := hFQ (liftElem a) (Finset.mem_image_of_mem liftElem ha)
  have hsum_eq : ∑ v ∈ FQ.image invObj, vertex k v =
      mk k V (∑ x ∈ FQ, TauCeti.PathAlgebra.vertexIdempotent k x) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinv_inj h, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [vertex, TauCeti.doubledVertexIdempotent_def, hinv_right x]
  rw [hsum_eq, ← hlift a, ← map_mul, ← map_mul, hL, hR]; exact ⟨rfl, rfl⟩

/-- Monotonicity of finite-sum vertex local units: if `(∑ v ∈ F, vertex k v) * a = a` and
`F ⊆ F'`, then `(∑ v ∈ F', vertex k v) * a = a`. -/
theorem sum_vertex_mul_eq_self_of_subset {F F' : Finset V}
    {a : NonUnitalLeavittPathAlgebra k V}
    (ha : (∑ v ∈ F, vertex k v) * a = a) (hsub : F ⊆ F') :
    (∑ v ∈ F', vertex k v) * a = a := by
  classical
  have idem_prod : (∑ v ∈ F', vertex k v) * (∑ w ∈ F, vertex k w) = ∑ w ∈ F, vertex k w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.sum_mul, Finset.sum_eq_single w]
    · exact vertex_mul_self k w
    · intro v _ hvw; exact vertex_mul_of_ne k hvw
    · intro habs; exact absurd (hsub hw) habs
  rw [← ha, ← mul_assoc, idem_prod]

/-- If `(∑ v ∈ F, vertex k v) * a = a` and `w ∉ F`, then `vertex k w * a = 0`. -/
theorem vertex_mul_eq_zero_of_notMem {F : Finset V} {w : V}
    {a : NonUnitalLeavittPathAlgebra k V}
    (ha : (∑ v ∈ F, vertex k v) * a = a) (hw : w ∉ F) :
    vertex k w * a = 0 := by
  rw [← ha, ← mul_assoc, Finset.mul_sum, Finset.sum_eq_zero]
  · exact zero_mul a
  · intro v hv; exact vertex_mul_of_ne k (fun h ↦ hw (h ▸ hv))

/-- Every two-sided ideal `J` of `NonUnitalLeavittPathAlgebra k V` is closed under `k`-scalar
multiplication (`r • a ∈ J`). -/
theorem smul_mem_twoSidedIdeal (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V))
    (r : k) {a : NonUnitalLeavittPathAlgebra k V} (ha : a ∈ J) : r • a ∈ J := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_sum_vertex_mul_eq_self k ({a} : Finset _)
  obtain ⟨hL, -⟩ := hF a (Finset.mem_singleton_self a)
  rw [← hL, ← smul_mul_assoc]; exact J.mul_mem_left _ _ ha

/-- A two-sided ideal `J` of `NonUnitalLeavittPathAlgebra k V` containing every vertex idempotent
`vertex k v` equals `⊤`. -/
theorem eq_top_of_forall_vertex_mem {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)}
    (hJ : ∀ v : V, vertex k v ∈ J) : J = ⊤ := by
  classical
  rw [eq_top_iff]; intro a _
  obtain ⟨F, hF⟩ := exists_finset_sum_vertex_mul_eq_self k ({a} : Finset _)
  obtain ⟨hL, -⟩ := hF a (Finset.mem_singleton_self a)
  rw [← hL]; exact J.mul_mem_right _ _ (J.finsetSum_mem F _ fun v _ ↦ hJ v)
end InstancesAndGenerators

/-! ### 4. Unital specialization for `[Finite V]` and carrier equivalence -/
section FiniteUnitalInstances
variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V] [Finite V]
/-- Unital ring structure on `NonUnitalLeavittPathAlgebra k V` when `V` is finite. -/
noncomputable instance instRingOfFinite : Ring (NonUnitalLeavittPathAlgebra k V) :=
  let _ : Finite (Symmetrify V) := by
    let _ := Fintype.ofFinite V; exact Finite.of_fintype (Symmetrify V)
  inferInstanceAs (Ring (cuntzKriegerIdeal k V).ringCon.Quotient)

/-- `k`-algebra structure on `NonUnitalLeavittPathAlgebra k V` when `V` is finite. -/
noncomputable instance instAlgebraOfFinite : Algebra k (NonUnitalLeavittPathAlgebra k V) :=
  let _ : Finite (Symmetrify V) := by
    let _ := Fintype.ofFinite V; exact Finite.of_fintype (Symmetrify V)
  { toSMul := instSMul k V
    algebraMap := (cuntzKriegerIdeal k V).ringCon.mk'.comp
      (algebraMap k (TauCeti.pathAlgebra k (Symmetrify V)))
    commutes' := fun r ↦ Quotient.ind' fun x ↦
      congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (Algebra.commutes r x)
    smul_def' := fun r ↦ Quotient.ind' fun x ↦
      congrArg (@Quotient.mk'' _ (cuntzKriegerIdeal k V).ringCon.toSetoid) (Algebra.smul_def r x) }
end FiniteUnitalInstances

section FintypeSumOne
variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V]
/-- When `V` is finite, `1 = ∑ u : V, vertex k u` in `NonUnitalLeavittPathAlgebra k V`. -/
theorem sum_vertex_eq_one_of_fintype [Fintype V] :
    ∑ u : V, vertex k u = (1 : NonUnitalLeavittPathAlgebra k V) := by
  let _ : Fintype (Symmetrify V) := TauCeti.instFintypeSymmetrify V
  change ∑ u : V, mk k V (TauCeti.doubledVertexIdempotent k u) = mk k V 1
  rw [← map_sum, TauCeti.PathAlgebra.one_def]; congr 1
  exact Finset.sum_bij (fun u _ ↦ Symmetrify.of.obj u)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ TauCeti.symmetrify_of_obj_bijective.1 h)
    (fun x _ ↦ let ⟨u, hu⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      ⟨u, Finset.mem_univ u, hu⟩)
    (fun u _ ↦ TauCeti.doubledVertexIdempotent_def k u)
end FintypeSumOne

section FiniteUnitalBridge
variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V] [Finite V]
/-- **Canonical `k`-algebra isomorphism** identifying `NonUnitalLeavittPathAlgebra k V` (when
`[Finite V]`) with the unital algebra `LeavittPathAlgebra k V`. -/
noncomputable def algEquivLeavittPathAlgebra :
    NonUnitalLeavittPathAlgebra k V ≃ₐ[k] LeavittPathAlgebra k V := by
  let hU := LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V
  let toLPA_nu : NonUnitalLeavittPathAlgebra k V →ₙₐ[k] LeavittPathAlgebra k V :=
    lift k (LeavittPathAlgebra.vertex k (V := V)) (LeavittPathAlgebra.arrow k)
      (LeavittPathAlgebra.ghostArrow k) (isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily.mpr
        hU.1)
  have h1_to : toLPA_nu 1 = 1 := by
    let _ := Fintype.ofFinite V
    rw [← sum_vertex_eq_one_of_fintype k V, map_sum, ← hU.sum_vertex_eq_one]
    exact Finset.sum_congr rfl fun u _ ↦ lift_vertex k _ _ _ _ u
  let toLPA : NonUnitalLeavittPathAlgebra k V →ₐ[k] LeavittPathAlgebra k V :=
    { toFun := toLPA_nu
      map_one' := h1_to
      map_mul' := toLPA_nu.map_mul'
      map_zero' := toLPA_nu.map_zero'
      map_add' := toLPA_nu.map_add'
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (toLPA_nu.map_smul' r 1).trans (congrArg (r • ·) h1_to) }
  have hNU_unital : IsUnitalCuntzKriegerFamily (vertex k (V := V)) (arrow k) (ghostArrow k) := by
    let _ := Fintype.ofFinite V
    rw [isUnitalCuntzKriegerFamily_iff_sum]
    exact ⟨isNonUnitalCuntzKriegerFamily_universal k V, sum_vertex_eq_one_of_fintype k V⟩
  let fromLPA : LeavittPathAlgebra k V →ₐ[k] NonUnitalLeavittPathAlgebra k V :=
    LeavittPathAlgebra.liftAlgHom k (vertex k (V := V)) (arrow k) (ghostArrow k) hNU_unital
  refine AlgEquiv.ofAlgHom toLPA fromLPA ?_ ?_
  · exact LeavittPathAlgebra.algHom_ext
      (fun u ↦ by change toLPA_nu (fromLPA _) = _; simp [toLPA_nu, fromLPA])
      (fun e ↦ by change toLPA_nu (fromLPA _) = _; simp [toLPA_nu, fromLPA])
      (fun e ↦ by change toLPA_nu (fromLPA _) = _; simp [toLPA_nu, fromLPA])
  · refine AlgHom.ext fun z ↦ ?_
    have hext : (fromLPA.toNonUnitalAlgHom).comp toLPA.toNonUnitalAlgHom =
        NonUnitalAlgHom.id k (NonUnitalLeavittPathAlgebra k V) :=
      nonUnitalAlgHom_ext
        (fun u ↦ by change fromLPA (toLPA_nu (vertex k u)) = vertex k u; simp [toLPA_nu, fromLPA])
        (fun e ↦ by change fromLPA (toLPA_nu (arrow k e)) = arrow k e; simp [toLPA_nu, fromLPA])
        (fun e ↦ by
          change fromLPA (toLPA_nu (ghostArrow k e)) = ghostArrow k e; simp [toLPA_nu, fromLPA])
    exact DFunLike.congr_fun hext z

/-- `algEquivLeavittPathAlgebra` sends `vertex k u` to `LeavittPathAlgebra.vertex k u`. -/
@[simp] theorem algEquivLeavittPathAlgebra_vertex (u : V) :
    algEquivLeavittPathAlgebra k V (vertex k u) = LeavittPathAlgebra.vertex k u := by
  dsimp [algEquivLeavittPathAlgebra]
  exact lift_vertex k _ _ _ (isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily.mpr
    (LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V).1) u

/-- `algEquivLeavittPathAlgebra` sends `arrow k e` to `LeavittPathAlgebra.arrow k e`. -/
@[simp] theorem algEquivLeavittPathAlgebra_arrow {u v : V} (e : u ⟶ v) :
    algEquivLeavittPathAlgebra k V (arrow k e) = LeavittPathAlgebra.arrow k e := by
  dsimp [algEquivLeavittPathAlgebra]
  exact lift_arrow k _ _ _ (isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily.mpr
    (LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V).1) e

/-- `algEquivLeavittPathAlgebra` sends `ghostArrow k e` to `LeavittPathAlgebra.ghostArrow k e`. -/
@[simp] theorem algEquivLeavittPathAlgebra_ghostArrow {u v : V} (e : u ⟶ v) :
    algEquivLeavittPathAlgebra k V (ghostArrow k e) = LeavittPathAlgebra.ghostArrow k e := by
  dsimp [algEquivLeavittPathAlgebra]
  exact lift_ghostArrow k _ _ _ (isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily.mpr
    (LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V).1) e
end FiniteUnitalBridge

/-! ### 5. Faithful scalar non-degeneracy for arbitrary `V` and non-unitality when `[Infinite V]` -/

section FaithfulAndInfinite
variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]
private theorem exists_fixed_unimodular_of_idempotent_ne_zero {B : Type*}
    {P : Module.End ℤ (B →₀ ℤ)} (hidem : P * P = P) (hne : P ≠ 0) :
    ∃ (z : B →₀ ℤ) (φ : (B →₀ ℤ) →ₗ[ℤ] ℤ), P z = z ∧ φ z = 1 := by
  classical
  have hex : ∃ x : B →₀ ℤ, P x ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  set y : B →₀ ℤ := P x
  have hy_fix : P y = y := by change (P * P) x = P x; rw [hidem]
  let I : Ideal ℤ := Ideal.span (Set.range fun b : B ↦ y b)
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hI0 : I = ⊥ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator I,
        show Submodule.IsPrincipal.generator I = 0 from hg0, Submodule.span_zero_singleton]
    apply hx; ext b
    have hmem : y b ∈ I := Ideal.subset_span ⟨b, rfl⟩
    rwa [hI0, Ideal.mem_bot] at hmem
  let z : B →₀ ℤ := y.mapRange (· / g) (Int.zero_ediv g)
  have hgz : g • z = y := by
    ext b
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, z, Finsupp.mapRange_apply]
    have hyb : y b ∈ I := Ideal.subset_span ⟨b, rfl⟩
    obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hyb
    change y b = q * g at hq
    exact Int.mul_ediv_cancel' ⟨q, by rw [hq, mul_comm]⟩
  have hz_fix : P z = z := by
    have hsmul : g • P z = g • z := by rw [← LinearMap.map_smul, hgz, hy_fix]
    exact smul_right_injective (B →₀ ℤ) hg_ne hsmul
  have hg_mem : g ∈ Submodule.span ℤ (Set.range fun b : B ↦ y b) :=
    Submodule.IsPrincipal.generator_mem I
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_mem
  have hw_one : ∑ b ∈ w.support, w b * z b = 1 := by
    apply mul_left_cancel₀ hg_ne
    rw [mul_one]
    calc g * ∑ b ∈ w.support, w b * z b
      _ = ∑ b ∈ w.support, w b * (g * z b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ b ∈ w.support, w b • y b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hgb : g * z b = y b := by simpa using DFunLike.congr_fun hgz b
          rw [hgb, smul_eq_mul]
      _ = g := hw
  let φ : (B →₀ ℤ) →ₗ[ℤ] ℤ := ∑ b ∈ w.support, w b • Finsupp.lapply b
  refine ⟨z, φ, hz_fix, ?_⟩
  simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  exact hw_one

/-- Exact scalar non-degeneracy of every vertex idempotent: `c • vertex k u = 0 ↔ c = 0` over any
commutative ring `k` and arbitrary quiver `V`. -/
@[simp] theorem smul_vertex_eq_zero_iff (c : k) (u : V) :
    c • vertex k u = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by rw [hc, zero_smul]⟩
  let B := V × List (Σ a b : V, a ⟶ b) × ℕ
  let M := B →₀ ℤ
  let bc : Module.End ℤ M →ₙ+* Module.End k (k ⊗[ℤ] M) :=
    (Module.End.baseChangeHom ℤ k M).toRingHom.toNonUnitalRingHom
  have hCK_Z : IsNonUnitalCuntzKriegerFamily (LeavittPathAlgebra.freeRepVertex ℤ (V := V))
      (LeavittPathAlgebra.freeRepArrow ℤ) (LeavittPathAlgebra.freeRepGhostArrow ℤ) :=
    isNonUnitalCuntzKriegerFamily_iff_isCuntzKriegerFamily.mpr
      (LeavittPathAlgebra.isCuntzKriegerFamily_freeRep ℤ V)
  let ρ : NonUnitalLeavittPathAlgebra k V →ₙₐ[k] Module.End k (k ⊗[ℤ] M) :=
    lift k (fun v ↦ bc (LeavittPathAlgebra.freeRepVertex ℤ v))
      (fun _ _ e ↦ bc (LeavittPathAlgebra.freeRepArrow ℤ e))
      (fun _ _ e ↦ bc (LeavittPathAlgebra.freeRepGhostArrow ℤ e))
      (hCK_Z.map bc)
  have hρ : ρ (c • vertex k u) = 0 := by rw [h0, map_zero]
  rw [map_smul] at hρ; dsimp only [ρ] at hρ; rw [lift_vertex] at hρ
  obtain ⟨z, φ, hz_fix, hφz⟩ := exists_fixed_unimodular_of_idempotent_ne_zero
    (hCK_Z.1 u) (LeavittPathAlgebra.freeRepVertex_ne_zero ℤ u)
  have heval := LinearMap.congr_fun hρ ((1 : k) ⊗ₜ[ℤ] z)
  have hbc : bc (LeavittPathAlgebra.freeRepVertex ℤ u) ((1 : k) ⊗ₜ[ℤ] z) = (1 : k) ⊗ₜ[ℤ] z := by
    change (LeavittPathAlgebra.freeRepVertex ℤ u).baseChange k ((1 : k) ⊗ₜ[ℤ] z) = _
    rw [LinearMap.baseChange_tmul, hz_fix]
  rw [LinearMap.smul_apply, LinearMap.zero_apply, hbc, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] at heval
  have hlin := congrArg ((TensorProduct.AlgebraTensorModule.rid ℤ k k).toLinearMap ∘ₗ
    φ.baseChange k) heval
  simpa [LinearMap.baseChange_tmul, hφz] using hlin

/-- Over a nontrivial ring `k`, every vertex idempotent `vertex k u` in
`NonUnitalLeavittPathAlgebra k V` is nonzero (even when `V` is infinite). -/
@[simp] theorem vertex_ne_zero [Nontrivial k] (u : V) : vertex k u ≠ 0 := by
  intro h0
  have h1 : (1 : k) • vertex k u = 0 := by rw [one_smul, h0]
  exact one_ne_zero ((smul_vertex_eq_zero_iff k (1 : k) u).mp h1)

/-- Over a nontrivial ring `k`, every real arrow `arrow k e` is nonzero. -/
@[simp] theorem arrow_ne_zero [Nontrivial k] {u v : V} (e : u ⟶ v) : arrow k e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k v (by rw [← arrow_mul_ghostArrow_self k e, h0, zero_mul])

/-- Over a nontrivial ring `k`, every ghost arrow `ghostArrow k e` is nonzero. -/
@[simp] theorem ghostArrow_ne_zero [Nontrivial k] {u v : V} (e : u ⟶ v) : ghostArrow k e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k v (by rw [← arrow_mul_ghostArrow_self k e, h0, mul_zero])

/-- Over a nontrivial ring `k`, every real path `realPath k α` is nonzero. -/
theorem realPath_ne_zero [Nontrivial k] {u w : V} (α : Path u w) : realPath k α ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k w (by rw [← realPath_mul_ghostPath_self k α, h0, zero_mul])

/-- Over a nontrivial ring `k`, every ghost path `ghostPath k α` is nonzero. -/
theorem ghostPath_ne_zero [Nontrivial k] {u w : V} (α : Path u w) : ghostPath k α ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k w (by rw [← realPath_mul_ghostPath_self k α, h0, mul_zero])

/-- `NonUnitalLeavittPathAlgebra k V` is nontrivial whenever `V` is nonempty and `k` is
nontrivial. -/
instance instNontrivial [Nonempty V] [Nontrivial k] :
    Nontrivial (NonUnitalLeavittPathAlgebra k V) :=
  let ⟨u⟩ := ‹Nonempty V›; ⟨⟨vertex k u, 0, vertex_ne_zero k u⟩⟩

/-- When `V` is empty, `NonUnitalLeavittPathAlgebra k V` is the zero ring (`Subsingleton`). -/
instance instSubsingletonOfIsEmpty [IsEmpty V] :
    Subsingleton (NonUnitalLeavittPathAlgebra k V) := by
  classical
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_finset_sum_vertex_mul_eq_self k ({a, b} : Finset _)
  have hF_empty : F = ∅ := Finset.eq_empty_of_isEmpty F
  have ha := (hF a (by simp)).1; have hb := (hF b (by simp)).1
  rw [hF_empty, Finset.sum_empty, zero_mul] at ha hb
  exact ha.symm.trans hb

/-- **Infinite-vertex non-unitality**: if `V` is infinite and `k` is nontrivial,
`NonUnitalLeavittPathAlgebra k V` possesses no two-sided multiplicative identity element. -/
theorem not_exists_two_sided_one_of_infinite [Infinite V] [Nontrivial k] :
    ¬∃ e : NonUnitalLeavittPathAlgebra k V,
      ∀ x : NonUnitalLeavittPathAlgebra k V, e * x = x ∧ x * e = x := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨F, hF⟩ := exists_finset_sum_vertex_mul_eq_self k ({e} : Finset _)
  obtain ⟨hLe, -⟩ := hF e (Finset.mem_singleton_self e)
  have hex : ∃ w : V, w ∉ F := by
    by_contra hall; push Not at hall
    have _ : Finite V := Finite.of_injective (fun x : V ↦ (⟨x, hall x⟩ : {v // v ∈ F}))
      fun _ _ h ↦ congrArg Subtype.val h
    exact not_finite V
  obtain ⟨w, hw⟩ := hex
  have hw0 : vertex k w * e = 0 := vertex_mul_eq_zero_of_notMem k hLe hw
  have hw_eq : vertex k w * e = vertex k w := (he (vertex k w)).2
  exact vertex_ne_zero k w (hw_eq.symm.trans hw0)
end FaithfulAndInfinite
end NonUnitalLeavittPathAlgebra
end PaperLib.Quiver
