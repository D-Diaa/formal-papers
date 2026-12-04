module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Combinatorics.Quiver.LoopPower

import PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Basis
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Finite-Vertex Unital Structure, Vertex Corner Algebras, and No-Exit Cycle Laurent Isomorphism

This module develops the unital algebra structure on row-finite unweighted Leavitt path algebras
over finite vertex sets, the unital vertex corner `k`-algebra `Corner k v` at an arbitrary vertex
of a possibly infinite quiver, polynomial evaluation along positive-length closed paths, and the
Laurent polynomial isomorphism for corners based on cycles without exits, working under standard
Lean axioms over an arbitrary universe-polymorphic commutative ring `k` and quiver `V`:

1. **Path-power bridge and scalar nonvanishing**: equivalence between `Quiver.Path.cyclePowNat` and
   `Quiver.Path.loopPow`, homogeneous negative grading of ghost paths, and scalar torsion-freeness
   `r • vertex u = 0 ↔ r = 0` over every commutative ring `k`.
2. **Finite-vertex unital ring and `k`-algebra structure**: `One`, `Ring`, and `Algebra k`
   instances on `Quiver.RowFiniteLeavittPathAlgebra k V` when `[Finite V]`, extending the canonical
   `NonUnitalRing` and `Module k` instances without typeclass diamonds, together with unital
   homomorphism/equivalence upgrades (`upgradeToAlgHom`, `upgradeToAlgHomOfSum`,
   `upgradeToAlgEquiv`) and generator extensionality (`algHom_ext`).
3. **Vertex corner algebra and closed-path polynomial evaluation**: `Corner k v` ($v L_k(V) v$),
   corner compression `toCorner v`, closed-path corner elements `closedPathCorner k c`, and
   `evalClosedPath k c : Polynomial k →ₐ[k] Corner k v`, proved injective whenever `0 < c.length`.
4. **No-exit cycle corner Laurent isomorphism and unit classification**: integer real/ghost path
   powers `closedPathZPow k c : ℤ → Corner k v`, additivity `closedPathZPow_add` for cycles without
   exits, the `k`-algebra isomorphism `noExitCornerAlgEquiv k hc : LaurentPolynomial k ≃ₐ[k]
   Corner k v`, the monomial unit characterization `isUnit_corner_of_isNoExitCycle_iff` over
   commutative rings without zero divisors, and concrete witnesses on `WeightedRoseQuiver 1` and
   `WeightedRoseQuiver 2`.

## Main declarations

* `Quiver.Path.cyclePowNat_eq_loopPow`
* `Quiver.RowFiniteLeavittPathAlgebra.smul_vertex_eq_zero_iff`,
  `Quiver.RowFiniteLeavittPathAlgebra.smul_realPath_eq_zero_iff`,
  `Quiver.RowFiniteLeavittPathAlgebra.smul_ghostPath_eq_zero_iff`,
  `Quiver.RowFiniteLeavittPathAlgebra.ghostPath_mem_unweightedGrading`
* `Quiver.RowFiniteLeavittPathAlgebra.instOne`, `Quiver.RowFiniteLeavittPathAlgebra.one_def`,
  `Quiver.RowFiniteLeavittPathAlgebra.one_eq_sum_vertex`,
  `Quiver.RowFiniteLeavittPathAlgebra.instRing`, `Quiver.RowFiniteLeavittPathAlgebra.instAlgebra`,
  `Quiver.RowFiniteLeavittPathAlgebra.algebraMap_def`,
  `Quiver.RowFiniteLeavittPathAlgebra.invol_one`,
  `Quiver.RowFiniteLeavittPathAlgebra.upgradeToAlgHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.upgradeToAlgHomOfSum`,
  `Quiver.RowFiniteLeavittPathAlgebra.upgradeToAlgEquiv`,
  `Quiver.RowFiniteLeavittPathAlgebra.algHom_ext`
* `Quiver.RowFiniteLeavittPathAlgebra.Corner`, `Quiver.RowFiniteLeavittPathAlgebra.toCorner`,
  `Quiver.RowFiniteLeavittPathAlgebra.closedPathCorner`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalClosedPath`,
  `Quiver.RowFiniteLeavittPathAlgebra.coe_evalClosedPath_eq_sum`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalClosedPath_injective`
* `Quiver.RowFiniteLeavittPathAlgebra.closedPathZPow`,
  `Quiver.RowFiniteLeavittPathAlgebra.closedPathZPow_add`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCornerAlgEquiv`,
  `Quiver.RowFiniteLeavittPathAlgebra.isUnit_corner_of_isNoExitCycle_iff`,
  `Quiver.RowFiniteLeavittPathAlgebra.cornerAlgEquivOfUnique`,
  `Quiver.RowFiniteLeavittPathAlgebra.weightedRoseOneAlgEquiv`,
  `Quiver.RowFiniteLeavittPathAlgebra.not_isUnit_closedPathCorner_weightedRoseTwo`
-/

public section

universe u v w

namespace Quiver

/-! ### 0. Path-power bridge and scalar torsion-freeness -/

/-- Natural cycle concatenation `Quiver.Path.cyclePowNat` coincides with `Quiver.Path.loopPow`. -/
theorem Path.cyclePowNat_eq_loopPow {V : Type u} [Quiver.{v} V] {v : V}
    (c : Path v v) (n : ℕ) : c.cyclePowNat n = c.loopPow n := by
  induction n with
  | zero => rw [Path.cyclePowNat_zero, Path.loopPow_zero]
  | succ n ih => rw [Path.cyclePowNat_succ, Path.loopPow_succ, ih]

namespace RowFiniteLeavittPathAlgebra

section ScalarNonvanishingAndGrading

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-- Scalar multiples of a vertex idempotent vanish only when the scalar vanishes. -/
@[simp, grind =]
theorem smul_vertex_eq_zero_iff (r : k) (u : V) :
    r • vertex (k := k) u = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ hr ▸ zero_smul k _⟩
  let b := WeightedLeavittPathAlgebra.nodPathBasis k V (unitWeight V)
    (defaultSpecialEdge (unitWeight V)) (defaultSpecialEdge_weight (unitWeight V))
  let p : NodPath V (unitWeight V) (defaultSpecialEdge (unitWeight V)) := NodPath.vertex u
  have hbp : b p = WeightedLeavittPathAlgebra.vertex u := by
    rw [WeightedLeavittPathAlgebra.nodPathBasis_apply, NodPath.vertex_val, DPath.eval_vertex]
  have hw : r • b p = 0 := by
    rw [hbp, ← weightedUnitWeightEquiv_symm_vertex k V u, ← map_smul, h, map_zero]
  have hrepr := congrArg (fun x ↦ b.repr x p) hw
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same,
    map_zero, Finsupp.zero_apply] using hrepr

/-- Scalar multiples of a real path vanish only when the scalar vanishes. -/
@[simp, grind =]
theorem smul_realPath_eq_zero_iff {u v : V} (r : k) (p : Path u v) :
    r • realPath (k := k) p = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ (smul_vertex_eq_zero_iff r v).mp ?_, fun hr ↦ hr ▸ zero_smul k _⟩
  rw [← ghostPath_mul_realPath_self p, ← mul_smul_comm, h, mul_zero]

/-- Scalar multiples of a ghost path vanish only when the scalar vanishes. -/
@[simp, grind =]
theorem smul_ghostPath_eq_zero_iff {u v : V} (r : k) (p : Path u v) :
    r • ghostPath (k := k) p = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ (smul_vertex_eq_zero_iff r v).mp ?_, fun hr ↦ hr ▸ zero_smul k _⟩
  rw [← ghostPath_mul_realPath_self p, ← smul_mul_assoc, h, zero_mul]

/-- Every ghost path `p` lies in homogeneous degree `-(p.length : ℤ)` of `unweightedGrading`. -/
theorem ghostPath_mem_unweightedGrading {u v : V} (p : Path u v) :
    ghostPath (k := k) p ∈ unweightedGrading k V (-(p.length : ℤ)) := by
  induction p with
  | nil => simpa only [Path.length_nil, Nat.cast_zero, neg_zero, ghostPath_nil] using
      vertex_mem_unweightedGrading u
  | cons p e ih =>
    rw [ghostPath_cons, show -((p.cons e).length : ℤ) = (-1 : ℤ) + -(p.length : ℤ) by
      rw [Path.length_cons, Nat.cast_add, Nat.cast_one]; omega]
    exact SetLike.GradedMul.mul_mem (ghost_mem_unweightedGrading e) ih

private noncomputable def homogeneousProj (d : ℤ) :
    RowFiniteLeavittPathAlgebra k V →+ RowFiniteLeavittPathAlgebra k V where
  toFun x := (DirectSum.decompose (unweightedGrading k V) x d : RowFiniteLeavittPathAlgebra k V)
  map_zero' := by simp
  map_add' x y := by simp

private theorem homogeneousProj_of_mem_same {d : ℤ} {x : RowFiniteLeavittPathAlgebra k V}
    (hx : x ∈ unweightedGrading k V d) : homogeneousProj d x = x := by
  change (DirectSum.decompose (unweightedGrading k V) x d : RowFiniteLeavittPathAlgebra k V) = x
  rw [DirectSum.decompose_of_mem_same _ hx]

private theorem homogeneousProj_of_mem_ne {d d' : ℤ} {x : RowFiniteLeavittPathAlgebra k V}
    (hx : x ∈ unweightedGrading k V d) (hne : d ≠ d') : homogeneousProj d' x = 0 := by
  change (DirectSum.decompose (unweightedGrading k V) x d' : RowFiniteLeavittPathAlgebra k V) = 0
  rw [DirectSum.decompose_of_mem_ne _ hx hne]

end ScalarNonvanishingAndGrading

/-! ### 1. Finite-vertex unital ring and `k`-algebra structure -/

section FiniteVertexUnital

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]

/-- Multiplicative identity on `RowFiniteLeavittPathAlgebra k V` when `V` is finite, given by the
sum of all vertex idempotents. -/
noncomputable instance instOne [Finite V] : One (RowFiniteLeavittPathAlgebra k V) where
  one := finsetVertexSum (k := k) (@Finset.univ V (Fintype.ofFinite V))

/-- Definitional characterization of `1` on `RowFiniteLeavittPathAlgebra k V` for `[Finite V]`. -/
theorem one_def [Finite V] :
    (1 : RowFiniteLeavittPathAlgebra k V) =
      finsetVertexSum (k := k) (@Finset.univ V (Fintype.ofFinite V)) := by
  rfl

variable {k V}

/-- Over a `[Fintype V]`, `1` in `RowFiniteLeavittPathAlgebra k V` equals `∑ u : V, vertex u`. -/
@[simp]
theorem one_eq_sum_vertex [Fintype V] :
    (1 : RowFiniteLeavittPathAlgebra k V) = ∑ u : V, vertex u := by
  rw [one_def, Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›, finsetVertexSum_def]

variable (k V)

/-- Unital ring structure on `RowFiniteLeavittPathAlgebra k V` when `V` is finite, extending the
canonical `NonUnitalRing` structure without typeclass diamonds. -/
noncomputable instance instRing [Finite V] : Ring (RowFiniteLeavittPathAlgebra k V) :=
  { (inferInstance : NonUnitalRing (RowFiniteLeavittPathAlgebra k V)) with
    one := 1
    one_mul := fun x ↦ by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      obtain ⟨F, hL, -⟩ := exists_finsetVertexSum_mul_eq (k := k) (V := V) x
      have hzero : ∀ u : V, u ∉ F → vertex (k := k) u * x = 0 := fun u hu ↦ by
        rw [← hL, finsetVertexSum_def, ← mul_assoc, Finset.mul_sum, Finset.sum_eq_zero, zero_mul]
        intro w hw
        exact vertex_mul_vertex_of_ne fun heq ↦ hu (heq ▸ hw)
      rw [one_eq_sum_vertex, Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ F)]
      · rwa [← Finset.sum_mul, ← finsetVertexSum_def]
      · intro u _ hu; exact hzero u hu
    mul_one := fun x ↦ by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      obtain ⟨F, -, hR⟩ := exists_finsetVertexSum_mul_eq (k := k) (V := V) x
      have hzero : ∀ u : V, u ∉ F → x * vertex (k := k) u = 0 := fun u hu ↦ by
        rw [← hR, finsetVertexSum_def, mul_assoc, Finset.sum_mul, Finset.sum_eq_zero, mul_zero]
        intro w hw
        exact vertex_mul_vertex_of_ne fun heq ↦ hu (heq.symm ▸ hw)
      rw [one_eq_sum_vertex, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ F)]
      · rwa [← Finset.mul_sum, ← finsetVertexSum_def]
      · intro u _ hu; exact hzero u hu
    natCast := fun n ↦ (n : k) • (1 : RowFiniteLeavittPathAlgebra k V)
    natCast_zero := by
      change ((0 : ℕ) : k) • (1 : RowFiniteLeavittPathAlgebra k V) = 0
      rw [Nat.cast_zero, zero_smul]
    natCast_succ := fun n ↦ by
      change ((n + 1 : ℕ) : k) • (1 : RowFiniteLeavittPathAlgebra k V) = (n : k) • 1 + 1
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    intCast := fun z ↦ (z : k) • (1 : RowFiniteLeavittPathAlgebra k V)
    intCast_ofNat := fun n ↦ by
      change ((Int.ofNat n : ℤ) : k) • (1 : RowFiniteLeavittPathAlgebra k V) = (n : k) • 1
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    intCast_negSucc := fun n ↦ by
      change (Int.negSucc n : k) • (1 : RowFiniteLeavittPathAlgebra k V) = -(((n + 1 : ℕ) : k) • 1)
      rw [Int.cast_negSucc, neg_smul]
    npow := npowRec
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl }

/-- Unital `k`-algebra structure on `RowFiniteLeavittPathAlgebra k V` when `V` is finite,
extending `instModule k V` without typeclass diamonds. -/
noncomputable instance instAlgebra [Finite V] : Algebra k (RowFiniteLeavittPathAlgebra k V) :=
  Algebra.ofModule (fun r x y ↦ smul_mul_assoc r x y) (fun r x y ↦ mul_smul_comm r x y)

/-- Definitional formula for `algebraMap k (RowFiniteLeavittPathAlgebra k V)` when `[Finite V]`. -/
theorem algebraMap_def [Finite V] (r : k) :
    algebraMap k (RowFiniteLeavittPathAlgebra k V) r = r • 1 := by
  rfl

-- Diamond sanity checks: `Ring` and `Algebra` forget definitionally to `NonUnitalRing` / `Module`.
private example [Finite V] :
    (instRing k V).toNonUnitalRing =
      (inferInstance : NonUnitalRing (RowFiniteLeavittPathAlgebra k V)) := rfl

private example [Finite V] :
    (instAlgebra k V).toModule = instModule k V := rfl

/-- The canonical involution preserves the multiplicative identity when `[Finite V]`. -/
@[simp, grind =]
theorem invol_one [Finite V] : invol k V 1 = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  simp only [one_eq_sum_vertex, map_sum, invol_vertex]

variable {k V}

/-- Upgrade a non-unital `k`-algebra homomorphism `RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A`
preserving `1` to a unital `k`-algebra homomorphism when `[Finite V]`. -/
def upgradeToAlgHom [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (φ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A) (h1 : φ 1 = 1) :
    RowFiniteLeavittPathAlgebra k V →ₐ[k] A where
  toFun := φ
  map_one' := h1
  map_mul' := map_mul φ
  map_zero' := map_zero φ
  map_add' := map_add φ
  commutes' r := by rw [algebraMap_def, map_smul, h1, Algebra.algebraMap_eq_smul_one]

/-- Definitional characterization of `upgradeToAlgHom`. -/
theorem upgradeToAlgHom_def [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (φ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A) (h1 : φ 1 = 1) :
    (upgradeToAlgHom φ h1 : RowFiniteLeavittPathAlgebra k V → A) = φ := by
  rfl

@[simp, grind =]
theorem upgradeToAlgHom_apply [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (φ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A) (h1 : φ 1 = 1)
    (x : RowFiniteLeavittPathAlgebra k V) :
    upgradeToAlgHom φ h1 x = φ x := by
  rfl

/-- Upgrade a non-unital `k`-algebra homomorphism `RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A`
whose vertex images sum to `1` to a unital `k`-algebra homomorphism when `[Fintype V]`. -/
noncomputable def upgradeToAlgHomOfSum [Fintype V] {A : Type*} [Ring A] [Algebra k A]
    (φ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A) (hsum : ∑ u : V, φ (vertex u) = 1) :
    RowFiniteLeavittPathAlgebra k V →ₐ[k] A :=
  upgradeToAlgHom φ (by rw [one_eq_sum_vertex, map_sum, hsum])

@[simp, grind =]
theorem upgradeToAlgHomOfSum_apply [Fintype V] {A : Type*} [Ring A] [Algebra k A]
    (φ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A) (hsum : ∑ u : V, φ (vertex u) = 1)
    (x : RowFiniteLeavittPathAlgebra k V) :
    upgradeToAlgHomOfSum φ hsum x = φ x := by
  rfl

/-- Upgrade a non-unital `k`-algebra equivalence `RowFiniteLeavittPathAlgebra k V ≃ₙₐ[k] A`
preserving `1` to a unital `k`-algebra equivalence when `[Finite V]`. -/
def upgradeToAlgEquiv [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (e : RowFiniteLeavittPathAlgebra k V ≃ₙₐ[k] A) (h1 : e 1 = 1) :
    RowFiniteLeavittPathAlgebra k V ≃ₐ[k] A :=
  { e with
    commutes' := fun r ↦ by
      change e (algebraMap k _ r) = _
      rw [algebraMap_def, map_smul, h1, Algebra.algebraMap_eq_smul_one] }

@[simp, grind =]
theorem upgradeToAlgEquiv_apply [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (e : RowFiniteLeavittPathAlgebra k V ≃ₙₐ[k] A) (h1 : e 1 = 1)
    (x : RowFiniteLeavittPathAlgebra k V) :
    upgradeToAlgEquiv e h1 x = e x := by
  rfl

@[simp, grind =]
theorem upgradeToAlgEquiv_symm_apply [Finite V] {A : Type*} [Ring A] [Algebra k A]
    (e : RowFiniteLeavittPathAlgebra k V ≃ₙₐ[k] A) (h1 : e 1 = 1) (y : A) :
    (upgradeToAlgEquiv e h1).symm y = e.symm y := by
  rfl

/-- Unital `k`-algebra homomorphisms out of `RowFiniteLeavittPathAlgebra k V` are uniquely
determined by their values on vertices, real arrows, and ghost arrows. -/
@[ext]
theorem algHom_ext [Finite V] {A : Type*} [Ring A] [Algebra k A]
    {φ₁ φ₂ : RowFiniteLeavittPathAlgebra k V →ₐ[k] A}
    (hv : ∀ u : V, φ₁ (vertex u) = φ₂ (vertex u))
    (he : ∀ ⦃a b : V⦄ (e : a ⟶ b), φ₁ (arrow e) = φ₂ (arrow e))
    (hg : ∀ ⦃a b : V⦄ (e : a ⟶ b), φ₁ (ghost e) = φ₂ (ghost e)) : φ₁ = φ₂ := by
  ext x
  exact DFunLike.congr_fun
    (hom_ext (φ₁ := φ₁.toNonUnitalAlgHom) (φ₂ := φ₂.toNonUnitalAlgHom) hv he hg) x

end FiniteVertexUnital

/-! ### 2. Vertex corner algebra `Corner k v` and closed-path polynomial evaluation -/

/-- The vertex corner `k`-algebra `v L_k(V) v` at an arbitrary vertex `v : V` of a quiver `V`.
Regardless of whether `V` is finite, `Corner k v` is a unital `k`-algebra with multiplicative
identity `vertex v`. -/
structure Corner (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V] (v : V) :
    Type (max u v w) where
  /-- Underlying element of `RowFiniteLeavittPathAlgebra k V`. -/
  val : RowFiniteLeavittPathAlgebra k V
  /-- Left absorption under the vertex idempotent `vertex v`. -/
  vertex_mul : vertex (k := k) v * val = val
  /-- Right absorption under the vertex idempotent `vertex v`. -/
  mul_vertex : val * vertex (k := k) v = val

attribute [ext] Corner
attribute [coe] Corner.val

namespace Corner

section Structure

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] {v : V}

/-- Canonical coercion from `Corner k v` to `RowFiniteLeavittPathAlgebra k V`. -/
instance instCoeOut : CoeOut (Corner k v) (RowFiniteLeavittPathAlgebra k V) :=
  ⟨Corner.val⟩

/-- Coercion from `Corner k v` to `RowFiniteLeavittPathAlgebra k V` is injective. -/
theorem val_injective :
    Function.Injective (Corner.val : Corner k v → RowFiniteLeavittPathAlgebra k V) :=
  fun _ _ h ↦ Corner.ext h

@[simp]
theorem coe_mk (x : RowFiniteLeavittPathAlgebra k V)
    (hx₁ : vertex (k := k) v * x = x) (hx₂ : x * vertex (k := k) v = x) :
    ((⟨x, hx₁, hx₂⟩ : Corner k v) : RowFiniteLeavittPathAlgebra k V) = x := by
  rfl

@[simp, grind =]
theorem vertex_mul_coe (a : Corner k v) :
    vertex (k := k) v * (a : RowFiniteLeavittPathAlgebra k V) = a :=
  a.vertex_mul

@[simp, grind =]
theorem coe_mul_vertex (a : Corner k v) :
    (a : RowFiniteLeavittPathAlgebra k V) * vertex (k := k) v =
      (a : RowFiniteLeavittPathAlgebra k V) :=
  a.mul_vertex

/-- Zero element of `Corner k v`. -/
noncomputable instance instZero : Zero (Corner k v) :=
  ⟨⟨0, mul_zero _, zero_mul _⟩⟩

/-- Multiplicative identity `vertex v` of `Corner k v`. -/
noncomputable instance instOne : One (Corner k v) :=
  ⟨⟨vertex v, vertex_mul_self v, vertex_mul_self v⟩⟩

/-- Addition on `Corner k v`. -/
noncomputable instance instAdd : Add (Corner k v) :=
  ⟨fun a b ↦ ⟨a.val + b.val,
    by rw [mul_add, a.vertex_mul, b.vertex_mul],
    by rw [add_mul, a.mul_vertex, b.mul_vertex]⟩⟩

/-- Negation on `Corner k v`. -/
noncomputable instance instNeg : Neg (Corner k v) :=
  ⟨fun a ↦ ⟨-a.val,
    by rw [mul_neg, a.vertex_mul],
    by rw [neg_mul, a.mul_vertex]⟩⟩

/-- Subtraction on `Corner k v`. -/
noncomputable instance instSub : Sub (Corner k v) :=
  ⟨fun a b ↦ ⟨a.val - b.val,
    by rw [mul_sub, a.vertex_mul, b.vertex_mul],
    by rw [sub_mul, a.mul_vertex, b.mul_vertex]⟩⟩

/-- Multiplication on `Corner k v`. -/
noncomputable instance instMul : Mul (Corner k v) :=
  ⟨fun a b ↦ ⟨a.val * b.val,
    by rw [← mul_assoc, a.vertex_mul],
    by rw [mul_assoc, b.mul_vertex]⟩⟩

/-- Scalar multiplication on `Corner k v` over any scalar type acting compatibly on
`RowFiniteLeavittPathAlgebra k V`. -/
instance instSMul {R : Type*} [SMul R (RowFiniteLeavittPathAlgebra k V)]
    [IsScalarTower R (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V)]
    [SMulCommClass R (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V)] :
    SMul R (Corner k v) where
  smul r a :=
    ⟨r • a.val,
      by rw [mul_smul_comm, a.vertex_mul],
      by rw [smul_mul_assoc, a.mul_vertex]⟩

/-- Natural-number cast into `Corner k v`. -/
noncomputable instance instNatCast : NatCast (Corner k v) :=
  ⟨fun n ↦ (n : k) • (1 : Corner k v)⟩

/-- Integer cast into `Corner k v`. -/
noncomputable instance instIntCast : IntCast (Corner k v) :=
  ⟨fun z ↦ (z : k) • (1 : Corner k v)⟩

@[simp, grind =]
theorem coe_zero : ((0 : Corner k v) : RowFiniteLeavittPathAlgebra k V) = 0 := by rfl

@[simp, grind =]
theorem coe_one : ((1 : Corner k v) : RowFiniteLeavittPathAlgebra k V) = vertex v := by rfl

@[simp, grind =]
theorem coe_add (a b : Corner k v) :
    ((a + b : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      (a : RowFiniteLeavittPathAlgebra k V) + b := by
  rfl

@[simp, grind =]
theorem coe_neg (a : Corner k v) :
    ((-a : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      -(a : RowFiniteLeavittPathAlgebra k V) := by
  rfl

@[simp, grind =]
theorem coe_sub (a b : Corner k v) :
    ((a - b : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      (a : RowFiniteLeavittPathAlgebra k V) - b := by
  rfl

@[simp, grind =]
theorem coe_mul (a b : Corner k v) :
    ((a * b : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      (a : RowFiniteLeavittPathAlgebra k V) * b := by
  rfl

@[simp, grind =]
theorem coe_smul {R : Type*} [SMul R (RowFiniteLeavittPathAlgebra k V)]
    [IsScalarTower R (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V)]
    [SMulCommClass R (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V)]
    (r : R) (a : Corner k v) :
    ((r • a : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      r • (a : RowFiniteLeavittPathAlgebra k V) := by
  rfl

@[simp, grind =]
theorem coe_natCast (n : ℕ) :
    ((n : Corner k v) : RowFiniteLeavittPathAlgebra k V) = (n : k) • vertex v := by rfl

@[simp, grind =]
theorem coe_intCast (z : ℤ) :
    ((z : Corner k v) : RowFiniteLeavittPathAlgebra k V) = (z : k) • vertex v := by rfl

/-- Unital ring structure on `Corner k v`, with `1` represented by `vertex v`. -/
noncomputable instance instRing : Ring (Corner k v) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul n a := n • a
  zsmul z a := z • a
  natCast := Nat.cast
  intCast := Int.cast
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc _ _ _ := Corner.ext (add_assoc _ _ _)
  zero_add _ := Corner.ext (zero_add _)
  add_zero _ := Corner.ext (add_zero _)
  nsmul_zero _ := Corner.ext (zero_nsmul _)
  nsmul_succ n _ := Corner.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := Corner.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Corner.ext (zero_zsmul _)
  zsmul_succ' n _ := Corner.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := Corner.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := Corner.ext (neg_add_cancel _)
  add_comm _ _ := Corner.ext (add_comm _ _)
  mul_assoc _ _ _ := Corner.ext (mul_assoc _ _ _)
  one_mul a := Corner.ext a.vertex_mul
  mul_one a := Corner.ext a.mul_vertex
  zero_mul _ := Corner.ext (zero_mul _)
  mul_zero _ := Corner.ext (mul_zero _)
  left_distrib _ _ _ := Corner.ext (mul_add _ _ _)
  right_distrib _ _ _ := Corner.ext (add_mul _ _ _)
  natCast_zero := Corner.ext (by simp [coe_natCast])
  natCast_succ n := Corner.ext (by simp [coe_natCast, add_smul])
  intCast_ofNat n := Corner.ext (by simp [coe_intCast, coe_natCast])
  intCast_negSucc n :=
    Corner.ext (by rw [coe_intCast, coe_neg, coe_natCast, Int.cast_negSucc, neg_smul])

/-- Coercion from `Corner k v` commutes with finite sums. -/
@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Corner k v) :
    ((∑ i ∈ s, f i : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      ∑ i ∈ s, (f i : RowFiniteLeavittPathAlgebra k V) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coe_add, ih, Finset.sum_insert ha]

/-- When `[Finite V]`, positive powers in `Corner k v` agree with powers in
`RowFiniteLeavittPathAlgebra k V`. -/
theorem coe_pow [Finite V] (a : Corner k v) {m : ℕ} (hm : m ≠ 0) :
    ((a ^ m : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      (a : RowFiniteLeavittPathAlgebra k V) ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a : Corner k v) (n + 1), coe_mul, ih (Nat.succ_ne_zero n), ← pow_succ]

/-- `k`-module structure on `Corner k v`. -/
noncomputable instance instModule : Module k (Corner k v) where
  one_smul _ := Corner.ext (one_smul k _)
  mul_smul _ _ _ := Corner.ext (mul_smul _ _ _)
  smul_zero _ := Corner.ext (smul_zero _)
  smul_add _ _ _ := Corner.ext (smul_add _ _ _)
  add_smul _ _ _ := Corner.ext (add_smul _ _ _)
  zero_smul _ := Corner.ext (zero_smul k _)

/-- Unital `k`-algebra structure on `Corner k v`. -/
noncomputable instance instAlgebra : Algebra k (Corner k v) :=
  Algebra.ofModule
    (fun r x y ↦ Corner.ext (smul_mul_assoc r x.val y.val))
    (fun r x y ↦ Corner.ext (mul_smul_comm r x.val y.val))

@[simp, grind =]
theorem coe_algebraMap (r : k) :
    (algebraMap k (Corner k v) r : RowFiniteLeavittPathAlgebra k V) = r • vertex v := by
  rw [Algebra.algebraMap_eq_smul_one, coe_smul, coe_one]

/-- Every vertex corner algebra over a nontrivial base ring is nontrivial. -/
instance instNontrivial [Nontrivial k] : Nontrivial (Corner k v) :=
  ⟨⟨1, 0, fun h ↦ vertex_ne_zero (k := k) v (by simpa using congrArg Corner.val h)⟩⟩

end Structure

end Corner

section CornerCompressionAndEval

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-- Corner compression `x ↦ vertex v * x * vertex v` projecting `RowFiniteLeavittPathAlgebra k V`
onto `Corner k v`. -/
noncomputable def toCorner (v : V) (x : RowFiniteLeavittPathAlgebra k V) : Corner k v where
  val := vertex v * x * vertex v
  vertex_mul := by rw [← mul_assoc, ← mul_assoc, vertex_mul_self]
  mul_vertex := by rw [mul_assoc, vertex_mul_self]

/-- Definitional characterization of `toCorner`. -/
theorem toCorner_def (v : V) (x : RowFiniteLeavittPathAlgebra k V) :
    (toCorner v x).val = vertex v * x * vertex v := by
  rfl

@[simp, grind =]
theorem coe_toCorner (v : V) (x : RowFiniteLeavittPathAlgebra k V) :
    (toCorner v x : RowFiniteLeavittPathAlgebra k V) = vertex v * x * vertex v := by
  rfl

@[simp, grind =]
theorem toCorner_coe {v : V} (a : Corner k v) :
    toCorner v (a : RowFiniteLeavittPathAlgebra k V) = a :=
  Corner.ext (by rw [coe_toCorner, a.vertex_mul, a.mul_vertex])

@[simp, grind =]
theorem toCorner_zero (v : V) : toCorner (k := k) v 0 = 0 :=
  Corner.ext (by simp)

@[simp, grind =]
theorem toCorner_add (v : V) (x y : RowFiniteLeavittPathAlgebra k V) :
    toCorner v (x + y) = toCorner v x + toCorner v y :=
  Corner.ext (by simp [mul_add, add_mul])

@[simp, grind =]
theorem toCorner_smul (v : V) (r : k) (x : RowFiniteLeavittPathAlgebra k V) :
    toCorner v (r • x) = r • toCorner v x :=
  Corner.ext (by simp [mul_smul_comm, smul_mul_assoc])

@[simp, grind =]
theorem toCorner_vertex_self (v : V) : toCorner (k := k) v (vertex v) = 1 :=
  Corner.ext (by simp)

/-- Compressing a distinct vertex idempotent into `Corner k v` gives `0`. -/
theorem toCorner_vertex_of_ne {v u : V} (h : v ≠ u) :
    toCorner (k := k) v (vertex u) = 0 :=
  Corner.ext (by rw [coe_toCorner, vertex_mul_vertex_of_ne h, zero_mul, Corner.coe_zero])

variable (k) in
/-- Real evaluation of a closed path `c : Path v v` as an element of `Corner k v`. -/
noncomputable def closedPathCorner {v : V} (c : Path v v) : Corner k v :=
  ⟨realPath c, vertex_mul_realPath c, realPath_mul_vertex c⟩

variable (k) in
/-- Definitional characterization of `closedPathCorner`. -/
theorem closedPathCorner_def {v : V} (c : Path v v) :
    closedPathCorner k c = ⟨realPath c, vertex_mul_realPath c, realPath_mul_vertex c⟩ := by
  rfl

@[simp, grind =]
theorem coe_closedPathCorner {v : V} (c : Path v v) :
    (closedPathCorner k c : RowFiniteLeavittPathAlgebra k V) = realPath c := by
  rfl

@[simp, grind =]
theorem closedPathCorner_nil (v : V) :
    closedPathCorner k (Path.nil : Path v v) = 1 :=
  Corner.ext (by rw [coe_closedPathCorner, Corner.coe_one, realPath_nil])

/-- Natural powers of `closedPathCorner k c` evaluate to `realPath (c.loopPow m)`. -/
@[simp, grind =]
theorem coe_closedPathCorner_pow {v : V} (c : Path v v) (m : ℕ) :
    ((closedPathCorner k c ^ m : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      realPath (c.loopPow m) := by
  induction m with
  | zero => rw [pow_zero, Corner.coe_one, Path.loopPow_zero, realPath_nil]
  | succ m ih =>
    rw [pow_succ, Corner.coe_mul, ih, coe_closedPathCorner, Path.loopPow_succ, realPath_comp]

/-- Natural powers of `closedPathCorner k c` written via `Path.cyclePowNat`. -/
theorem coe_closedPathCorner_pow_eq_cyclePowNat {v : V} (c : Path v v) (m : ℕ) :
    ((closedPathCorner k c ^ m : Corner k v) : RowFiniteLeavittPathAlgebra k V) =
      realPath (c.cyclePowNat m) := by
  rw [Path.cyclePowNat_eq_loopPow, coe_closedPathCorner_pow]

variable (k) in
/-- Unital `k`-algebra homomorphism evaluating polynomials in `Polynomial k` at a closed path
`c : Path v v` inside the corner algebra `Corner k v`. -/
noncomputable def evalClosedPath {v : V} (c : Path v v) : Polynomial k →ₐ[k] Corner k v :=
  Polynomial.aeval (closedPathCorner k c)

variable (k) in
/-- Definitional characterization of `evalClosedPath`. -/
theorem evalClosedPath_def {v : V} (c : Path v v) :
    evalClosedPath k c = Polynomial.aeval (closedPathCorner k c) := by
  rfl

/-- `evalClosedPath` sends `1` to `1`. -/
@[grind =]
theorem evalClosedPath_one {v : V} (c : Path v v) : evalClosedPath k c 1 = 1 :=
  map_one (evalClosedPath k c)

@[simp, grind =]
theorem evalClosedPath_X {v : V} (c : Path v v) :
    evalClosedPath k c Polynomial.X = closedPathCorner k c := by
  rw [evalClosedPath_def, Polynomial.aeval_X]

@[simp, grind =]
theorem evalClosedPath_C {v : V} (c : Path v v) (r : k) :
    evalClosedPath k c (Polynomial.C r) = algebraMap k (Corner k v) r := by
  rw [evalClosedPath_def, Polynomial.aeval_C]

/-- `evalClosedPath` sends `X ^ m` to `closedPathCorner k c ^ m`. -/
@[grind =]
theorem evalClosedPath_X_pow {v : V} (c : Path v v) (m : ℕ) :
    evalClosedPath k c (Polynomial.X ^ m) = closedPathCorner k c ^ m := by
  rw [map_pow, evalClosedPath_X]

/-- Explicit support-sum expansion of `evalClosedPath k c f` in
`RowFiniteLeavittPathAlgebra k V`. -/
theorem coe_evalClosedPath_eq_sum {v : V} (c : Path v v) (f : Polynomial k) :
    (evalClosedPath k c f : RowFiniteLeavittPathAlgebra k V) =
      ∑ m ∈ f.support, f.coeff m • realPath (c.loopPow m) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum, Corner.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, evalClosedPath_C, evalClosedPath_X_pow, ← Algebra.smul_def, Corner.coe_smul,
    coe_closedPathCorner_pow]

/-- Over any commutative ring `k` and arbitrary quiver `V`, polynomial evaluation along any
closed path `c : Path v v` of positive length is injective. -/
theorem evalClosedPath_injective {v : V} {c : Path v v} (hc : 0 < c.length) :
    Function.Injective (evalClosedPath k c) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hsum : ∑ m ∈ f.support, f.coeff m • realPath (k := k) (c.loopPow m) = 0 := by
    rw [← coe_evalClosedPath_eq_sum, hf, Corner.coe_zero]
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n ∈ f.support
  · let d : ℕ → ℤ := fun m ↦ ((m * c.length : ℕ) : ℤ)
    have hmem : ∀ m : ℕ,
        f.coeff m • realPath (k := k) (c.loopPow m) ∈ unweightedGrading k V (d m) := fun m ↦ by
      have hlen : ((c.loopPow m).length : ℤ) = d m := by rw [Path.length_loopPow]
      exact hlen ▸ Submodule.smul_mem _ _ (realPath_mem_unweightedGrading _)
    have hproj := congrArg (homogeneousProj (k := k) (V := V) (d n)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single n] at hproj
    · rw [homogeneousProj_of_mem_same (hmem n)] at hproj
      exact (smul_realPath_eq_zero_iff (f.coeff n) (c.loopPow n)).mp hproj
    · intro m _ hmn
      have hd : d m ≠ d n := fun heq ↦
        hmn (Nat.eq_of_mul_eq_mul_right hc (Int.ofNat.inj heq))
      exact homogeneousProj_of_mem_ne (hmem m) hd
    · intro hnot; exact absurd hn hnot
  · exact Polynomial.notMem_support_iff.mp hn

end CornerCompressionAndEval

/-! ### 3. No-exit cycle corner Laurent isomorphism and unit classification -/

section NoExitCornerLaurent

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

variable (k) in
/-- Integer real/ghost powers of a closed path `c : Path v v` inside `Corner k v`: nonnegative
integers evaluate `realPath (c.loopPow n)` and negative integers evaluate
`ghostPath (c.loopPow (n + 1))`. -/
noncomputable def closedPathZPow {v : V} (c : Path v v) : ℤ → Corner k v
  | Int.ofNat n => ⟨realPath (c.loopPow n), vertex_mul_realPath _, realPath_mul_vertex _⟩
  | Int.negSucc n =>
    ⟨ghostPath (c.loopPow (n + 1)), vertex_mul_ghostPath _, ghostPath_mul_vertex _⟩

/-- Definitional formula for `closedPathZPow` on `Int.ofNat`. -/
theorem closedPathZPow_ofNat {v : V} (c : Path v v) (n : ℕ) :
    closedPathZPow k c (Int.ofNat n) =
      ⟨realPath (c.loopPow n), vertex_mul_realPath _, realPath_mul_vertex _⟩ := by
  rfl

/-- Definitional formula for `closedPathZPow` on `Int.negSucc`. -/
theorem closedPathZPow_negSucc {v : V} (c : Path v v) (n : ℕ) :
    closedPathZPow k c (Int.negSucc n) =
      ⟨ghostPath (c.loopPow (n + 1)), vertex_mul_ghostPath _, ghostPath_mul_vertex _⟩ := by
  rfl

@[simp, grind =]
theorem closedPathZPow_zero {v : V} (c : Path v v) : closedPathZPow k c 0 = 1 :=
  Corner.ext (by
    rw [Corner.coe_one]
    change realPath (c.loopPow 0) = vertex v
    rw [Path.loopPow_zero, realPath_nil])

@[simp, grind =]
theorem closedPathZPow_one {v : V} (c : Path v v) :
    closedPathZPow k c 1 = closedPathCorner k c :=
  Corner.ext (by
    change realPath (c.loopPow 1) = realPath c
    rw [Path.loopPow_succ, Path.loopPow_zero, Path.nil_comp])

@[simp, grind =]
theorem closedPathZPow_neg_one {v : V} (c : Path v v) :
    closedPathZPow k c (-1) = ⟨ghostPath c, vertex_mul_ghostPath c, ghostPath_mul_vertex c⟩ :=
  Corner.ext (by
    change ghostPath (c.loopPow 1) = ghostPath c
    rw [Path.loopPow_succ, Path.loopPow_zero, Path.nil_comp])

@[simp, grind =]
theorem closedPathZPow_natCast {v : V} (c : Path v v) (n : ℕ) :
    closedPathZPow k c (n : ℤ) = closedPathCorner k c ^ n :=
  Corner.ext (by
    rw [coe_closedPathCorner_pow]
    rfl)

/-- Negated natural-number evaluation of `closedPathZPow` in `RowFiniteLeavittPathAlgebra k V`. -/
@[grind =]
theorem coe_closedPathZPow_neg_natCast {v : V} (c : Path v v) (n : ℕ) :
    (closedPathZPow k c (-(n : ℤ)) : RowFiniteLeavittPathAlgebra k V) =
      ghostPath (c.loopPow n) := by
  cases n with
  | zero => simp [Path.loopPow_zero]
  | succ m => rfl

/-- Negated natural-number evaluation of `closedPathZPow` in `Corner k v`. -/
theorem closedPathZPow_neg_natCast {v : V} (c : Path v v) (n : ℕ) :
    closedPathZPow k c (-(n : ℤ)) =
      ⟨ghostPath (c.loopPow n), vertex_mul_ghostPath _, ghostPath_mul_vertex _⟩ :=
  Corner.ext (coe_closedPathZPow_neg_natCast c n)

/-- Every integer power `closedPathZPow k c m` lies in degree `m * (c.length : ℤ)` of
`unweightedGrading`. -/
theorem coe_closedPathZPow_mem_unweightedGrading {v : V} (c : Path v v) (m : ℤ) :
    (closedPathZPow k c m : RowFiniteLeavittPathAlgebra k V) ∈
      unweightedGrading k V (m * (c.length : ℤ)) := by
  cases m with
  | ofNat n =>
    change realPath (c.loopPow n) ∈ unweightedGrading k V ((n : ℤ) * (c.length : ℤ))
    have hdeg : ((c.loopPow n).length : ℤ) = (n : ℤ) * (c.length : ℤ) := by
      rw [Path.length_loopPow, Nat.cast_mul]
    exact hdeg ▸ realPath_mem_unweightedGrading (c.loopPow n)
  | negSucc n =>
    change ghostPath (c.loopPow (n + 1)) ∈
      unweightedGrading k V (Int.negSucc n * (c.length : ℤ))
    have hdeg : -((c.loopPow (n + 1)).length : ℤ) = Int.negSucc n * (c.length : ℤ) := by
      rw [Path.length_loopPow, Int.negSucc_eq]
      push_cast
      ring
    exact hdeg ▸ ghostPath_mem_unweightedGrading (c.loopPow (n + 1))

/-- Scalar multiples of `closedPathZPow k c m` vanish only when the scalar vanishes. -/
@[simp, grind =]
theorem smul_closedPathZPow_eq_zero_iff {v : V} (r : k) (c : Path v v) (m : ℤ) :
    r • closedPathZPow k c m = 0 ↔ r = 0 := by
  rw [Corner.ext_iff, Corner.coe_smul, Corner.coe_zero]
  cases m with
  | ofNat n => exact smul_realPath_eq_zero_iff r (c.loopPow n)
  | negSucc n => exact smul_ghostPath_eq_zero_iff r (c.loopPow (n + 1))

private theorem not_hasExit_loopPow {v : V} {c : Path v v} (hno : ¬ c.HasExit) (n : ℕ) :
    ¬ (c.loopPow n).HasExit := by
  induction n with
  | zero => simp [Path.loopPow_zero]
  | succ n ih =>
    rw [Path.loopPow_succ, Path.hasExit_comp]
    push Not
    exact ⟨ih, hno⟩

private theorem realPath_loopPow_mul_ghostPath_loopPow {v : V} {c : Path v v}
    (hno : ¬ c.HasExit) (a b : ℕ) :
    realPath (k := k) (c.loopPow a) * ghostPath (c.loopPow b) =
      (closedPathZPow k c ((a : ℤ) - (b : ℤ)) : RowFiniteLeavittPathAlgebra k V) := by
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.add_comm b d, Path.loopPow_add, realPath_comp, mul_assoc,
      realPath_mul_ghostPath_of_not_hasExit (not_hasExit_loopPow hno b), realPath_mul_vertex,
      show ((d + b : ℕ) : ℤ) - (b : ℤ) = (d : ℤ) by omega, closedPathZPow_natCast,
      coe_closedPathCorner_pow]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm a d, Path.loopPow_add, ghostPath_comp, ← mul_assoc,
      realPath_mul_ghostPath_of_not_hasExit (not_hasExit_loopPow hno a), vertex_mul_ghostPath,
      show (a : ℤ) - ((d + a : ℕ) : ℤ) = -(d : ℤ) by omega, coe_closedPathZPow_neg_natCast]

private theorem ghostPath_loopPow_mul_realPath_loopPow {v : V} (c : Path v v) (a b : ℕ) :
    ghostPath (k := k) (c.loopPow a) * realPath (c.loopPow b) =
      (closedPathZPow k c ((b : ℤ) - (a : ℤ)) : RowFiniteLeavittPathAlgebra k V) := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Path.loopPow_add, ghostPath_mul_realPath_comp,
      show ((a + d : ℕ) : ℤ) - (a : ℤ) = (d : ℤ) by omega, closedPathZPow_natCast,
      coe_closedPathCorner_pow]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Path.loopPow_add, ghostPath_comp_mul_realPath,
      show (b : ℤ) - ((b + d : ℕ) : ℤ) = -(d : ℤ) by omega, coe_closedPathZPow_neg_natCast]

/-- When `c` is a cycle without exit, `closedPathZPow k c` converts integer addition into
multiplication in `Corner k v`. -/
theorem closedPathZPow_add {v : V} {c : Path v v} (hc : c.IsNoExitCycle) (m n : ℤ) :
    closedPathZPow k c (m + n) = closedPathZPow k c m * closedPathZPow k c n := by
  apply Corner.ext
  rw [Corner.coe_mul]
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      change realPath (c.loopPow (a + b)) = realPath (c.loopPow a) * realPath (c.loopPow b)
      rw [Path.loopPow_add, realPath_comp]
    | negSucc b =>
      have h : (Int.ofNat a + Int.negSucc b : ℤ) = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact (realPath_loopPow_mul_ghostPath_loopPow hc.not_hasExit a (b + 1)).symm
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h : (Int.negSucc a + Int.ofNat b : ℤ) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact (ghostPath_loopPow_mul_realPath_loopPow c (a + 1) b).symm
    | negSucc b =>
      have h : (Int.negSucc a + Int.negSucc b : ℤ) = -(((a + 1) + (b + 1) : ℕ) : ℤ) := by
        simp only [Int.negSucc_eq]; omega
      rw [h, coe_closedPathZPow_neg_natCast]
      change ghostPath (c.loopPow ((a + 1) + (b + 1))) =
        ghostPath (c.loopPow (a + 1)) * ghostPath (c.loopPow (b + 1))
      rw [Nat.add_comm (a + 1) (b + 1), Path.loopPow_add, ghostPath_comp]

variable (k) in
private noncomputable def closedPathZPowMulHom {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) : Multiplicative ℤ →* Corner k v where
  toFun m := closedPathZPow k c m.toAdd
  map_one' := closedPathZPow_zero c
  map_mul' m n := closedPathZPow_add hc m.toAdd n.toAdd

variable (k) in
private noncomputable def noExitCornerAlgHom {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) : LaurentPolynomial k →ₐ[k] Corner k v :=
  AddMonoidAlgebra.lift k (Corner k v) ℤ (closedPathZPowMulHom k hc)

private theorem noExitCornerAlgHom_T {v : V} {c : Path v v} (hc : c.IsNoExitCycle) (m : ℤ) :
    noExitCornerAlgHom k hc (LaurentPolynomial.T m) = closedPathZPow k c m := by
  change AddMonoidAlgebra.lift k (Corner k v) ℤ (closedPathZPowMulHom k hc)
    (AddMonoidAlgebra.single m 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem noExitCornerAlgHom_injective {v : V} {c : Path v v} (hc : c.IsNoExitCycle) :
    Function.Injective (noExitCornerAlgHom k hc) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hsum : ∑ m ∈ f.coeff.support,
      f.coeff m • (closedPathZPow k c m : RowFiniteLeavittPathAlgebra k V) = 0 := by
    have hval := congrArg Corner.val hf
    rw [noExitCornerAlgHom, AddMonoidAlgebra.lift_apply, Finsupp.sum, Corner.coe_sum,
      Corner.coe_zero] at hval
    simp only [Corner.coe_smul, closedPathZPowMulHom, MonoidHom.coe_mk, OneHom.coe_mk] at hval
    exact hval
  ext n
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hn : n ∈ f.coeff.support
  · let d : ℤ → ℤ := fun m ↦ m * (c.length : ℤ)
    have hmem : ∀ m : ℤ,
        f.coeff m • (closedPathZPow k c m : RowFiniteLeavittPathAlgebra k V) ∈
          unweightedGrading k V (d m) :=
      fun m ↦ Submodule.smul_mem _ _ (coe_closedPathZPow_mem_unweightedGrading c m)
    have hproj := congrArg (homogeneousProj (k := k) (V := V) (d n)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single n] at hproj
    · rw [homogeneousProj_of_mem_same (hmem n)] at hproj
      exact (smul_closedPathZPow_eq_zero_iff (f.coeff n) c n).mp
        (Corner.ext (by rw [Corner.coe_smul, Corner.coe_zero]; exact hproj))
    · intro m _ hmn
      have hlen_ne : (c.length : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc.length_pos)
      have hd : d m ≠ d n := fun heq ↦ hmn (mul_right_cancel₀ hlen_ne heq)
      exact homogeneousProj_of_mem_ne (hmem m) hd
    · intro hnot; exact absurd hn hnot
  · exact Finsupp.notMem_support_iff.mp hn

private theorem not_hasExit_of_mem_noExitCycle_vertices {v u w : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) (t : Path u w) : ¬ t.HasExit := by
  induction t with
  | nil => simp
  | @cons x y t' e ih =>
    rw [Path.hasExit_cons]
    push Not
    refine ⟨ih, fun z f ↦ ?_⟩
    have hx : x ∈ c.vertices := hc.mem_vertices_of_path hu t'
    exact (hc.subsingleton_star_of_mem_vertices hx).elim _ _

private theorem noExitCornerAlgHom_surjective {v : V} {c : Path v v} (hc : c.IsNoExitCycle) :
    Function.Surjective (noExitCornerAlgHom k hc) := by
  intro y
  have hy_mem : (y : RowFiniteLeavittPathAlgebra k V) ∈
      Submodule.span k (realGhostMonomialSet k V) := by
    rw [span_realGhostMonomialSet_eq_top]; trivial
  suffices hmem : toCorner v (y : RowFiniteLeavittPathAlgebra k V) ∈
      (noExitCornerAlgHom k hc).range by
    rwa [toCorner_coe] at hmem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_mem
  · rintro x ⟨u, w, z, p, q, rfl⟩
    by_cases huv : v = u
    · subst huv
      by_cases hwv : v = w
      · subst hwv
        have hv_mem : v ∈ noExitCycleVertices V := ⟨v, c, hc, Path.start_mem_vertices c⟩
        have hz_vc : z ∈ c.vertices := hc.mem_vertices_of_path (Path.start_mem_vertices c) p
        obtain ⟨t⟩ := reachable_symm_of_mem_noExitCycleVertices hv_mem ⟨p⟩
        have ht_no : ¬ t.HasExit := not_hasExit_of_mem_noExitCycle_vertices hc hz_vc t
        obtain ⟨a, ha⟩ := hc.exists_eq_cyclePowNat (p.comp t)
        obtain ⟨b, hb⟩ := hc.exists_eq_cyclePowNat (q.comp t)
        rw [Path.cyclePowNat_eq_loopPow] at ha hb
        refine ⟨LaurentPolynomial.T ((a : ℤ) - (b : ℤ)), ?_⟩
        change noExitCornerAlgHom k hc (LaurentPolynomial.T ((a : ℤ) - (b : ℤ))) = _
        rw [noExitCornerAlgHom_T]
        apply Corner.ext
        rw [coe_toCorner, ← mul_assoc (vertex v) (realPath p), vertex_mul_realPath, mul_assoc,
          ghostPath_mul_vertex, ← realPath_loopPow_mul_ghostPath_loopPow hc.not_hasExit a b,
          ← ha, ← hb, realPath_comp, ghostPath_comp, mul_assoc (realPath p),
          ← mul_assoc (realPath t), realPath_mul_ghostPath_of_not_hasExit ht_no,
          ← mul_assoc, realPath_mul_vertex]
      · refine ⟨0, ?_⟩
        change noExitCornerAlgHom k hc 0 = _
        rw [map_zero]
        exact Corner.ext (by
          rw [Corner.coe_zero, coe_toCorner, ← ghostPath_mul_vertex q]
          simp only [mul_assoc, vertex_mul_vertex_of_ne (Ne.symm hwv), mul_zero])
    · refine ⟨0, ?_⟩
      change noExitCornerAlgHom k hc 0 = _
      rw [map_zero]
      exact Corner.ext (by
        rw [Corner.coe_zero, coe_toCorner, ← vertex_mul_realPath p]
        simp only [← mul_assoc, vertex_mul_vertex_of_ne huv, zero_mul])
  · rw [toCorner_zero]; exact Subalgebra.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [toCorner_add]; exact Subalgebra.add_mem _ hx₁ hx₂
  · intro r x _ hx; rw [toCorner_smul]; exact Subalgebra.smul_mem _ hx r

variable (k) in
/-- For any cycle without exit `c : Path v v` in an arbitrary quiver `V` over any commutative ring
`k`, the corner algebra `Corner k v` is canonically isomorphic as a unital `k`-algebra to the
Laurent polynomial algebra `LaurentPolynomial k` via `T m ↦ closedPathZPow k c m`. -/
noncomputable def noExitCornerAlgEquiv {v : V} {c : Path v v} (hc : c.IsNoExitCycle) :
    LaurentPolynomial k ≃ₐ[k] Corner k v :=
  AlgEquiv.ofBijective (noExitCornerAlgHom k hc)
    ⟨noExitCornerAlgHom_injective hc, noExitCornerAlgHom_surjective hc⟩

@[simp, grind =]
theorem noExitCornerAlgEquiv_T {v : V} {c : Path v v} (hc : c.IsNoExitCycle) (m : ℤ) :
    noExitCornerAlgEquiv k hc (LaurentPolynomial.T m) = closedPathZPow k c m :=
  noExitCornerAlgHom_T hc m

@[simp, grind =]
theorem noExitCornerAlgEquiv_C {v : V} {c : Path v v} (hc : c.IsNoExitCycle) (r : k) :
    noExitCornerAlgEquiv k hc (LaurentPolynomial.C r) = algebraMap k (Corner k v) r := by
  change AddMonoidAlgebra.lift k (Corner k v) ℤ (closedPathZPowMulHom k hc)
    (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.lift_single, Algebra.algebraMap_eq_smul_one]
  change r • closedPathZPow k c 0 = r • 1
  rw [closedPathZPow_zero]

@[simp, grind =]
theorem noExitCornerAlgEquiv_symm_closedPathZPow {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (m : ℤ) :
    (noExitCornerAlgEquiv k hc).symm (closedPathZPow k c m) = LaurentPolynomial.T m :=
  (noExitCornerAlgEquiv k hc).injective (by simp)

/-- `noExitCornerAlgEquiv` extends polynomial evaluation `evalClosedPath` along
`Polynomial.toLaurent`. -/
theorem noExitCornerAlgEquiv_toLaurent {v : V} {c : Path v v} (hc : c.IsNoExitCycle)
    (f : Polynomial k) :
    noExitCornerAlgEquiv k hc f.toLaurent = evalClosedPath k c f := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
    noExitCornerAlgEquiv_C, noExitCornerAlgEquiv_T, closedPathZPow_natCast,
    evalClosedPath_C, evalClosedPath_X_pow]

/-- Over a commutative ring without zero divisors, the units of `Corner k v` at a cycle without
exit `c : Path v v` are precisely the scalar unit multiples `a • c^s` (`s : ℤ`). -/
theorem isUnit_corner_of_isNoExitCycle_iff [NoZeroDivisors k] {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) {u : Corner k v} :
    IsUnit u ↔
      ∃ (a : k) (s : ℤ), IsUnit a ∧ u = algebraMap k (Corner k v) a * closedPathZPow k c s := by
  let e := noExitCornerAlgEquiv k hc
  constructor
  · intro hu
    obtain ⟨a, ha, s, hs⟩ := LaurentPolynomial.isUnit_iff.mp (hu.map e.symm)
    refine ⟨a, s, ha, ?_⟩
    have hmap := congrArg e hs
    rw [e.apply_symm_apply, map_mul, noExitCornerAlgEquiv_C, noExitCornerAlgEquiv_T] at hmap
    exact hmap.symm
  · rintro ⟨a, s, ha, rfl⟩
    have hf : IsUnit (LaurentPolynomial.C a * LaurentPolynomial.T s) :=
      LaurentPolynomial.isUnit_iff.mpr ⟨a, ha, s, rfl⟩
    have hmap : e (LaurentPolynomial.C a * LaurentPolynomial.T s) =
        algebraMap k (Corner k v) a * closedPathZPow k c s := by
      rw [map_mul, noExitCornerAlgEquiv_C, noExitCornerAlgEquiv_T]
    exact hmap ▸ hf.map e

end NoExitCornerLaurent

end RowFiniteLeavittPathAlgebra

/-! ### 4. Single-vertex corner equivalence and concrete rose witnesses -/

section ConcreteWitnesses

/-- `WeightedRoseQuiver m` has a unique vertex `.base`. -/
instance instUniqueWeightedRoseQuiver (m : ℕ) : Unique (WeightedRoseQuiver m) where
  default := .base
  uniq | .base => rfl

/-- `Fintype` instance on `WeightedRoseQuiver m`. -/
instance instFintypeWeightedRoseQuiver (m : ℕ) : Fintype (WeightedRoseQuiver m) :=
  Fintype.ofSubsingleton .base

namespace RowFiniteLeavittPathAlgebra

/-- When `V` has a unique vertex `default`, the corner algebra `Corner k default` is canonically
isomorphic as a unital `k`-algebra to the entire algebra `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def cornerAlgEquivOfUnique (k : Type w) [CommRing k]
    (V : Type u) [Quiver.{v} V] [Unique V] :
    Corner k (default : V) ≃ₐ[k] RowFiniteLeavittPathAlgebra k V :=
  let _ : Fintype V := Fintype.ofSubsingleton (default : V)
  have hone : (1 : RowFiniteLeavittPathAlgebra k V) = vertex (default : V) := by
    rw [one_eq_sum_vertex, Finset.univ_unique, Finset.sum_singleton]
  { toFun := Corner.val
    invFun := toCorner (default : V)
    left_inv := toCorner_coe
    right_inv := fun x ↦ by rw [coe_toCorner, ← hone, one_mul, mul_one]
    map_mul' := Corner.coe_mul
    map_add' := Corner.coe_add
    commutes' := fun r ↦ by rw [Corner.coe_algebraMap, algebraMap_def, hone] }

@[simp, grind =]
theorem cornerAlgEquivOfUnique_apply {k : Type w} [CommRing k]
    {V : Type u} [Quiver.{v} V] [Unique V] (a : Corner k (default : V)) :
    cornerAlgEquivOfUnique k V a = (a : RowFiniteLeavittPathAlgebra k V) := by
  rfl

@[simp, grind =]
theorem cornerAlgEquivOfUnique_symm_apply {k : Type w} [CommRing k]
    {V : Type u} [Quiver.{v} V] [Unique V] (x : RowFiniteLeavittPathAlgebra k V) :
    (cornerAlgEquivOfUnique k V).symm x = toCorner (default : V) x := by
  rfl

private theorem isNoExitCycle_roseOne_loop :
    (@Quiver.Hom.toPath (WeightedRoseQuiver 1) _ .base .base (0 : Fin 1)).IsNoExitCycle := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  intro h
  obtain ⟨a, b, c, _, e, _, f, _, hfe⟩ := Path.hasExit_iff.mp h
  cases a; cases b; cases c
  exact hfe (Sigma.ext rfl (heq_of_eq (Fin.eq_of_val_eq (by omega))))

/-- Canonical unital `k`-algebra isomorphism
`RowFiniteLeavittPathAlgebra k (WeightedRoseQuiver 1) ≃ₐ[k] LaurentPolynomial k` sending the
unique loop generator to `T 1` and its ghost to `T (-1)`. -/
noncomputable def weightedRoseOneAlgEquiv (k : Type w) [CommRing k] :
    RowFiniteLeavittPathAlgebra k (WeightedRoseQuiver 1) ≃ₐ[k] LaurentPolynomial k :=
  (cornerAlgEquivOfUnique k (WeightedRoseQuiver 1)).symm.trans
    (noExitCornerAlgEquiv k isNoExitCycle_roseOne_loop).symm

@[simp, grind =]
theorem weightedRoseOneAlgEquiv_arrow (k : Type w) [CommRing k] :
    weightedRoseOneAlgEquiv k
      (arrow (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1)) =
      LaurentPolynomial.T 1 := by
  let c₀ := @Quiver.Hom.toPath (WeightedRoseQuiver 1) _ .base .base (0 : Fin 1)
  change (noExitCornerAlgEquiv k isNoExitCycle_roseOne_loop).symm
    (toCorner .base (arrow (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1))) = _
  have h : toCorner .base
      (arrow (k := k) (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1)) =
      closedPathZPow k c₀ 1 :=
    Corner.ext (by simp [c₀])
  rw [h, noExitCornerAlgEquiv_symm_closedPathZPow]

@[simp, grind =]
theorem weightedRoseOneAlgEquiv_ghost (k : Type w) [CommRing k] :
    weightedRoseOneAlgEquiv k
      (ghost (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1)) =
      LaurentPolynomial.T (-1) := by
  let c₀ := @Quiver.Hom.toPath (WeightedRoseQuiver 1) _ .base .base (0 : Fin 1)
  change (noExitCornerAlgEquiv k isNoExitCycle_roseOne_loop).symm
    (toCorner .base (ghost (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1))) = _
  have h : toCorner .base
      (ghost (k := k) (a := (@WeightedRoseQuiver.base 1)) (b := .base) (0 : Fin 1)) =
      closedPathZPow k c₀ (-1) :=
    Corner.ext (by simp [c₀])
  rw [h, noExitCornerAlgEquiv_symm_closedPathZPow]

/-- On the two-loop quiver `WeightedRoseQuiver 2` over any nontrivial commutative ring `k`, the
first loop has an exit (`1 : Fin 2`) and its corner element is NOT invertible in
`Corner k WeightedRoseQuiver.base`, demonstrating sharpness of the no-exit hypothesis. -/
theorem not_isUnit_closedPathCorner_weightedRoseTwo (k : Type w) [CommRing k] [Nontrivial k] :
    ¬ IsUnit (closedPathCorner k
      (@Quiver.Hom.toPath (WeightedRoseQuiver 2) _ .base .base (0 : Fin 2))) := by
  rintro ⟨u, hu⟩
  let e₀ : (@WeightedRoseQuiver.base 2 ⟶ .base) := (0 : Fin 2)
  let e₁ : (@WeightedRoseQuiver.base 2 ⟶ .base) := (1 : Fin 2)
  let v_inv : Corner k (@WeightedRoseQuiver.base 2) := ↑u⁻¹
  have hmul : realPath (k := k) e₀.toPath * (v_inv : RowFiniteLeavittPathAlgebra k _) =
      vertex .base := by
    have h1 := congrArg Corner.val u.mul_inv
    rw [Corner.coe_mul, Corner.coe_one, hu] at h1
    exact h1
  have hinv : (v_inv : RowFiniteLeavittPathAlgebra k _) = ghost e₀ := by
    calc (v_inv : RowFiniteLeavittPathAlgebra k _)
        = vertex .base * (v_inv : RowFiniteLeavittPathAlgebra k _) := v_inv.vertex_mul.symm
      _ = (ghost e₀ * arrow e₀) * (v_inv : RowFiniteLeavittPathAlgebra k _) := by
          rw [ghost_mul_arrow_self]
      _ = ghost e₀ * (realPath e₀.toPath * (v_inv : RowFiniteLeavittPathAlgebra k _)) := by
          rw [realPath_toPath, mul_assoc]
      _ = ghost e₀ * vertex .base := by rw [hmul]
      _ = ghost e₀ := ghost_mul_vertex e₀
  have hck : arrow (k := k) e₀ * ghost e₀ = vertex .base := by
    rwa [realPath_toPath, hinv] at hmul
  have hne : (⟨.base, e₁⟩ : Star (@WeightedRoseQuiver.base 2)) ≠ ⟨.base, e₀⟩ := by
    intro heq
    exact absurd (congrArg (fun s : Star (@WeightedRoseQuiver.base 2) ↦ s.2.val) heq) (by decide)
  have hzero : vertex (k := k) (@WeightedRoseQuiver.base 2) = 0 := by
    calc vertex (k := k) (@WeightedRoseQuiver.base 2)
        = ghost e₁ * arrow e₁ := (ghost_mul_arrow_self e₁).symm
      _ = (ghost e₁ * vertex .base) * arrow e₁ := by rw [ghost_mul_vertex]
      _ = (ghost e₁ * (arrow e₀ * ghost e₀)) * arrow e₁ := by rw [hck]
      _ = ((ghost (k := k) (⟨.base, e₁⟩ : Star _).2 * arrow (⟨.base, e₀⟩ : Star _).2) *
            ghost e₀) * arrow e₁ := by simp only [mul_assoc]
      _ = 0 := by rw [ghost_mul_arrow_of_ne hne, zero_mul, zero_mul]
  exact vertex_ne_zero (k := k) (@WeightedRoseQuiver.base 2) hzero

end RowFiniteLeavittPathAlgebra

end ConcreteWitnesses

end Quiver
