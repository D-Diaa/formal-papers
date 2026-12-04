module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Combinatorial Two-Complexes and the Tower Theorem

This module develops a finite combinatorial framework for $2$-complexes equipped with
multiplicative $1$-cocycles, twisted Fox walk evaluations, and twisted cellular differentials over
commutative rings, culminating in the combinatorial tower theorem
`AlgebraicTopology.not_injective_twistedD2_of_tower`.

## Main declarations

* `AlgebraicTopology.stepSrc`, `AlgebraicTopology.stepTgt`, `AlgebraicTopology.IsWalkFromTo`,
  `AlgebraicTopology.Comb2Complex`, `AlgebraicTopology.Comb2Complex.IsConnected`,
  `AlgebraicTopology.Comb2Complex.Hom`,
  `AlgebraicTopology.Comb2Complex.IsCohomologicallyTrivial`: oriented walks and morphisms of
  combinatorial $2$-complexes.
* `AlgebraicTopology.walkSum`, `AlgebraicTopology.walkProd`, `AlgebraicTopology.walkFox`,
  `AlgebraicTopology.twistedD1`, `AlgebraicTopology.twistedD2`,
  `AlgebraicTopology.twistedD1_twistedD2`: additive and multiplicative walk evaluations, twisted
  Fox walk vectors, twisted cellular differentials, and the chain identity $d_1 \circ d_2 = 0$.
* `AlgebraicTopology.not_injective_twistedD2_of_isCohomologicallyTrivial`,
  `AlgebraicTopology.not_injective_twistedD2_of_tower`: base case for finite connected
  cohomologically trivial $2$-complexes and the finite infinite-cyclic-cover tower induction.
-/

public section

namespace AlgebraicTopology

/-! ### 1. Combinatorial Two-Complexes, Walks, and Twisted Differentials -/

section CombComplexDefs

/-- Initial vertex of an oriented edge step `(e, b)` relative to incidence maps `src, tgt`. -/
@[expose] def stepSrc {V E : Type*} (src tgt : E → V) : E × Bool → V
  | (e, true) => src e
  | (e, false) => tgt e

/-- Terminal vertex of an oriented edge step `(e, b)` relative to incidence maps `src, tgt`. -/
@[expose] def stepTgt {V E : Type*} (src tgt : E → V) : E × Bool → V
  | (e, true) => tgt e
  | (e, false) => src e

@[simp] theorem stepSrc_true {V E : Type*} (src tgt : E → V) (e : E) :
    stepSrc src tgt (e, true) = src e := by rfl

@[simp] theorem stepSrc_false {V E : Type*} (src tgt : E → V) (e : E) :
    stepSrc src tgt (e, false) = tgt e := by rfl

@[simp] theorem stepTgt_true {V E : Type*} (src tgt : E → V) (e : E) :
    stepTgt src tgt (e, true) = tgt e := by rfl

@[simp] theorem stepTgt_false {V E : Type*} (src tgt : E → V) (e : E) :
    stepTgt src tgt (e, false) = src e := by rfl

/-- Valid oriented walk from `u` to `v` in a graph with incidence maps `src, tgt`. -/
@[expose] def IsWalkFromTo {V E : Type*} (src tgt : E → V) (u v : V) :
    List (E × Bool) → Prop
  | [] => u = v
  | p :: W => stepSrc src tgt p = u ∧ IsWalkFromTo src tgt (stepTgt src tgt p) v W

/-- Nil characterization for `AlgebraicTopology.IsWalkFromTo`. -/
@[simp] theorem isWalkFromTo_nil {V E : Type*} (src tgt : E → V) (u v : V) :
    IsWalkFromTo src tgt u v [] ↔ u = v := Iff.rfl

/-- Cons characterization for `AlgebraicTopology.IsWalkFromTo`. -/
@[simp] theorem isWalkFromTo_cons {V E : Type*} (src tgt : E → V) (u v : V)
    (p : E × Bool) (W : List (E × Bool)) :
    IsWalkFromTo src tgt u v (p :: W) ↔
      stepSrc src tgt p = u ∧ IsWalkFromTo src tgt (stepTgt src tgt p) v W := Iff.rfl

/-- A combinatorial $2$-complex consisting of vertex, edge, and $2$-cell types together with
incidence maps and closed boundary walks. -/
structure Comb2Complex where
  /-- Vertex type. -/
  V : Type*
  /-- Directed edge type. -/
  E : Type*
  /-- $2$-cell (face) type. -/
  F : Type*
  /-- Edge source incidence map. -/
  src : E → V
  /-- Edge target incidence map. -/
  tgt : E → V
  /-- Base vertex of each $2$-cell boundary walk. -/
  startV : F → V
  /-- Boundary walk of each $2$-cell. -/
  bdry : F → List (E × Bool)
  /-- Each $2$-cell boundary walk is a closed walk based at `startV f`. -/
  bdry_closed : ∀ f : F, IsWalkFromTo src tgt (startV f) (startV f) (bdry f)

/-- Connectedness of a combinatorial $2$-complex: nonempty vertex set and walk reachability. -/
structure Comb2Complex.IsConnected (K : Comb2Complex) : Prop where
  /-- The vertex set is nonempty. -/
  nonempty : Nonempty K.V
  /-- Every ordered pair of vertices is joined by a valid oriented walk. -/
  connected : ∀ u v : K.V, ∃ W : List (K.E × Bool), IsWalkFromTo K.src K.tgt u v W

/-- Morphism of combinatorial $2$-complexes preserving incidence and $2$-cell boundaries. -/
structure Comb2Complex.Hom (M K : Comb2Complex) where
  /-- Map on vertices. -/
  onV : M.V → K.V
  /-- Map on edges. -/
  onE : M.E → K.E
  /-- Map on $2$-cells. -/
  onF : M.F → K.F
  /-- Compatibility with edge sources. -/
  map_src : ∀ e : M.E, onV (M.src e) = K.src (onE e)
  /-- Compatibility with edge targets. -/
  map_tgt : ∀ e : M.E, onV (M.tgt e) = K.tgt (onE e)
  /-- Compatibility with $2$-cell base vertices. -/
  map_startV : ∀ f : M.F, onV (M.startV f) = K.startV (onF f)
  /-- Compatibility with $2$-cell boundary walks. -/
  map_bdry : ∀ f : M.F, K.bdry (onF f) = (M.bdry f).map fun p ↦ (onE p.1, p.2)

/-- Additive evaluation of a $1$-cochain `c : E → A` along an oriented walk. -/
@[expose] def walkSum {E A : Type*} [AddCommGroup A] (c : E → A) : List (E × Bool) → A
  | [] => 0
  | (e, true) :: W => c e + walkSum c W
  | (e, false) :: W => -c e + walkSum c W

/-- Empty-walk value of `AlgebraicTopology.walkSum`. -/
@[simp] theorem walkSum_nil {E A : Type*} [AddCommGroup A] (c : E → A) :
    walkSum c [] = 0 := rfl

/-- Forward-step value of `AlgebraicTopology.walkSum`. -/
@[simp] theorem walkSum_cons_true {E A : Type*} [AddCommGroup A] (c : E → A) (e : E)
    (W : List (E × Bool)) :
    walkSum c ((e, true) :: W) = c e + walkSum c W := rfl

/-- Backward-step value of `AlgebraicTopology.walkSum`. -/
@[simp] theorem walkSum_cons_false {E A : Type*} [AddCommGroup A] (c : E → A) (e : E)
    (W : List (E × Bool)) :
    walkSum c ((e, false) :: W) = -c e + walkSum c W := rfl

/-- Cohomological triviality ($H^1(K; \mathbb{Z}) = 0$): every integral $1$-cochain vanishing on
all $2$-cell boundary walks is a coboundary. -/
@[expose] def Comb2Complex.IsCohomologicallyTrivial (K : Comb2Complex) : Prop :=
  ∀ c : K.E → ℤ, (∀ f : K.F, walkSum c (K.bdry f) = 0) →
    ∃ ψ : K.V → ℤ, ∀ e : K.E, c e = ψ (K.tgt e) - ψ (K.src e)

/-- Multiplicative evaluation of a $1$-cochain `ρ : E → H` along an oriented walk. -/
@[expose] def walkProd {E H : Type*} [Group H] (ρ : E → H) : List (E × Bool) → H
  | [] => 1
  | (e, true) :: W => ρ e * walkProd ρ W
  | (e, false) :: W => (ρ e)⁻¹ * walkProd ρ W

/-- Empty-walk value of `AlgebraicTopology.walkProd`. -/
@[simp] theorem walkProd_nil {E H : Type*} [Group H] (ρ : E → H) :
    walkProd ρ [] = 1 := rfl

/-- Forward-step value of `AlgebraicTopology.walkProd`. -/
@[simp] theorem walkProd_cons_true {E H : Type*} [Group H] (ρ : E → H) (e : E)
    (W : List (E × Bool)) :
    walkProd ρ ((e, true) :: W) = ρ e * walkProd ρ W := rfl

/-- Backward-step value of `AlgebraicTopology.walkProd`. -/
@[simp] theorem walkProd_cons_false {E H : Type*} [Group H] (ρ : E → H) (e : E)
    (W : List (E × Bool)) :
    walkProd ρ ((e, false) :: W) = (ρ e)⁻¹ * walkProd ρ W := rfl

/-- Naturality of `AlgebraicTopology.walkProd` under an edge map `f : E₁ → E₂`. -/
theorem walkProd_map {E₁ E₂ H : Type*} [Group H] (f : E₁ → E₂) (ρ : E₂ → H)
    (W : List (E₁ × Bool)) :
    walkProd ρ (W.map fun p ↦ (f p.1, p.2)) = walkProd (ρ ∘ f) W := by
  induction W with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨e, b⟩; cases b <;> simp [ih]

/-- Twisted Fox walk vector $\mathrm{fox}_\rho(W) : E \to R$ of an oriented walk `W` with
respect to a multiplicative $1$-cochain `ρ : E → Rˣ`. -/
@[expose] noncomputable def walkFox {E R : Type*} [CommRing R] (ρ : E → Rˣ) :
    List (E × Bool) → E → R
  | [] => fun _ ↦ 0
  | (e, true) :: W => fun e' ↦
      @ite R (e = e') (Classical.propDecidable _) 1 0 + (ρ e : R) * walkFox ρ W e'
  | (e, false) :: W => fun e' ↦
      -(↑(ρ e)⁻¹ : R) * @ite R (e = e') (Classical.propDecidable _) 1 0 +
        (↑(ρ e)⁻¹ : R) * walkFox ρ W e'

/-- Empty-walk value of `AlgebraicTopology.walkFox`. -/
@[simp] theorem walkFox_nil {E R : Type*} [CommRing R] (ρ : E → Rˣ) :
    walkFox ρ [] = 0 := rfl

/-- Forward-step value of `AlgebraicTopology.walkFox`. -/
@[simp] theorem walkFox_cons_true {E R : Type*} [CommRing R] (ρ : E → Rˣ)
    (e : E) (W : List (E × Bool)) (e' : E) :
    walkFox ρ ((e, true) :: W) e' =
      @ite R (e = e') (Classical.propDecidable _) 1 0 + (ρ e : R) * walkFox ρ W e' :=
  rfl

/-- Backward-step value of `AlgebraicTopology.walkFox`. -/
@[simp] theorem walkFox_cons_false {E R : Type*} [CommRing R] (ρ : E → Rˣ)
    (e : E) (W : List (E × Bool)) (e' : E) :
    walkFox ρ ((e, false) :: W) e' =
      -(↑(ρ e)⁻¹ : R) * @ite R (e = e') (Classical.propDecidable _) 1 0 +
        (↑(ρ e)⁻¹ : R) * walkFox ρ W e' :=
  rfl

/-- Twisted cellular $1$-differential $d_1 : (K.E \to R) \to_R (K.V \to R)$. -/
noncomputable def twistedD1 (K : Comb2Complex) [Fintype K.E] {R : Type*} [CommRing R]
    (ρ : K.E → Rˣ) : (K.E → R) →ₗ[R] (K.V → R) where
  toFun x v := ∑ e : K.E, x e *
    (@ite R (K.tgt e = v) (Classical.propDecidable _) (ρ e : R) 0 -
      @ite R (K.src e = v) (Classical.propDecidable _) 1 0)
  map_add' x y := by
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext v
    simp [Finset.mul_sum, mul_assoc]

/-- Evaluation formula for `AlgebraicTopology.twistedD1`. -/
theorem twistedD1_apply (K : Comb2Complex) [Fintype K.E] {R : Type*} [CommRing R]
    (ρ : K.E → Rˣ) (x : K.E → R) (v : K.V) :
    twistedD1 K ρ x v = ∑ e : K.E, x e *
      (@ite R (K.tgt e = v) (Classical.propDecidable _) (ρ e : R) 0 -
        @ite R (K.src e = v) (Classical.propDecidable _) 1 0) := by
  rfl

/-- Twisted cellular $2$-differential $d_2 : (K.F \to R) \to_R (K.E \to R)$. -/
noncomputable def twistedD2 (K : Comb2Complex) [Fintype K.F] {R : Type*} [CommRing R]
    (ρ : K.E → Rˣ) : (K.F → R) →ₗ[R] (K.E → R) where
  toFun y e := ∑ f : K.F, y f * walkFox ρ (K.bdry f) e
  map_add' x y := by
    ext e
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext e
    simp [Finset.mul_sum, mul_assoc]

/-- Evaluation formula for `AlgebraicTopology.twistedD2`. -/
theorem twistedD2_apply (K : Comb2Complex) [Fintype K.F] {R : Type*} [CommRing R]
    (ρ : K.E → Rˣ) (y : K.F → R) (e : K.E) :
    twistedD2 K ρ y e = ∑ f : K.F, y f * walkFox ρ (K.bdry f) e := by
  rfl

private theorem twistedD1_walkFox {K : Comb2Complex} [Fintype K.E] {R : Type*} [CommRing R]
    (ρ : K.E → Rˣ) {u w : K.V} {W : List (K.E × Bool)}
    (hW : IsWalkFromTo K.src K.tgt u w W) (v : K.V) :
    twistedD1 K ρ (walkFox ρ W) v =
      @ite R (w = v) (Classical.propDecidable _) ((walkProd ρ W : Rˣ) : R) 0 -
        @ite R (u = v) (Classical.propDecidable _) 1 0 := by
  classical
  induction W generalizing u with
  | nil =>
    rw [(isWalkFromTo_nil ..).mp hW]
    simp [twistedD1_apply]
  | cons p W ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
    cases b <;> dsimp only [stepSrc, stepTgt] at hu hrest
    · have hstep :
          twistedD1 K ρ (fun e' ↦ @ite R (e = e') (Classical.propDecidable _) 1 0) v =
            (if K.tgt e = v then (ρ e : R) else 0) - (if K.src e = v then 1 else 0) := by
        rw [twistedD1_apply, Finset.sum_eq_single e]
        · simp
        · intro e' _ he'
          simp [Ne.symm he']
        · intro he
          exact (he (Finset.mem_univ e)).elim
      have hsrc : K.tgt e = u := hu
      have hfox : walkFox ρ ((e, false) :: W) =
          (-(↑(ρ e)⁻¹ : R)) • (fun e' ↦ @ite R (e = e') (Classical.propDecidable _) 1 0) +
            (↑(ρ e)⁻¹ : R) • walkFox ρ W := by
        ext e'; simp only [walkFox_cons_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfox, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hstep, ih hrest]
      rw [walkProd_cons_false, Units.val_mul]
      simp only [hsrc]
      split_ifs <;> (repeat rw [mul_sub]) <;> simp <;> ring
    · have hstep :
          twistedD1 K ρ (fun e' ↦ @ite R (e = e') (Classical.propDecidable _) 1 0) v =
            (if K.tgt e = v then (ρ e : R) else 0) - (if K.src e = v then 1 else 0) := by
        rw [twistedD1_apply, Finset.sum_eq_single e]
        · simp
        · intro e' _ he'
          simp [Ne.symm he']
        · intro he
          exact (he (Finset.mem_univ e)).elim
      have hsrc : K.src e = u := hu
      have hfox : walkFox ρ ((e, true) :: W) =
          (fun e' ↦ @ite R (e = e') (Classical.propDecidable _) 1 0) +
            (ρ e : R) • walkFox ρ W := by
        ext e'; simp [walkFox_cons_true]
      rw [hfox, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstep, ih hrest]
      rw [walkProd_cons_true, Units.val_mul]
      simp only [hsrc]
      by_cases hwv : w = v <;> by_cases htv : K.tgt e = v <;> by_cases hsv : K.src e = v <;>
        by_cases huv : u = v <;> simp_all <;> ring

/-- Chain complex identity $d_1 \circ d_2 = 0$ for any multiplicative $1$-cocycle `ρ`. -/
theorem twistedD1_twistedD2 (K : Comb2Complex) [Fintype K.E] [Fintype K.F] {R : Type*}
    [CommRing R] (ρ : K.E → Rˣ) (hcoc : ∀ f : K.F, walkProd ρ (K.bdry f) = 1)
    (y : K.F → R) :
    twistedD1 K ρ (twistedD2 K ρ y) = 0 := by
  classical
  ext v
  rw [twistedD1_apply, Pi.zero_apply]
  have hsum :
      (∑ e : K.E, twistedD2 K ρ y e * ((if K.tgt e = v then (ρ e : R) else 0) -
          (if K.src e = v then 1 else 0))) =
        ∑ f : K.F, y f * twistedD1 K ρ (walkFox ρ (K.bdry f)) v := by
    simp only [twistedD2_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [twistedD1_apply, Finset.mul_sum]
  rw [hsum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hf := twistedD1_walkFox ρ (K.bdry_closed f) v
  rw [hcoc f, Units.val_one] at hf
  have hf0 : twistedD1 K ρ (walkFox ρ (K.bdry f)) v = 0 := by rw [hf]; simp
  rw [hf0, mul_zero]

end CombComplexDefs

/-! ### 2. Base Case for Cohomologically Trivial Finite Complexes -/

section BaseCase

private theorem walkSum_add {E A : Type*} [AddCommGroup A] (c₁ c₂ : E → A)
    (W : List (E × Bool)) : walkSum (c₁ + c₂) W = walkSum c₁ W + walkSum c₂ W := by
  induction W with
  | nil => simp
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    cases b
    · rw [walkSum_cons_false, walkSum_cons_false, walkSum_cons_false, ih, Pi.add_apply]; abel
    · rw [walkSum_cons_true, walkSum_cons_true, walkSum_cons_true, ih, Pi.add_apply]; abel

private theorem walkSum_smul {E R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (r : R) (c : E → A) (W : List (E × Bool)) :
    walkSum (r • c) W = r • walkSum c W := by
  induction W with
  | nil => simp
  | cons p _ ih => rcases p with ⟨e, b⟩; cases b <;> simp [ih, smul_neg, smul_add]

private theorem walkSum_ratCast {E : Type*} (c : E → ℤ) (W : List (E × Bool)) :
    ((walkSum c W : ℤ) : ℚ) = walkSum (fun e ↦ (c e : ℚ)) W := by
  induction W with
  | nil => simp
  | cons p _ ih => rcases p with ⟨e, b⟩; cases b <;> simp [ih]

private theorem walkSum_coboundary {V E A : Type*} [AddCommGroup A] (src tgt : E → V)
    (φ : V → A) {u v : V} {W : List (E × Bool)} (hW : IsWalkFromTo src tgt u v W) :
    walkSum (fun e ↦ φ (tgt e) - φ (src e)) W = φ v - φ u := by
  induction W generalizing u with
  | nil => rw [(isWalkFromTo_nil ..).mp hW, walkSum_nil, sub_self]
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
    dsimp only [stepSrc, stepTgt] at hu hrest
    cases b
    · have hsrc : tgt e = u := hu
      rw [walkSum_cons_false, ih hrest, ← hsrc]
      abel
    · have hsrc : src e = u := hu
      rw [walkSum_cons_true, ih hrest, ← hsrc]
      abel

private theorem euler_ineq_of_isCohomologicallyTrivial (K : Comb2Complex)
    [Fintype K.V] [Fintype K.E] [Fintype K.F] (hconn : K.IsConnected)
    (hcohom : K.IsCohomologicallyTrivial) :
    Fintype.card K.E + 1 ≤ Fintype.card K.V + Fintype.card K.F := by
  classical
  let δ0 : (K.V → ℚ) →ₗ[ℚ] (K.E → ℚ) :=
    { toFun := fun φ e ↦ φ (K.tgt e) - φ (K.src e)
      map_add' := fun φ ψ ↦ by ext e; simp; ring
      map_smul' := fun r φ ↦ by ext e; simp; ring }
  let δ1 : (K.E → ℚ) →ₗ[ℚ] (K.F → ℚ) :=
    { toFun := fun c f ↦ walkSum c (K.bdry f)
      map_add' := fun c₁ c₂ ↦ by ext f; exact walkSum_add c₁ c₂ (K.bdry f)
      map_smul' := fun r c ↦ by ext f; exact walkSum_smul r c (K.bdry f) }
  obtain ⟨v₀⟩ := hconn.nonempty
  have hker0 : Module.finrank ℚ (LinearMap.ker δ0) = 1 := by
    let e0 : LinearMap.ker δ0 ≃ₗ[ℚ] ℚ :=
      { toFun := fun φ ↦ φ.1 v₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun q ↦ ⟨fun _ ↦ q, by ext e; simp [δ0]⟩
        left_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| funext fun v ↦ by
          obtain ⟨W, hW⟩ := hconn.connected v₀ v
          have hsum := walkSum_coboundary K.src K.tgt φ hW
          have h0 : (fun e ↦ φ (K.tgt e) - φ (K.src e)) = 0 := hφ
          rw [h0] at hsum
          have hnil : ∀ L : List (K.E × Bool), walkSum (0 : K.E → ℚ) L = 0 := fun L ↦ by
            induction L with
            | nil => simp
            | cons p _ ih => rcases p with ⟨_, b⟩; cases b <;> simp [ih]
          rw [hnil W] at hsum
          exact (sub_eq_zero.mp hsum.symm).symm
        right_inv := fun _ ↦ rfl }
    exact e0.finrank_eq.trans (Module.finrank_self ℚ)
  have hker1 : LinearMap.ker δ1 = LinearMap.range δ0 := by
    apply le_antisymm
    · intro c hc
      let D : ℕ := ∏ e : K.E, (c e).den
      have hD_pos : 0 < D := Finset.prod_pos fun e _ ↦ (c e).den_pos
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      let cZ : K.E → ℤ := fun e ↦ (c e).num * (∏ e' ∈ Finset.univ.erase e, (c e').den : ℕ)
      have hcZ_cast (e : K.E) : (cZ e : ℚ) = (D : ℚ) * c e := by
        have hD_fac : D = (c e).den * ∏ e' ∈ Finset.univ.erase e, (c e').den :=
          (Finset.mul_prod_erase Finset.univ (fun e' ↦ (c e').den) (Finset.mem_univ e)).symm
        have hden : ((c e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c e).den_ne_zero
        calc
          (cZ e : ℚ) = ((c e).num : ℚ) * (∏ e' ∈ Finset.univ.erase e, (c e').den : ℕ) := by
            simp [cZ]
          _ = (((c e).num : ℚ) / (c e).den) * ((c e).den *
              (∏ e' ∈ Finset.univ.erase e, (c e').den : ℕ)) := by field_simp
          _ = c e * (D : ℚ) := by rw [Rat.num_div_den, hD_fac]; push_cast; rfl
          _ = (D : ℚ) * c e := mul_comm _ _
      have hbdryZ (f : K.F) : walkSum cZ (K.bdry f) = 0 := by
        have hq : ((walkSum cZ (K.bdry f) : ℤ) : ℚ) = 0 := by
          rw [walkSum_ratCast]
          have hfn : (fun e ↦ (cZ e : ℚ)) = (D : ℚ) • c := funext hcZ_cast
          rw [hfn, walkSum_smul, smul_eq_mul]
          have hcf : walkSum c (K.bdry f) = 0 := congrFun hc f
          rw [hcf, mul_zero]
        exact Int.cast_eq_zero.mp hq
      obtain ⟨ψ, hψ⟩ := hcohom cZ hbdryZ
      refine ⟨fun v ↦ (ψ v : ℚ) / (D : ℚ), funext fun e ↦ ?_⟩
      change ((ψ (K.tgt e) : ℚ) / D) - ((ψ (K.src e) : ℚ) / D) = c e
      have hqe : (D : ℚ) * c e = (ψ (K.tgt e) : ℚ) - (ψ (K.src e) : ℚ) := by
        rw [← hcZ_cast e, hψ e]; push_cast; rfl
      calc
        ((ψ (K.tgt e) : ℚ) / D) - ((ψ (K.src e) : ℚ) / D) =
            ((ψ (K.tgt e) : ℚ) - (ψ (K.src e) : ℚ)) / D := by ring
        _ = ((D : ℚ) * c e) / D := by rw [hqe]
        _ = c e := mul_div_cancel_left₀ (c e) hD_ne
    · rintro c ⟨φ, rfl⟩
      ext f
      change walkSum (fun e ↦ φ (K.tgt e) - φ (K.src e)) (K.bdry f) = 0
      exact (walkSum_coboundary K.src K.tgt φ (K.bdry_closed f)).trans (sub_self _)
  have hrk0 := LinearMap.finrank_range_add_finrank_ker δ0
  have hrk1 := LinearMap.finrank_range_add_finrank_ker δ1
  rw [Module.finrank_fintype_fun_eq_card, hker0] at hrk0
  rw [Module.finrank_fintype_fun_eq_card, hker1] at hrk1
  have hr1_le : Module.finrank ℚ (LinearMap.range δ1) ≤ Fintype.card K.F :=
    (Submodule.finrank_le _).trans (le_of_eq (Module.finrank_fintype_fun_eq_card ℚ))
  omega

private theorem walk_eigen {K : Comb2Complex} (ρ : K.E → ℂˣ) (lam : K.V → ℂ)
    (heigen : ∀ e : K.E, (ρ e : ℂ) * lam (K.tgt e) = lam (K.src e))
    {u v : K.V} {L : List (K.E × Bool)} (hL : IsWalkFromTo K.src K.tgt u v L) :
    lam u = ((walkProd ρ L : ℂˣ) : ℂ) * lam v := by
  induction L generalizing u with
  | nil => rw [(isWalkFromTo_nil ..).mp hL]; simp
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hL with ⟨hu, hrest⟩
    cases b <;> dsimp only [stepSrc, stepTgt] at hu hrest
    · have hsrc : K.tgt e = u := hu
      have hinv : lam (K.tgt e) = (↑(ρ e)⁻¹ : ℂ) * lam (K.src e) := by
        have h1 : (↑(ρ e)⁻¹ : ℂ) * (ρ e : ℂ) = 1 := by simp
        rw [← heigen e, ← mul_assoc, h1, one_mul]
      rw [← hsrc, hinv, ih hrest, walkProd_cons_false, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_assoc]
    · have hsrc : K.src e = u := hu
      rw [← hsrc, ← heigen e, ih hrest, walkProd_cons_true, Units.val_mul, mul_assoc]

/-- Base case of the tower theorem: on a finite connected combinatorial $2$-complex `K` with
$H^1(K; \mathbb{Z}) = 0$, any multiplicative $1$-cocycle `ρ : K.E → ℂˣ` having nontrivial
monodromy on some closed walk forces `twistedD2 K ρ` to fail injectivity. -/
theorem not_injective_twistedD2_of_isCohomologicallyTrivial (K : Comb2Complex)
    [Finite K.V] [Finite K.E] [Fintype K.F]
    (hconn : K.IsConnected) (hcohom : K.IsCohomologicallyTrivial)
    (ρ : K.E → ℂˣ) (hcoc : ∀ f : K.F, walkProd ρ (K.bdry f) = 1)
    {u₀ : K.V} {W : List (K.E × Bool)} (hW : IsWalkFromTo K.src K.tgt u₀ u₀ W)
    (hWne : walkProd ρ W ≠ 1) :
    ¬ Function.Injective (twistedD2 K ρ) := by
  classical
  let _ : Fintype K.V := Fintype.ofFinite K.V
  let _ : Fintype K.E := Fintype.ofFinite K.E
  have heuler := euler_ineq_of_isCohomologicallyTrivial K hconn hcohom
  have hsurj : Function.Surjective (twistedD1 K ρ) := by
    by_contra hnsurj
    have hlt : LinearMap.range (twistedD1 K ρ) < ⊤ :=
      lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hnsurj)
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let lam : K.V → ℂ := fun v ↦ φ (Pi.single v 1)
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hφ_ne <| LinearMap.ext fun y ↦ by
      have hy : y = ∑ v : K.V, y v • Pi.single v (1 : ℂ) := by
        ext v; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [map_smul, show φ (Pi.single v 1) = lam v from rfl, h0, Pi.zero_apply, smul_zero]
    have heigen (e : K.E) : (ρ e : ℂ) * lam (K.tgt e) = lam (K.src e) := by
      have h0 : φ (twistedD1 K ρ (Pi.single e 1)) = 0 :=
        hφ_le (LinearMap.mem_range_self _ (Pi.single e 1))
      have hvec : twistedD1 K ρ (Pi.single e 1) =
          (ρ e : ℂ) • Pi.single (K.tgt e) 1 - Pi.single (K.src e) 1 := by
        ext v
        rw [twistedD1_apply, Finset.sum_eq_single e]
        · by_cases htv : K.tgt e = v <;> by_cases hsv : K.src e = v <;>
            simp [Pi.single_apply, eq_comm, htv, hsv]
        · intro e' _ he'; simp [Ne.symm he']
        · intro he; exact (he (Finset.mem_univ e)).elim
      rw [hvec, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      exact h0
    have hlam_u0 : lam u₀ = 0 := by
      have hw := walk_eigen ρ lam heigen hW
      have hne1 : ((walkProd ρ W : ℂˣ) : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hWne (Units.ext h))
      have hmul : (((walkProd ρ W : ℂˣ) : ℂ) - 1) * lam u₀ = 0 := by linear_combination -hw
      exact (mul_eq_zero.mp hmul).resolve_left hne1
    exact hlam_ne <| funext fun v ↦ by
      obtain ⟨L, hL⟩ := hconn.connected v u₀
      rw [walk_eigen ρ lam heigen hL, hlam_u0, mul_zero]; rfl
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (twistedD1 K ρ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrk1
  have hle_EV : Fintype.card K.V ≤ Fintype.card K.E := by omega
  have hrange2_le : LinearMap.range (twistedD2 K ρ) ≤ LinearMap.ker (twistedD1 K ρ) := by
    rintro _ ⟨y, rfl⟩
    exact twistedD1_twistedD2 K ρ hcoc y
  have hr2_le : Module.finrank ℂ (LinearMap.range (twistedD2 K ρ)) ≤
      Module.finrank ℂ (LinearMap.ker (twistedD1 K ρ)) := Submodule.finrank_mono hrange2_le
  have hrk2 := LinearMap.finrank_range_add_finrank_ker (twistedD2 K ρ)
  rw [Module.finrank_fintype_fun_eq_card] at hrk2
  have hker2_pos : 0 < Module.finrank ℂ (LinearMap.ker (twistedD2 K ρ)) := by omega
  have hker2_ne : LinearMap.ker (twistedD2 K ρ) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker2_pos
    omega
  rw [← LinearMap.ker_eq_bot]
  exact hker2_ne

end BaseCase

/-! ### 3. Infinite Cyclic Cover and Tower Induction -/

section TowerInduction

private noncomputable def imgSrc {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (e : Set.range φ.onE) : Set.range φ.onV :=
  ⟨K.src e.1, ⟨M.src e.2.choose, by rw [φ.map_src, e.2.choose_spec]⟩⟩

private noncomputable def imgTgt {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (e : Set.range φ.onE) : Set.range φ.onV :=
  ⟨K.tgt e.1, ⟨M.tgt e.2.choose, by rw [φ.map_tgt, e.2.choose_spec]⟩⟩

private noncomputable def imgStartV {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (f : Set.range φ.onF) : Set.range φ.onV :=
  ⟨K.startV f.1, ⟨M.startV f.2.choose, by rw [φ.map_startV, f.2.choose_spec]⟩⟩

private noncomputable def imageComplex {M K : Comb2Complex} (φ : Comb2Complex.Hom M K) :
    Comb2Complex where
  V := Set.range φ.onV
  E := Set.range φ.onE
  F := Set.range φ.onF
  src := imgSrc φ
  tgt := imgTgt φ
  startV := imgStartV φ
  bdry f := (M.bdry f.2.choose).map fun p ↦ (⟨φ.onE p.1, p.1, rfl⟩, p.2)
  bdry_closed f := by
    let f₀ := f.2.choose
    have hf₀ : φ.onF f₀ = f.1 := f.2.choose_spec
    have hsub : ∀ {u v : M.V} {W : List (M.E × Bool)},
        IsWalkFromTo M.src M.tgt u v W →
        IsWalkFromTo (imgSrc φ) (imgTgt φ) (⟨φ.onV u, u, rfl⟩ : Set.range φ.onV)
          (⟨φ.onV v, v, rfl⟩ : Set.range φ.onV)
          (W.map fun p ↦ ((⟨φ.onE p.1, p.1, rfl⟩ : Set.range φ.onE), p.2)) := by
      intro u v W hW
      induction W generalizing u with
      | nil => obtain rfl := (isWalkFromTo_nil ..).mp hW; exact rfl
      | cons p _ ih =>
        rcases p with ⟨e, b⟩
        rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
        cases b <;> dsimp only [stepSrc, stepTgt] at hu hrest ⊢
        · rw [List.map_cons, isWalkFromTo_cons]
          dsimp only [stepSrc, stepTgt]
          refine ⟨Subtype.ext ?_, ?_⟩
          · change K.tgt (φ.onE e) = φ.onV u
            rw [← φ.map_tgt, hu]
          · rw [show imgSrc φ ⟨φ.onE e, e, rfl⟩ = ⟨φ.onV (M.src e), M.src e, rfl⟩ from
              Subtype.ext (φ.map_src e).symm]
            exact ih hrest
        · rw [List.map_cons, isWalkFromTo_cons]
          dsimp only [stepSrc, stepTgt]
          refine ⟨Subtype.ext ?_, ?_⟩
          · change K.src (φ.onE e) = φ.onV u
            rw [← φ.map_src, hu]
          · rw [show imgTgt φ ⟨φ.onE e, e, rfl⟩ = ⟨φ.onV (M.tgt e), M.tgt e, rfl⟩ from
              Subtype.ext (φ.map_tgt e).symm]
            exact ih hrest
    have hwalk := hsub (M.bdry_closed f₀)
    have hstart : (⟨φ.onV (M.startV f₀), M.startV f₀, rfl⟩ : Set.range φ.onV) = imgStartV φ f :=
      Subtype.ext (by change φ.onV (M.startV f₀) = K.startV f.1; rw [φ.map_startV, hf₀])
    rw [hstart] at hwalk
    exact hwalk

private noncomputable def imageFactor {M K : Comb2Complex} (φ : Comb2Complex.Hom M K) :
    Comb2Complex.Hom M (imageComplex φ) where
  onV v := ⟨φ.onV v, v, rfl⟩
  onE e := ⟨φ.onE e, e, rfl⟩
  onF f := ⟨φ.onF f, f, rfl⟩
  map_src e := Subtype.ext (φ.map_src e)
  map_tgt e := Subtype.ext (φ.map_tgt e)
  map_startV f := Subtype.ext (φ.map_startV f)
  map_bdry f := by
    let f₀ := (⟨φ.onF f, f, rfl⟩ : Set.range φ.onF).2.choose
    have hf₀ : φ.onF f₀ = φ.onF f := (⟨φ.onF f, f, rfl⟩ : Set.range φ.onF).2.choose_spec
    have hmb := (φ.map_bdry f₀).symm.trans ((congrArg K.bdry hf₀).trans (φ.map_bdry f))
    change (M.bdry f₀).map (fun p ↦ ((⟨φ.onE p.1, p.1, rfl⟩ : Set.range φ.onE), p.2)) =
      (M.bdry f).map (fun p ↦ ((⟨φ.onE p.1, p.1, rfl⟩ : Set.range φ.onE), p.2))
    clear_value f₀
    generalize M.bdry f₀ = W₁ at hmb ⊢
    generalize M.bdry f = W₂ at hmb ⊢
    induction W₁ generalizing W₂ with
    | nil => cases W₂ <;> simp_all
    | cons p₁ W₁ ih =>
      cases W₂ with
      | nil => simp at hmb
      | cons p₂ W₂ =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmb ⊢
        exact ⟨⟨Subtype.ext hmb.1.1, hmb.1.2⟩, ih W₂ hmb.2⟩

private theorem imageFactor_surj {M K : Comb2Complex} (φ : Comb2Complex.Hom M K) :
    Function.Surjective (imageFactor φ).onV ∧ Function.Surjective (imageFactor φ).onE ∧
      Function.Surjective (imageFactor φ).onF :=
  ⟨fun ⟨_, v, rfl⟩ ↦ ⟨v, rfl⟩, fun ⟨_, e, rfl⟩ ↦ ⟨e, rfl⟩, fun ⟨_, f, rfl⟩ ↦ ⟨f, rfl⟩⟩

private theorem imageComplex_bdry_val {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (f : (imageComplex φ).F) :
    ((imageComplex φ).bdry f).map (fun p ↦ (p.1.1, p.2)) = K.bdry f.1 := by
  change ((M.bdry f.2.choose).map fun p ↦ ((⟨φ.onE p.1, p.1, rfl⟩ : Set.range φ.onE), p.2)).map
      (fun p ↦ (p.1.1, p.2)) = K.bdry f.1
  rw [List.map_map]
  exact (φ.map_bdry f.2.choose).symm.trans (congrArg K.bdry f.2.choose_spec)

private theorem isWalkFromTo_map {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    {u v : M.V} {W : List (M.E × Bool)} (hW : IsWalkFromTo M.src M.tgt u v W) :
    IsWalkFromTo K.src K.tgt (φ.onV u) (φ.onV v) (W.map fun p ↦ (φ.onE p.1, p.2)) := by
  induction W generalizing u with
  | nil => rw [(isWalkFromTo_nil ..).mp hW]; exact rfl
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
    cases b <;> dsimp only [stepSrc, stepTgt] at hu hrest ⊢
    · rw [List.map_cons, isWalkFromTo_cons]
      dsimp only [stepSrc, stepTgt]
      refine ⟨?_, ?_⟩
      · rw [← φ.map_tgt, hu]
      · rw [← φ.map_src e]; exact ih hrest
    · rw [List.map_cons, isWalkFromTo_cons]
      dsimp only [stepSrc, stepTgt]
      refine ⟨?_, ?_⟩
      · rw [← φ.map_src, hu]
      · rw [← φ.map_tgt e]; exact ih hrest

private theorem isConnected_of_surj {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (hsurjV : Function.Surjective φ.onV) (hconn : M.IsConnected) : K.IsConnected := by
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨⟨φ.onV v₀⟩, fun u v ↦ ?_⟩
  obtain ⟨u₀, rfl⟩ := hsurjV u
  obtain ⟨v₁, rfl⟩ := hsurjV v
  obtain ⟨W, hW⟩ := hconn.connected u₀ v₁
  exact ⟨_, isWalkFromTo_map φ hW⟩

private theorem walkFox_map_injective {E₁ E₂ R : Type*} [CommRing R] (ι : E₁ → E₂)
    (hι : Function.Injective ι) (ρ : E₂ → Rˣ) (W : List (E₁ × Bool)) (e₁ : E₁) :
    walkFox (ρ ∘ ι) W e₁ = walkFox ρ (W.map fun p ↦ (ι p.1, p.2)) (ι e₁) := by
  induction W with
  | nil => simp
  | cons p _ ih =>
    rcases p with ⟨e', b⟩
    cases b <;>
      simp only [List.map_cons, walkFox_cons_false, walkFox_cons_true, Function.comp_apply,
        ih] <;>
      by_cases he : e' = e₁ <;>
      simp [he, hι.eq_iff]

private theorem walkFox_map_notMem {E₁ E₂ R : Type*} [CommRing R] (ι : E₁ → E₂)
    (ρ : E₂ → Rˣ) (W : List (E₁ × Bool)) {e₂ : E₂} (he₂ : e₂ ∉ Set.range ι) :
    walkFox ρ (W.map fun p ↦ (ι p.1, p.2)) e₂ = 0 := by
  induction W with
  | nil => simp
  | cons p _ ih =>
    rcases p with ⟨e', b⟩
    have hne : ι e' ≠ e₂ := fun h ↦ he₂ ⟨e', h⟩
    cases b <;> simp [hne, ih]

private theorem ringHom_map_walkFox {E R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (ρ : E → Rˣ) (W : List (E × Bool)) (e : E) :
    σ (walkFox ρ W e) = walkFox (Units.map σ.toMonoidHom ∘ ρ) W e := by
  induction W with
  | nil => simp
  | cons p _ ih =>
    rcases p with ⟨e', b⟩
    cases b
    · rw [walkFox_cons_false, map_add, map_mul, map_neg, map_mul, walkFox_cons_false, ih]
      have hinv : σ (↑(ρ e')⁻¹ : R) = (↑((Units.map σ.toMonoidHom) (ρ e'))⁻¹ : S) := by simp
      simp only [Function.comp_apply]
      rw [hinv]
      split_ifs <;> simp
    · rw [walkFox_cons_true, map_add, map_mul, walkFox_cons_true, ih]
      simp only [Function.comp_apply, Units.coe_map]
      split_ifs <;> simp

private theorem walkProd_imageComplex_cocycle {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (ρ : K.E → ℂˣ) (hcoc : ∀ f : K.F, walkProd ρ (K.bdry f) = 1)
    (f : (imageComplex φ).F) :
    walkProd (ρ ∘ fun e : (imageComplex φ).E ↦ e.1) ((imageComplex φ).bdry f) = 1 := by
  rw [← walkProd_map (fun e : (imageComplex φ).E ↦ e.1) ρ, imageComplex_bdry_val]
  exact hcoc f.1

private theorem injective_twistedD2_imageComplex {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    [Finite M.F] [Fintype K.F] (ρ : K.E → ℂˣ)
    (hinj : Function.Injective (twistedD2 K ρ)) :
    let _ : Fintype (imageComplex φ).F := @Fintype.ofFinite _ (Set.finite_range φ.onF).to_subtype
    Function.Injective (twistedD2 (imageComplex φ) (ρ ∘ fun e : (imageComplex φ).E ↦ e.1)) := by
  classical
  intro _ y₁ y₂ heq
  suffices h0 : ∀ y : (imageComplex φ).F → ℂ,
      twistedD2 (imageComplex φ) (ρ ∘ fun e : (imageComplex φ).E ↦ e.1) y = 0 → y = 0 by
    exact sub_eq_zero.mp (h0 (y₁ - y₂) (by rw [map_sub, heq, sub_self]))
  intro y hy
  let y_ext : K.F → ℂ := fun f ↦ if hf : f ∈ Set.range φ.onF then y ⟨f, hf⟩ else 0
  have hext0 : twistedD2 K ρ y_ext = 0 := by
    ext e
    rw [twistedD2_apply, Pi.zero_apply]
    have hsum :
        (∑ f : K.F, y_ext f * walkFox ρ (K.bdry f) e) =
          ∑ f : (imageComplex φ).F, y f * walkFox ρ (K.bdry f.1) e := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range φ.onF)]
      have hzero : ∑ f ∈ Finset.univ.filter (fun x ↦ x ∉ Set.range φ.onF),
          y_ext f * walkFox ρ (K.bdry f) e = 0 := by
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        have hnot : f ∉ Set.range φ.onF := (Finset.mem_filter.mp hf).2
        dsimp only [y_ext]
        split_ifs
        exact zero_mul _
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun (f : (imageComplex φ).F) _ ↦ f.1)
        (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun f hf ↦ ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩)
        (fun f _ ↦ ?_)
      dsimp only [y_ext]
      split_ifs <;> [rfl; exact absurd f.2 ‹_›]
    rw [hsum]
    by_cases he : e ∈ Set.range φ.onE
    · let e' : (imageComplex φ).E := ⟨e, he⟩
      have hrow : twistedD2 (imageComplex φ) (ρ ∘ fun e₁ : (imageComplex φ).E ↦ e₁.1) y e' =
          0 := congrFun hy e'
      rw [twistedD2_apply] at hrow
      refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans hrow
      congr 1
      have hb : ((imageComplex φ).bdry f).map (fun p ↦ (p.1.1, p.2)) = K.bdry f.1 :=
        imageComplex_bdry_val φ f
      rw [walkFox_map_injective (fun e₁ : (imageComplex φ).E ↦ e₁.1) Subtype.val_injective ρ
        ((imageComplex φ).bdry f) e', hb]
    · refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hb : K.bdry f.1 = ((imageComplex φ).bdry f).map fun p ↦ (p.1.1, p.2) :=
        (imageComplex_bdry_val φ f).symm
      have he_not : e ∉ Set.range (fun e₁ : (imageComplex φ).E ↦ e₁.1) := by
        rintro ⟨⟨e', _⟩, rfl⟩; exact he ‹_›
      rw [hb, walkFox_map_notMem (fun e₁ : (imageComplex φ).E ↦ e₁.1) ρ _ he_not, mul_zero]
  have hy_ext : y_ext = 0 := hinj (hext0.trans (map_zero (twistedD2 K ρ)).symm)
  ext f
  have hfx := congrFun hy_ext f.1
  dsimp only [y_ext] at hfx
  split_ifs at hfx
  · exact hfx
  · exact absurd f.2 ‹_›

private def liftCoverWalk {E : Type*} (c : E → ℤ) :
    List (E × Bool) → ℤ → List ((E × ℤ) × Bool)
  | [], _ => []
  | (e, true) :: W, k => ((e, k), true) :: liftCoverWalk c W (k + c e)
  | (e, false) :: W, k => ((e, k - c e), false) :: liftCoverWalk c W (k - c e)

private theorem isWalkFromTo_liftCoverWalk {V E : Type*} (src tgt : E → V) (c : E → ℤ)
    {u v : V} {W : List (E × Bool)} (k : ℤ) (hW : IsWalkFromTo src tgt u v W) :
    IsWalkFromTo (fun e : E × ℤ ↦ (src e.1, e.2))
      (fun e : E × ℤ ↦ (tgt e.1, e.2 + c e.1))
      (u, k) (v, k + walkSum c W) (liftCoverWalk c W k) := by
  induction W generalizing u k with
  | nil =>
    rw [(isWalkFromTo_nil ..).mp hW, walkSum_nil, add_zero]
    exact rfl
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
    cases b <;> dsimp only [stepSrc, stepTgt] at hu hrest ⊢
    · have hsrc : tgt e = u := hu
      rw [liftCoverWalk, isWalkFromTo_cons]
      dsimp only [stepSrc, stepTgt]
      refine ⟨Prod.ext hsrc (by ring), ?_⟩
      simpa [walkSum_cons_false, add_assoc, sub_eq_add_neg, add_left_comm, add_comm] using
        ih (k - c e) hrest
    · have hsrc : src e = u := hu
      rw [liftCoverWalk, isWalkFromTo_cons]
      dsimp only [stepSrc, stepTgt]
      refine ⟨Prod.ext hsrc rfl, ?_⟩
      simpa [walkSum_cons_true, add_assoc] using ih (k + c e) hrest

private def coverComplex (K : Comb2Complex) (c : K.E → ℤ)
    (hc : ∀ f : K.F, walkSum c (K.bdry f) = 0) : Comb2Complex where
  V := K.V × ℤ
  E := K.E × ℤ
  F := K.F × ℤ
  src e := (K.src e.1, e.2)
  tgt e := (K.tgt e.1, e.2 + c e.1)
  startV f := (K.startV f.1, f.2)
  bdry f := liftCoverWalk c (K.bdry f.1) f.2
  bdry_closed f := by
    have h := isWalkFromTo_liftCoverWalk K.src K.tgt c f.2 (K.bdry_closed f.1)
    rwa [hc f.1, add_zero] at h

private theorem liftCoverWalk_map {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (c : K.E → ℤ) (ψ : M.V → ℤ)
    (hψ : ∀ e : M.E, c (φ.onE e) = ψ (M.tgt e) - ψ (M.src e))
    {u v : M.V} {W : List (M.E × Bool)} (hW : IsWalkFromTo M.src M.tgt u v W) :
    liftCoverWalk c (W.map fun p ↦ (φ.onE p.1, p.2)) (ψ u) =
      W.map fun p ↦ ((φ.onE p.1, ψ (M.src p.1)), p.2) := by
  induction W generalizing u with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨e, b⟩
    rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hrest⟩
    dsimp only [stepSrc, stepTgt] at hu hrest
    cases b
    · have hsrc : M.tgt e = u := hu
      have hk : ψ u - c (φ.onE e) = ψ (M.src e) := by rw [← hsrc, hψ e]; ring
      rw [List.map_cons, List.map_cons, liftCoverWalk, hk, ih hrest]
    · have hsrc : M.src e = u := hu
      have hk : ψ u + c (φ.onE e) = ψ (M.tgt e) := by rw [← hsrc, hψ e]; ring
      rw [List.map_cons, List.map_cons, liftCoverWalk, hsrc, hk, ih hrest]

private def liftCoverHom {M K : Comb2Complex} (φ : Comb2Complex.Hom M K)
    (c : K.E → ℤ) (hc : ∀ f : K.F, walkSum c (K.bdry f) = 0)
    (ψ : M.V → ℤ) (hψ : ∀ e : M.E, c (φ.onE e) = ψ (M.tgt e) - ψ (M.src e)) :
    Comb2Complex.Hom M (coverComplex K c hc) where
  onV v := (φ.onV v, ψ v)
  onE e := (φ.onE e, ψ (M.src e))
  onF f := (φ.onF f, ψ (M.startV f))
  map_src e := Prod.ext (φ.map_src e) rfl
  map_tgt e := Prod.ext (φ.map_tgt e) (by
    change ψ (M.tgt e) = ψ (M.src e) + c (φ.onE e); rw [hψ e]; ring)
  map_startV f := Prod.ext (φ.map_startV f) rfl
  map_bdry f := by
    change liftCoverWalk c (K.bdry (φ.onF f)) (ψ (M.startV f)) = _
    rw [φ.map_bdry f]
    exact liftCoverWalk_map φ c ψ hψ (M.bdry_closed f)

private theorem walkProd_liftCoverWalk {E H : Type*} [Group H] (ρ : E → H) (c : E → ℤ)
    (W : List (E × Bool)) (k : ℤ) :
    walkProd (fun p : E × ℤ ↦ ρ p.1) (liftCoverWalk c W k) = walkProd ρ W := by
  induction W generalizing k with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨e, b⟩; cases b <;> simp [liftCoverWalk, ih]

private theorem coeff_C_mul_T_mul (a : ℂ) (k : ℤ) (p : LaurentPolynomial ℂ) (j : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T k * p).coeff j = a * p.coeff (j - k) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | C_mul_T m b =>
    have hmul : LaurentPolynomial.C a * LaurentPolynomial.T k * (LaurentPolynomial.C b *
        LaurentPolynomial.T m) = LaurentPolynomial.C (a * b) * LaurentPolynomial.T (k + m) := by
      simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single]
    by_cases hkm : k + m = j
    · have hm : m = j - k := by omega
      simp [hm]
    · have hm : m ≠ j - k := by omega
      simp [Ne.symm hkm, hm]

private noncomputable def tLaurentUnit (n : ℤ) : (LaurentPolynomial ℂ)ˣ where
  val := LaurentPolynomial.T n
  inv := LaurentPolynomial.T (-n)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private theorem coeff_walkFox_laurent {E : Type*} (ρ : E → ℂˣ) (c : E → ℤ)
    (W : List (E × Bool)) (e : E) (k j : ℤ) :
    let ρL : E → (LaurentPolynomial ℂ)ˣ := fun e' ↦
      Units.map (LaurentPolynomial.C (R := ℂ)).toMonoidHom (ρ e') * tLaurentUnit (c e')
    (walkFox ρL W e).coeff (j - k) =
      walkFox (fun p : E × ℤ ↦ ρ p.1) (liftCoverWalk c W k) (e, j) := by
  classical
  intro ρL
  induction W generalizing k with
  | nil => simp [liftCoverWalk]
  | cons p W ih =>
    rcases p with ⟨e₀, b⟩
    cases b
    · have hval : (↑(ρL e₀)⁻¹ : LaurentPolynomial ℂ) =
          LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) * LaurentPolynomial.T (-c e₀) := by
        simp only [ρL, mul_inv_rev, Units.val_mul]
        change LaurentPolynomial.T (-c e₀) * LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) = _
        rw [LaurentPolynomial.T_mul]
      rw [walkFox_cons_false, liftCoverWalk, walkFox_cons_false]
      simp only [AddMonoidAlgebra.coeff_add, neg_mul, AddMonoidAlgebra.coeff_neg, hval]
      have hterm1 : (-(LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) * LaurentPolynomial.T (-c e₀) *
          @ite (LaurentPolynomial ℂ) (e₀ = e) (Classical.propDecidable _) 1 0)).coeff (j - k) =
          -(↑(ρ e₀)⁻¹ : ℂ) * if (e₀, k - c e₀) = (e, j) then (1 : ℂ) else 0 := by
        rw [AddMonoidAlgebra.coeff_neg]
        by_cases he : e₀ = e
        · subst he
          simp only [↓reduceIte, mul_one, ← LaurentPolynomial.single_eq_C_mul_T,
            AddMonoidAlgebra.coeff_single]
          by_cases hk : -c e₀ = j - k
          · have hpair : (e₀, k - c e₀) = (e₀, j) := Prod.ext rfl (by omega)
            simp [hk, hpair]
          · have hpair : (e₀, k - c e₀) ≠ (e₀, j) := fun h ↦
              hk (by have := congrArg Prod.snd h; omega)
            simp [hk, hpair]
        · have hpair : (e₀, k - c e₀) ≠ (e, j) := fun h ↦ he (congrArg Prod.fst h)
          simp [he, hpair]
      have hterm2 : (LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) * LaurentPolynomial.T (-c e₀) *
          walkFox ρL W e).coeff (j - k) =
          (↑(ρ e₀)⁻¹ : ℂ) * walkFox (fun p : E × ℤ ↦ ρ p.1)
            (liftCoverWalk c W (k - c e₀)) (e, j) := by
        rw [coeff_C_mul_T_mul, show j - k - -c e₀ = j - (k - c e₀) by ring, ih]
      change (-(LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) * LaurentPolynomial.T (-c e₀) *
          @ite (LaurentPolynomial ℂ) (e₀ = e) (Classical.propDecidable _) 1 0)).coeff (j - k) +
          (LaurentPolynomial.C (↑(ρ e₀)⁻¹ : ℂ) * LaurentPolynomial.T (-c e₀) *
            walkFox ρL W e).coeff (j - k) = _
      rw [hterm1, hterm2]
      by_cases he : e₀ = e
      · subst he
        by_cases hk : k - c e₀ = j <;> simp [hk]
      · simp [he]
    · have hval : (ρL e₀ : LaurentPolynomial ℂ) =
          LaurentPolynomial.C (ρ e₀ : ℂ) * LaurentPolynomial.T (c e₀) := rfl
      rw [walkFox_cons_true, liftCoverWalk, walkFox_cons_true]
      simp only [AddMonoidAlgebra.coeff_add, hval]
      have hterm1 : (@ite (LaurentPolynomial ℂ) (e₀ = e)
          (Classical.propDecidable _) 1 0).coeff (j - k) =
          if (e₀, k) = (e, j) then (1 : ℂ) else 0 := by
        by_cases he : e₀ = e
        · subst he
          simp only [↓reduceIte, ← LaurentPolynomial.T_zero]
          rw [LaurentPolynomial.T_apply]
          by_cases hk : (0 : ℤ) = j - k
          · have hpair : (e₀, k) = (e₀, j) := Prod.ext rfl (by omega)
            simp [hk, hpair]
          · have hpair : (e₀, k) ≠ (e₀, j) := fun h ↦
              hk (by have := congrArg Prod.snd h; omega)
            simp [hk, hpair]
        · have hpair : (e₀, k) ≠ (e, j) := fun h ↦ he (congrArg Prod.fst h)
          simp [he, hpair]
      have hterm2 : (LaurentPolynomial.C (ρ e₀ : ℂ) * LaurentPolynomial.T (c e₀) *
          walkFox ρL W e).coeff (j - k) =
          (ρ e₀ : ℂ) * walkFox (fun p : E × ℤ ↦ ρ p.1)
            (liftCoverWalk c W (k + c e₀)) (e, j) := by
        rw [coeff_C_mul_T_mul, show j - k - c e₀ = j - (k + c e₀) by ring, ih]
      change (@ite (LaurentPolynomial ℂ) (e₀ = e) (Classical.propDecidable _) 1 0).coeff (j - k) +
          (LaurentPolynomial.C (ρ e₀ : ℂ) * LaurentPolynomial.T (c e₀) *
            walkFox ρL W e).coeff (j - k) = _
      rw [hterm1, hterm2]
      simp

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℂ)
    (a : ℤ) : (∑ i ∈ s, g i).coeff a = ∑ i ∈ s, (g i).coeff a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx _ih => simp [Finset.sum_insert hx]

private theorem injective_twistedD2_cover_image {M K : Comb2Complex} [Finite M.F] [Fintype K.F]
    (φ : Comb2Complex.Hom M K) (c : K.E → ℤ) (hc : ∀ f : K.F, walkSum c (K.bdry f) = 0)
    (ψ : M.V → ℤ) (hψ : ∀ e : M.E, c (φ.onE e) = ψ (M.tgt e) - ψ (M.src e))
    (ρ : K.E → ℂˣ) (hinj : Function.Injective (twistedD2 K ρ)) :
    let liftHom := liftCoverHom φ c hc ψ hψ
    let K₂ := imageComplex liftHom
    let _ : Fintype K₂.F := @Fintype.ofFinite _ (Set.finite_range liftHom.onF).to_subtype
    Function.Injective (twistedD2 K₂ (fun e ↦ ρ e.1.1)) := by
  classical
  intro liftHom K₂ _ y₁ y₂ heq
  suffices h0 : ∀ y : K₂.F → ℂ, twistedD2 K₂ (fun e ↦ ρ e.1.1) y = 0 → y = 0 by
    exact sub_eq_zero.mp (h0 (y₁ - y₂) (by rw [map_sub, heq, sub_self]))
  intro y hy
  by_contra hy_ne
  let ρL : K.E → (LaurentPolynomial ℂ)ˣ := fun e ↦
    Units.map (LaurentPolynomial.C (R := ℂ)).toMonoidHom (ρ e) * tLaurentUnit (c e)
  let P : K.F → LaurentPolynomial ℂ := fun f ↦
    ∑ fk : K₂.F, if fk.1.1 = f then LaurentPolynomial.C (y fk) * LaurentPolynomial.T fk.1.2 else 0
  have hP_coeff (fk₀ : K₂.F) : (P fk₀.1.1).coeff fk₀.1.2 = y fk₀ := by
    dsimp only [P]
    erw [coeff_finset_sum]
    refine (Finset.sum_eq_single fk₀ ?_ ?_).trans ?_
    · intro fk _ hne
      split_ifs with h1
      · have h2 : fk₀.1.2 ≠ fk.1.2 := fun h2 ↦ hne (Subtype.ext (Prod.ext h1 h2.symm))
        simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne h2
      · simp
    · intro h
      exact (h (Finset.mem_univ fk₀)).elim
    · simp only [↓reduceIte, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
  have hP_ne : P ≠ 0 := by
    have hex : ∃ fk₀ : K₂.F, y fk₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hy_ne (funext h)
    obtain ⟨fk₀, hfk₀⟩ := hex
    intro h0
    apply hfk₀
    simp [← hP_coeff fk₀, h0]
  have hP_ker : twistedD2 K ρL P = 0 := by
    refine funext fun e ↦ ?_
    rw [Pi.zero_apply]
    have hj (j : ℤ) : (twistedD2 K ρL P e).coeff j = (0 : LaurentPolynomial ℂ).coeff j := by
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, twistedD2_apply]
      erw [coeff_finset_sum]
      have hterm (f : K.F) :
          (P f * walkFox ρL (K.bdry f) e).coeff j =
            ∑ fk : K₂.F, if fk.1.1 = f then
              y fk * walkFox (fun p : K.E × ℤ ↦ ρ p.1) (liftCoverWalk c (K.bdry f) fk.1.2) (e, j)
            else 0 := by
        dsimp only [P]
        rw [Finset.sum_mul]
        erw [coeff_finset_sum]
        refine Finset.sum_congr rfl fun fk _ ↦ ?_
        split_ifs with h1
        · rw [coeff_C_mul_T_mul, coeff_walkFox_laurent]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hsum2 :
          (∑ fk : K₂.F, ∑ f : K.F, if fk.1.1 = f then
              y fk * walkFox (fun p : K.E × ℤ ↦ ρ p.1) (liftCoverWalk c (K.bdry f) fk.1.2) (e, j)
            else 0) =
            ∑ fk : K₂.F, y fk * walkFox (fun p : K.E × ℤ ↦ ρ p.1)
              (liftCoverWalk c (K.bdry fk.1.1) fk.1.2) (e, j) := by
        refine Finset.sum_congr rfl fun fk _ ↦ ?_
        rw [Finset.sum_eq_single fk.1.1]
        · simp
        · intro f _ hf; simp [Ne.symm hf]
        · intro hf; exact (hf (Finset.mem_univ _)).elim
      rw [hsum2]
      by_cases hej : (e, j) ∈ Set.range liftHom.onE
      · let ej' : K₂.E := ⟨(e, j), hej⟩
        have hrow : twistedD2 K₂ (fun e₁ : K₂.E ↦ ρ e₁.1.1) y ej' = 0 := congrFun hy ej'
        rw [twistedD2_apply] at hrow
        refine (Finset.sum_congr rfl fun fk _ ↦ ?_).trans hrow
        congr 1
        have hb : ((K₂.bdry fk).map fun p ↦ (p.1.1, p.2)) =
            liftCoverWalk c (K.bdry fk.1.1) fk.1.2 := imageComplex_bdry_val liftHom fk
        have hwi := walkFox_map_injective (fun e₁ : K₂.E ↦ e₁.1) Subtype.val_injective
          (fun p : K.E × ℤ ↦ ρ p.1) (K₂.bdry fk) ej'
        have hhb : walkFox (fun p : K.E × ℤ ↦ ρ p.1) (liftCoverWalk c (K.bdry fk.1.1) fk.1.2)
            (e, j) =
            walkFox (fun p : K.E × ℤ ↦ ρ p.1) ((K₂.bdry fk).map fun p ↦ (p.1.1, p.2)) ej'.1 :=
          congrArg (fun W ↦ walkFox (fun p : K.E × ℤ ↦ ρ p.1) W (e, j)) hb.symm
        exact hhb.trans hwi.symm
      · refine Finset.sum_eq_zero fun fk _ ↦ ?_
        have hb : liftCoverWalk c (K.bdry fk.1.1) fk.1.2 =
            (K₂.bdry fk).map fun p ↦ (p.1.1, p.2) := (imageComplex_bdry_val liftHom fk).symm
        have hej_not : (e, j) ∉ Set.range (fun e₁ : K₂.E ↦ e₁.1) := by
          rintro ⟨⟨e', _⟩, rfl⟩; exact hej ‹_›
        have hwm := walkFox_map_notMem (fun e₁ : K₂.E ↦ e₁.1)
          (fun p : K.E × ℤ ↦ ρ p.1) (K₂.bdry fk) hej_not
        rw [hb]
        erw [hwm]
        exact mul_zero _
    exact AddMonoidAlgebra.ext (DFunLike.coe_injective (funext hj))
  let N : ℕ := Finset.univ.sup fun f : K.F ↦ (LaurentPolynomial.exists_T_pow (P f)).choose
  let Qpoly : K.F → Polynomial ℂ := fun f ↦
    (LaurentPolynomial.exists_T_pow (P f)).choose_spec.choose *
      Polynomial.X ^ (N - (LaurentPolynomial.exists_T_pow (P f)).choose)
  have hQpoly (f : K.F) : Polynomial.toLaurent (Qpoly f) = P f * LaurentPolynomial.T N := by
    have hn : (LaurentPolynomial.exists_T_pow (P f)).choose ≤ N :=
      Finset.le_sup (f := fun f : K.F ↦ (LaurentPolynomial.exists_T_pow (P f)).choose)
        (Finset.mem_univ f)
    have hsp := (LaurentPolynomial.exists_T_pow (P f)).choose_spec.choose_spec
    dsimp only [Qpoly]
    rw [map_mul, Polynomial.toLaurent_X_pow, hsp, LaurentPolynomial.mul_T_assoc,
      ← Int.natCast_add, Nat.add_sub_of_le hn]
  have hQ_ne : Qpoly ≠ 0 := by
    intro h0
    apply hP_ne
    refine funext fun f ↦ ?_
    have hq0 := congrFun h0 f
    have ht := hQpoly f
    rw [hq0, Pi.zero_apply, map_zero] at ht
    have hmul := congrArg (· * LaurentPolynomial.T (-N : ℤ)) ht
    rw [zero_mul, LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one] at hmul
    exact hmul.symm
  let Snz : Finset K.F := Finset.univ.filter fun f ↦ Qpoly f ≠ 0
  have hSnz : Snz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hQ_ne (funext fun f ↦ by by_contra h; exact hemp (Finset.mem_univ f) h)
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ :=
    Finset.exists_min_image Snz (fun f ↦ (Qpoly f).rootMultiplicity 1) hSnz
  have hf₀_ne : Qpoly f₀ ≠ 0 := (Finset.mem_filter.mp hf₀_mem).2
  let m : ℕ := (Qpoly f₀).rootMultiplicity 1
  have hm_dvd (f : K.F) : (Polynomial.X - Polynomial.C 1) ^ m ∣ Qpoly f := by
    by_cases hf : Qpoly f = 0
    · rw [hf]; exact dvd_zero _
    · have hf_mem : f ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
      exact dvd_trans (pow_dvd_pow _ (hf₀_min f hf_mem)) (Polynomial.pow_rootMultiplicity_dvd _ _)
  let Rpoly : K.F → Polynomial ℂ := fun f ↦ (hm_dvd f).choose
  have hRpoly (f : K.F) : Qpoly f = (Polynomial.X - Polynomial.C 1) ^ m * Rpoly f :=
    (hm_dvd f).choose_spec
  have hRf₀ : (Rpoly f₀).eval 1 ≠ 0 := by
    intro hev
    have hdvd : Polynomial.X - Polynomial.C 1 ∣ Rpoly f₀ := Polynomial.dvd_iff_isRoot.mpr hev
    have hm1 : (Polynomial.X - Polynomial.C 1) ^ (m + 1) ∣ Qpoly f₀ := by
      rw [hRpoly f₀, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    have hle := (Polynomial.le_rootMultiplicity_iff hf₀_ne).mpr hm1
    dsimp only [m] at hle
    omega
  let QL : K.F → LaurentPolynomial ℂ := fun f ↦
    LaurentPolynomial.T (-N : ℤ) * Polynomial.toLaurent (Rpoly f)
  have hP_fac (f : K.F) : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m * QL f = P f := by
    have hq := hQpoly f
    rw [hRpoly f, map_mul, map_pow, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      map_one] at hq
    calc
      (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m * QL f =
          (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m *
            (Polynomial.toLaurent (Rpoly f) * LaurentPolynomial.T (-N : ℤ)) := by
        dsimp only [QL]; rw [mul_comm (LaurentPolynomial.T (-N : ℤ))]
      _ = ((LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m *
            Polynomial.toLaurent (Rpoly f)) * LaurentPolynomial.T (-N : ℤ) := (mul_assoc _ _ _).symm
      _ = (P f * LaurentPolynomial.T N) * LaurentPolynomial.T (-N : ℤ) := by rw [← hq]
      _ = P f := by
        rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  have hQL_ker : twistedD2 K ρL QL = 0 := by
    have hfac : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m • twistedD2 K ρL QL = 0 := by
      rw [← map_smul]
      have hsmul : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m • QL = P :=
        funext fun f ↦ hP_fac f
      rw [hsmul, hP_ker]
    have hT_ne : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff 1) h0
      rw [← LaurentPolynomial.T_zero] at hc1
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        LaurentPolynomial.T_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc1
      norm_num at hc1
    have hpow_ne : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ^ m ≠ 0 := pow_ne_zero m hT_ne
    refine funext fun e ↦ ?_
    exact (mul_eq_zero.mp (congrFun hfac e)).resolve_left hpow_ne
  let evalOne : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)
  have heval_ρL : Units.map evalOne.toMonoidHom ∘ ρL = ρ := by
    ext e
    dsimp only [Function.comp_apply, ρL, tLaurentUnit, evalOne]
    simp
  have hzero_eval : twistedD2 K ρ (fun f ↦ evalOne (QL f)) = 0 := by
    ext e
    rw [twistedD2_apply, Pi.zero_apply]
    have h0 := congrArg evalOne (congrFun hQL_ker e)
    rw [Pi.zero_apply, map_zero, twistedD2_apply, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    conv_rhs => rw [map_mul, ringHom_map_walkFox evalOne ρL (K.bdry f) e, heval_ρL]
  have hQL_inj : (fun f ↦ evalOne (QL f)) = 0 :=
    hinj (hzero_eval.trans (map_zero (twistedD2 K ρ)).symm)
  have hf0_zero := congrFun hQL_inj f₀
  rw [Pi.zero_apply] at hf0_zero
  have hf0_val : evalOne (QL f₀) = (Rpoly f₀).eval 1 := by
    dsimp only [QL, evalOne]
    simp [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_eq_eval_map]
  rw [hf0_val] at hf0_zero
  exact hRf₀ hf0_zero

private theorem not_injective_twistedD2_of_surj_aux (M : Comb2Complex)
    [Finite M.V] [Finite M.E] [Finite M.F] (hconn : M.IsConnected)
    (hcohom : M.IsCohomologicallyTrivial) :
    ∀ d : ℕ, ∀ (K : Comb2Complex) [Finite K.V] [Finite K.E] [Fintype K.F]
      (φ : Comb2Complex.Hom M K), Function.Surjective φ.onV → Function.Surjective φ.onE →
      Function.Surjective φ.onF → Nat.card M.V - Nat.card K.V ≤ d →
      ∀ (ρ : K.E → ℂˣ), (∀ f : K.F, walkProd ρ (K.bdry f) = 1) →
      {u : M.V} → {W : List (M.E × Bool)} → IsWalkFromTo M.src M.tgt u u W →
      walkProd (ρ ∘ φ.onE) W ≠ 1 → ¬ Function.Injective (twistedD2 K ρ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K _ _ _ φ hsurjV hsurjE _ hdiff ρ hcoc u W hW hWne hinj
    by_cases hcohomK : K.IsCohomologicallyTrivial
    · exact not_injective_twistedD2_of_isCohomologicallyTrivial K
        (isConnected_of_surj φ hsurjV hconn) hcohomK ρ hcoc (isWalkFromTo_map φ hW)
        (by rwa [walkProd_map]) hinj
    · obtain ⟨c, hc, hnotcob⟩ : ∃ c : K.E → ℤ, (∀ f : K.F, walkSum c (K.bdry f) = 0) ∧
          ¬ ∃ s : K.V → ℤ, ∀ e : K.E, c e = s (K.tgt e) - s (K.src e) := by
        simpa [Comb2Complex.IsCohomologicallyTrivial] using hcohomK
      have hpull (f : M.F) : walkSum (c ∘ φ.onE) (M.bdry f) = 0 := by
        have hsum_map : ∀ L : List (M.E × Bool),
            walkSum (c ∘ φ.onE) L = walkSum c (L.map fun p ↦ (φ.onE p.1, p.2)) := by
          intro L; induction L with
          | nil => rfl
          | cons p _ ihL => rcases p with ⟨_, b⟩; cases b <;> simp [ihL]
        rw [hsum_map, ← φ.map_bdry f]
        exact hc (φ.onF f)
      obtain ⟨ψ, hψ⟩ := hcohom (c ∘ φ.onE) hpull
      let liftHom := liftCoverHom φ c hc ψ hψ
      let K₂ := imageComplex liftHom
      let φ₂ := imageFactor liftHom
      let _ : Fintype K₂.F := @Fintype.ofFinite _ (Set.finite_range liftHom.onF).to_subtype
      have _ : Finite K₂.V := (Set.finite_range liftHom.onV).to_subtype
      have _ : Finite K₂.E := (Set.finite_range liftHom.onE).to_subtype
      have hcard_le1 : Nat.card K.V ≤ Nat.card K₂.V := by
        refine Nat.card_le_card_of_surjective (fun v ↦ v.1.1) fun v₁ ↦ ?_
        obtain ⟨v₀, rfl⟩ := hsurjV v₁
        exact ⟨⟨liftHom.onV v₀, v₀, rfl⟩, rfl⟩
      have hcard_le2 : Nat.card K₂.V ≤ Nat.card M.V :=
        Nat.card_le_card_of_surjective φ₂.onV (imageFactor_surj liftHom).1
      have hcard_lt : Nat.card K.V < Nat.card K₂.V := by
        refine lt_of_le_of_ne hcard_le1 fun heq ↦ hnotcob ?_
        have hfst_surj : Function.Surjective (fun v : K₂.V ↦ v.1.1) := fun v₁ ↦ by
          obtain ⟨v₀, rfl⟩ := hsurjV v₁
          exact ⟨⟨liftHom.onV v₀, v₀, rfl⟩, rfl⟩
        let _ : Fintype K.V := Fintype.ofFinite K.V
        let _ : Fintype K₂.V := Fintype.ofFinite K₂.V
        have heq_ft : Fintype.card K₂.V = Fintype.card K.V := by
          simpa [Nat.card_eq_fintype_card] using heq.symm
        have hfst_bij : Function.Bijective (fun v : K₂.V ↦ v.1.1) :=
          (Fintype.bijective_iff_surjective_and_card (fun v : K₂.V ↦ v.1.1)).mpr
            ⟨hfst_surj, heq_ft⟩
        have hsec : ∃ g : K.V → K₂.V, ∀ v, (g v).1.1 = v :=
          ⟨Function.surjInv hfst_surj, fun v ↦ Function.surjInv_eq hfst_surj v⟩
        obtain ⟨g, hg⟩ := hsec
        refine ⟨fun v ↦ (g v).1.2, fun e₁ ↦ ?_⟩
        obtain ⟨e, rfl⟩ := hsurjE e₁
        have hfg (v : M.V) : (g (φ.onV v)).1.2 = ψ v := by
          have hinj_fst : g (φ.onV v) = ⟨liftHom.onV v, v, rfl⟩ :=
            hfst_bij.1 (hg (φ.onV v))
          exact congrArg (fun z : K₂.V ↦ z.1.2) hinj_fst
        have hψe : c (φ.onE e) = ψ (M.tgt e) - ψ (M.src e) := hψ e
        rw [hψe, ← hfg (M.tgt e), ← hfg (M.src e), ← φ.map_tgt, ← φ.map_src]
      have hd_lt : Nat.card M.V - Nat.card K₂.V < d := by omega
      have hcoc₂ : ∀ f : K₂.F, walkProd (fun e : K₂.E ↦ ρ e.1.1) (K₂.bdry f) = 1 := by
        intro f
        have hmap_eq : walkProd (fun e : K₂.E ↦ ρ e.1.1) (K₂.bdry f) =
            walkProd (fun p : K.E × ℤ ↦ ρ p.1) ((K₂.bdry f).map fun p ↦ (p.1.1, p.2)) :=
          (walkProd_map (fun e : K₂.E ↦ e.1) (fun p : K.E × ℤ ↦ ρ p.1) (K₂.bdry f)).symm
        have hbd := imageComplex_bdry_val liftHom f
        rw [hmap_eq]
        erw [hbd]
        change walkProd (fun p : K.E × ℤ ↦ ρ p.1) (liftCoverWalk c (K.bdry f.1.1) f.1.2) = 1
        rw [walkProd_liftCoverWalk]
        exact hcoc f.1.1
      have hinj₂ : Function.Injective (twistedD2 K₂ (fun e : K₂.E ↦ ρ e.1.1)) :=
        injective_twistedD2_cover_image φ c hc ψ hψ ρ hinj
      exact ih (Nat.card M.V - Nat.card K₂.V) hd_lt K₂ φ₂
        (imageFactor_surj liftHom).1 (imageFactor_surj liftHom).2.1
        (imageFactor_surj liftHom).2.2 le_rfl (fun e ↦ ρ e.1.1) hcoc₂ hW hWne hinj₂

/-- **Combinatorial Tower Theorem**:
Let `M` be a finite connected combinatorial $2$-complex that is cohomologically trivial
($H^1(M; \mathbb{Z}) = 0$), let `K` be a combinatorial $2$-complex with finite $2$-cell set, and
let `φ : Comb2Complex.Hom M K` be a morphism. Let `ρ : K.E → ℂˣ` be a multiplicative $1$-cocycle
satisfying `walkProd ρ (K.bdry f) = 1` for all `f : K.F`. If there exists a closed walk `W` in `M`
with `walkProd (ρ ∘ φ.onE) W ≠ 1`, then `twistedD2 K ρ` is not injective. -/
theorem not_injective_twistedD2_of_tower {M K : Comb2Complex}
    [Finite M.V] [Finite M.E] [Finite M.F] [Fintype K.F]
    (φ : Comb2Complex.Hom M K) (hconn : M.IsConnected) (hcohom : M.IsCohomologicallyTrivial)
    (ρ : K.E → ℂˣ) (hcoc : ∀ f : K.F, walkProd ρ (K.bdry f) = 1)
    {u : M.V} {W : List (M.E × Bool)} (hW : IsWalkFromTo M.src M.tgt u u W)
    (hWne : walkProd (ρ ∘ φ.onE) W ≠ 1) :
    ¬ Function.Injective (twistedD2 K ρ) := by
  classical
  let K₁ := imageComplex φ
  let φ₁ := imageFactor φ
  let _ : Fintype K₁.F := @Fintype.ofFinite _ (Set.finite_range φ.onF).to_subtype
  have _ : Finite K₁.V := (Set.finite_range φ.onV).to_subtype
  have _ : Finite K₁.E := (Set.finite_range φ.onE).to_subtype
  intro hinj
  exact not_injective_twistedD2_of_surj_aux M hconn hcohom (Nat.card M.V - Nat.card K₁.V)
    K₁ φ₁ (imageFactor_surj φ).1 (imageFactor_surj φ).2.1 (imageFactor_surj φ).2.2 le_rfl
    (ρ ∘ fun e : K₁.E ↦ e.1) (walkProd_imageComplex_cocycle φ ρ hcoc) hW hWne
    (injective_twistedD2_imageComplex φ ρ hinj)

end TowerInduction

end AlgebraicTopology
