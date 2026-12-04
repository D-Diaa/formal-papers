/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Linear Equations and Resolution Over Linear Equations

Syntactic and semantic `Res(lin_K)` (resolution over affine linear equations over an arbitrary
field `K`), the correspondence with complements of affine subspaces of `V → K`, affine width,
soundness over arbitrary fields, closure under affine substitutions, coordinate restrictions, and
hyperplane restrictions, and completeness over finite fields (including `ZMod p` for prime `p`),
all under standard Lean axioms.

## References

* R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals of
  Pure and Applied Logic **155** (2008), no. 3, 194–224, `doi:10.1016/j.apal.2008.06.004`,
  Zbl 1159.03042.
* D. Itsykson and D. Sokolov, *Resolution over linear equations modulo two*, Annals of Pure and
  Applied Logic **171** (2020), no. 1, 102722, `doi:10.1016/j.apal.2019.102722`,
  Zbl 1467.03039.
* F. Part and I. Tzameret, *Resolution with counting: Dag-like lower bounds and different
  moduli*, ACM Transactions on Computation Theory **13** (2021), no. 3, Art. 14,
  `doi:10.1145/3464422`.
* J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019,
  `doi:10.1017/9781108242066`, ISBN 978-1-108-41684-9, Zbl 1532.03002.

## Tags

resolution over linear equations, proof complexity, affine subspace, affine width, finite field
-/

public section

namespace PaperLib
namespace ProofComplexity

section Equations
variable {K V : Type*}

/-- An affine linear equation `a · x = b` over coefficient type `K` and variable type `V`. -/
@[ext] structure AffineLinearEq (K V : Type*) [Zero K] where
  /-- Linear coefficient vector (finitely supported). -/
  coeffs : V →₀ K
  /-- Constant right-hand side. -/
  rhs : K

/-- Evaluates the linear part `∑ v, e.coeffs v * x v` of an affine linear equation at `x`. -/
@[expose] def AffineLinearEq.evalLinear [Semiring K] (e : AffineLinearEq K V) (x : V → K) : K :=
  e.coeffs.sum fun v c ↦ c * x v

/-- Satisfaction of an affine linear equation `e` by an assignment `x : V → K`. -/
@[expose] def AffineLinearEq.Sat [Semiring K] (e : AffineLinearEq K V) (x : V → K) : Prop :=
  e.evalLinear x = e.rhs

/-- Single-variable equation `x_v = b`. -/
@[expose] noncomputable def AffineLinearEq.ofVar [Semiring K] (v : V) (b : K) :
    AffineLinearEq K V := ⟨Finsupp.single v 1, b⟩

/-- Constant equation `0 = b` with zero coefficient vector. -/
@[expose] def AffineLinearEq.const [Zero K] (b : K) : AffineLinearEq K V := ⟨0, b⟩

/-- Linear combination `α • e₁ + β • e₂` of two affine linear equations. -/
@[expose] noncomputable def AffineLinearEq.linComb [Ring K] (α β : K)
    (e₁ e₂ : AffineLinearEq K V) : AffineLinearEq K V :=
  ⟨α • e₁.coeffs + β • e₂.coeffs, α * e₁.rhs + β * e₂.rhs⟩
@[simp, grind =] theorem AffineLinearEq.ofVar_coeffs [Semiring K] (v : V) (b : K) :
    (AffineLinearEq.ofVar v b : AffineLinearEq K V).coeffs = Finsupp.single v 1 := rfl
@[simp, grind =] theorem AffineLinearEq.ofVar_rhs [Semiring K] (v : V) (b : K) :
    (AffineLinearEq.ofVar v b : AffineLinearEq K V).rhs = b := rfl
@[simp, grind =] theorem AffineLinearEq.const_coeffs [Zero K] (b : K) :
    (AffineLinearEq.const b : AffineLinearEq K V).coeffs = 0 := rfl
@[simp, grind =] theorem AffineLinearEq.const_rhs [Zero K] (b : K) :
    (AffineLinearEq.const b : AffineLinearEq K V).rhs = b := rfl
@[simp, grind =] theorem AffineLinearEq.linComb_coeffs [Ring K] (α β : K)
    (e₁ e₂ : AffineLinearEq K V) :
    (e₁.linComb α β e₂).coeffs = α • e₁.coeffs + β • e₂.coeffs := rfl
@[simp, grind =] theorem AffineLinearEq.linComb_rhs [Ring K] (α β : K)
    (e₁ e₂ : AffineLinearEq K V) : (e₁.linComb α β e₂).rhs = α * e₁.rhs + β * e₂.rhs := rfl
@[simp, grind =] theorem AffineLinearEq.evalLinear_const [Semiring K] (b : K) (x : V → K) :
    (AffineLinearEq.const b : AffineLinearEq K V).evalLinear x = 0 := by
  simp [AffineLinearEq.evalLinear, AffineLinearEq.const]
@[simp, grind =] theorem AffineLinearEq.evalLinear_ofVar [Semiring K] (v : V) (b : K) (x : V → K) :
    (AffineLinearEq.ofVar v b : AffineLinearEq K V).evalLinear x = x v := by
  simp [AffineLinearEq.evalLinear, AffineLinearEq.ofVar, Finsupp.sum_single_index]
@[simp, grind =] theorem AffineLinearEq.evalLinear_linComb [Ring K] (α β : K)
    (e₁ e₂ : AffineLinearEq K V) (x : V → K) :
    (e₁.linComb α β e₂).evalLinear x = α * e₁.evalLinear x + β * e₂.evalLinear x := by
  classical
  simp only [AffineLinearEq.evalLinear, AffineLinearEq.linComb]
  rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_smul_index' (h := fun v c ↦ c * x v) (fun _ ↦ zero_mul _),
    Finsupp.sum_smul_index' (h := fun v c ↦ c * x v) (fun _ ↦ zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
@[simp, grind =] theorem AffineLinearEq.sat_const_iff [Semiring K] (b : K) (x : V → K) :
    (AffineLinearEq.const b : AffineLinearEq K V).Sat x ↔ (0 : K) = b := by
  simp [AffineLinearEq.Sat]
@[simp, grind =] theorem AffineLinearEq.sat_ofVar_iff [Semiring K] (v : V) (b : K) (x : V → K) :
    (AffineLinearEq.ofVar v b : AffineLinearEq K V).Sat x ↔ x v = b := by simp [AffineLinearEq.Sat]
theorem AffineLinearEq.Sat.linComb [Ring K] {e₁ e₂ : AffineLinearEq K V} {x : V → K}
    (h₁ : e₁.Sat x) (h₂ : e₂.Sat x) (α β : K) : (e₁.linComb α β e₂).Sat x := by
  simp only [AffineLinearEq.Sat] at h₁ h₂ ⊢
  rw [AffineLinearEq.evalLinear_linComb, h₁, h₂, AffineLinearEq.linComb_rhs]
end Equations
section Clauses
variable {K V : Type*}

/-- An affine linear clause is a finite list of affine linear equations read disjunctively. -/
abbrev AffineClause (K V : Type*) [Zero K] : Type _ := List (AffineLinearEq K V)

/-- Disjunctive satisfaction of an affine clause `C` at assignment `x : V → K`. -/
@[expose] def AffineClause.Sat [Semiring K] (C : AffineClause K V) (x : V → K) : Prop :=
  ∃ e ∈ C, e.Sat x

/-- An affine clause is a tautology if it is satisfied by every assignment `x : V → K`. -/
@[expose] def AffineClause.IsTautology [Semiring K] (C : AffineClause K V) : Prop :=
  ∀ x : V → K, C.Sat x

/-- Semantic implication: every assignment satisfying `C` also satisfies `D`. -/
@[expose] def AffineClause.SemImplies [Semiring K] (C D : AffineClause K V) : Prop :=
  ∀ x : V → K, C.Sat x → D.Sat x

/-- Satisfiability of a set `Γ` of affine clauses over `K`. -/
@[expose] def AffineClause.SatisfiableSet [Semiring K] (Γ : Set (AffineClause K V)) : Prop :=
  ∃ x : V → K, ∀ C ∈ Γ, C.Sat x

/-- Over a finite ring `K`, the domain axiom clause `⋁_{c ∈ K} (x_v = c)`. -/
@[expose] noncomputable def AffineClause.fieldDomainClause [CommRing K] [Fintype K] (v : V) :
    AffineClause K V := Finset.univ.toList.map (AffineLinearEq.ofVar v)

/-- Boolean axiom clause `x_v = 0 ∨ x_v = 1`. -/
@[expose] noncomputable def AffineClause.booleanAxiomClause [CommRing K] (v : V) :
    AffineClause K V := [AffineLinearEq.ofVar v 0, AffineLinearEq.ofVar v 1]
@[simp] theorem AffineClause.sat_nil [Semiring K] (x : V → K) :
    ¬ AffineClause.Sat ([] : AffineClause K V) x := by simp [AffineClause.Sat]
@[simp] theorem AffineClause.sat_cons [Semiring K] (e : AffineLinearEq K V)
    (C : AffineClause K V) (x : V → K) :
    AffineClause.Sat (e :: C) x ↔ e.Sat x ∨ C.Sat x := by simp [AffineClause.Sat]
@[simp] theorem AffineClause.sat_append [Semiring K] (C₁ C₂ : AffineClause K V) (x : V → K) :
    AffineClause.Sat (C₁ ++ C₂) x ↔ C₁.Sat x ∨ C₂.Sat x := by
  simp [AffineClause.Sat, or_and_right, exists_or]
theorem AffineClause.Sat.mono [Semiring K] {C D : AffineClause K V} {x : V → K}
    (hsub : ∀ e ∈ C, e ∈ D) (hC : C.Sat x) : D.Sat x :=
  let ⟨e, heC, he⟩ := hC; ⟨e, hsub e heC, he⟩
theorem AffineClause.SemImplies.refl [Semiring K] (C : AffineClause K V) : C.SemImplies C :=
  fun _ h ↦ h
theorem AffineClause.SemImplies.trans [Semiring K] {C D E : AffineClause K V}
    (h₁ : C.SemImplies D) (h₂ : D.SemImplies E) : C.SemImplies E := fun x h ↦ h₂ x (h₁ x h)
theorem AffineClause.IsTautology.semImplies [Semiring K] (C : AffineClause K V)
    {D : AffineClause K V} (hD : D.IsTautology) : C.SemImplies D := fun x _ ↦ hD x
theorem AffineClause.SatisfiableSet.mono [Semiring K] {Γ Δ : Set (AffineClause K V)}
    (hsub : Γ ⊆ Δ) (hΔ : AffineClause.SatisfiableSet Δ) : AffineClause.SatisfiableSet Γ :=
  let ⟨x, hx⟩ := hΔ; ⟨x, fun C hC ↦ hx C (hsub hC)⟩
theorem AffineClause.not_satisfiableSet_of_empty_mem [Semiring K] {Γ : Set (AffineClause K V)}
    (h : [] ∈ Γ) : ¬ AffineClause.SatisfiableSet Γ :=
  fun ⟨x, hx⟩ ↦ AffineClause.sat_nil x (hx [] h)
theorem AffineClause.isTautology_fieldDomainClause [CommRing K] [Fintype K] (v : V) :
    (AffineClause.fieldDomainClause (K := K) v).IsTautology := fun x ↦
  ⟨AffineLinearEq.ofVar v (x v), by simp [AffineClause.fieldDomainClause], by simp⟩
theorem AffineClause.sat_booleanAxiomClause_iff [CommRing K] (v : V) (x : V → K) :
    (AffineClause.booleanAxiomClause (K := K) v).Sat x ↔ x v = 0 ∨ x v = 1 := by
  simp [AffineClause.booleanAxiomClause, AffineClause.Sat]

end Clauses

section AffineSubspaces
variable {K V : Type*}
private def evalLinearMap [Field K] (e : AffineLinearEq K V) : (V → K) →ₗ[K] K where
  toFun x := e.evalLinear x
  map_add' x y := by
    change e.coeffs.sum (fun v c ↦ c * (x v + y v)) =
      e.coeffs.sum (fun v c ↦ c * x v) + e.coeffs.sum (fun v c ↦ c * y v)
    simp only [mul_add]; exact Finsupp.sum_add
  map_smul' a x := by
    change e.coeffs.sum (fun v c ↦ c * (a * x v)) = a * e.coeffs.sum (fun v c ↦ c * x v)
    rw [show (fun v c ↦ c * (a * x v)) = (fun v c ↦ a * (c * x v)) by ext v c; ring,
      ← Finsupp.mul_sum]

/-- Affine subspace `{x : V → K | e.Sat x}` attached to an affine linear equation `e`. -/
noncomputable def affineSubspaceOfEq [Field K] (e : AffineLinearEq K V) :
    AffineSubspace K (V → K) := by
  classical exact if h : ∃ x₀ : V → K, e.Sat x₀ then
    AffineSubspace.mk' h.choose (LinearMap.ker (evalLinearMap e)) else ⊥
theorem mem_affineSubspaceOfEq_iff [Field K] (e : AffineLinearEq K V) (x : V → K) :
    x ∈ affineSubspaceOfEq e ↔ e.Sat x := by
  classical
  simp only [affineSubspaceOfEq]; split_ifs with h
  · have hx₀ : e.evalLinear h.choose = e.rhs := h.choose_spec
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
    change evalLinearMap e x - evalLinearMap e h.choose = 0 ↔ e.evalLinear x = e.rhs
    simp only [evalLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hx₀, sub_eq_zero]
  · exact ⟨False.elim, fun hx ↦ h ⟨x, hx⟩⟩

/-- Affine subspace `{x : V → K | ∀ e ∈ S, e.Sat x}` attached to a list of equations `S`. -/
noncomputable def affineSubspaceOfEqs [Field K] (S : List (AffineLinearEq K V)) :
    AffineSubspace K (V → K) := ⨅ e ∈ S, affineSubspaceOfEq e
theorem mem_affineSubspaceOfEqs_iff [Field K] (S : List (AffineLinearEq K V)) (x : V → K) :
    x ∈ affineSubspaceOfEqs S ↔ ∀ e ∈ S, e.Sat x := by
  rw [affineSubspaceOfEqs, ← SetLike.mem_coe, AffineSubspace.coe_iInf]
  simp only [Set.mem_iInter, AffineSubspace.coe_iInf, SetLike.mem_coe, mem_affineSubspaceOfEq_iff]

/-- Over a finite field `K`, the affine clause representing `(affineSubspaceOfEqs S)ᶜ`. -/
@[expose] noncomputable def AffineClause.negOfEqs [Field K] [Fintype K] [DecidableEq K]
    (S : List (AffineLinearEq K V)) : AffineClause K V :=
  S.flatMap fun e ↦ (Finset.univ.erase e.rhs).toList.map fun c ↦ ⟨e.coeffs, c⟩
theorem sat_negOfEqs_iff [Field K] [Fintype K] [DecidableEq K]
    (S : List (AffineLinearEq K V)) (x : V → K) :
    (AffineClause.negOfEqs S).Sat x ↔ x ∉ (affineSubspaceOfEqs S : Set (V → K)) := by
  simp only [AffineClause.Sat, AffineClause.negOfEqs, List.mem_flatMap, List.mem_map,
    Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true, SetLike.mem_coe,
    mem_affineSubspaceOfEqs_iff, not_forall]
  exact ⟨fun ⟨_, ⟨e, heS, ⟨c, hne, hc_eq⟩⟩, hsat⟩ ↦
      ⟨e, heS, fun hesat ↦ hne ((hc_eq ▸ hsat).symm.trans hesat)⟩,
    fun ⟨e, heS, hnsat⟩ ↦
      ⟨⟨e.coeffs, e.evalLinear x⟩, ⟨e, heS, ⟨e.evalLinear x, hnsat, rfl⟩⟩, rfl⟩⟩

/-- **Representation of affine subspace complements**: over a finite field `K` and finite `V`,
every affine subspace `A : AffineSubspace K (V → K)` has complement represented by a clause `C`. -/
theorem exists_affineClause_sat_iff_notMem_affineSubspace [Field K] [Finite K] [Finite V]
    (A : AffineSubspace K (V → K)) :
    ∃ C : AffineClause K V, ∀ x : V → K, C.Sat x ↔ x ∉ (A : Set (V → K)) := by
  classical
  have : Fintype K := Fintype.ofFinite K; have : Fintype V := Fintype.ofFinite V
  by_cases hA : (A : Set (V → K)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hA
    let D := A.direction; let Ann := D.dualAnnihilator; let b := Module.finBasis K Ann
    let eqOfDual : Module.Dual K (V → K) → AffineLinearEq K V := fun f ↦
      ⟨Finsupp.equivFunOnFinite.symm (fun v ↦ f (Pi.single v 1)), f x₀⟩
    have heq_eval : ∀ (f : Module.Dual K (V → K)) (x : V → K),
        (eqOfDual f).evalLinear x = f x := fun f x ↦ by
      have hx_sum : x = ∑ v : V, x v • Pi.single v (1 : K) := by
        ext w; simp [Finset.sum_apply, Pi.single_apply]
      calc (eqOfDual f).evalLinear x
          = ∑ v : V, x v * f (Pi.single v 1) := by
            simp only [AffineLinearEq.evalLinear, eqOfDual]
            rw [Finsupp.sum_fintype _ _ (by simp)]
            exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
        _ = f (∑ v : V, x v • Pi.single v (1 : K)) := by simp [map_sum, map_smul, smul_eq_mul]
        _ = f x := by rw [← hx_sum]
    refine ⟨AffineClause.negOfEqs ((Finset.univ : Finset (Fin (Module.finrank K Ann))).toList.map
      fun i ↦ eqOfDual (b i : Module.Dual K (V → K))), fun x ↦ ?_⟩
    rw [sat_negOfEqs_iff, SetLike.mem_coe, mem_affineSubspaceOfEqs_iff]; refine not_congr ?_
    rw [show x ∈ (A : Set (V → K)) ↔ x - x₀ ∈ D from by
        rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub],
      ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := D)]
    simp only [Submodule.mem_dualCoannihilator]; constructor
    · intro h f hf
      have hf_mem : (⟨f, hf⟩ : Ann) ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun K] at hf_mem; rcases hf_mem with ⟨c, hc⟩
      have hf_eq : f = ∑ i, c i • (b i : Module.Dual K (V → K)) := by
        simpa [Finset.sum_apply] using (congrArg Subtype.val hc).symm
      rw [hf_eq, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (eqOfDual (b i : Module.Dual K (V → K))).Sat x :=
        h _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
      simp only [AffineLinearEq.Sat, heq_eval, eqOfDual] at hi
      simp [LinearMap.smul_apply, smul_eq_mul, map_sub, hi]
    · intro h e he; rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      simp only [AffineLinearEq.Sat, heq_eval, eqOfDual]
      have hbi : (b i : Module.Dual K (V → K)) (x - x₀) = 0 := h (b i) (b i).property
      rwa [map_sub, sub_eq_zero] at hbi
  · refine ⟨[AffineLinearEq.const 0], fun x ↦ ?_⟩
    have hxnot : x ∉ (A : Set (V → K)) := fun hx ↦ hA ⟨x, hx⟩
    simp [AffineClause.Sat, hxnot]
private theorem zmod2_ne_add_one_iff (a b : ZMod 2) : a ≠ b + 1 ↔ a = b := by revert a b; decide

/-- **Exact correspondence over `𝔽₂`**: over `ZMod 2`, every affine clause defines the
complement of an affine subspace of `V → ZMod 2`. -/
theorem exists_affineSubspace_zmod2_falsifyingSet (C : AffineClause (ZMod 2) V) :
    ∃ A : AffineSubspace (ZMod 2) (V → ZMod 2),
      ∀ x : V → ZMod 2, C.Sat x ↔ x ∉ (A : Set (V → ZMod 2)) := by
  refine ⟨affineSubspaceOfEqs (C.map fun e ↦ ⟨e.coeffs, e.rhs + 1⟩), fun x ↦ ?_⟩
  simp only [SetLike.mem_coe, mem_affineSubspaceOfEqs_iff, List.mem_map, not_forall,
    AffineClause.Sat]
  exact ⟨fun ⟨e, heC, hesat⟩ ↦ ⟨⟨e.coeffs, e.rhs + 1⟩, ⟨e, heC, rfl⟩,
      by simp only [AffineLinearEq.Sat, AffineLinearEq.evalLinear] at hesat ⊢
         exact (zmod2_ne_add_one_iff _ _).mpr hesat⟩,
    fun ⟨_, ⟨e, heC, rfl⟩, hnsat⟩ ↦ ⟨e, heC,
      by simp only [AffineLinearEq.Sat, AffineLinearEq.evalLinear] at hnsat ⊢
         exact (zmod2_ne_add_one_iff _ _).mp hnsat⟩⟩

end AffineSubspaces

section AffineWidth
variable {K V : Type*} [Field K]

/-- Linear span of all equation coefficient vectors occurring in an affine clause `C`. -/
@[expose] noncomputable def AffineClause.affineSpan (C : AffineClause K V) : Submodule K (V →₀ K) :=
  Submodule.span K { a | ∃ e ∈ C, e.coeffs = a }
theorem AffineClause.affineSpan_def (C : AffineClause K V) :
    C.affineSpan = Submodule.span K { a | ∃ e ∈ C, e.coeffs = a } := rfl

/-- Affine width of `C`: the `K`-dimension (`Module.finrank`) of its coefficient span. -/
@[expose] noncomputable def AffineClause.affineWidth (C : AffineClause K V) : ℕ :=
  Module.finrank K C.affineSpan
theorem AffineClause.affineWidth_def (C : AffineClause K V) :
    C.affineWidth = Module.finrank K C.affineSpan := rfl
theorem AffineClause.affineSpan_finiteDimensional (C : AffineClause K V) :
    FiniteDimensional K C.affineSpan := by
  classical
  have heq : { a : V →₀ K | ∃ e ∈ C, e.coeffs = a } =
      ((C.map AffineLinearEq.coeffs).toFinset : Set (V →₀ K)) := by ext a; simp
  rw [AffineClause.affineSpan, heq]
  exact FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
@[simp] theorem AffineClause.affineWidth_nil :
    AffineClause.affineWidth ([] : AffineClause K V) = 0 := by
  have h : AffineClause.affineSpan ([] : AffineClause K V) = ⊥ := by
    simp [AffineClause.affineSpan]
  rw [AffineClause.affineWidth, h, finrank_bot]
theorem AffineClause.affineWidth_le_length (C : AffineClause K V) : C.affineWidth ≤ C.length := by
  classical
  let s : Finset (V →₀ K) := (C.map AffineLinearEq.coeffs).toFinset
  have hspan : C.affineSpan = Submodule.span K (s : Set (V →₀ K)) := by
    simp only [AffineClause.affineSpan, s]; congr 1; ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  rw [AffineClause.affineWidth, hspan]
  exact (finrank_span_finset_le_card (R := K) s).trans
    ((List.toFinset_card_le _).trans (List.length_map _).le)
private theorem finrank_span_singleton_le_one {M : Type*} [AddCommGroup M] [Module K M]
    (v : M) : Module.finrank K (K ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le _
  · exact (finrank_span_singleton hv).le
theorem AffineClause.affineWidth_cons_le (e : AffineLinearEq K V) (C : AffineClause K V) :
    AffineClause.affineWidth (e :: C) ≤ C.affineWidth + 1 := by
  have hspan : AffineClause.affineSpan (e :: C) = (K ∙ e.coeffs) ⊔ C.affineSpan := by
    have hset : { a : V →₀ K | ∃ e' ∈ e :: C, e'.coeffs = a } =
        insert e.coeffs { a | ∃ e' ∈ C, e'.coeffs = a } := by ext a; simp [eq_comm]
    rw [AffineClause.affineSpan, hset, Submodule.span_insert]; rfl
  have : FiniteDimensional K (K ∙ e.coeffs) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton _)
  have := C.affineSpan_finiteDimensional
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ e.coeffs) C.affineSpan
  have h1 := finrank_span_singleton_le_one (K := K) e.coeffs
  change Module.finrank K (AffineClause.affineSpan (e :: C)) ≤ Module.finrank K C.affineSpan + 1
  rw [hspan]; omega
theorem AffineClause.affineWidth_append_le (C₁ C₂ : AffineClause K V) :
    AffineClause.affineWidth (C₁ ++ C₂) ≤ C₁.affineWidth + C₂.affineWidth := by
  have hspan : AffineClause.affineSpan (C₁ ++ C₂) = C₁.affineSpan ⊔ C₂.affineSpan := by
    have hset : { a : V →₀ K | ∃ e ∈ C₁ ++ C₂, e.coeffs = a } =
        { a | ∃ e ∈ C₁, e.coeffs = a } ∪ { a | ∃ e ∈ C₂, e.coeffs = a } := by
      ext a; simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
      exact ⟨fun ⟨e, h, he⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨e, h1, he⟩)
          (fun h2 ↦ Or.inr ⟨e, h2, he⟩),
        fun h ↦ h.elim (fun ⟨e, h1, he⟩ ↦ ⟨e, Or.inl h1, he⟩)
          (fun ⟨e, h2, he⟩ ↦ ⟨e, Or.inr h2, he⟩)⟩
    rw [AffineClause.affineSpan, hset, Submodule.span_union]; rfl
  have := C₁.affineSpan_finiteDimensional; have := C₂.affineSpan_finiteDimensional
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq C₁.affineSpan C₂.affineSpan
  change Module.finrank K (AffineClause.affineSpan (C₁ ++ C₂)) ≤
    Module.finrank K C₁.affineSpan + Module.finrank K C₂.affineSpan
  rw [hspan]; omega
theorem AffineClause.affineWidth_mono_subset {C D : AffineClause K V}
    (hsub : ∀ e ∈ C, e ∈ D) : C.affineWidth ≤ D.affineWidth := by
  have := D.affineSpan_finiteDimensional
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro a ⟨e, he, rfl⟩; exact ⟨e, hsub e he, rfl⟩
theorem AffineClause.affineWidth_same_coeffs_le_one (C : AffineClause K V) (L : V →₀ K)
    (hsame : ∀ e ∈ C, e.coeffs = L) : C.affineWidth ≤ 1 := by
  have : FiniteDimensional K (K ∙ L) := FiniteDimensional.span_of_finite K (Set.finite_singleton _)
  have hle : C.affineSpan ≤ K ∙ L := Submodule.span_le.mpr fun a ⟨e, he, h⟩ ↦
    h ▸ (hsame e he).symm ▸ Submodule.mem_span_singleton_self L
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one (K := K) L)
theorem AffineClause.affineWidth_append_same_coeffs_le (C D : AffineClause K V) (L : V →₀ K)
    (hsame : ∀ e ∈ D, e.coeffs = L) : AffineClause.affineWidth (C ++ D) ≤ C.affineWidth + 1 :=
  (C.affineWidth_append_le D).trans
    (Nat.add_le_add_left (D.affineWidth_same_coeffs_le_one L hsame) C.affineWidth)

end AffineWidth

section ResLinSystems
variable {K V : Type*} [Field K]

/-- Single inference step of syntactic `Res(lin_K)` from available clause pool `avail`. -/
inductive SyntacticResLinStep (avail : Set (AffineClause K V)) : AffineClause K V → Prop
  | domain (S : Finset K) (hS : ∀ c : K, c ∈ S) (v : V) :
      SyntacticResLinStep avail (S.toList.map (AffineLinearEq.ofVar v))
  | resolve {C₁ C₂ D₁ D₂ : AffineClause K V} (e₁ e₂ : AffineLinearEq K V) (α β : K) :
      C₁ ∈ avail → C₂ ∈ avail →
      (∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) → (∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) →
      SyntacticResLinStep avail (e₁.linComb α β e₂ :: (D₁ ++ D₂))
  | simplify {C D : AffineClause K V} (c : K) (hc : c ≠ 0) :
      C ∈ avail → (∀ e ∈ C, e = AffineLinearEq.const c ∨ e ∈ D) → SyntacticResLinStep avail D
  | weaken {C D : AffineClause K V} : C ∈ avail → (∀ e ∈ C, e ∈ D) → SyntacticResLinStep avail D

/-- A syntactic `Res(lin_K)` derivation from hypothesis set `Γ` (newest-first). -/
inductive SyntacticResLinDeriv (Γ : Set (AffineClause K V)) : List (AffineClause K V) → Prop
  | nil : SyntacticResLinDeriv Γ []
  | step {steps : List (AffineClause K V)} {D : AffineClause K V} :
      SyntacticResLinDeriv Γ steps →
      SyntacticResLinStep (Γ ∪ {C | C ∈ steps}) D → SyntacticResLinDeriv Γ (D :: steps)

/-- `Γ` is syntactically `Res(lin_K)`-refutable if `[] ∈ Γ` or `[]` is syntactically derived. -/
@[expose] def SyntacticResLinRefutable (Γ : Set (AffineClause K V)) : Prop :=
  ∃ steps : List (AffineClause K V), SyntacticResLinDeriv Γ steps ∧ ([] ∈ Γ ∨ [] ∈ steps)

/-- Single inference step of semantic `Res(lin_K)` from available clause pool `avail`. -/
inductive SemanticResLinStep (avail : Set (AffineClause K V)) : AffineClause K V → Prop
  | taut {C : AffineClause K V} : C.IsTautology → SemanticResLinStep avail C
  | semWeaken {C D : AffineClause K V} : C ∈ avail → C.SemImplies D → SemanticResLinStep avail D
  | resolve {C₁ C₂ D₁ D₂ : AffineClause K V} (e₁ e₂ : AffineLinearEq K V) (α β : K) :
      C₁ ∈ avail → C₂ ∈ avail →
      (∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) → (∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) →
      SemanticResLinStep avail (e₁.linComb α β e₂ :: (D₁ ++ D₂))

/-- A semantic `Res(lin_K)` derivation from hypothesis set `Γ` (newest-first). -/
inductive SemanticResLinDeriv (Γ : Set (AffineClause K V)) : List (AffineClause K V) → Prop
  | nil : SemanticResLinDeriv Γ []
  | step {steps : List (AffineClause K V)} {D : AffineClause K V} :
      SemanticResLinDeriv Γ steps →
      SemanticResLinStep (Γ ∪ {C | C ∈ steps}) D → SemanticResLinDeriv Γ (D :: steps)

/-- `Γ` is semantically `Res(lin_K)`-refutable if `[] ∈ Γ` or `[]` is semantically derived. -/
@[expose] def SemanticResLinRefutable (Γ : Set (AffineClause K V)) : Prop :=
  ∃ steps : List (AffineClause K V), SemanticResLinDeriv Γ steps ∧ ([] ∈ Γ ∨ [] ∈ steps)

/-- `Γ` is semantically `Res(lin_K)`-refutable in affine width `w`. -/
@[expose] def SemanticResLinRefutableInWidth (Γ : Set (AffineClause K V)) (w : ℕ) : Prop :=
  ∃ steps : List (AffineClause K V),
    SemanticResLinDeriv Γ steps ∧ ([] ∈ Γ ∨ [] ∈ steps) ∧ ∀ C ∈ steps, C.affineWidth ≤ w
theorem SyntacticResLinStep.toSemantic {avail : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SyntacticResLinStep avail D) : SemanticResLinStep avail D := by
  cases hst with
  | domain S hS v => exact SemanticResLinStep.taut fun x ↦ ⟨AffineLinearEq.ofVar v (x v),
      List.mem_map.mpr ⟨x v, Finset.mem_toList.mpr (hS (x v)), rfl⟩, by simp⟩
  | resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂ => exact SemanticResLinStep.resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂
  | simplify c hc hC hsub =>
    exact SemanticResLinStep.semWeaken hC fun x ⟨e, heC, hesat⟩ ↦ (hsub e heC).elim
      (fun h ↦ absurd (by simpa [h] using hesat : (0 : K) = c).symm hc) (fun h ↦ ⟨e, h, hesat⟩)
  | weaken hC hsub => exact SemanticResLinStep.semWeaken hC fun _ hx ↦ AffineClause.Sat.mono hsub hx
theorem SyntacticResLinDeriv.toSemantic {Γ : Set (AffineClause K V)}
    {steps : List (AffineClause K V)} (h : SyntacticResLinDeriv Γ steps) :
    SemanticResLinDeriv Γ steps := by
  induction h with
  | nil => exact SemanticResLinDeriv.nil
  | step _ hst ih => exact SemanticResLinDeriv.step ih hst.toSemantic
theorem SyntacticResLinRefutable.toSemantic {Γ : Set (AffineClause K V)}
    (h : SyntacticResLinRefutable Γ) : SemanticResLinRefutable Γ :=
  let ⟨steps, hd, hem⟩ := h; ⟨steps, hd.toSemantic, hem⟩
theorem SyntacticResLinStep.mono {avail₁ avail₂ : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SyntacticResLinStep avail₁ D) (hsub : avail₁ ⊆ avail₂) :
    SyntacticResLinStep avail₂ D := by
  cases hst with
  | domain S hS v => exact SyntacticResLinStep.domain S hS v
  | resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
    exact SyntacticResLinStep.resolve e₁ e₂ α β (hsub h₁) (hsub h₂) hd₁ hd₂
  | simplify c hc hC hsubD => exact SyntacticResLinStep.simplify c hc (hsub hC) hsubD
  | weaken hC hsubD => exact SyntacticResLinStep.weaken (hsub hC) hsubD
theorem SyntacticResLinDeriv.mono {Γ Δ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (h : SyntacticResLinDeriv Γ steps) (hsub : Γ ⊆ Δ) : SyntacticResLinDeriv Δ steps := by
  induction h with
  | nil => exact SyntacticResLinDeriv.nil
  | step _ hst ih =>
    exact SyntacticResLinDeriv.step ih (hst.mono (Set.union_subset_union_left _ hsub))
theorem SyntacticResLinDeriv.trans {Γ : Set (AffineClause K V)}
    {steps₁ steps₂ : List (AffineClause K V)} (h₁ : SyntacticResLinDeriv Γ steps₁)
    (h₂ : SyntacticResLinDeriv (Γ ∪ {C | C ∈ steps₁}) steps₂) :
    SyntacticResLinDeriv Γ (steps₂ ++ steps₁) := by
  induction h₂ with
  | nil => exact h₁
  | @step _ _ _ hst ih => exact SyntacticResLinDeriv.step ih (hst.mono fun C hC ↦ hC.elim
      (fun h ↦ h.elim Or.inl (fun h1 ↦ Or.inr (List.mem_append_right _ h1)))
      (fun h2 ↦ Or.inr (List.mem_append_left _ h2)))
theorem SyntacticResLinRefutable.mono {Γ Δ : Set (AffineClause K V)}
    (h : SyntacticResLinRefutable Γ) (hsub : Γ ⊆ Δ) : SyntacticResLinRefutable Δ :=
  let ⟨st, hd, hem⟩ := h
  ⟨st, hd.mono hsub, hem.elim (fun h1 ↦ Or.inl (hsub h1)) Or.inr⟩
theorem SemanticResLinStep.mono {avail₁ avail₂ : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SemanticResLinStep avail₁ D) (hsub : avail₁ ⊆ avail₂) :
    SemanticResLinStep avail₂ D := by
  cases hst with
  | taut hD => exact SemanticResLinStep.taut hD
  | semWeaken hC himp => exact SemanticResLinStep.semWeaken (hsub hC) himp
  | resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
    exact SemanticResLinStep.resolve e₁ e₂ α β (hsub h₁) (hsub h₂) hd₁ hd₂
theorem SemanticResLinDeriv.mono {Γ Δ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (h : SemanticResLinDeriv Γ steps) (hsub : Γ ⊆ Δ) : SemanticResLinDeriv Δ steps := by
  induction h with
  | nil => exact SemanticResLinDeriv.nil
  | step _ hst ih =>
    exact SemanticResLinDeriv.step ih (hst.mono (Set.union_subset_union_left _ hsub))
theorem SemanticResLinDeriv.trans {Γ : Set (AffineClause K V)}
    {steps₁ steps₂ : List (AffineClause K V)} (h₁ : SemanticResLinDeriv Γ steps₁)
    (h₂ : SemanticResLinDeriv (Γ ∪ {C | C ∈ steps₁}) steps₂) :
    SemanticResLinDeriv Γ (steps₂ ++ steps₁) := by
  induction h₂ with
  | nil => exact h₁
  | @step _ _ _ hst ih => exact SemanticResLinDeriv.step ih (hst.mono fun C hC ↦ hC.elim
      (fun h ↦ h.elim Or.inl (fun h1 ↦ Or.inr (List.mem_append_right _ h1)))
      (fun h2 ↦ Or.inr (List.mem_append_left _ h2)))
theorem SemanticResLinRefutable.mono {Γ Δ : Set (AffineClause K V)}
    (h : SemanticResLinRefutable Γ) (hsub : Γ ⊆ Δ) : SemanticResLinRefutable Δ :=
  let ⟨st, hd, hem⟩ := h
  ⟨st, hd.mono hsub, hem.elim (fun h1 ↦ Or.inl (hsub h1)) Or.inr⟩
theorem SemanticResLinRefutableInWidth.mono {Γ Δ : Set (AffineClause K V)} {w : ℕ}
    (h : SemanticResLinRefutableInWidth Γ w) (hsub : Γ ⊆ Δ) :
    SemanticResLinRefutableInWidth Δ w :=
  let ⟨st, hd, hem, hw⟩ := h
  ⟨st, hd.mono hsub, hem.elim (fun h1 ↦ Or.inl (hsub h1)) Or.inr, hw⟩
theorem SemanticResLinRefutableInWidth.mono_width {Γ : Set (AffineClause K V)} {w₁ w₂ : ℕ}
    (h : SemanticResLinRefutableInWidth Γ w₁) (hle : w₁ ≤ w₂) :
    SemanticResLinRefutableInWidth Γ w₂ :=
  let ⟨st, hd, hem, hw⟩ := h; ⟨st, hd, hem, fun C hC ↦ (hw C hC).trans hle⟩

/-- **Soundness of a semantic `Res(lin_K)` step** over any field `K`. -/
theorem SemanticResLinStep.sound {avail : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SemanticResLinStep avail D) {x : V → K} (havail : ∀ C ∈ avail, C.Sat x) : D.Sat x := by
  cases hst with
  | taut hD => exact hD x
  | semWeaken hC himp => exact himp x (havail _ hC)
  | resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
    rcases havail _ h₁ with ⟨a₁, ha₁C, ha₁⟩; rcases havail _ h₂ with ⟨a₂, ha₂C, ha₂⟩
    rcases hd₁ a₁ ha₁C with rfl | ha₁D
    · rcases hd₂ a₂ ha₂C with rfl | ha₂D
      · exact ⟨a₁.linComb α β a₂, List.mem_cons_self, ha₁.linComb ha₂ α β⟩
      · exact ⟨a₂, List.mem_cons_of_mem _ (List.mem_append_right _ ha₂D), ha₂⟩
    · exact ⟨a₁, List.mem_cons_of_mem _ (List.mem_append_left _ ha₁D), ha₁⟩

/-- **Soundness of semantic `Res(lin_K)` derivations** over any field `K`. -/
theorem SemanticResLinDeriv.sound {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SemanticResLinDeriv Γ steps) {x : V → K} (hΓ : ∀ C ∈ Γ, C.Sat x) :
    ∀ D ∈ steps, D.Sat x := by
  induction hd with
  | nil => intro D hD; simp at hD
  | @step _ _ _ hst ih =>
    intro E hE; rcases List.mem_cons.mp hE with rfl | hmem
    · exact hst.sound fun C hC ↦ hC.elim (hΓ C) (ih C)
    · exact ih E hmem
theorem SyntacticResLinStep.sound {avail : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SyntacticResLinStep avail D) {x : V → K} (havail : ∀ C ∈ avail, C.Sat x) : D.Sat x :=
  hst.toSemantic.sound havail
theorem SyntacticResLinDeriv.sound {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SyntacticResLinDeriv Γ steps) {x : V → K} (hΓ : ∀ C ∈ Γ, C.Sat x) :
    ∀ D ∈ steps, D.Sat x := hd.toSemantic.sound hΓ

/-- **Soundness of semantic `Res(lin_K)` refutations** over any field `K`. -/
theorem not_satisfiableSet_of_semanticResLinRefutable {Γ : Set (AffineClause K V)}
    (href : SemanticResLinRefutable Γ) : ¬ AffineClause.SatisfiableSet Γ := by
  rintro ⟨x, hx⟩; rcases href with ⟨steps, hd, hΓ | hsteps⟩
  · exact AffineClause.sat_nil x (hx [] hΓ)
  · exact AffineClause.sat_nil x (hd.sound hx [] hsteps)

/-- **Soundness of syntactic `Res(lin_K)` refutations** over any field `K`. -/
theorem not_satisfiableSet_of_syntacticResLinRefutable {Γ : Set (AffineClause K V)}
    (href : SyntacticResLinRefutable Γ) : ¬ AffineClause.SatisfiableSet Γ :=
  not_satisfiableSet_of_semanticResLinRefutable href.toSemantic

end ResLinSystems

section AffineSubstitutionsAndRestrictions
variable {K V W : Type*}

/-- An affine substitution `σ` from variables `V` to variables `W`. -/
@[ext] structure AffineSubst (K V W : Type*) [Zero K] where
  /-- Linear coefficient vector for each target variable `w : W`. -/
  lin : W → (V →₀ K)
  /-- Constant shift for each target variable `w : W`. -/
  shift : W → K

/-- Evaluates an affine substitution `σ` at `x : V → K` to produce an assignment `W → K`. -/
@[expose] noncomputable def AffineSubst.eval [Semiring K] (σ : AffineSubst K V W)
    (x : V → K) (w : W) : K := (σ.lin w).sum (fun v c ↦ c * x v) + σ.shift w

/-- Pulls back an affine linear equation over `W` along an affine substitution `σ : V ↦ W`. -/
@[expose] noncomputable def AffineLinearEq.pullback [Ring K] (σ : AffineSubst K V W)
    (e : AffineLinearEq K W) : AffineLinearEq K V :=
  ⟨e.coeffs.sum fun w d ↦ d • σ.lin w, e.rhs - e.coeffs.sum fun w d ↦ d * σ.shift w⟩

/-- Pulls back an affine clause over `W` along an affine substitution `σ`. -/
@[expose] noncomputable def AffineClause.pullback [Ring K] (σ : AffineSubst K V W)
    (C : AffineClause K W) : AffineClause K V := C.map (AffineLinearEq.pullback σ)
@[simp, grind =] theorem AffineLinearEq.pullback_const [Ring K] (σ : AffineSubst K V W) (b : K) :
    (AffineLinearEq.const b : AffineLinearEq K W).pullback σ = AffineLinearEq.const b := by
  simp [AffineLinearEq.pullback, AffineLinearEq.const]
@[simp] private theorem AffineClause.pullback_cons [Ring K] (σ : AffineSubst K V W)
    (e : AffineLinearEq K W) (C : AffineClause K W) :
    AffineClause.pullback σ (e :: C) = e.pullback σ :: C.pullback σ := rfl
@[simp] private theorem AffineClause.pullback_append [Ring K] (σ : AffineSubst K V W)
    (C₁ C₂ : AffineClause K W) :
    AffineClause.pullback σ (C₁ ++ C₂) = C₁.pullback σ ++ C₂.pullback σ := List.map_append
theorem AffineLinearEq.evalLinear_pullback [Ring K] (σ : AffineSubst K V W)
    (e : AffineLinearEq K W) (x : V → K) :
    (e.pullback σ).evalLinear x =
      e.evalLinear (σ.eval x) - e.coeffs.sum fun w d ↦ d * σ.shift w := by
  classical
  have hlin : (e.coeffs.sum fun w d ↦ d • σ.lin w).sum (fun v c ↦ c * x v) =
      e.coeffs.sum fun w d ↦ d * (σ.lin w).sum (fun v c ↦ c * x v) := by
    induction e.coeffs using Finsupp.induction with
    | zero => simp
    | single_add w d a hw hd ih =>
      rw [Finsupp.sum_add_index' (h := fun w d ↦ d • σ.lin w)
          (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_single_index (h := fun w d ↦ d • σ.lin w) (zero_smul K _),
        Finsupp.sum_add_index' (h := fun v c ↦ c * x v)
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_add_index' (h := fun w d ↦ d * (σ.lin w).sum (fun v c ↦ c * x v))
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), ih,
        Finsupp.sum_smul_index' (h := fun v c ↦ c * x v) (fun _ ↦ zero_mul _)]
      simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
  simp only [AffineLinearEq.evalLinear, AffineLinearEq.pullback, AffineSubst.eval]; rw [hlin]
  rw [show (e.coeffs.sum fun w d ↦ d * ((σ.lin w).sum (fun v c ↦ c * x v) + σ.shift w)) =
      (e.coeffs.sum fun w d ↦ d * (σ.lin w).sum (fun v c ↦ c * x v)) +
        (e.coeffs.sum fun w d ↦ d * σ.shift w) by simp only [mul_add]; exact Finsupp.sum_add,
    add_sub_cancel_right]
@[simp, grind =] theorem AffineLinearEq.sat_pullback_iff [Ring K] (σ : AffineSubst K V W)
    (e : AffineLinearEq K W) (x : V → K) : (e.pullback σ).Sat x ↔ e.Sat (σ.eval x) := by
  rw [AffineLinearEq.Sat, AffineLinearEq.evalLinear_pullback, AffineLinearEq.Sat]
  simp [AffineLinearEq.pullback, sub_left_inj]
@[simp] theorem AffineClause.sat_pullback_iff [Ring K] (σ : AffineSubst K V W)
    (C : AffineClause K W) (x : V → K) : (C.pullback σ).Sat x ↔ C.Sat (σ.eval x) := by
  simp [AffineClause.Sat, AffineClause.pullback]
theorem AffineLinearEq.pullback_linComb [CommRing K] (σ : AffineSubst K V W)
    (α β : K) (e₁ e₂ : AffineLinearEq K W) :
    (e₁.linComb α β e₂).pullback σ = (e₁.pullback σ).linComb α β (e₂.pullback σ) := by
  classical ext v <;> simp only [AffineLinearEq.pullback, AffineLinearEq.linComb]
  · rw [Finsupp.sum_add_index' (h := fun w d ↦ d • σ.lin w)
        (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_smul_index' (h := fun w d ↦ d • σ.lin w) (fun _ ↦ zero_smul K _),
      Finsupp.sum_smul_index' (h := fun w d ↦ d • σ.lin w) (fun _ ↦ zero_smul K _)]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.sum_apply, Finsupp.smul_apply, ← smul_eq_mul,
      Finsupp.smul_sum, smul_smul]
  · rw [Finsupp.sum_add_index' (h := fun w d ↦ d * σ.shift w)
        (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_smul_index' (h := fun w d ↦ d * σ.shift w) (fun _ ↦ zero_mul _),
      Finsupp.sum_smul_index' (h := fun w d ↦ d * σ.shift w) (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]; ring
private noncomputable def pullbackLinearMap [Field K] (σ : AffineSubst K V W) :
    (W →₀ K) →ₗ[K] (V →₀ K) :=
  Finsupp.lsum K fun w ↦ LinearMap.smulRight (LinearMap.id : K →ₗ[K] K) (σ.lin w)
theorem AffineClause.affineWidth_pullback_le [Field K] (σ : AffineSubst K V W)
    (C : AffineClause K W) : (C.pullback σ).affineWidth ≤ C.affineWidth := by
  let f := pullbackLinearMap σ
  have happly : ∀ a : W →₀ K, f a = a.sum fun w d ↦ d • σ.lin w := fun a ↦ by
    simp [f, pullbackLinearMap, Finsupp.lsum_apply]
  have hspan : (C.pullback σ).affineSpan = C.affineSpan.map f := by
    rw [AffineClause.affineSpan, AffineClause.affineSpan, Submodule.map_span]; congr 1; ext b
    simp only [Set.mem_ofPred_eq, AffineClause.pullback, List.mem_map, Set.mem_image]
    exact ⟨fun ⟨_, ⟨e, heC, rfl⟩, h⟩ ↦ ⟨e.coeffs, ⟨e, heC, rfl⟩, by rw [happly, ← h]; rfl⟩,
      fun ⟨_, ⟨e, heC, rfl⟩, h⟩ ↦ ⟨e.pullback σ, ⟨e, heC, rfl⟩, by rw [← h, happly]; rfl⟩⟩
  have := C.affineSpan_finiteDimensional
  change Module.finrank K (C.pullback σ).affineSpan ≤ Module.finrank K C.affineSpan
  rw [hspan]; exact Submodule.finrank_map_le f C.affineSpan
theorem AffineClause.SemImplies.pullback [Ring K] (σ : AffineSubst K V W)
    {C D : AffineClause K W} (himp : C.SemImplies D) :
    (C.pullback σ).SemImplies (D.pullback σ) := fun x hx ↦
  (AffineClause.sat_pullback_iff σ D x).mpr (himp _ ((AffineClause.sat_pullback_iff σ C x).mp hx))
theorem AffineClause.IsTautology.pullback [Ring K] (σ : AffineSubst K V W)
    {C : AffineClause K W} (hC : C.IsTautology) : (C.pullback σ).IsTautology :=
  fun x ↦ (AffineClause.sat_pullback_iff σ C x).mpr (hC _)
theorem SemanticResLinStep.pullback [Field K] (σ : AffineSubst K V W)
    {avail : Set (AffineClause K W)} {D : AffineClause K W} (hst : SemanticResLinStep avail D) :
    SemanticResLinStep (AffineClause.pullback σ '' avail) (D.pullback σ) := by
  cases hst with
  | taut hD =>
    exact SemanticResLinStep.taut fun x ↦ (AffineClause.sat_pullback_iff σ _ x).mpr (hD _)
  | semWeaken hC himp =>
    exact SemanticResLinStep.semWeaken ⟨_, hC, rfl⟩ fun x hx ↦
      (AffineClause.sat_pullback_iff σ _ x).mpr
        (himp _ ((AffineClause.sat_pullback_iff _ _ _).mp hx))
  | resolve e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
    simp only [AffineClause.pullback_cons, AffineClause.pullback_append,
      AffineLinearEq.pullback_linComb]
    refine SemanticResLinStep.resolve (e₁.pullback σ) (e₂.pullback σ) α β
      ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ ?_ ?_ <;>
    · intro e he; rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      exact (by assumption : ∀ a ∈ _, a = _ ∨ a ∈ _) e' he' |>.elim
        (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (List.mem_map_of_mem h))
theorem SemanticResLinDeriv.pullback [Field K] (σ : AffineSubst K V W)
    {Γ : Set (AffineClause K W)} {steps : List (AffineClause K W)}
    (hd : SemanticResLinDeriv Γ steps) :
    SemanticResLinDeriv (AffineClause.pullback σ '' Γ) (steps.map (AffineClause.pullback σ)) := by
  induction hd with
  | nil => exact SemanticResLinDeriv.nil
  | step _ hst ih =>
    refine SemanticResLinDeriv.step ih ((hst.pullback σ).mono ?_)
    rintro _ ⟨C', h | h, rfl⟩
    · exact Or.inl ⟨C', h, rfl⟩
    · exact Or.inr (List.mem_map_of_mem h)
theorem SemanticResLinRefutable.pullback [Field K] (σ : AffineSubst K V W)
    {Γ : Set (AffineClause K W)} (href : SemanticResLinRefutable Γ) :
    SemanticResLinRefutable (AffineClause.pullback σ '' Γ) :=
  let ⟨st, hd, hem⟩ := href
  ⟨st.map (AffineClause.pullback σ), hd.pullback σ,
    hem.elim (fun h ↦ Or.inl ⟨[], h, rfl⟩) (fun h ↦ Or.inr (List.mem_map.mpr ⟨[], h, rfl⟩))⟩
theorem SemanticResLinRefutableInWidth.pullback [Field K] (σ : AffineSubst K V W)
    {Γ : Set (AffineClause K W)} {w : ℕ} (href : SemanticResLinRefutableInWidth Γ w) :
    SemanticResLinRefutableInWidth (AffineClause.pullback σ '' Γ) w :=
  let ⟨st, hd, hem, hw⟩ := href
  ⟨st.map (AffineClause.pullback σ), hd.pullback σ,
    hem.elim (fun h ↦ Or.inl ⟨[], h, rfl⟩) (fun h ↦ Or.inr (List.mem_map.mpr ⟨[], h, rfl⟩)),
    fun _ hC ↦ let ⟨C', hC', heq⟩ := List.mem_map.mp hC
      heq ▸ (C'.affineWidth_pullback_le σ).trans (hw C' hC')⟩

section CoordinateRestriction

/-- Coordinate restriction of an affine linear equation `e` by setting `x_{v₀} = r`. -/
@[expose] noncomputable def AffineLinearEq.restrictCoord [Ring K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) : AffineLinearEq K V :=
  ⟨e.coeffs.erase v₀, e.rhs - e.coeffs v₀ * r⟩

/-- Coordinate restriction of an affine clause `C` by setting `x_{v₀} = r`. -/
@[expose] noncomputable def AffineClause.restrictCoord [Ring K]
    (C : AffineClause K V) (v₀ : V) (r : K) : AffineClause K V := C.map (·.restrictCoord v₀ r)
private noncomputable def coordSubst [DecidableEq V] [CommRing K] (v₀ : V) (r : K) :
    AffineSubst K V V where
  lin v := if v = v₀ then 0 else Finsupp.single v 1
  shift v := if v = v₀ then r else 0
private theorem restrictCoord_eq_pullback [DecidableEq V] [CommRing K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) :
    e.restrictCoord v₀ r = e.pullback (coordSubst v₀ r) := by
  ext v
  · simp only [AffineLinearEq.restrictCoord, AffineLinearEq.pullback, Finsupp.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_apply]
    split_ifs with hvv₀
    · subst hvv₀; symm; rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun w _ ↦ by
        by_cases hw : w = v <;> simp [coordSubst, hw, Finsupp.single_eq_of_ne, Ne.symm]
    · rw [show (e.coeffs.sum fun w d ↦ d * (coordSubst v₀ r).lin w v) =
          e.coeffs.sum fun w d ↦ if w = v then d else 0 from Finsupp.sum_congr fun w _ ↦ by
        simp only [coordSubst]
        by_cases hwv₀ : w = v₀ <;> by_cases hwv : w = v <;>
          simp [hwv₀, hwv, hvv₀, Finsupp.single_eq_of_ne, Ne.symm], Finsupp.sum_ite_eq']
      split_ifs with hv <;> simp_all
  · simp only [AffineLinearEq.restrictCoord, AffineLinearEq.pullback, coordSubst]
    rw [show (e.coeffs.sum fun w d ↦ d * if w = v₀ then r else 0) =
        e.coeffs.sum fun w d ↦ if w = v₀ then d * r else 0 from
      Finsupp.sum_congr fun w _ ↦ by split_ifs <;> simp, Finsupp.sum_ite_eq']
    split_ifs with hv₀
    · rfl
    · simp [Finsupp.notMem_support_iff.mp hv₀]
private theorem coordSubst_eval_eq_update [DecidableEq V] [CommRing K]
    (v₀ : V) (r : K) (x : V → K) : (coordSubst v₀ r).eval x = Function.update x v₀ r := by
  ext v; by_cases hv : v = v₀
  · subst hv; simp [AffineSubst.eval, coordSubst]
  · simp [AffineSubst.eval, coordSubst, hv, Finsupp.sum_single_index, Function.update_of_ne]
private theorem restrictCoord_clause_eq_pullback [DecidableEq V] [CommRing K]
    (C : AffineClause K V) (v₀ : V) (r : K) :
    C.restrictCoord v₀ r = C.pullback (coordSubst v₀ r) :=
  List.map_congr_left fun e _ ↦ restrictCoord_eq_pullback e v₀ r
private theorem restrictCoord_image_eq [DecidableEq V] [CommRing K]
    (Γ : Set (AffineClause K V)) (v₀ : V) (r : K) :
    (fun C ↦ C.restrictCoord v₀ r) '' Γ = AffineClause.pullback (coordSubst v₀ r) '' Γ := by
  ext C'; simp [restrictCoord_clause_eq_pullback]
@[simp, grind =] theorem AffineLinearEq.restrictCoord_coeffs_self [Ring K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) : (e.restrictCoord v₀ r).coeffs v₀ = 0 := by
  simp [AffineLinearEq.restrictCoord]
theorem AffineLinearEq.restrictCoord_coeffs_support [DecidableEq V] [Ring K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) :
    (e.restrictCoord v₀ r).coeffs.support = e.coeffs.support.erase v₀ := by
  simp [AffineLinearEq.restrictCoord, Finsupp.support_erase]
@[simp, grind =] theorem AffineLinearEq.restrictCoord_coeffs_ne [Ring K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) {v : V} (hv : v ≠ v₀) :
    (e.restrictCoord v₀ r).coeffs v = e.coeffs v := by
  simp [AffineLinearEq.restrictCoord, Finsupp.erase_ne hv]
theorem AffineLinearEq.restrictCoord_linComb [CommRing K]
    (α β : K) (e₁ e₂ : AffineLinearEq K V) (v₀ : V) (r : K) :
    (e₁.linComb α β e₂).restrictCoord v₀ r =
      (e₁.restrictCoord v₀ r).linComb α β (e₂.restrictCoord v₀ r) := by
  classical simp only [restrictCoord_eq_pullback, AffineLinearEq.pullback_linComb]
@[simp] theorem AffineLinearEq.evalLinear_restrictCoord_update [DecidableEq V] [CommRing K]
    (e : AffineLinearEq K V) (v₀ : V) (r s : K) (x : V → K) :
    (e.restrictCoord v₀ r).evalLinear (Function.update x v₀ s) =
      (e.restrictCoord v₀ r).evalLinear x := by
  rw [restrictCoord_eq_pullback, AffineLinearEq.evalLinear_pullback,
    AffineLinearEq.evalLinear_pullback, coordSubst_eval_eq_update, coordSubst_eval_eq_update,
    show Function.update (Function.update x v₀ s) v₀ r = Function.update x v₀ r by
      ext v; by_cases hv : v = v₀ <;> simp [hv]]
theorem AffineLinearEq.sat_restrictCoord_iff [CommRing K]
    (e : AffineLinearEq K V) (v₀ : V) (r : K) {x : V → K} (hx : x v₀ = r) :
    (e.restrictCoord v₀ r).Sat x ↔ e.Sat x := by
  classical
  rw [restrictCoord_eq_pullback, AffineLinearEq.sat_pullback_iff, coordSubst_eval_eq_update,
    show Function.update x v₀ r = x by ext v; by_cases hv : v = v₀ <;> simp [hv, hx]]
theorem AffineClause.sat_restrictCoord_iff [CommRing K]
    (C : AffineClause K V) (v₀ : V) (r : K) {x : V → K} (hx : x v₀ = r) :
    (C.restrictCoord v₀ r).Sat x ↔ C.Sat x := by
  classical
  rw [restrictCoord_clause_eq_pullback, AffineClause.sat_pullback_iff, coordSubst_eval_eq_update,
    show Function.update x v₀ r = x by ext v; by_cases hv : v = v₀ <;> simp [hv, hx]]
theorem AffineClause.affineWidth_restrictCoord_le [Field K]
    (C : AffineClause K V) (v₀ : V) (r : K) :
    (C.restrictCoord v₀ r).affineWidth ≤ C.affineWidth := by
  classical exact restrictCoord_clause_eq_pullback C v₀ r ▸
    C.affineWidth_pullback_le (coordSubst v₀ r)
theorem AffineClause.SemImplies.restrictCoord [CommRing K]
    {C D : AffineClause K V} (himp : C.SemImplies D) (v₀ : V) (r : K) :
    (C.restrictCoord v₀ r).SemImplies (D.restrictCoord v₀ r) := by
  classical
  rw [restrictCoord_clause_eq_pullback, restrictCoord_clause_eq_pullback]
  exact himp.pullback (coordSubst v₀ r)
theorem AffineClause.IsTautology.restrictCoord [CommRing K]
    {C : AffineClause K V} (hC : C.IsTautology) (v₀ : V) (r : K) :
    (C.restrictCoord v₀ r).IsTautology := by
  classical exact restrictCoord_clause_eq_pullback C v₀ r ▸ hC.pullback (coordSubst v₀ r)
theorem SemanticResLinStep.restrictCoord [Field K]
    {avail : Set (AffineClause K V)} {D : AffineClause K V}
    (hst : SemanticResLinStep avail D) (v₀ : V) (r : K) :
    SemanticResLinStep ((fun C ↦ C.restrictCoord v₀ r) '' avail) (D.restrictCoord v₀ r) := by
  classical
  rw [restrictCoord_image_eq, restrictCoord_clause_eq_pullback]
  exact hst.pullback (coordSubst v₀ r)
theorem SemanticResLinDeriv.restrictCoord [Field K]
    {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SemanticResLinDeriv Γ steps) (v₀ : V) (r : K) :
    SemanticResLinDeriv ((fun C ↦ C.restrictCoord v₀ r) '' Γ)
      (steps.map (·.restrictCoord v₀ r)) := by
  classical
  rw [restrictCoord_image_eq]
  simpa only [List.map_congr_left fun C _ ↦ restrictCoord_clause_eq_pullback C v₀ r] using
    hd.pullback (coordSubst v₀ r)
theorem SemanticResLinRefutable.restrictCoord [Field K]
    {Γ : Set (AffineClause K V)} (href : SemanticResLinRefutable Γ) (v₀ : V) (r : K) :
    SemanticResLinRefutable ((fun C ↦ C.restrictCoord v₀ r) '' Γ) := by
  classical exact restrictCoord_image_eq Γ v₀ r ▸ href.pullback (coordSubst v₀ r)
theorem SemanticResLinRefutableInWidth.restrictCoord [Field K]
    {Γ : Set (AffineClause K V)} {w : ℕ} (href : SemanticResLinRefutableInWidth Γ w)
    (v₀ : V) (r : K) : SemanticResLinRefutableInWidth ((fun C ↦ C.restrictCoord v₀ r) '' Γ) w := by
  classical exact restrictCoord_image_eq Γ v₀ r ▸ href.pullback (coordSubst v₀ r)

end CoordinateRestriction

section HyperplaneRestriction

/-- Hyperplane restriction of `e` eliminating variable `v₀` along `L · x = c`. -/
@[expose] noncomputable def AffineLinearEq.restrictByEq [Field K]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) : AffineLinearEq K V :=
  ⟨e.coeffs - (e.coeffs v₀ * (L v₀)⁻¹) • L, e.rhs - (e.coeffs v₀ * (L v₀)⁻¹) * c⟩

/-- Hyperplane restriction of an affine clause `C` eliminating variable `v₀` along `L · x = c`. -/
@[expose] noncomputable def AffineClause.restrictByEq [Field K]
    (C : AffineClause K V) (L : V →₀ K) (c : K) (v₀ : V) : AffineClause K V :=
  C.map (·.restrictByEq L c v₀)
private noncomputable def hyperplaneSubst [Field K] [DecidableEq V]
    (L : V →₀ K) (c : K) (v₀ : V) : AffineSubst K V V where
  lin v := if v = v₀ then -(L v₀)⁻¹ • L.erase v₀ else Finsupp.single v 1
  shift v := if v = v₀ then (L v₀)⁻¹ * c else 0
private theorem restrictByEq_eq_pullback [Field K] [DecidableEq V]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    e.restrictByEq L c v₀ = e.pullback (hyperplaneSubst L c v₀) := by
  ext v
  · simp only [AffineLinearEq.restrictByEq, AffineLinearEq.pullback, Finsupp.coe_sub,
      Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum_apply,
      Finsupp.smul_apply]
    rw [← Finsupp.add_sum_erase' e.coeffs v₀ (fun w d ↦ d * (hyperplaneSubst L c v₀).lin w v)
      (fun _ ↦ zero_mul _)]
    have hrest : (e.coeffs.erase v₀).sum (fun w d ↦ d * (hyperplaneSubst L c v₀).lin w v) =
        if v = v₀ then 0 else e.coeffs v := by
      rw [show (e.coeffs.erase v₀).sum (fun w d ↦ d * (hyperplaneSubst L c v₀).lin w v) =
          (e.coeffs.erase v₀).sum (fun w d ↦ if w = v then d else 0) from
        Finsupp.sum_congr fun w hw ↦ by
          have hwne : w ≠ v₀ :=
            Finset.ne_of_mem_erase (Finsupp.support_erase (a := v₀) (f := e.coeffs) ▸ hw)
          simp only [hyperplaneSubst, hwne, ↓reduceIte]
          by_cases hwv : w = v <;> simp [hwv, Finsupp.single_eq_of_ne, Ne.symm],
        Finsupp.sum_ite_eq']
      by_cases h1 : v ∈ (e.coeffs.erase v₀).support <;> by_cases h2 : v = v₀ <;>
        simp_all [Finsupp.erase_ne]
    rw [hrest]; simp only [hyperplaneSubst, ite_true]
    by_cases hvv₀ : v = v₀
    · subst hvv₀; simp [mul_assoc, inv_mul_cancel₀ hv₀]
    · simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_ne hvv₀, hvv₀, ↓reduceIte]; ring
  · simp only [AffineLinearEq.restrictByEq, AffineLinearEq.pullback, hyperplaneSubst]
    rw [show (e.coeffs.sum fun w d ↦ d * if w = v₀ then (L v₀)⁻¹ * c else 0) =
        e.coeffs.sum fun w d ↦ if w = v₀ then d * ((L v₀)⁻¹ * c) else 0 from
      Finsupp.sum_congr fun w _ ↦ by split_ifs <;> simp, Finsupp.sum_ite_eq']
    split_ifs with hv₀mem
    · ring
    · simp [Finsupp.notMem_support_iff.mp hv₀mem]
private theorem restrictByEq_clause_eq_pullback [Field K] [DecidableEq V]
    (C : AffineClause K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    C.restrictByEq L c v₀ = C.pullback (hyperplaneSubst L c v₀) :=
  List.map_congr_left fun e _ ↦ restrictByEq_eq_pullback e L c v₀ hv₀
private theorem restrictByEq_image_eq [Field K] [DecidableEq V]
    (Γ : Set (AffineClause K V)) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (fun C ↦ C.restrictByEq L c v₀) '' Γ = AffineClause.pullback (hyperplaneSubst L c v₀) '' Γ := by
  ext C'; simp [restrictByEq_clause_eq_pullback _ L c v₀ hv₀]
@[simp, grind =] theorem AffineLinearEq.restrictByEq_coeffs_self [Field K]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (e.restrictByEq L c v₀).coeffs v₀ = 0 := by
  simp [AffineLinearEq.restrictByEq, mul_assoc, inv_mul_cancel₀ hv₀]
@[simp] theorem AffineLinearEq.evalLinear_restrictByEq_update [Field K] [DecidableEq V]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) (s : K) (x : V → K) :
    (e.restrictByEq L c v₀).evalLinear (Function.update x v₀ s) =
      (e.restrictByEq L c v₀).evalLinear x := by
  have hzero : (e.restrictByEq L c v₀).coeffs v₀ = 0 := e.restrictByEq_coeffs_self L c v₀ hv₀
  simp only [AffineLinearEq.evalLinear]; refine Finsupp.sum_congr fun v hv ↦ ?_
  rw [Function.update_of_ne (fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hzero)]
theorem AffineLinearEq.sat_restrictByEq_iff_of_sat [Field K]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) {x : V → K}
    (hsat : (⟨L, c⟩ : AffineLinearEq K V).Sat x) : (e.restrictByEq L c v₀).Sat x ↔ e.Sat x :=
  ⟨fun h ↦ (by ext v <;> simp [AffineLinearEq.restrictByEq] :
      e = (e.restrictByEq L c v₀).linComb 1 (e.coeffs v₀ * (L v₀)⁻¹) ⟨L, c⟩) ▸
      h.linComb hsat 1 (e.coeffs v₀ * (L v₀)⁻¹),
    fun h ↦ (by ext v <;> simp [AffineLinearEq.restrictByEq, sub_eq_add_neg] :
      e.restrictByEq L c v₀ = e.linComb 1 (-(e.coeffs v₀ * (L v₀)⁻¹)) ⟨L, c⟩) ▸
      h.linComb hsat 1 (-(e.coeffs v₀ * (L v₀)⁻¹))⟩
theorem AffineClause.sat_restrictByEq_iff_of_sat [Field K]
    (C : AffineClause K V) (L : V →₀ K) (c : K) (v₀ : V) {x : V → K}
    (hsat : (⟨L, c⟩ : AffineLinearEq K V).Sat x) : (C.restrictByEq L c v₀).Sat x ↔ C.Sat x := by
  simp only [AffineClause.Sat, AffineClause.restrictByEq, List.mem_map]
  exact ⟨fun ⟨_, ⟨e, heC, rfl⟩, he⟩ ↦ ⟨e, heC, (e.sat_restrictByEq_iff_of_sat L c v₀ hsat).mp he⟩,
    fun ⟨e, heC, he⟩ ↦
      ⟨e.restrictByEq L c v₀, ⟨e, heC, rfl⟩, (e.sat_restrictByEq_iff_of_sat L c v₀ hsat).mpr he⟩⟩
private noncomputable def restrictByEqLinearMap [Field K] (L : V →₀ K) (v₀ : V) :
    (V →₀ K) →ₗ[K] (V →₀ K) where
  toFun a := a - (a v₀ * (L v₀)⁻¹) • L
  map_add' a b := by ext v; simp; ring
  map_smul' k a := by ext v; simp; ring
theorem AffineClause.affineWidth_restrictByEq_le [Field K]
    (C : AffineClause K V) (L : V →₀ K) (c : K) (v₀ : V) :
    (C.restrictByEq L c v₀).affineWidth ≤ C.affineWidth := by
  let f := restrictByEqLinearMap L v₀
  have hspan : (C.restrictByEq L c v₀).affineSpan = C.affineSpan.map f := by
    rw [AffineClause.affineSpan, AffineClause.affineSpan, Submodule.map_span]; congr 1; ext b
    simp only [Set.mem_ofPred_eq, AffineClause.restrictByEq, List.mem_map, Set.mem_image]
    exact ⟨fun ⟨_, ⟨e, heC, rfl⟩, h⟩ ↦ ⟨e.coeffs, ⟨e, heC, rfl⟩, by rw [← h]; rfl⟩,
      fun ⟨_, ⟨e, heC, rfl⟩, h⟩ ↦ ⟨e.restrictByEq L c v₀, ⟨e, heC, rfl⟩, by rw [← h]; rfl⟩⟩
  have := C.affineSpan_finiteDimensional
  change Module.finrank K (C.restrictByEq L c v₀).affineSpan ≤ Module.finrank K C.affineSpan
  rw [hspan]; exact Submodule.finrank_map_le f C.affineSpan
theorem AffineLinearEq.restrictByEq_linComb [Field K]
    (α β : K) (e₁ e₂ : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (e₁.linComb α β e₂).restrictByEq L c v₀ =
      (e₁.restrictByEq L c v₀).linComb α β (e₂.restrictByEq L c v₀) := by
  classical simp only [restrictByEq_eq_pullback _ L c v₀ hv₀, AffineLinearEq.pullback_linComb]
theorem AffineClause.SemImplies.restrictByEq [Field K] {C D : AffineClause K V}
    (himp : C.SemImplies D) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (C.restrictByEq L c v₀).SemImplies (D.restrictByEq L c v₀) := by
  classical
  rw [restrictByEq_clause_eq_pullback _ L c v₀ hv₀, restrictByEq_clause_eq_pullback _ L c v₀ hv₀]
  exact himp.pullback (hyperplaneSubst L c v₀)
theorem AffineClause.IsTautology.restrictByEq [Field K] {C : AffineClause K V}
    (hC : C.IsTautology) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (C.restrictByEq L c v₀).IsTautology := by
  classical
  exact restrictByEq_clause_eq_pullback C L c v₀ hv₀ ▸ hC.pullback (hyperplaneSubst L c v₀)
theorem SemanticResLinStep.restrictByEq [Field K]
    {avail : Set (AffineClause K V)} {D : AffineClause K V} (hst : SemanticResLinStep avail D)
    (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    SemanticResLinStep ((fun C ↦ C.restrictByEq L c v₀) '' avail) (D.restrictByEq L c v₀) := by
  classical
  rw [restrictByEq_image_eq avail L c v₀ hv₀, restrictByEq_clause_eq_pullback D L c v₀ hv₀]
  exact hst.pullback (hyperplaneSubst L c v₀)
theorem SemanticResLinDeriv.restrictByEq [Field K]
    {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SemanticResLinDeriv Γ steps) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    SemanticResLinDeriv ((fun C ↦ C.restrictByEq L c v₀) '' Γ)
      (steps.map (·.restrictByEq L c v₀)) := by
  classical
  rw [restrictByEq_image_eq Γ L c v₀ hv₀]
  simpa only [List.map_congr_left fun C _ ↦ restrictByEq_clause_eq_pullback C L c v₀ hv₀] using
    hd.pullback (hyperplaneSubst L c v₀)
theorem SemanticResLinRefutable.restrictByEq [Field K]
    {Γ : Set (AffineClause K V)} (href : SemanticResLinRefutable Γ)
    (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    SemanticResLinRefutable ((fun C ↦ C.restrictByEq L c v₀) '' Γ) := by
  classical exact restrictByEq_image_eq Γ L c v₀ hv₀ ▸ href.pullback (hyperplaneSubst L c v₀)
theorem SemanticResLinRefutableInWidth.restrictByEq [Field K]
    {Γ : Set (AffineClause K V)} {w : ℕ} (href : SemanticResLinRefutableInWidth Γ w)
    (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    SemanticResLinRefutableInWidth ((fun C ↦ C.restrictByEq L c v₀) '' Γ) w := by
  classical exact restrictByEq_image_eq Γ L c v₀ hv₀ ▸ href.pullback (hyperplaneSubst L c v₀)

end HyperplaneRestriction

section SyntacticPullbackAndRestrictions

private theorem syntacticResLinDeriv_elim_finset [Field K] [DecidableEq K]
    (Γ : Set (AffineClause K V)) (Goal : AffineClause K V) (L : V →₀ K)
    (S : Finset K) (hS : ∀ c : K, c ∈ S)
    (hsingle : ∀ r : K, ∃ steps, SyntacticResLinDeriv Γ steps ∧
      (Goal ++ (S.erase r).toList.map (fun c ↦ (⟨L, c⟩ : AffineLinearEq K V))) ∈
        Γ ∪ {C | C ∈ steps}) :
    ∃ steps, SyntacticResLinDeriv Γ steps ∧ Goal ∈ Γ ∪ {C | C ∈ steps} := by
  have hsub : ∀ (m : ℕ), 1 ≤ m → ∀ R : Finset K, R.card = m →
      ∃ steps, SyntacticResLinDeriv Γ steps ∧
        (Goal ++ (S \ R).toList.map (fun c ↦ (⟨L, c⟩ : AffineLinearEq K V))) ∈
          Γ ∪ {C | C ∈ steps} := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ R hR; by_cases hm0 : m = 0
      · subst hm0; rcases Finset.card_eq_one.mp hR with ⟨r, rfl⟩
        simpa [Finset.sdiff_singleton_eq_erase] using hsingle r
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨s, hsR1⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hrR, hR]; omega : 0 < (R.erase r).card)
        have hsR := Finset.mem_of_mem_erase hsR1; have hsr := Finset.ne_of_mem_erase hsR1
        obtain ⟨st₁, hd₁, hm₁⟩ :=
          ih hm1 (R.erase r) (by rw [Finset.card_erase_of_mem hrR, hR]; simp)
        obtain ⟨st₂, hd₂, hm₂⟩ :=
          ih hm1 (R.erase s) (by rw [Finset.card_erase_of_mem hsR, hR]; simp)
        let D := Goal ++ (S \ R).toList.map (fun c ↦ (⟨L, c⟩ : AffineLinearEq K V))
        let e₁ : AffineLinearEq K V := ⟨L, r⟩; let e₂ : AffineLinearEq K V := ⟨L, s⟩
        let mid := e₁.linComb 1 (-1) e₂ :: (D ++ D)
        have hmem_sdiff : ∀ (t : K) e, e ∈ Goal ++
            (S \ R.erase t).toList.map (fun c ↦ (⟨L, c⟩ : AffineLinearEq K V)) →
            e = ⟨L, t⟩ ∨ e ∈ D := fun t e he ↦ by
          simp only [D, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_sdiff,
            Finset.mem_erase] at he ⊢
          rcases he with hG | ⟨c, ⟨hcS, hnot⟩, rfl⟩
          · exact Or.inr (Or.inl hG)
          · by_cases hct : c = t
            · subst hct; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨c, ⟨hcS, fun hcR ↦ hnot ⟨hct, hcR⟩⟩, rfl⟩)
        exact ⟨D :: mid :: (st₂ ++ st₁), SyntacticResLinDeriv.step (SyntacticResLinDeriv.step
            (hd₁.trans (hd₂.mono Set.subset_union_left)) (SyntacticResLinStep.resolve e₁ e₂ 1 (-1)
              (hm₁.elim Or.inl (fun h ↦ Or.inr (List.mem_append_right _ h)))
              (hm₂.elim Or.inl (fun h ↦ Or.inr (List.mem_append_left _ h)))
              (hmem_sdiff r) (hmem_sdiff s)))
            (SyntacticResLinStep.simplify (r - s) (sub_ne_zero.mpr hsr.symm)
              (Or.inr List.mem_cons_self) fun e he ↦ (List.mem_cons.mp he).elim
                (fun h ↦ Or.inl (by rw [h]; ext v <;> simp [e₁, e₂, sub_eq_add_neg]))
                (fun h ↦ Or.inr ((List.mem_append.mp h).elim id id))),
          Or.inr List.mem_cons_self⟩
  obtain ⟨steps, hd, hmem⟩ := hsub S.card (Finset.card_pos.mpr ⟨0, hS 0⟩) S rfl
  exact ⟨steps, hd, by simpa using hmem⟩
private theorem syntacticResLinDeriv_map_replace [Field K]
    (Γ : Set (AffineClause K V)) {α : Type*} (f g : α → AffineLinearEq K V)
    (e₂ : AffineLinearEq K V) (a : K) (b : α → K) (C₂ D₂ tail : AffineClause K V)
    (hstep_eq : ∀ x, (f x).linComb a (b x) e₂ = g x)
    (hC₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) (hD₂ : ∀ e ∈ D₂, e ∈ tail) :
    ∀ (L₁ L₂ : List α) (steps : List (AffineClause K V)),
      SyntacticResLinDeriv Γ steps → C₂ ∈ Γ ∪ {C | C ∈ steps} →
      (L₁.map g ++ L₂.map f ++ tail) ∈ Γ ∪ {C | C ∈ steps} →
      ∃ steps', SyntacticResLinDeriv Γ steps' ∧
        ((L₁ ++ L₂).map g ++ tail) ∈ Γ ∪ {C | C ∈ steps'} ∧ ∀ C ∈ steps, C ∈ steps' := by
  intro L₁ L₂; induction L₂ generalizing L₁ with
  | nil => intro steps hd _ hmem; exact ⟨steps, hd, by simpa using hmem, fun _ h ↦ h⟩
  | cons x L₂ ih =>
    intro steps hd hC₂mem hmem
    let rest := L₁.map g ++ L₂.map f ++ tail; let tgt := (L₁ ++ [x]).map g ++ L₂.map f ++ tail
    let res := (f x).linComb a (b x) e₂ :: (rest ++ D₂)
    have hres : SyntacticResLinStep (Γ ∪ {C | C ∈ steps}) res :=
      SyntacticResLinStep.resolve (f x) e₂ a (b x) hmem hC₂mem (fun e he ↦ by
        simp only [rest, List.mem_append, List.map_cons, List.mem_cons] at he ⊢; tauto) hC₂
    have hweak : SyntacticResLinStep (Γ ∪ {C | C ∈ res :: steps}) tgt :=
      SyntacticResLinStep.weaken (Or.inr List.mem_cons_self) fun e he ↦ by
        rcases List.mem_cons.mp he with rfl | he'
        · rw [hstep_eq x]; simp [tgt]
        · rcases List.mem_append.mp he' with hr | heD₂
          · simp only [tgt, List.map_append, List.map_cons, List.map_nil]
            simp only [rest, List.mem_append] at hr ⊢; tauto
          · exact List.mem_append_right _ (hD₂ e heD₂)
    obtain ⟨steps', hd', hmem', hsub'⟩ := ih (L₁ ++ [x]) (tgt :: res :: steps)
      (SyntacticResLinDeriv.step (SyntacticResLinDeriv.step hd hres) hweak)
      (hC₂mem.elim Or.inl (fun h ↦ Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (Or.inr List.mem_cons_self)
    exact ⟨steps', hd', by simpa [List.append_assoc] using hmem',
      fun C hC ↦ hsub' C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC))⟩

/-- From the empty hypothesis set, `[const 0]` is syntactically derivable over any nonempty `V`. -/
theorem syntacticResLinDeriv_const_zero [Field K] [Nonempty V] (S : Finset K)
    (hS : ∀ c : K, c ∈ S) :
    ∃ steps : List (AffineClause K V), SyntacticResLinDeriv (∅ : Set (AffineClause K V)) steps ∧
      [AffineLinearEq.const (0 : K)] ∈ steps := by
  let v₀ : V := Classical.arbitrary V; let dom := S.toList.map (AffineLinearEq.ofVar v₀)
  have hc0 : ∀ c : K, (AffineLinearEq.ofVar v₀ c).linComb 1 (-1) (AffineLinearEq.ofVar v₀ c) =
      AffineLinearEq.const (0 : K) := fun c ↦ by ext w <;> simp
  have helim : ∀ (L : List K) (steps : List (AffineClause K V)), SyntacticResLinDeriv ∅ steps →
      (AffineLinearEq.const (0 : K) :: L.map (AffineLinearEq.ofVar v₀)) ∈ steps →
      ∃ steps' : List (AffineClause K V),
        SyntacticResLinDeriv ∅ steps' ∧ [AffineLinearEq.const (0 : K)] ∈ steps' := by
    intro L; induction L with
    | nil => intro steps hd hmem; exact ⟨steps, hd, by simpa using hmem⟩
    | cons c L ih =>
      intro steps hd hmem
      let nxt := AffineLinearEq.const (0 : K) :: L.map (AffineLinearEq.ofVar v₀)
      let mid := (AffineLinearEq.ofVar v₀ c).linComb 1 (-1) (AffineLinearEq.ofVar v₀ c) ::
        (nxt ++ nxt)
      exact ih (nxt :: mid :: steps) (SyntacticResLinDeriv.step (SyntacticResLinDeriv.step hd
          (SyntacticResLinStep.resolve _ _ 1 (-1) (Or.inr hmem) (Or.inr hmem)
            (fun e he ↦ by simp only [nxt, List.mem_cons, List.map_cons] at he ⊢; tauto)
            (fun e he ↦ by simp only [nxt, List.mem_cons, List.map_cons] at he ⊢; tauto)))
          (SyntacticResLinStep.weaken (Or.inr List.mem_cons_self) fun e he ↦
            (List.mem_cons.mp he).elim (fun h ↦ by rw [h, hc0 c]; exact List.mem_cons_self)
              (fun h ↦ (List.mem_append.mp h).elim id id))) List.mem_cons_self
  let mid0 := (AffineLinearEq.ofVar v₀ (0 : K)).linComb 1 (-1) (AffineLinearEq.ofVar v₀ 0) ::
    (dom ++ dom)
  exact helim S.toList ((AffineLinearEq.const 0 :: dom) :: mid0 :: [dom])
    (SyntacticResLinDeriv.step (SyntacticResLinDeriv.step
      (SyntacticResLinDeriv.step SyntacticResLinDeriv.nil (SyntacticResLinStep.domain S hS v₀ :
        SyntacticResLinStep (∅ ∪ {C | C ∈ ([] : List (AffineClause K V))}) dom))
      (SyntacticResLinStep.resolve _ _ 1 (-1) (Or.inr List.mem_cons_self)
        (Or.inr List.mem_cons_self) (fun _ h ↦ Or.inr h) (fun _ h ↦ Or.inr h)))
      (SyntacticResLinStep.weaken (Or.inr List.mem_cons_self) fun e he ↦
        (List.mem_cons.mp he).elim (fun h ↦ by rw [h, hc0 0]; exact List.mem_cons_self)
          (fun h ↦ List.mem_cons_of_mem _ ((List.mem_append.mp h).elim id id)))) List.mem_cons_self

/-- From `∅`, the full domain clause `[⟨L, d⟩ | d ∈ S]` is syntactically derivable for any
linear form `L` over nonempty `V`. -/
theorem syntacticResLinDeriv_fullClause [Field K] [Nonempty V] (S : Finset K)
    (hS : ∀ c : K, c ∈ S) (L : V →₀ K) :
    ∃ steps : List (AffineClause K V), SyntacticResLinDeriv (∅ : Set (AffineClause K V)) steps ∧
      (S.toList.map fun d ↦ (⟨L, d⟩ : AffineLinearEq K V)) ∈ steps := by
  classical
  induction L using Finsupp.induction with
  | zero =>
    obtain ⟨st0, hd0, hm0⟩ := syntacticResLinDeriv_const_zero (V := V) S hS
    exact ⟨_ :: st0, SyntacticResLinDeriv.step hd0 (SyntacticResLinStep.weaken (Or.inr hm0)
      fun e he ↦ (List.mem_singleton.mp he) ▸
        List.mem_map.mpr ⟨0, Finset.mem_toList.mpr (hS 0), rfl⟩), List.mem_cons_self⟩
  | @single_add v a L' hv ha ih =>
    obtain ⟨st', hd', hm'⟩ := ih
    obtain ⟨st0, hd0, hm0⟩ := syntacticResLinDeriv_const_zero (V := V) S hS
    let dom := S.toList.map (AffineLinearEq.ofVar v)
    obtain ⟨st_sc, hd_sc, hm_sc, hsub_sc⟩ := syntacticResLinDeriv_map_replace ∅
      (AffineLinearEq.ofVar v) (fun c ↦ ⟨Finsupp.single v a, a * c⟩) (AffineLinearEq.const 0)
      a (fun _ ↦ 0) [AffineLinearEq.const 0] [] [] (fun c ↦ by ext w <;> simp)
      (fun e he ↦ Or.inl (List.mem_singleton.mp he)) (fun _ h ↦ by simp at h)
      [] S.toList (dom :: (st0 ++ st'))
      (SyntacticResLinDeriv.step (hd'.trans (hd0.mono (Set.empty_subset _)))
        (SyntacticResLinStep.domain S hS v))
      (Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hm0))) (Or.inr (by simp [dom]))
    let C_v := S.toList.map fun d ↦ (⟨Finsupp.single v a, d⟩ : AffineLinearEq K V)
    let st_v := C_v :: st_sc
    have hm_sc' : (S.toList.map fun c ↦ (⟨Finsupp.single v a, a * c⟩ : AffineLinearEq K V)) ∈
        ∅ ∪ {C | C ∈ st_sc} := by simpa using hm_sc
    have hd_v : SyntacticResLinDeriv (∅ : Set (AffineClause K V)) st_v :=
      SyntacticResLinDeriv.step hd_sc (SyntacticResLinStep.weaken hm_sc' fun e he ↦ by
        rcases List.mem_map.mp he with ⟨c, _, rfl⟩
        exact List.mem_map.mpr ⟨a * c, Finset.mem_toList.mpr (hS _), rfl⟩)
    have hm'_v : (S.toList.map fun b ↦ (⟨L', b⟩ : AffineLinearEq K V)) ∈ st_v :=
      List.mem_cons_of_mem _ (hsub_sc _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm')))
    let Goal := S.toList.map fun d ↦ (⟨Finsupp.single v a + L', d⟩ : AffineLinearEq K V)
    obtain ⟨st_fin, hd_fin, hm_fin⟩ :=
      syntacticResLinDeriv_elim_finset (∅ ∪ {C | C ∈ st_v}) Goal L' S hS fun r ↦ by
        let disj := (S.erase r).toList.map (fun c ↦ (⟨L', c⟩ : AffineLinearEq K V))
        obtain ⟨st_rep, hd_rep, hm_rep, _⟩ := syntacticResLinDeriv_map_replace (∅ ∪ {C | C ∈ st_v})
          (fun c ↦ (⟨Finsupp.single v a, c⟩ : AffineLinearEq K V))
          (fun c ↦ (⟨Finsupp.single v a + L', c + r⟩ : AffineLinearEq K V))
          (⟨L', r⟩ : AffineLinearEq K V) 1 (fun _ ↦ 1)
          (S.toList.map fun b ↦ (⟨L', b⟩ : AffineLinearEq K V)) disj disj
          (fun c ↦ by ext w <;> simp) (fun e he ↦ by
            rcases List.mem_map.mp he with ⟨b, _, rfl⟩; by_cases hbr : b = r
            · subst hbr; exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨b,
                Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbr, hS _⟩), rfl⟩))
          (fun _ h ↦ h) [] S.toList [C_v ++ disj]
          (SyntacticResLinDeriv.step SyntacticResLinDeriv.nil
            (SyntacticResLinStep.weaken (Or.inl (Or.inr List.mem_cons_self))
              (fun _ h ↦ List.mem_append_left _ h)))
          (Or.inl (Or.inr hm'_v)) (Or.inr (by simp [C_v]))
        refine ⟨(Goal ++ disj) :: st_rep, SyntacticResLinDeriv.step hd_rep
          (SyntacticResLinStep.weaken (by simpa using hm_rep) fun e he ↦
            (List.mem_append.mp he).elim (fun hg ↦ by
              rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
              exact List.mem_append_left _
                (List.mem_map.mpr ⟨c + r, Finset.mem_toList.mpr (hS _), rfl⟩))
              (fun hd2 ↦ List.mem_append_right _ hd2)), Or.inr List.mem_cons_self⟩
    refine ⟨st_fin ++ st_v, hd_v.trans hd_fin, ?_⟩
    rcases hm_fin with (h0 | hv) | hfin
    · simp at h0
    · exact List.mem_append_right _ hv
    · exact List.mem_append_left _ hfin

/-- Pullback preserves syntactic `Res(lin_K)` derivations over any nonempty `V`. -/
theorem SyntacticResLinDeriv.pullback [Field K] [Nonempty V] (σ : AffineSubst K V W)
    {Γ : Set (AffineClause K W)} {steps : List (AffineClause K W)}
    (hd : SyntacticResLinDeriv Γ steps) :
    ∃ steps' : List (AffineClause K V),
      SyntacticResLinDeriv (AffineClause.pullback σ '' Γ) steps' ∧
      ∀ C ∈ steps, C.pullback σ ∈ steps' := by
  induction hd with
  | nil => exact ⟨[], SyntacticResLinDeriv.nil, fun _ h ↦ by simp at h⟩
  | @step steps D _ hst ih =>
    rcases ih with ⟨steps', hd', hmem'⟩
    have hpool : ∀ {C}, C ∈ Γ ∪ {A | A ∈ steps} →
        C.pullback σ ∈ AffineClause.pullback σ '' Γ ∪ {A | A ∈ steps'} := fun hC ↦
      hC.elim (fun h ↦ Or.inl ⟨_, h, rfl⟩) (fun h ↦ Or.inr (hmem' _ h))
    have hret : SyntacticResLinStep (AffineClause.pullback σ '' Γ ∪ {A | A ∈ steps'})
        (D.pullback σ) → ∃ steps'', SyntacticResLinDeriv (AffineClause.pullback σ '' Γ) steps'' ∧
          ∀ C ∈ D :: steps, C.pullback σ ∈ steps'' := fun h ↦
      ⟨D.pullback σ :: steps', SyntacticResLinDeriv.step hd' h, fun C hC ↦
        (List.mem_cons.mp hC).elim (fun h' ↦ h' ▸ List.mem_cons_self)
          (fun h' ↦ List.mem_cons_of_mem _ (hmem' C h'))⟩
    cases hst with
    | domain S hS w =>
      obtain ⟨st_f, hd_f, hm_f⟩ := syntacticResLinDeriv_fullClause (V := V) S hS (σ.lin w)
      let tgt := AffineClause.pullback σ (S.toList.map (AffineLinearEq.ofVar w))
      have hw : SyntacticResLinStep
          ((AffineClause.pullback σ '' Γ ∪ {A | A ∈ steps'}) ∪ {A | A ∈ st_f}) tgt :=
        SyntacticResLinStep.weaken (Or.inr hm_f) fun e he ↦ by
          rcases List.mem_map.mp he with ⟨d, _, rfl⟩
          refine List.mem_map.mpr ⟨AffineLinearEq.ofVar w (d + σ.shift w),
            List.mem_map.mpr ⟨d + σ.shift w, Finset.mem_toList.mpr (hS _), rfl⟩, ?_⟩
          ext u <;> simp [AffineLinearEq.pullback, AffineLinearEq.ofVar, Finsupp.sum_single_index]
      exact ⟨(tgt :: st_f) ++ steps',
        hd'.trans (SyntacticResLinDeriv.step (hd_f.mono (Set.empty_subset _)) hw),
        fun C hC ↦ (List.mem_cons.mp hC).elim
          (fun h ↦ h ▸ List.mem_append_left _ List.mem_cons_self)
          (fun h ↦ List.mem_append_right _ (hmem' C h))⟩
    | @resolve _ _ D₁ D₂ e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
      have hpb : AffineClause.pullback σ (e₁.linComb α β e₂ :: (D₁ ++ D₂)) =
          (e₁.pullback σ).linComb α β (e₂.pullback σ) :: (D₁.pullback σ ++ D₂.pullback σ) := by
        simp only [AffineClause.pullback_cons, AffineClause.pullback_append,
          AffineLinearEq.pullback_linComb]
      exact hret (hpb ▸ SyntacticResLinStep.resolve (e₁.pullback σ) (e₂.pullback σ) α β
        (hpool h₁) (hpool h₂)
        (fun e he ↦ let ⟨e', he', h'⟩ := List.mem_map.mp he
          h' ▸ (hd₁ e' he').elim (fun h ↦ Or.inl (congrArg _ h))
            (fun h ↦ Or.inr (List.mem_map_of_mem h)))
        (fun e he ↦ let ⟨e', he', h'⟩ := List.mem_map.mp he
          h' ▸ (hd₂ e' he').elim (fun h ↦ Or.inl (congrArg _ h))
            (fun h ↦ Or.inr (List.mem_map_of_mem h))))
    | simplify c hc hC hsub =>
      exact hret (SyntacticResLinStep.simplify c hc (hpool hC) fun e he ↦
        let ⟨e', he', h'⟩ := List.mem_map.mp he
        h' ▸ (hsub e' he').elim (fun h ↦ Or.inl (by rw [h, AffineLinearEq.pullback_const]))
          (fun h ↦ Or.inr (List.mem_map_of_mem h)))
    | weaken hC hsub =>
      exact hret (SyntacticResLinStep.weaken (hpool hC) fun e he ↦
        let ⟨e', he', h'⟩ := List.mem_map.mp he; h' ▸ List.mem_map_of_mem (hsub e' he'))
theorem SyntacticResLinRefutable.pullback [Field K] [Nonempty V] (σ : AffineSubst K V W)
    {Γ : Set (AffineClause K W)} (href : SyntacticResLinRefutable Γ) :
    SyntacticResLinRefutable (AffineClause.pullback σ '' Γ) := by
  rcases href with ⟨steps, hd, hΓ | hs⟩
  · obtain ⟨steps', hd', _⟩ := hd.pullback σ; exact ⟨steps', hd', Or.inl ⟨[], hΓ, rfl⟩⟩
  · obtain ⟨steps', hd', hmem'⟩ := hd.pullback σ
    exact ⟨steps', hd', Or.inr (by simpa [AffineClause.pullback] using hmem' [] hs)⟩
theorem SyntacticResLinDeriv.restrictCoord [Field K]
    {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SyntacticResLinDeriv Γ steps) (v₀ : V) (r : K) :
    ∃ steps' : List (AffineClause K V),
      SyntacticResLinDeriv ((fun C ↦ C.restrictCoord v₀ r) '' Γ) steps' ∧
      ∀ C ∈ steps, C.restrictCoord v₀ r ∈ steps' := by
  classical
  have : Nonempty V := ⟨v₀⟩; rw [restrictCoord_image_eq]
  simpa only [restrictCoord_clause_eq_pullback] using hd.pullback (coordSubst v₀ r)
theorem SyntacticResLinRefutable.restrictCoord [Field K]
    {Γ : Set (AffineClause K V)} (href : SyntacticResLinRefutable Γ) (v₀ : V) (r : K) :
    SyntacticResLinRefutable ((fun C ↦ C.restrictCoord v₀ r) '' Γ) := by
  classical
  have : Nonempty V := ⟨v₀⟩
  exact restrictCoord_image_eq Γ v₀ r ▸ SyntacticResLinRefutable.pullback (coordSubst v₀ r) href
theorem SyntacticResLinDeriv.restrictByEq [Field K]
    {Γ : Set (AffineClause K V)} {steps : List (AffineClause K V)}
    (hd : SyntacticResLinDeriv Γ steps) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    ∃ steps' : List (AffineClause K V),
      SyntacticResLinDeriv ((fun C ↦ C.restrictByEq L c v₀) '' Γ) steps' ∧
      ∀ C ∈ steps, C.restrictByEq L c v₀ ∈ steps' := by
  classical
  have : Nonempty V := ⟨v₀⟩; rw [restrictByEq_image_eq Γ L c v₀ hv₀]
  simpa only [restrictByEq_clause_eq_pullback _ L c v₀ hv₀] using
    hd.pullback (hyperplaneSubst L c v₀)
theorem SyntacticResLinRefutable.restrictByEq [Field K]
    {Γ : Set (AffineClause K V)} (href : SyntacticResLinRefutable Γ)
    (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    SyntacticResLinRefutable ((fun C ↦ C.restrictByEq L c v₀) '' Γ) := by
  classical
  have : Nonempty V := ⟨v₀⟩
  exact restrictByEq_image_eq Γ L c v₀ hv₀ ▸
    SyntacticResLinRefutable.pullback (hyperplaneSubst L c v₀) href

end SyntacticPullbackAndRestrictions
end AffineSubstitutionsAndRestrictions

section Completeness
variable {K V : Type*}
private theorem simplify_all_const_clause [Field K]
    (avail : Set (AffineClause K V)) (C₁ C₂ : AffineClause K V) (hmem : C₁ ++ C₂ ∈ avail)
    (hc : ∀ e ∈ C₂, ∃ c : K, c ≠ 0 ∧ e = AffineLinearEq.const c) :
    ∃ steps : List (AffineClause K V),
      SyntacticResLinDeriv avail steps ∧ C₁ ∈ avail ∪ {A | A ∈ steps} := by
  induction C₂ generalizing C₁ avail with
  | nil => exact ⟨[], SyntacticResLinDeriv.nil, Or.inl (by simpa using hmem)⟩
  | cons e C₂ ih =>
    rcases hc e List.mem_cons_self with ⟨c, hne, rfl⟩; let D := C₁ ++ C₂
    have hd1 := SyntacticResLinDeriv.step SyntacticResLinDeriv.nil
      (SyntacticResLinStep.simplify c hne (Or.inl hmem) fun e' he' ↦ by
        simp only [D, List.mem_append, List.mem_cons] at he' ⊢; tauto :
        SyntacticResLinStep (avail ∪ {A | A ∈ ([] : List (AffineClause K V))}) D)
    obtain ⟨steps₂, hd₂, hmem₂⟩ := ih (avail ∪ {A | A ∈ [D]}) C₁
      (Or.inr List.mem_cons_self) (fun e' he' ↦ hc e' (List.mem_cons_of_mem _ he'))
    exact ⟨steps₂ ++ [D], hd1.trans hd₂, hmem₂.elim
      (fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr (List.mem_append_right _ h')))
      (fun h ↦ Or.inr (List.mem_append_left _ h))⟩
private theorem derive_restrictCoord_disj [Field K] [Fintype K] [DecidableEq K]
    (Γ : Set (AffineClause K V)) (v₀ : V) (r : K) (C : AffineClause K V) (hC : C ∈ Γ) :
    let disj := ((Finset.univ : Finset K).erase r).toList.map (AffineLinearEq.ofVar v₀)
    ∃ steps : List (AffineClause K V), SyntacticResLinDeriv Γ steps ∧
      (C.restrictCoord v₀ r ++ disj) ∈ Γ ∪ {A | A ∈ steps} := by
  classical
  intro disj; let dom := (Finset.univ : Finset K).toList.map (AffineLinearEq.ofVar v₀)
  have hd_dom := SyntacticResLinDeriv.step SyntacticResLinDeriv.nil
    (SyntacticResLinStep.domain Finset.univ (fun c ↦ Finset.mem_univ c) v₀ :
      SyntacticResLinStep (Γ ∪ {A | A ∈ ([] : List (AffineClause K V))}) dom)
  obtain ⟨steps', hd', hmem', _⟩ := syntacticResLinDeriv_map_replace Γ id (·.restrictCoord v₀ r)
    (AffineLinearEq.ofVar v₀ r) 1 (fun e ↦ -e.coeffs v₀) dom disj disj
    (fun e ↦ by
      ext v
      · simp only [AffineLinearEq.linComb_coeffs, AffineLinearEq.ofVar_coeffs,
          AffineLinearEq.restrictCoord, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hv : v = v₀ <;> simp [hv, Finsupp.erase_ne]
      · simp [AffineLinearEq.restrictCoord, sub_eq_add_neg])
    (fun e he ↦ by
      rcases List.mem_map.mp he with ⟨c, _, rfl⟩; by_cases hcr : c = r
      · subst hcr; exact Or.inl rfl
      · exact Or.inr (List.mem_map.mpr ⟨c,
          Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hcr, Finset.mem_univ _⟩), rfl⟩))
    (fun _ h ↦ h) [] C ((C ++ disj) :: [dom]) (SyntacticResLinDeriv.step hd_dom
      (SyntacticResLinStep.weaken (Or.inl hC) (fun _ h ↦ List.mem_append_left _ h)))
    (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
  exact ⟨steps', hd', hmem'⟩
private theorem lift_deriv_append_disj [Field K] [Fintype K] [DecidableEq K]
    {Γ : Set (AffineClause K V)} (v₀ : V) (r : K)
    (hΓ : ∀ C ∈ Γ, ∃ steps, SyntacticResLinDeriv Γ steps ∧
      (C.restrictCoord v₀ r ++
        ((Finset.univ : Finset K).erase r).toList.map (AffineLinearEq.ofVar v₀)) ∈
        Γ ∪ {A | A ∈ steps})
    {steps : List (AffineClause K V)}
    (hd : SyntacticResLinDeriv ((fun C ↦ C.restrictCoord v₀ r) '' Γ) steps) :
    let disj := ((Finset.univ : Finset K).erase r).toList.map (AffineLinearEq.ofVar v₀)
    ∃ steps' : List (AffineClause K V),
      SyntacticResLinDeriv Γ steps' ∧ ∀ C ∈ steps, (C ++ disj) ∈ Γ ∪ {A | A ∈ steps'} := by
  classical
  intro disj; induction hd with
  | nil => exact ⟨[], SyntacticResLinDeriv.nil, fun _ h ↦ by simp at h⟩
  | @step steps D _ hst ih =>
    rcases ih with ⟨steps', hd', hmem'⟩
    have hpool : ∀ {C : AffineClause K V},
        C ∈ (fun C ↦ C.restrictCoord v₀ r) '' Γ ∪ {A | A ∈ steps} →
        ∃ st_C, SyntacticResLinDeriv Γ st_C ∧ (C ++ disj) ∈ Γ ∪ {A | A ∈ st_C ++ steps'} := by
      intro C hC; rcases hC with ⟨C₀, hC₀Γ, rfl⟩ | hCs
      · obtain ⟨stC, hdC, hmC⟩ := hΓ C₀ hC₀Γ
        exact ⟨stC, hdC, hmC.elim Or.inl (fun h ↦ Or.inr (List.mem_append_left _ h))⟩
      · exact ⟨[], SyntacticResLinDeriv.nil,
          (hmem' C hCs).elim Or.inl (fun h ↦ Or.inr (List.mem_append_right _ h))⟩
    have hret1 : ∀ {st₁ : List (AffineClause K V)}, SyntacticResLinDeriv Γ st₁ →
        SyntacticResLinStep (Γ ∪ {A | A ∈ st₁ ++ steps'}) (D ++ disj) →
        ∃ steps'', SyntacticResLinDeriv Γ steps'' ∧
          ∀ C ∈ D :: steps, (C ++ disj) ∈ Γ ∪ {A | A ∈ steps''} := fun {st₁} hdst₁ hstep ↦
      ⟨(D ++ disj) :: (st₁ ++ steps'),
        SyntacticResLinDeriv.step (hd'.trans (hdst₁.mono Set.subset_union_left)) hstep,
        fun C' hC' ↦ (List.mem_cons.mp hC').elim (fun h ↦ h ▸ Or.inr List.mem_cons_self)
          (fun h ↦ (hmem' C' h).elim Or.inl
            (fun h' ↦ Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h'))))⟩
    cases hst with
    | domain S hS v =>
      exact hret1 (SyntacticResLinDeriv.step SyntacticResLinDeriv.nil
          (SyntacticResLinStep.domain S hS v))
        (SyntacticResLinStep.weaken (Or.inr List.mem_cons_self)
          (fun _ h ↦ List.mem_append_left _ h))
    | @resolve C₁ C₂ D₁ D₂ e₁ e₂ α β h₁ h₂ hd₁ hd₂ =>
      obtain ⟨st₁, hdst₁, hm₁⟩ := hpool h₁; obtain ⟨st₂, hdst₂, hm₂⟩ := hpool h₂
      have hm₁' : (C₁ ++ disj) ∈ Γ ∪ {A | A ∈ st₂ ++ st₁ ++ steps'} := by
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hm₁ ⊢; tauto
      have hm₂' : (C₂ ++ disj) ∈ Γ ∪ {A | A ∈ st₂ ++ st₁ ++ steps'} := by
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hm₂ ⊢; tauto
      let res := e₁.linComb α β e₂ :: ((D₁ ++ disj) ++ (D₂ ++ disj))
      let hd₁₂ := hd'.trans ((hdst₁.mono Set.subset_union_left).trans
        (hdst₂.mono (Set.subset_union_left.trans Set.subset_union_left)))
      exact ⟨(e₁.linComb α β e₂ :: (D₁ ++ D₂) ++ disj) :: res :: (st₂ ++ st₁ ++ steps'),
        SyntacticResLinDeriv.step (SyntacticResLinDeriv.step hd₁₂
          (SyntacticResLinStep.resolve e₁ e₂ α β hm₁' hm₂'
            (fun e he ↦ (List.mem_append.mp he).elim
              (fun h ↦ (hd₁ e h).elim Or.inl (fun h' ↦ Or.inr (List.mem_append_left _ h')))
              (fun h ↦ Or.inr (List.mem_append_right _ h)))
            (fun e he ↦ (List.mem_append.mp he).elim
              (fun h ↦ (hd₂ e h).elim Or.inl (fun h' ↦ Or.inr (List.mem_append_left _ h')))
              (fun h ↦ Or.inr (List.mem_append_right _ h)))))
          (SyntacticResLinStep.weaken (Or.inr List.mem_cons_self) fun e he ↦ by
            simp only [res, List.mem_cons, List.mem_append] at he ⊢; tauto),
        fun C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ Or.inr List.mem_cons_self)
          (fun h ↦ (hmem' C h).elim Or.inl (fun h' ↦ Or.inr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ h')))))⟩
    | simplify c hc hC hsub =>
      obtain ⟨st₁, hdst₁, hm₁⟩ := hpool hC
      exact hret1 hdst₁ (SyntacticResLinStep.simplify c hc hm₁ fun e he ↦
        (List.mem_append.mp he).elim
          (fun h ↦ (hsub e h).elim Or.inl (fun h' ↦ Or.inr (List.mem_append_left _ h')))
          (fun h ↦ Or.inr (List.mem_append_right _ h)))
    | weaken hC hsub =>
      obtain ⟨st₁, hdst₁, hm₁⟩ := hpool hC
      exact hret1 hdst₁ (SyntacticResLinStep.weaken hm₁ fun e he ↦
        (List.mem_append.mp he).elim (fun h ↦ List.mem_append_left _ (hsub e h))
          (fun h ↦ List.mem_append_right _ h))
private theorem syntacticResLinRefutable_of_activeVars [Field K] [Finite K] [Finite V]
    (U : Finset V) :
    ∀ Γ : Set (AffineClause K V), (∀ C ∈ Γ, ∀ e ∈ C, e.coeffs.support ⊆ U) →
      ¬ AffineClause.SatisfiableSet Γ → SyntacticResLinRefutable Γ := by
  classical
  have : Fintype K := Fintype.ofFinite K; have : Fintype V := Fintype.ofFinite V
  induction U using Finset.induction with
  | empty =>
    intro Γ hsupp hunsat
    have hfail : ∃ C ∈ Γ, ¬ C.Sat (fun _ ↦ (0 : K)) := by
      by_contra hall; push Not at hall; exact hunsat ⟨fun _ ↦ 0, hall⟩
    obtain ⟨C, hCΓ, hCsat⟩ := hfail
    refine simplify_all_const_clause Γ [] C (by simpa using hCΓ) fun e heC ↦ ?_
    have he0 : e.coeffs = 0 :=
      Finsupp.support_eq_empty.mp (Finset.subset_empty.mp (hsupp C hCΓ e heC))
    exact ⟨e.rhs, fun hr0 ↦ hCsat ⟨e, heC, by
      simp [AffineLinearEq.Sat, AffineLinearEq.evalLinear, he0, hr0]⟩, by ext v <;> simp [he0]⟩
  | @insert v₀ U' hv₀ ih =>
    intro Γ hsupp hunsat
    have hdisj : ∀ r : K, ∃ steps, SyntacticResLinDeriv Γ steps ∧
        ((Finset.univ : Finset K).erase r).toList.map (AffineLinearEq.ofVar v₀) ∈
          Γ ∪ {A | A ∈ steps} := fun r ↦ by
      let Γ_r : Set (AffineClause K V) := (fun C ↦ C.restrictCoord v₀ r) '' Γ
      have hsupp_r : ∀ C' ∈ Γ_r, ∀ e' ∈ C', e'.coeffs.support ⊆ U' := by
        rintro _ ⟨C, hCΓ, rfl⟩ e' he'; rcases List.mem_map.mp he' with ⟨e, heC, rfl⟩
        rw [AffineLinearEq.restrictCoord_coeffs_support]; intro v hv
        rcases Finset.mem_insert.mp (hsupp C hCΓ e heC (Finset.mem_of_mem_erase hv)) with rfl | hvU'
        · exact absurd rfl (Finset.ne_of_mem_erase hv)
        · exact hvU'
      have hunsat_r : ¬ AffineClause.SatisfiableSet Γ_r := by
        rintro ⟨x, hx⟩; apply hunsat; refine ⟨Function.update x v₀ r, fun C hCΓ ↦ ?_⟩
        rw [← AffineClause.sat_restrictCoord_iff C v₀ r (Function.update_self v₀ r x)]
        rcases hx (C.restrictCoord v₀ r) ⟨C, hCΓ, rfl⟩ with ⟨e', he', hsat'⟩
        refine ⟨e', he', ?_⟩; rcases List.mem_map.mp he' with ⟨e, _, rfl⟩
        simpa [AffineLinearEq.Sat, AffineLinearEq.evalLinear_restrictCoord_update] using hsat'
      obtain ⟨steps_r, hd_r, hmem_r⟩ := ih Γ_r hsupp_r hunsat_r
      rcases hmem_r with ⟨C₀, hC₀Γ, hC₀eq⟩ | hsteps_r
      · obtain ⟨st, hd_st, hm_st⟩ := derive_restrictCoord_disj Γ v₀ r C₀ hC₀Γ
        change C₀.restrictCoord v₀ r = [] at hC₀eq
        rw [hC₀eq, List.nil_append] at hm_st; exact ⟨st, hd_st, hm_st⟩
      · obtain ⟨steps', hd', hmem'⟩ :=
          lift_deriv_append_disj v₀ r (fun C hCΓ ↦ derive_restrictCoord_disj Γ v₀ r C hCΓ) hd_r
        have hm := hmem' [] hsteps_r; rw [List.nil_append] at hm; exact ⟨steps', hd', hm⟩
    exact syntacticResLinDeriv_elim_finset Γ [] (Finsupp.single v₀ 1) Finset.univ
      (fun c ↦ Finset.mem_univ c) fun r ↦ by
        obtain ⟨st, hd_st, hm_st⟩ := hdisj r
        refine ⟨st, hd_st, ?_⟩; rw [List.nil_append]; convert hm_st using 2; ext c <;> rfl

/-- **Completeness of syntactic `Res(lin_K)` over finite fields**: every unsatisfiable set of
affine clauses over a finite field `K` and finite `V` is syntactically `Res(lin_K)`-refutable. -/
theorem syntacticResLinRefutable_of_not_satisfiableSet [Field K] [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} (hunsat : ¬ AffineClause.SatisfiableSet Γ) :
    SyntacticResLinRefutable Γ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact syntacticResLinRefutable_of_activeVars Finset.univ Γ
    (fun _ _ _ _ _ _ ↦ Finset.mem_univ _) hunsat
theorem syntacticResLinRefutable_iff_not_satisfiableSet [Field K] [Finite K] [Finite V]
    (Γ : Set (AffineClause K V)) : SyntacticResLinRefutable Γ ↔ ¬ AffineClause.SatisfiableSet Γ :=
  ⟨not_satisfiableSet_of_syntacticResLinRefutable, syntacticResLinRefutable_of_not_satisfiableSet⟩
theorem semanticResLinRefutable_iff_not_satisfiableSet [Field K] [Finite K] [Finite V]
    (Γ : Set (AffineClause K V)) : SemanticResLinRefutable Γ ↔ ¬ AffineClause.SatisfiableSet Γ :=
  ⟨not_satisfiableSet_of_semanticResLinRefutable,
    fun h ↦ (syntacticResLinRefutable_of_not_satisfiableSet h).toSemantic⟩
theorem syntacticResLinRefutable_zmod_iff_not_satisfiableSet (p : ℕ) [Fact p.Prime] [Finite V]
    (Γ : Set (AffineClause (ZMod p) V)) :
    SyntacticResLinRefutable Γ ↔ ¬ AffineClause.SatisfiableSet Γ :=
  syntacticResLinRefutable_iff_not_satisfiableSet Γ
theorem semanticResLinRefutable_zmod_iff_not_satisfiableSet (p : ℕ) [Fact p.Prime] [Finite V]
    (Γ : Set (AffineClause (ZMod p) V)) :
    SemanticResLinRefutable Γ ↔ ¬ AffineClause.SatisfiableSet Γ :=
  semanticResLinRefutable_iff_not_satisfiableSet Γ
end Completeness
section Examples
private theorem zmod3ExampleSet_syntacticResLinRefutable :
    let c1 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 0, AffineLinearEq.ofVar 0 1]
    let c2 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 1, AffineLinearEq.ofVar 0 2]
    let c3 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 2, AffineLinearEq.ofVar 0 0]
    SyntacticResLinRefutable ({c1, c2, c3} : Set (AffineClause (ZMod 3) (Fin 1))) := by
  intro c1 c2 c3; refine (syntacticResLinRefutable_zmod_iff_not_satisfiableSet 3 _).mpr ?_
  rintro ⟨x, hx⟩
  have h1 := hx c1 (Or.inl rfl); have h2 := hx c2 (Or.inr (Or.inl rfl))
  have h3 := hx c3 (Or.inr (Or.inr rfl))
  simp only [c1, c2, c3, AffineClause.Sat, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, AffineLinearEq.sat_ofVar_iff] at h1 h2 h3
  have hall : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hall (x 0) with h | h | h <;> rw [h] at h1 h2 h3 <;> revert h1 h2 h3 <;> decide
end Examples
end ProofComplexity
end PaperLib
