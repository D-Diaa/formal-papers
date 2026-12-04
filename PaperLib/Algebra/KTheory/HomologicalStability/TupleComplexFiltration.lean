/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Ordered Tuple Complexes and Bad-Vertex Simplicial Filtration

This module develops the abstract ordered semi-simplicial complex formalism `TupleComplex V` and
the bad-vertex simplicial filtration engine used in homological stability proofs for linear groups
(R. M. Charney, *Invent. Math.* **56** (1980), 1–17; W. van der Kallen, *Invent. Math.* **60**
(1980), 269–295; O. Randal-Williams and N. Wahl, *Invent. Math.* **209** (2017), 501–602) under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

Given an ordered tuple complex `T : TupleComplex V` and a subset `Good : Set V`, every cycle
`z : TSimplex T (p + 1) →₀ ℤ` can be pushed modulo boundaries into the subcomplex `goodSub T Good`
provided that for every `t ≤ p` and every valid `(t + 1)`-tuple `u` whose leading vertex lies
outside `Good`, the left link `leftLink T Good u hu` is exact in degree `p - t`.

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.TupleComplex`:
  ordered semi-simplicial tuple complex with face closure and empty `0`-tuple.
* `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.TSimplex`,
  `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.tFace`,
  `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.tBoundary`,
  `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.TExact`:
  simplices, face deletion, alternating boundary `∂_k`, and augmented exactness.
* `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.goodSub`,
  `PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration.leftLink`:
  subcomplex of good tuples and left-link complex of a tuple `u`.

## Main results

* `tBoundary_comp_tBoundary`: simplicial chain complex identity `∂_k ∘ ∂_{k+1} = 0`.
* `tExact_of_simplexEquiv` and `tExact_of_equiv`: transport of exactness along face-preserving
  simplex equivalences and vertex bijections.
* `tExact_mod_good`: bad-vertex filtration pushing any `(p + 1)`-cycle modulo boundaries into
  `goodSub T Good`.
* `tExact_of_good_cone` and `tExact_of_good_exact`: acyclicity criteria from a cone vertex over
  `Good` or exactness of `goodSub T Good`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* O. Randal-Williams and N. Wahl, *Homological stability for automorphism groups*, Invent. Math.
  **209** (2017), 501–602.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration

universe u v

/-! ### 1. Ordered Tuple Complexes, Faces, and Simplicial Boundary -/

/-- An ordered semi-simplicial complex of `k`-tuples in a vertex type `V`, closed under face
deletion and containing the unique empty `0`-tuple (`\label{def:hs-tcf-tuple-complex}`). -/
structure TupleComplex (V : Type u) where
  /-- Set of valid ordered `k`-tuples (`(k - 1)`-simplices) in `V`. -/
  simplices : ∀ k : ℕ, Set (Fin k → V)
  /-- The unique empty `0`-tuple belongs to the complex. -/
  mem_zero : Fin.elim0 ∈ simplices 0
  /-- Face closure under omitting any coordinate via `i.succAbove`. -/
  mem_face : ∀ {k : ℕ} {σ : Fin (k + 1) → V} (i : Fin (k + 1)),
    σ ∈ simplices (k + 1) → (σ ∘ i.succAbove) ∈ simplices k

/-- Predicate shorthand for membership of an ordered `k`-tuple in a `TupleComplex V`
(`\label{def:hs-tcf-tuple-complex}`). -/
@[expose] def TupleComplex.mem {V : Type u} (T : TupleComplex V) (k : ℕ)
    (σ : Fin k → V) : Prop :=
  σ ∈ T.simplices k

/-- The type of valid `k`-tuples (`(k - 1)`-simplices) of a `TupleComplex V`
(`\label{def:hs-tcf-tuple-complex}`). -/
@[expose] def TSimplex {V : Type u} (T : TupleComplex V) (k : ℕ) : Type u :=
  { σ : Fin k → V // T.mem k σ }

/-- Simplicial face deletion `d_i` on `TSimplex T (k + 1)`
(`\label{def:hs-tcf-tuple-complex}`). -/
@[expose] def tFace {V : Type u} (T : TupleComplex V) {k : ℕ} (i : Fin (k + 1))
    (σ : TSimplex T (k + 1)) : TSimplex T k :=
  ⟨σ.1 ∘ i.succAbove, T.mem_face i σ.2⟩

/-- Underlying tuple of `tFace T i σ` (`\label{def:hs-tcf-tuple-complex}`). -/
@[scoped simp]
theorem tFace_val {V : Type u} (T : TupleComplex V) {k : ℕ} (i : Fin (k + 1))
    (σ : TSimplex T (k + 1)) : (tFace T i σ).1 = σ.1 ∘ i.succAbove :=
  rfl

/-- Alternating boundary map `∂_k : ℤ[TSimplex T (k + 1)] →ₗ[ℤ] ℤ[TSimplex T k]`
(`\label{def:hs-tcf-tuple-complex}`). -/
@[expose] def tBoundary {V : Type u} (T : TupleComplex V) (k : ℕ) :
    (TSimplex T (k + 1) →₀ ℤ) →ₗ[ℤ] (TSimplex T k →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ ↦ ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lsingle (tFace T i σ)

/-- Exactness of the augmented tuple complex `T` at degree `k`: surjectivity of `∂_0` for `k = 0`,
and `ker(∂_p) ≤ range(∂_{p+1})` for `k = p + 1` (`\label{def:hs-tcf-tuple-complex}`). -/
@[expose] def TExact {V : Type u} (T : TupleComplex V) : ℕ → Prop
  | 0 => Function.Surjective (tBoundary T 0)
  | p + 1 => ∀ z : TSimplex T (p + 1) →₀ ℤ, tBoundary T p z = 0 →
      z ∈ LinearMap.range (tBoundary T (p + 1))

/-- Evaluation of `tBoundary T k` on a single simplex (`\label{def:hs-tcf-tuple-complex}`). -/
@[scoped simp]
theorem tBoundary_single {V : Type u} (T : TupleComplex V) (k : ℕ)
    (σ : TSimplex T (k + 1)) (c : ℤ) :
    tBoundary T k (Finsupp.single σ c) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (tFace T i σ) c := by
  simp [tBoundary]

/-- Simplicial face identity `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j`
(`\label{thm:hs-tcf-boundary-sq}`). -/
theorem tFace_comp_succ {V : Type u} (T : TupleComplex V) {k : ℕ} {i j : Fin (k + 1)}
    (hij : i ≤ j) (σ : TSimplex T (k + 2)) :
    tFace T i (tFace T j.succ σ) = tFace T j (tFace T i.castSucc σ) := by
  refine Subtype.ext (funext fun a ↦ congrArg σ.1 (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  by_cases ha1 : (a : ℕ) < (i : ℕ)
  · simp [ha1, Nat.lt_succ_of_lt (lt_of_lt_of_le ha1 hij), lt_of_lt_of_le ha1 hij]
  · by_cases ha3 : (a : ℕ) < (j : ℕ)
    · simp [ha1, ha3, show (a : ℕ) + 1 < (j : ℕ) + 1 by omega]
    · simp [ha1, ha3, show ¬ (a : ℕ) + 1 < (j : ℕ) + 1 by omega,
        show ¬ (a : ℕ) + 1 < (i : ℕ) by omega]

/-- Chain complex identity `∂_k ∘ ∂_{k+1} = 0` for any `TupleComplex V`
(`\label{thm:hs-tcf-boundary-sq}`). -/
theorem tBoundary_comp_tBoundary {V : Type u} (T : TupleComplex V) (k : ℕ) :
    (tBoundary T k).comp (tBoundary T (k + 1)) = 0 := by
  refine Finsupp.lhom_ext fun σ c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, tBoundary_single, map_sum,
    LinearMap.map_smul, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  let term : Fin (k + 2) × Fin (k + 1) → (TSimplex T k →₀ ℤ) := fun p ↦
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single (tFace T p.2 (tFace T p.1 σ)) c
  change ∑ p ∈ (Finset.univ : Finset (Fin (k + 2) × Fin (k + 1))), term p = 0
  let invMap : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun p ↦
    if hp : (p.1 : ℕ) ≤ (p.2 : ℕ) then (p.2.succ, ⟨p.1, by omega⟩)
    else (p.2.castSucc, ⟨p.1 - 1, by omega⟩)
  refine Finset.sum_involution (fun p _ ↦ invMap p) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte]
      let i' : Fin (k + 1) := ⟨p.1, by omega⟩
      change term p + ((-1 : ℤ) ^ ((p.2 : ℕ) + 1) * (-1 : ℤ) ^ (i' : ℕ)) •
        Finsupp.single (tFace T i' (tFace T p.2.succ σ)) c = 0
      rw [tFace_comp_succ T (hp : i' ≤ p.2) σ, show i'.castSucc = p.1 from Fin.ext rfl]
      dsimp only [term]
      rw [← add_smul, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    · simp only [invMap, hp, ↓reduceDIte]
      let j' : Fin (k + 1) := ⟨p.1 - 1, by omega⟩
      have hj' : p.2 ≤ j' := Nat.le_sub_one_of_lt (Nat.lt_of_not_le hp)
      have hsucc : j'.succ = p.1 := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))
      change term p + ((-1 : ℤ) ^ (p.2 : ℕ) * (-1 : ℤ) ^ (j' : ℕ)) •
        Finsupp.single (tFace T j' (tFace T p.2.castSucc σ)) c = 0
      rw [← tFace_comp_succ T hj' σ, hsucc]
      dsimp only [term]
      rw [← add_smul, show (p.1 : ℕ) = (j' : ℕ) + 1 from
        (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ))).symm, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
  · intro p _ _ hfix
    have h1 := congrArg (fun q : Fin (k + 2) × Fin (k + 1) ↦ (q.1 : ℕ)) hfix
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ] at h1
      omega
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc] at h1
      omega
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ,
        show ¬ (p.2 : ℕ) + 1 ≤ (p.1 : ℕ) by omega]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc,
        show (p.2 : ℕ) ≤ (p.1 : ℕ) - 1 by omega]
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))) (Fin.ext rfl)

/-- Every `0`-simplex of `T` equals `⟨Fin.elim0, T.mem_zero⟩`
(`\label{def:hs-tcf-tuple-complex}`). -/
theorem tSimplex_zero_eq {V : Type u} (T : TupleComplex V) (σ : TSimplex T 0) :
    σ = ⟨Fin.elim0, T.mem_zero⟩ :=
  Subtype.ext (funext fun a ↦ Fin.elim0 a)

/-- Nonemptiness of `TSimplex T 1` implies `TExact T 0`
(`\label{thm:hs-tcf-transport}`). -/
theorem tExact_zero_of_nonempty {V : Type u} (T : TupleComplex V)
    (h : Nonempty (TSimplex T 1)) : TExact T 0 := by
  obtain ⟨σ⟩ := h
  intro y
  let e0 : TSimplex T 0 := ⟨Fin.elim0, T.mem_zero⟩
  refine ⟨Finsupp.single σ (y e0), ?_⟩
  rw [tBoundary_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  ext τ
  have h1 : tFace T 0 σ = e0 := tSimplex_zero_eq T (tFace T 0 σ)
  have h2 : τ = e0 := tSimplex_zero_eq T τ
  rw [h1, h2, Finsupp.single_eq_same]

/-- `TExact T 0` implies `Nonempty (TSimplex T 1)` (`\label{thm:hs-tcf-transport}`). -/
theorem tNonempty_of_tExact_zero {V : Type u} (T : TupleComplex V)
    (h : TExact T 0) : Nonempty (TSimplex T 1) := by
  let e0 : TSimplex T 0 := ⟨Fin.elim0, T.mem_zero⟩
  obtain ⟨y, hy⟩ := h (Finsupp.single e0 1)
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hy
    have h10 : (1 : ℤ) = 0 := by
      simpa [Finsupp.single_eq_same] using congrArg (fun f : TSimplex T 0 →₀ ℤ ↦ f e0) hy.symm
    exact one_ne_zero h10
  obtain ⟨σ, _⟩ := Finsupp.support_nonempty_iff.mpr hy_ne
  exact ⟨σ⟩

/-- Transport of `T.mem` along an equality of arities (`\label{thm:hs-tcf-transport}`). -/
theorem tupleComplex_mem_congr {V : Type u} {T : TupleComplex V} {m n : ℕ} (h : m = n)
    {σ : Fin m → V} {τ : Fin n → V} (hστ : ∀ i : Fin m, σ i = τ (Fin.cast h i))
    (hm : T.mem m σ) : T.mem n τ := by
  subst h
  have heq : σ = τ := funext fun i ↦ hστ i
  rwa [← heq]

/-- Transport of `TExact` along any face-compatible retraction pair of simplex maps
(`\label{thm:hs-tcf-transport}`). -/
theorem tExact_of_simplexRetract {V₁ : Type u} {V₂ : Type v} {T₁ : TupleComplex V₁}
    {T₂ : TupleComplex V₂} (fwd : ∀ k, TSimplex T₁ k → TSimplex T₂ k)
    (bwd : ∀ k, TSimplex T₂ k → TSimplex T₁ k)
    (hfb : ∀ k (τ : TSimplex T₂ k), fwd k (bwd k τ) = τ)
    (hface_f : ∀ {k} (i : Fin (k + 1)) (σ : TSimplex T₁ (k + 1)),
      tFace T₂ i (fwd (k + 1) σ) = fwd k (tFace T₁ i σ))
    (hface_b : ∀ {k} (i : Fin (k + 1)) (τ : TSimplex T₂ (k + 1)),
      tFace T₁ i (bwd (k + 1) τ) = bwd k (tFace T₂ i τ))
    {d : ℕ} (h : TExact T₁ d) : TExact T₂ d := by
  let F : ∀ k, (TSimplex T₁ k →₀ ℤ) →ₗ[ℤ] (TSimplex T₂ k →₀ ℤ) := fun k ↦
    Finsupp.lmapDomain ℤ ℤ (fwd k)
  let B : ∀ k, (TSimplex T₂ k →₀ ℤ) →ₗ[ℤ] (TSimplex T₁ k →₀ ℤ) := fun k ↦
    Finsupp.lmapDomain ℤ ℤ (bwd k)
  have hFB : ∀ k z, F k (B k z) = z := fun k z ↦ by
    change (Finsupp.lmapDomain ℤ ℤ (fwd k)).comp (Finsupp.lmapDomain ℤ ℤ (bwd k)) z = z
    rw [← Finsupp.lmapDomain_comp, show fwd k ∘ bwd k = id from funext (hfb k),
      Finsupp.lmapDomain_id, LinearMap.id_apply]
  have hcommF : ∀ k, (tBoundary T₂ k).comp (F (k + 1)) = (F k).comp (tBoundary T₁ k) := fun k ↦ by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, F, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hface_f]
  have hcommB : ∀ k, (tBoundary T₁ k).comp (B (k + 1)) = (B k).comp (tBoundary T₂ k) := fun k ↦ by
    refine Finsupp.lhom_ext fun τ c ↦ ?_
    simp only [LinearMap.comp_apply, B, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hface_b]
  cases d with
  | zero =>
    obtain ⟨σ⟩ := tNonempty_of_tExact_zero T₁ h
    exact tExact_zero_of_nonempty T₂ ⟨fwd 1 σ⟩
  | succ p =>
    intro z hz
    have hBz : tBoundary T₁ p (B (p + 1) z) = 0 := by
      rw [← LinearMap.comp_apply, hcommB, LinearMap.comp_apply, hz, map_zero]
    obtain ⟨y, hy⟩ := h (B (p + 1) z) hBz
    refine ⟨F (p + 2) y, ?_⟩
    rw [← LinearMap.comp_apply, hcommF, LinearMap.comp_apply, hy, hFB]

/-- Transport of `TExact` along a vertex bijection preserving valid tuples
(`\label{thm:hs-tcf-transport}`). -/
theorem tExact_of_equiv {V₁ : Type u} {V₂ : Type v} {T₁ : TupleComplex V₁}
    {T₂ : TupleComplex V₂} (e : V₁ ≃ V₂)
    (hmem : ∀ {k : ℕ} (σ : Fin k → V₁), T₁.mem k σ ↔ T₂.mem k (e ∘ σ)) {d : ℕ}
    (h : TExact T₁ d) : TExact T₂ d :=
  tExact_of_simplexRetract
    (fun _ σ ↦ ⟨e ∘ σ.1, (hmem σ.1).mp σ.2⟩)
    (fun _ τ ↦ ⟨e.symm ∘ τ.1, (hmem (e.symm ∘ τ.1)).mpr (by
      convert τ.2 using 1
      ext a
      exact e.apply_symm_apply (τ.1 a))⟩)
    (fun _ τ ↦ Subtype.ext (funext fun a ↦ e.apply_symm_apply (τ.1 a)))
    (fun _ _ ↦ Subtype.ext rfl)
    (fun _ _ ↦ Subtype.ext rfl)
    h

/-! ### 2. Good Subcomplex, Left Link, and Bad-Vertex Filtration -/

/-- Subcomplex of tuples whose vertices all lie in `Good : Set V`
(`\label{def:hs-tcf-good-link}`). -/
@[expose] def goodSub {V : Type u} (T : TupleComplex V) (Good : Set V) : TupleComplex V where
  simplices k := { σ | (∀ j : Fin k, σ j ∈ Good) ∧ T.mem k σ }
  mem_zero := ⟨fun a ↦ Fin.elim0 a, T.mem_zero⟩
  mem_face i h := ⟨fun j ↦ h.1 (i.succAbove j), T.mem_face i h.2⟩

/-- Left link of a valid `b`-tuple `u` inside `Good`: valid `a`-tuples `g` of vertices in `Good`
such that the concatenation `Fin.addCases g u` lies in `T` (`\label{def:hs-tcf-good-link}`). -/
@[expose] def leftLink {V : Type u} (T : TupleComplex V) (Good : Set V) {b : ℕ}
    (u : Fin b → V) (hu : T.mem b u) : TupleComplex V where
  simplices a := { g | (∀ j : Fin a, g j ∈ Good) ∧ T.mem (a + b) (Fin.addCases g u) }
  mem_zero := ⟨fun a ↦ Fin.elim0 a,
    tupleComplex_mem_congr (Nat.zero_add b).symm (fun i ↦ by
      have h1 : (Fin.cast (Nat.zero_add b).symm i : Fin (0 + b)) = Fin.natAdd 0 i :=
        Fin.ext (by simp)
      rw [h1, Fin.addCases_right]) hu⟩
  mem_face {a} {g} i h := by
    refine ⟨fun j ↦ h.1 (i.succAbove j), ?_⟩
    let i' : Fin ((a + b) + 1) := ⟨i.1, by omega⟩
    have hstep : T.mem ((a + b) + 1)
        ((Fin.addCases g u) ∘ Fin.cast (Nat.succ_add a b).symm) :=
      tupleComplex_mem_congr (Nat.succ_add a b) (fun j ↦ by simp) h.2
    have hface := T.mem_face i' hstep
    refine tupleComplex_mem_congr rfl (fun j ↦ ?_) hface
    simp only [Fin.cast_refl, id_eq, Function.comp_apply]
    by_cases hj : j.1 < a
    · let ja : Fin a := ⟨j.1, hj⟩
      have hja : j = Fin.castAdd b ja := Fin.ext rfl
      have hleft : Fin.cast (Nat.succ_add a b).symm (i'.succAbove j) =
          Fin.castAdd b (i.succAbove ja) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castAdd, i', ja]
        by_cases hji : j.1 < i.1
        · simp [hji]
        · simp [hji]
      rw [hleft, Fin.addCases_left, hja, Fin.addCases_left, Function.comp_apply]
    · let jb : Fin b := ⟨j.1 - a, by omega⟩
      have hjb : j = Fin.natAdd a jb := Fin.ext (by
        dsimp only [Fin.natAdd, jb]
        omega)
      have hright : Fin.cast (Nat.succ_add a b).symm (i'.succAbove j) =
          Fin.natAdd (a + 1) jb := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_natAdd, Fin.val_castSucc,
          i', jb]
        have hnot : ¬ j.1 < i.1 := by omega
        simp only [hnot, ↓reduceIte, Fin.val_succ]
        omega
      rw [hright, Fin.addCases_right, hjb, Fin.addCases_right]

private def badCount {V : Type u} (Good : Set V) {k : ℕ} (σ : Fin k → V) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin k ↦ σ j ∉ Good).card

private def tailLen {V : Type u} (Good : Set V) {k : ℕ} (σ : Fin k → V) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun j : Fin k ↦ σ j ∉ Good).Nonempty then
    k - 1 - ((Finset.univ.filter fun j : Fin k ↦ σ j ∉ Good).min' h : ℕ)
  else 0

private def badRank {V : Type u} (Good : Set V) {p : ℕ} (σ : Fin (p + 1) → V) : ℕ :=
  if badCount Good σ = 0 then 0 else (badCount Good σ - 1) * (p + 1) + tailLen Good σ + 1

private theorem badCount_comp_cast {V : Type u} (Good : Set V) {m n : ℕ} (h : m = n)
    (σ : Fin m → V) : badCount Good (σ ∘ Fin.cast h.symm) = badCount Good σ := by
  subst h
  rfl

private theorem tailLen_comp_cast {V : Type u} (Good : Set V) {m n : ℕ} (h : m = n)
    (σ : Fin m → V) : tailLen Good (σ ∘ Fin.cast h.symm) = tailLen Good σ := by
  subst h
  rfl

private theorem badCount_eq_zero_iff {V : Type u} (Good : Set V) {k : ℕ} (σ : Fin k → V) :
    badCount Good σ = 0 ↔ ∀ j : Fin k, σ j ∈ Good := by
  classical
  simp [badCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private theorem badRank_eq_zero_iff {V : Type u} (Good : Set V) {p : ℕ} (σ : Fin (p + 1) → V) :
    badRank Good σ = 0 ↔ ∀ j : Fin (p + 1), σ j ∈ Good := by
  rw [badRank, ← badCount_eq_zero_iff Good σ]
  by_cases h : badCount Good σ = 0
  · simp [h]
  · simp [h]

private theorem tailLen_le {V : Type u} (Good : Set V) {p : ℕ} (σ : Fin (p + 1) → V) :
    tailLen Good σ ≤ p := by
  classical
  dsimp only [tailLen]
  split_ifs
  · omega
  · exact Nat.zero_le p

private theorem badRank_eq_of_badCount_pos {V : Type u} (Good : Set V) {p : ℕ}
    (σ : Fin (p + 1) → V) (hpos : 0 < badCount Good σ) :
    badRank Good σ = (badCount Good σ - 1) * (p + 1) + tailLen Good σ + 1 := by
  simp only [badRank, Nat.ne_of_gt hpos, ↓reduceIte]

private theorem badRank_lt_of_badCount_lt {V : Type u} (Good : Set V) {p r t : ℕ}
    (σ : Fin (p + 1) → V) (hr : 1 ≤ r) (hbc : badCount Good σ < r) :
    badRank Good σ < (r - 1) * (p + 1) + t + 1 := by
  by_cases h0 : badCount Good σ = 0
  · simp only [badRank, h0, ↓reduceIte]
    omega
  · simp only [badRank, h0, ↓reduceIte]
    have htl := tailLen_le Good σ
    have hmul : (badCount Good σ - 1) * (p + 1) + (p + 1) ≤ (r - 1) * (p + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right (p + 1) (by omega)
    omega

private theorem badCount_face_le {V : Type u} (Good : Set V) {k : ℕ} (i : Fin (k + 1))
    (σ : Fin (k + 1) → V) : badCount Good (σ ∘ i.succAbove) ≤ badCount Good σ := by
  classical
  dsimp only [badCount]
  refine Finset.card_le_card_of_injOn i.succAbove (fun j hj ↦ ?_) (fun a _ b _ hab ↦
    (Fin.strictMono_succAbove i).injective hab)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply] at hj ⊢
  exact hj

private theorem badCount_face_eq_sub_one {V : Type u} (Good : Set V) {k : ℕ} (i : Fin (k + 1))
    (σ : Fin (k + 1) → V) (hi : σ i ∉ Good) :
    badCount Good (σ ∘ i.succAbove) + 1 = badCount Good σ := by
  classical
  dsimp only [badCount]
  let S := Finset.univ.filter fun j : Fin (k + 1) ↦ σ j ∉ Good
  let S' := Finset.univ.filter fun j : Fin k ↦ σ (i.succAbove j) ∉ Good
  have hiS : i ∈ S := by simp [S, hi]
  have himg : S'.image i.succAbove = S.erase i := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      S, S']
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Fin.succAbove_ne i j, hj⟩
    · rintro ⟨hxi, hx⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
      exact ⟨j, hx, rfl⟩
  change S'.card + 1 = S.card
  rw [← Finset.card_image_of_injective S' (Fin.strictMono_succAbove i).injective, himg,
    Finset.card_erase_add_one hiS]

private theorem badCount_addCases_good {V : Type u} (Good : Set V) {a b : ℕ}
    (g : Fin a → V) (hg : ∀ j, g j ∈ Good) (u : Fin b → V) :
    badCount Good (Fin.addCases g u) = badCount Good u := by
  classical
  dsimp only [badCount]
  let Su := Finset.univ.filter fun j : Fin b ↦ u j ∉ Good
  let Sg := Finset.univ.filter fun j : Fin (a + b) ↦ Fin.addCases g u j ∉ Good
  have himg : Su.image (Fin.natAdd a) = Sg := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Su, Sg]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa [Fin.addCases_right] using hj
    · intro hx
      by_cases hxa : x.1 < a
      · let xa : Fin a := ⟨x.1, hxa⟩
        have hxeq : x = Fin.castAdd b xa := Fin.ext rfl
        rw [hxeq, Fin.addCases_left] at hx
        exact absurd (hg xa) hx
      · let xb : Fin b := ⟨x.1 - a, by omega⟩
        have hxeq : x = Fin.natAdd a xb := Fin.ext (by
          dsimp only [Fin.natAdd, xb]
          omega)
        rw [hxeq, Fin.addCases_right] at hx
        exact ⟨xb, hx, hxeq.symm⟩
  change Sg.card = Su.card
  rw [← himg, Finset.card_image_of_injective Su (Fin.natAdd_injective b a)]

private theorem tailLen_addCases_good {V : Type u} (Good : Set V) {a t : ℕ}
    (g : Fin a → V) (hg : ∀ j, g j ∈ Good) (u : Fin (t + 1) → V) (hu0 : u 0 ∉ Good) :
    tailLen Good (Fin.addCases g u) = t := by
  classical
  let S := Finset.univ.filter fun j : Fin (a + (t + 1)) ↦ Fin.addCases g u j ∉ Good
  have hmem : Fin.natAdd a (0 : Fin (t + 1)) ∈ S := by
    simp [S, Fin.addCases_right, hu0]
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hmin : S.min' hne = Fin.natAdd a (0 : Fin (t + 1)) := by
    refine le_antisymm (Finset.min'_le S _ hmem) ?_
    refine Finset.le_min' S _ _ fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
    change a + 0 ≤ x.1
    by_contra hlt
    let xa : Fin a := ⟨x.1, by omega⟩
    have hxeq : x = Fin.castAdd (t + 1) xa := Fin.ext rfl
    rw [hxeq, Fin.addCases_left] at hx
    exact hx (hg xa)
  change (if h : S.Nonempty then (a + (t + 1)) - 1 - (S.min' h : ℕ) else 0) = t
  simp only [hne, ↓reduceDIte, hmin, Fin.val_natAdd, Fin.val_zero, add_zero]
  omega

private theorem split_at_firstBad {V : Type u} (Good : Set V) {p r t : ℕ}
    (σ : Fin (p + 1) → V) (hbc : badCount Good σ = r) (hr : 1 ≤ r)
    (htl : tailLen Good σ = t) :
    (∀ j : Fin (p - t), σ ⟨j.1, by omega⟩ ∈ Good) ∧
      σ ⟨p - t, by omega⟩ ∉ Good := by
  classical
  let S := Finset.univ.filter fun j : Fin (p + 1) ↦ σ j ∉ Good
  have hne : S.Nonempty := Finset.card_pos.mp (by
    rw [← badCount]
    omega)
  let m : Fin (p + 1) := S.min' hne
  have hm_mem : σ m ∉ Good := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have htl' : p - m.1 = t := by
    change (if h : S.Nonempty then (p + 1) - 1 - (S.min' h : ℕ) else 0) = t at htl
    simp only [hne, ↓reduceDIte] at htl
    omega
  have hm_val : m.1 = p - t := by omega
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_contra hbad
    have hj_mem : (⟨j.1, by omega⟩ : Fin (p + 1)) ∈ S := by simp [S, hbad]
    have hle : m ≤ ⟨j.1, by omega⟩ := Finset.min'_le S _ hj_mem
    have : m.1 ≤ j.1 := hle
    omega
  · have hmeq : (⟨p - t, by omega⟩ : Fin (p + 1)) = m := Fin.ext hm_val.symm
    rw [hmeq]
    exact hm_mem

private theorem tBoundary_apply_eq_sum {V : Type u} (T : TupleComplex V) (k : ℕ)
    [DecidableEq (TSimplex T k)]
    (z : TSimplex T (k + 1) →₀ ℤ) (τ : TSimplex T k) :
    (tBoundary T k z) τ =
      ∑ σ ∈ z.support, ∑ i : Fin (k + 1),
        if tFace T i σ = τ then (-1 : ℤ) ^ (i : ℕ) * z σ else 0 := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [tBoundary_single, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hih : tFace T i σ = τ
  · simp [hih]
  · simp [hih]

private theorem tExact_mod_good_step {V : Type u} (T : TupleComplex V) (Good : Set V)
    {p M : ℕ}
    (hlink : ∀ (t : ℕ), t ≤ p → ∀ (u : Fin (t + 1) → V) (hu : T.mem (t + 1) u),
      u 0 ∉ Good → TExact (leftLink T Good u hu) (p - t))
    (z : TSimplex T (p + 1) →₀ ℤ) (hz : tBoundary T p z = 0)
    (hsupp : ∀ σ ∈ z.support, badRank Good σ.1 ≤ M + 1) :
    ∃ y : TSimplex T (p + 2) →₀ ℤ,
      ∀ σ ∈ (z - tBoundary T (p + 1) y).support, badRank Good σ.1 ≤ M := by
  classical
  let r : ℕ := M / (p + 1) + 1
  let t : ℕ := M % (p + 1)
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have ht : t ≤ p := Nat.le_of_lt_succ (Nat.mod_lt M (Nat.succ_pos p))
  have hM : (r - 1) * (p + 1) + t = M := by
    dsimp only [r, t]
    rw [Nat.add_sub_cancel, mul_comm]
    exact Nat.div_add_mod M (p + 1)
  let a : ℕ := p - t
  have hat : a + (t + 1) = p + 1 := by omega
  have hat1 : (a + 1) + (t + 1) = p + 2 := by omega
  let tailOf : TSimplex T (p + 1) → Fin (t + 1) → V := fun σ j ↦ σ.1 ⟨a + j.1, by omega⟩
  let topSet : Finset (TSimplex T (p + 1)) := z.support.filter fun σ ↦ badRank Good σ.1 = M + 1
  let tails : Finset (Fin (t + 1) → V) := topSet.image tailOf
  have htop_props : ∀ σ ∈ topSet,
      badCount Good σ.1 = r ∧ tailLen Good σ.1 = t ∧
        (∀ j : Fin a, σ.1 ⟨j.1, by omega⟩ ∈ Good) ∧ σ.1 ⟨a, by omega⟩ ∉ Good := by
    intro σ hσ
    have hrank : badRank Good σ.1 = M + 1 := (Finset.mem_filter.mp hσ).2
    have hbc_pos : 0 < badCount Good σ.1 := by
      by_contra h0
      have h0' : badCount Good σ.1 = 0 := by omega
      simp only [badRank, h0', ↓reduceIte] at hrank
      omega
    rw [badRank_eq_of_badCount_pos Good σ.1 hbc_pos] at hrank
    have htl_le := tailLen_le Good σ.1
    have hbc_eq : badCount Good σ.1 = r := by
      have h1 : tailLen Good σ.1 + (badCount Good σ.1 - 1) * (p + 1) =
          t + (r - 1) * (p + 1) := by omega
      have hdiv := congrArg (· / (p + 1)) h1
      rw [Nat.add_mul_div_right _ _ (Nat.succ_pos p),
        Nat.add_mul_div_right _ _ (Nat.succ_pos p),
        Nat.div_eq_of_lt (by omega : tailLen Good σ.1 < p + 1),
        Nat.div_eq_of_lt (by omega : t < p + 1), zero_add, zero_add] at hdiv
      omega
    have htl_eq : tailLen Good σ.1 = t := by
      rw [hbc_eq] at hrank
      omega
    obtain ⟨hgood, hbad0⟩ := split_at_firstBad Good σ.1 hbc_eq hr htl_eq
    exact ⟨hbc_eq, htl_eq, hgood, hbad0⟩
  have htail_mem : ∀ u ∈ tails, T.mem (t + 1) u ∧ u 0 ∉ Good ∧ badCount Good u = r := by
    intro u hu
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hbc, _, hgood, hbad0⟩ := htop_props σ hσ
    have hmem_u : T.mem (t + 1) (tailOf σ) := by
      let rec dropPrefix : ∀ (k : ℕ), k ≤ a →
          T.mem (p + 1 - k) (fun j : Fin (p + 1 - k) ↦ σ.1 ⟨k + j.1, by omega⟩)
        | 0, _ => tupleComplex_mem_congr rfl (fun j ↦ by simp) σ.2
        | k + 1, hk => by
          have prev := dropPrefix k (by omega)
          have h1 : p + 1 - k = (p + 1 - (k + 1)) + 1 := by omega
          have prev' : T.mem ((p + 1 - (k + 1)) + 1)
              (fun j : Fin ((p + 1 - (k + 1)) + 1) ↦ σ.1 ⟨k + j.1, by omega⟩) :=
            tupleComplex_mem_congr h1 (fun j ↦ rfl) prev
          have hf := T.mem_face (0 : Fin ((p + 1 - (k + 1)) + 1)) prev'
          refine tupleComplex_mem_congr rfl (fun j ↦ ?_) hf
          change σ.1 ⟨k + ((0 : Fin _).succAbove j).1, _⟩ = σ.1 ⟨k + 1 + j.1, _⟩
          exact congrArg σ.1 (Fin.ext (by
            simp only [Fin.succAbove_zero, Fin.val_succ]
            omega))
      exact tupleComplex_mem_congr (by omega : p + 1 - a = t + 1) (fun _ ↦ rfl)
        (dropPrefix a le_rfl)
    have hadd_eq : σ.1 = (Fin.addCases (fun j : Fin a ↦ σ.1 ⟨j.1, by omega⟩) (tailOf σ)) ∘
        Fin.cast hat.symm := by
      ext j
      simp only [Function.comp_apply]
      by_cases hj : j.1 < a
      · have hcast : Fin.cast hat.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hcast, Fin.addCases_left]
      · have hcast : Fin.cast hat.symm j = Fin.natAdd a ⟨j.1 - a, by omega⟩ :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd]
            omega)
        rw [hcast, Fin.addCases_right]
        dsimp only [tailOf]
        exact congrArg σ.1 (Fin.ext (by
          dsimp only
          omega))
    have hbc_u : badCount Good (tailOf σ) = r := by
      rw [← hbc, hadd_eq, badCount_comp_cast Good hat, badCount_addCases_good Good _ hgood]
    refine ⟨hmem_u, ?_, hbc_u⟩
    simpa [tailOf] using hbad0
  have hper_u : ∀ u : Fin (t + 1) → V, u ∈ tails →
      ∃ yu : TSimplex T (p + 2) →₀ ℤ,
        (∀ σ : TSimplex T (p + 1), badRank Good σ.1 = M + 1 →
          (tBoundary T (p + 1) yu) σ = if tailOf σ = u then z σ else 0) ∧
        (∀ σ ∈ (tBoundary T (p + 1) yu).support, badRank Good σ.1 ≤ M + 1) := by
    intro u hu_mem
    obtain ⟨hu, hu0, hbc_u⟩ := htail_mem u hu_mem
    let L := leftLink T Good u hu
    have hLex : TExact L a := hlink t ht u hu hu0
    have hL_good : ∀ {k} (g : TSimplex L k) (j : Fin k), g.1 j ∈ Good := fun g ↦
      (g.2 : (∀ j, g.1 j ∈ Good) ∧ T.mem _ _).1
    have hL_mem : ∀ {k} (g : TSimplex L k), T.mem (k + (t + 1)) (Fin.addCases g.1 u) := fun g ↦
      (g.2 : (∀ j, g.1 j ∈ Good) ∧ T.mem _ _).2
    let glue : ∀ {k n : ℕ}, k + (t + 1) = n → TSimplex L k → TSimplex T n :=
      fun hkn g ↦ ⟨Fin.addCases g.1 u ∘ Fin.cast hkn.symm,
        tupleComplex_mem_congr hkn (fun j ↦ by simp) (hL_mem g)⟩
    have hglue_inj : ∀ {k n : ℕ} (hkn : k + (t + 1) = n), Function.Injective (glue hkn) := by
      intro k n hkn g₁ g₂ hEq
      refine Subtype.ext (funext fun j ↦ ?_)
      have hval := congrArg (fun τ : TSimplex T n ↦ τ.1 (Fin.cast hkn (Fin.castAdd (t + 1) j))) hEq
      simpa [glue, Fin.addCases_left] using hval
    have hglue_tail : ∀ g : TSimplex L a, tailOf (glue hat g) = u := fun g ↦ by
      ext j
      dsimp only [tailOf, glue, Function.comp_apply]
      have hc : Fin.cast hat.symm ⟨a + j.1, by omega⟩ = Fin.natAdd a j := Fin.ext rfl
      rw [hc, Fin.addCases_right]
    have hglue_rank : ∀ g : TSimplex L a, badRank Good (glue hat g).1 = M + 1 := fun g ↦ by
      have hbc_g : badCount Good (glue hat g).1 = r := by
        dsimp only [glue]
        rw [badCount_comp_cast Good hat, badCount_addCases_good Good g.1 (hL_good g) u, hbc_u]
      have htl_g : tailLen Good (glue hat g).1 = t := by
        dsimp only [glue]
        rw [tailLen_comp_cast Good hat, tailLen_addCases_good Good g.1 (hL_good g) u hu0]
      rw [badRank_eq_of_badCount_pos Good _ (by omega), hbc_g, htl_g, hM]
    have hmk_glue : ∀ (σ : TSimplex T (p + 1)),
        (∀ j : Fin a, σ.1 ⟨j.1, by omega⟩ ∈ Good) → tailOf σ = u →
          ∃ g : TSimplex L a, glue hat g = σ := by
      intro σ hgood htu
      let gfun : Fin a → V := fun j ↦ σ.1 ⟨j.1, by omega⟩
      have hgmem : L.mem a gfun := by
        refine ⟨hgood, tupleComplex_mem_congr hat.symm (fun j ↦ ?_) σ.2⟩
        by_cases hj : j.1 < a
        · have hc : Fin.cast hat.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hc, Fin.addCases_left]
        · have hc : Fin.cast hat.symm j = Fin.natAdd a ⟨j.1 - a, by omega⟩ :=
            Fin.ext (by
              simp only [Fin.val_cast, Fin.val_natAdd]
              omega)
          rw [hc, Fin.addCases_right, ← htu]
          dsimp only [tailOf]
          exact congrArg σ.1 (Fin.ext (by
            dsimp only
            omega))
      refine ⟨⟨gfun, hgmem⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      dsimp only [glue, Function.comp_apply]
      by_cases hj : j.1 < a
      · have hc : Fin.cast hat.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hc, Fin.addCases_left]
      · have hc : Fin.cast hat.symm j = Fin.natAdd a ⟨j.1 - a, by omega⟩ :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd]
            omega)
        rw [hc, Fin.addCases_right, ← htu]
        dsimp only [tailOf]
        exact congrArg σ.1 (Fin.ext (by
          dsimp only
          omega))
    have hface_low : ∀ {k n : ℕ} (hkn : k + (t + 1) = n) (hkn1 : (k + 1) + (t + 1) = n + 1)
        (w : TSimplex L (k + 1)) (i : Fin (n + 1)) (hi : i.1 < k + 1),
        tFace T i (glue hkn1 w) = glue hkn (tFace L ⟨i.1, hi⟩ w) := by
      intro k n hkn hkn1 w i hi
      refine Subtype.ext (funext fun j ↦ ?_)
      dsimp only [tFace, glue, Function.comp_apply]
      by_cases hj : j.1 < k
      · have h1 : Fin.cast hkn.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
        have h2 : Fin.cast hkn1.symm (i.succAbove j) =
            Fin.castAdd (t + 1) ((⟨i.1, hi⟩ : Fin (k + 1)).succAbove ⟨j.1, hj⟩) := by
          apply Fin.ext
          simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castAdd]
          by_cases hji : j.1 < i.1
          · simp [hji]
          · simp [hji]
        rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
        rfl
      · have h1 : Fin.cast hkn.symm j = Fin.natAdd k ⟨j.1 - k, by omega⟩ :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd]
            omega)
        have h2 : Fin.cast hkn1.symm (i.succAbove j) =
            Fin.natAdd (k + 1) ⟨j.1 - k, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_natAdd, Fin.val_castSucc]
          have hnot : ¬ j.1 < i.1 := by omega
          simp only [hnot, ↓reduceIte, Fin.val_succ]
          omega
        rw [h1, h2, Fin.addCases_right, Fin.addCases_right]
    have hface_high : ∀ (w : TSimplex L (a + 1)) (i : Fin (p + 2)),
        a + 1 ≤ i.1 → badRank Good (tFace T i (glue hat1 w)).1 ≤ M := by
      intro w i hi
      let τ := tFace T i (glue hat1 w)
      have hbc_w : badCount Good (glue hat1 w).1 = r := by
        dsimp only [glue]
        rw [badCount_comp_cast Good hat1, badCount_addCases_good Good w.1 (hL_good w) u, hbc_u]
      by_cases hi0 : i.1 = a + 1
      · have hbad_i : (glue hat1 w).1 i ∉ Good := by
          dsimp only [glue, Function.comp_apply]
          have hc : Fin.cast hat1.symm i = Fin.natAdd (a + 1) (0 : Fin (t + 1)) :=
            Fin.ext (by
              simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero]
              omega)
          rw [hc, Fin.addCases_right]
          exact hu0
        have hbc_τ : badCount Good τ.1 + 1 = badCount Good (glue hat1 w).1 :=
          badCount_face_eq_sub_one Good i (glue hat1 w).1 hbad_i
        have hlt := badRank_lt_of_badCount_lt (t := t) Good τ.1 hr
          (by omega : badCount Good τ.1 < r)
        change badRank Good τ.1 ≤ M
        omega
      · have hbc_le : badCount Good τ.1 ≤ r := by
          rw [← hbc_w]
          exact badCount_face_le Good i (glue hat1 w).1
        by_cases hlt_bc : badCount Good τ.1 < r
        · have hlt := badRank_lt_of_badCount_lt (t := t) Good τ.1 hr hlt_bc
          change badRank Good τ.1 ≤ M
          omega
        · have hbc_eq : badCount Good τ.1 = r := by omega
          have hτ_good : ∀ j : Fin (p + 1), j.1 < a + 1 → τ.1 j ∈ Good := fun j hj ↦ by
            dsimp only [τ, tFace, glue, Function.comp_apply]
            have hlt_ij : j.1 < i.1 := by omega
            have hcast : Fin.cast hat1.symm (i.succAbove j) = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := by
              apply Fin.ext
              simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, hlt_ij, ↓reduceIte,
                Fin.val_castSucc, Fin.val_castAdd]
            rw [hcast, Fin.addCases_left]
            exact hL_good w ⟨j.1, hj⟩
          let Sτ := Finset.univ.filter fun j : Fin (p + 1) ↦ τ.1 j ∉ Good
          have hSτ_ne : Sτ.Nonempty :=
            Finset.card_pos.mp (by
              change 0 < badCount Good τ.1
              omega)
          have hmin_ge : a + 1 ≤ (Sτ.min' hSτ_ne : ℕ) := by
            by_contra hlt_m
            exact (Finset.mem_filter.mp (Finset.min'_mem Sτ hSτ_ne)).2
              (hτ_good (Sτ.min' hSτ_ne) (by omega))
          have htl_lt : tailLen Good τ.1 < t := by
            change (if h : Sτ.Nonempty then (p + 1) - 1 - (Sτ.min' h : ℕ) else 0) < t
            simp only [hSτ_ne, ↓reduceDIte]
            omega
          rw [badRank_eq_of_badCount_pos Good τ.1 (by omega), hbc_eq]
          omega
    let push : (TSimplex L (a + 1) →₀ ℤ) →ₗ[ℤ] (TSimplex T (p + 2) →₀ ℤ) :=
      Finsupp.lmapDomain ℤ ℤ (glue hat1)
    let zu : TSimplex L a →₀ ℤ :=
      Finsupp.lsum ℤ (fun σ : TSimplex T (p + 1) ↦
        if h : ∃ g : TSimplex L a, glue hat g = σ then
          Finsupp.lsingle (R := ℤ) (Classical.choose h)
        else 0) z
    have hzu_apply : ∀ g : TSimplex L a, zu g = z (glue hat g) := fun g ↦ by
      dsimp only [zu]
      rw [Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply']
      by_cases hmem_g : glue hat g ∈ z.support
      · rw [Finset.sum_eq_single (glue hat g)]
        · have hex : ∃ g' : TSimplex L a, glue hat g' = glue hat g := ⟨g, rfl⟩
          simp only [hex, ↓reduceDIte, hglue_inj hat (Classical.choose_spec hex)]
          simp
        · intro σ _ hne
          by_cases hex : ∃ g' : TSimplex L a, glue hat g' = σ
          · simp only [hex, ↓reduceDIte]
            have hne' : Classical.choose hex ≠ g := fun heq ↦
              hne ((Classical.choose_spec hex).symm.trans (congrArg (glue hat) heq))
            simp [hne']
          · simp [hex]
        · intro hnot
          exact absurd hmem_g hnot
      · rw [Finsupp.notMem_support_iff.mp hmem_g]
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        by_cases hex : ∃ g' : TSimplex L a, glue hat g' = σ
        · simp only [hex, ↓reduceDIte]
          have hne' : Classical.choose hex ≠ g := fun heq ↦
            hmem_g ((Classical.choose_spec hex).symm.trans (congrArg (glue hat) heq) ▸ hσ)
          simp [hne']
        · simp [hex]
    have hexists_w_aux : ∀ (k : ℕ) (hk : k + (t + 1) = p + 1), k = a →
        TExact L k → ∀ (zuk : TSimplex L k →₀ ℤ),
        (∀ g : TSimplex L k, zuk g = z (glue hk g)) →
        ∃ wu : TSimplex L (k + 1) →₀ ℤ, tBoundary L k wu = zuk := by
      intro k hk hka hLexk zuk hzuk
      cases k with
      | zero => exact hLexk zuk
      | succ a' =>
        refine hLexk zuk ?_
        ext h
        rw [Finsupp.zero_apply]
        have ha't : a' + (t + 1) = p := by omega
        let τ : TSimplex T p := glue ha't h
        have hzero : (tBoundary T p z) τ = 0 := by rw [hz, Finsupp.zero_apply]
        rw [← hzero, tBoundary_apply_eq_sum, tBoundary_apply_eq_sum]
        have hτ_bc : badCount Good τ.1 = r := by
          dsimp only [τ, glue]
          rw [badCount_comp_cast Good ha't, badCount_addCases_good Good h.1 (hL_good h) u, hbc_u]
        have hface_match : ∀ (σ : TSimplex T (p + 1)), σ ∈ z.support →
            ∀ (i : Fin (p + 1)), tFace T i σ = τ →
              i.1 < a' + 1 ∧ ∃ g : TSimplex L (a' + 1), glue hk g = σ := by
          intro σ hσ i hfi
          have hσ_le := hsupp σ hσ
          have hi_lt : i.1 < a' + 1 := by
            by_contra hge
            have hσ_bc_ge : r ≤ badCount Good σ.1 := by
              rw [← hτ_bc, ← hfi]
              exact badCount_face_le Good i σ.1
            have hσ_good : ∀ j : Fin (p + 1), j.1 < a' → σ.1 j ∈ Good := fun j hj ↦ by
              have hval := congrArg (fun x : TSimplex T p ↦ x.1 ⟨j.1, by omega⟩) hfi
              dsimp only [tFace, Function.comp_apply, τ, glue] at hval
              have hsa : i.succAbove ⟨j.1, by omega⟩ = j := Fin.ext (by
                simp only [Fin.succAbove, Fin.lt_def, show j.1 < i.1 by omega, ↓reduceIte,
                  Fin.val_castSucc])
              have hc : Fin.cast ha't.symm ⟨j.1, by omega⟩ = Fin.castAdd (t + 1) ⟨j.1, hj⟩ :=
                Fin.ext rfl
              rw [hsa, hc, Fin.addCases_left] at hval
              rw [hval]
              exact hL_good h ⟨j.1, hj⟩
            have hσ_bad_a' : σ.1 ⟨a', by omega⟩ ∉ Good := by
              have hval := congrArg (fun x : TSimplex T p ↦ x.1 ⟨a', by omega⟩) hfi
              dsimp only [tFace, Function.comp_apply, τ, glue] at hval
              have hsa : i.succAbove ⟨a', by omega⟩ = ⟨a', by omega⟩ := Fin.ext (by
                simp only [Fin.succAbove, Fin.lt_def, show a' < i.1 by omega, ↓reduceIte,
                  Fin.val_castSucc])
              have hc : Fin.cast ha't.symm ⟨a', by omega⟩ = Fin.natAdd a' (0 : Fin (t + 1)) :=
                Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero, add_zero])
              rw [hsa, hc, Fin.addCases_right] at hval
              rw [hval]
              exact hu0
            let Sσ := Finset.univ.filter fun j : Fin (p + 1) ↦ σ.1 j ∉ Good
            have hSσ_ne : Sσ.Nonempty := ⟨⟨a', by omega⟩, by simp [Sσ, hσ_bad_a']⟩
            have hmin_eq : Sσ.min' hSσ_ne = ⟨a', by omega⟩ := by
              refine le_antisymm (Finset.min'_le Sσ _ (by simp [Sσ, hσ_bad_a']))
                (Finset.le_min' Sσ _ _ fun j hj ↦ ?_)
              change a' ≤ j.1
              by_contra hlt_ja
              exact (Finset.mem_filter.mp hj).2 (hσ_good j (by omega))
            have htl_σ : tailLen Good σ.1 = t + 1 := by
              change (if h : Sσ.Nonempty then (p + 1) - 1 - (Sσ.min' h : ℕ) else 0) = t + 1
              simp only [hSσ_ne, ↓reduceDIte, hmin_eq]
              omega
            rw [badRank_eq_of_badCount_pos Good σ.1 (by omega), htl_σ] at hσ_le
            have hmul : (r - 1) * (p + 1) ≤ (badCount Good σ.1 - 1) * (p + 1) :=
              Nat.mul_le_mul_right (p + 1) (by omega)
            omega
          have hσ_tail : tailOf σ = u := by
            ext j
            have hval := congrArg (fun x : TSimplex T p ↦ x.1 ⟨a' + j.1, by omega⟩) hfi
            dsimp only [tFace, Function.comp_apply, τ, glue] at hval
            have hsa : i.succAbove ⟨a' + j.1, by omega⟩ = ⟨a + j.1, by omega⟩ := Fin.ext (by
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
                show ¬ (a' + j.1 < i.1) by omega, ↓reduceIte, Fin.val_succ]
              omega)
            have hc : Fin.cast ha't.symm ⟨a' + j.1, by omega⟩ = Fin.natAdd a' j := Fin.ext rfl
            rw [hsa, hc, Fin.addCases_right] at hval
            exact hval
          have hσ_good_i : σ.1 i ∈ Good := by
            by_contra hbad_i
            have hbc_σ : badCount Good τ.1 + 1 = badCount Good σ.1 := by
              rw [← hfi]
              exact badCount_face_eq_sub_one Good i σ.1 hbad_i
            rw [hτ_bc] at hbc_σ
            rw [badRank_eq_of_badCount_pos Good σ.1 (by omega)] at hσ_le
            have hmul : r * (p + 1) = (r - 1) * (p + 1) + (p + 1) := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
            have hsub : badCount Good σ.1 - 1 = r := by omega
            rw [hsub, hmul] at hσ_le
            omega
          have hσ_good : ∀ j : Fin (a' + 1), σ.1 ⟨j.1, by omega⟩ ∈ Good := fun j ↦ by
            by_cases hji : j.1 = i.1
            · have hjeq : (⟨j.1, by omega⟩ : Fin (p + 1)) = i := Fin.ext hji
              rw [hjeq]
              exact hσ_good_i
            · by_cases hlt : j.1 < i.1
              · have hval := congrArg (fun x : TSimplex T p ↦ x.1 ⟨j.1, by omega⟩) hfi
                dsimp only [tFace, Function.comp_apply, τ, glue] at hval
                have hsa : i.succAbove ⟨j.1, by omega⟩ = ⟨j.1, by omega⟩ := Fin.ext (by
                  simp only [Fin.succAbove, Fin.lt_def, hlt, ↓reduceIte, Fin.val_castSucc])
                have hc : Fin.cast ha't.symm ⟨j.1, by omega⟩ =
                    Fin.castAdd (t + 1) ⟨j.1, by omega⟩ := Fin.ext rfl
                rw [hsa, hc, Fin.addCases_left] at hval
                rw [hval]
                exact hL_good h ⟨j.1, by omega⟩
              · have hval := congrArg (fun x : TSimplex T p ↦ x.1 ⟨j.1 - 1, by omega⟩) hfi
                dsimp only [tFace, Function.comp_apply, τ, glue] at hval
                have hsa : i.succAbove ⟨j.1 - 1, by omega⟩ = ⟨j.1, by omega⟩ := Fin.ext (by
                  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
                    show ¬ (j.1 - 1 < i.1) by omega, ↓reduceIte, Fin.val_succ]
                  omega)
                have hc : Fin.cast ha't.symm ⟨j.1 - 1, by omega⟩ =
                    Fin.castAdd (t + 1) ⟨j.1 - 1, by omega⟩ := Fin.ext rfl
                rw [hsa, hc, Fin.addCases_left] at hval
                rw [hval]
                exact hL_good h ⟨j.1 - 1, by omega⟩
          refine ⟨hi_lt, ?_⟩
          let gfun : Fin (a' + 1) → V := fun j ↦ σ.1 ⟨j.1, by omega⟩
          have hgmem : L.mem (a' + 1) gfun := by
            refine ⟨hσ_good, tupleComplex_mem_congr hk.symm (fun j ↦ ?_) σ.2⟩
            by_cases hj : j.1 < a' + 1
            · have hc : Fin.cast hk.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
              rw [hc, Fin.addCases_left]
            · have hc : Fin.cast hk.symm j = Fin.natAdd (a' + 1) ⟨j.1 - (a' + 1), by omega⟩ :=
                Fin.ext (by
                  simp only [Fin.val_cast, Fin.val_natAdd]
                  omega)
              rw [hc, Fin.addCases_right]
              have hu_eq : u ⟨j.1 - (a' + 1), by omega⟩ =
                  tailOf σ ⟨j.1 - (a' + 1), by omega⟩ := (congrFun hσ_tail _).symm
              rw [hu_eq]
              dsimp only [tailOf]
              exact congrArg σ.1 (Fin.ext (by
                dsimp only
                omega))
          refine ⟨⟨gfun, hgmem⟩, Subtype.ext (funext fun j ↦ ?_)⟩
          dsimp only [glue, Function.comp_apply]
          by_cases hj : j.1 < a' + 1
          · have hc : Fin.cast hk.symm j = Fin.castAdd (t + 1) ⟨j.1, hj⟩ := Fin.ext rfl
            rw [hc, Fin.addCases_left]
          · have hc : Fin.cast hk.symm j = Fin.natAdd (a' + 1) ⟨j.1 - (a' + 1), by omega⟩ :=
              Fin.ext (by
                simp only [Fin.val_cast, Fin.val_natAdd]
                omega)
            rw [hc, Fin.addCases_right]
            have hu_eq : u ⟨j.1 - (a' + 1), by omega⟩ =
                tailOf σ ⟨j.1 - (a' + 1), by omega⟩ := (congrFun hσ_tail _).symm
            rw [hu_eq]
            dsimp only [tailOf]
            exact congrArg σ.1 (Fin.ext (by
              dsimp only
              omega))
        have hsum_eq : ∑ σ ∈ z.support, ∑ i : Fin (p + 1),
            (if tFace T i σ = τ then (-1 : ℤ) ^ (i : ℕ) * z σ else 0) =
            ∑ σ ∈ zuk.support.image (glue hk), ∑ i : Fin (p + 1),
              (if tFace T i σ = τ then (-1 : ℤ) ^ (i : ℕ) * z σ else 0) := by
          refine (Finset.sum_subset (fun σ hσ ↦ ?_) fun σ hσ hnot ↦ ?_).symm
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hσ
            rw [Finsupp.mem_support_iff, hzuk] at hg
            exact Finsupp.mem_support_iff.mpr hg
          · refine Finset.sum_eq_zero fun i _ ↦ ?_
            split_ifs with hfi
            · exfalso
              obtain ⟨_, g, rfl⟩ := hface_match σ hσ i hfi
              apply hnot
              refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
              rw [Finsupp.mem_support_iff, hzuk]
              exact Finsupp.mem_support_iff.mp hσ
            · rfl
        rw [hsum_eq, Finset.sum_image (fun x _ y _ hxy ↦ hglue_inj hk hxy)]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        have hg_supp : glue hk g ∈ z.support := by
          rw [Finsupp.mem_support_iff, hzuk] at hg
          exact Finsupp.mem_support_iff.mpr hg
        rw [hzuk g]
        have hinner : ∑ i : Fin (p + 1),
            (if tFace T i (glue hk g) = τ then (-1 : ℤ) ^ (i : ℕ) * z (glue hk g) else 0) =
            ∑ i ∈ (Finset.univ : Finset (Fin (a' + 1))).image
              (fun j : Fin (a' + 1) ↦ (⟨j.1, by omega⟩ : Fin (p + 1))),
              (if tFace T i (glue hk g) = τ then (-1 : ℤ) ^ (i : ℕ) * z (glue hk g) else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_).symm
          split_ifs with hfi
          · exfalso
            obtain ⟨hi_lt, _⟩ := hface_match (glue hk g) hg_supp i hfi
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · rfl
        rw [hinner]
        rw [Finset.sum_image (g := fun j : Fin (a' + 1) ↦ (⟨j.1, by omega⟩ : Fin (p + 1)))
          (fun x _ y _ hxy ↦ Fin.ext (congrArg (Fin.val : Fin (p + 1) → ℕ) hxy))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hface_low ha't hk g ⟨i.1, by omega⟩ i.isLt]
        have hiff : glue ha't (tFace L i g) = τ ↔ tFace L i g = h :=
          ⟨fun heq ↦ hglue_inj ha't heq, fun heq ↦ congrArg (glue ha't) heq⟩
        by_cases hih : tFace L i g = h
        · simp [hih, τ]
        · simp [hih, mt hiff.mp hih]
    obtain ⟨wu, hwu⟩ := hexists_w_aux a hat rfl hLex zu hzu_apply
    let yu : TSimplex T (p + 2) →₀ ℤ := push wu
    have hbdry_decomp : ∀ σ : TSimplex T (p + 1),
        (tBoundary T (p + 1) yu) σ =
          (Finsupp.lmapDomain ℤ ℤ (glue hat) zu) σ +
            (∑ w ∈ wu.support, ∑ i ∈ (Finset.univ : Finset (Fin (p + 2))).filter
              (fun i ↦ a + 1 ≤ i.1),
              (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (tFace T i (glue hat1 w)) (wu w)) σ := by
      intro σ
      have heq_chain : tBoundary T (p + 1) yu =
          Finsupp.lmapDomain ℤ ℤ (glue hat) (tBoundary L a wu) +
            ∑ w ∈ wu.support, ∑ i ∈ (Finset.univ : Finset (Fin (p + 2))).filter
              (fun i ↦ a + 1 ≤ i.1),
              (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (tFace T i (glue hat1 w)) (wu w) := by
        dsimp only [yu, push]
        conv_lhs => rw [← Finsupp.sum_single wu]
        conv_rhs =>
          arg 1
          arg 2
          rw [← Finsupp.sum_single wu]
        rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, tBoundary_single,
          tBoundary_single, map_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 2) ↦ i.1 < a + 1)]
        congr 1
        · refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (a + 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (a + 1) → ℕ) h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, by simp, Fin.ext rfl⟩) fun i hi ↦ ?_
          rw [LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            hface_low hat hat1 w i (Finset.mem_filter.mp hi).2]
        · refine Finset.sum_congr (by
          ext i
          simp [not_lt]) fun _ _ ↦ rfl
      rw [heq_chain, hwu, Finsupp.add_apply]
    have herr_le : ∀ σ : TSimplex T (p + 1), M + 1 ≤ badRank Good σ.1 →
        (∑ w ∈ wu.support, ∑ i ∈ (Finset.univ : Finset (Fin (p + 2))).filter
          (fun i ↦ a + 1 ≤ i.1),
          (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (tFace T i (glue hat1 w)) (wu w)) σ = 0 := by
      intro σ hσ_ge
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle := hface_high w i (Finset.mem_filter.mp hi).2
      have hne : tFace T i (glue hat1 w) ≠ σ := fun heq ↦ by
        rw [heq] at hle
        omega
      simp [hne]
    have hmap_glue : ∀ g : TSimplex L a,
        (Finsupp.lmapDomain ℤ ℤ (glue hat) zu) (glue hat g) = zu g := fun g ↦ by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
      by_cases hg : g ∈ zu.support
      · rw [Finset.sum_eq_single g
          (fun b _ hbg ↦ by
            have hne : glue hat b ≠ glue hat g := fun h ↦ hbg (hglue_inj hat h)
            simp [hne])
          (fun h ↦ absurd hg h), Finsupp.single_eq_same]
      · rw [Finsupp.notMem_support_iff.mp hg]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hne : glue hat b ≠ glue hat g := fun h ↦ hg (hglue_inj hat h ▸ hb)
        simp [hne]
    refine ⟨yu, fun σ hrank ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [hbdry_decomp σ, herr_le σ (by omega), add_zero]
      by_cases htu : tailOf σ = u
      · simp only [htu, ↓reduceIte]
        by_cases hσ_z : σ ∈ z.support
        · obtain ⟨_, _, hgood, _⟩ := htop_props σ (Finset.mem_filter.mpr ⟨hσ_z, hrank⟩)
          obtain ⟨g, rfl⟩ := hmk_glue σ hgood htu
          rw [hmap_glue, hzu_apply]
        · have hz0 : z σ = 0 := Finsupp.notMem_support_iff.mp hσ_z
          rw [hz0]
          by_cases hex : ∃ g : TSimplex L a, glue hat g = σ
          · obtain ⟨g, rfl⟩ := hex
            rw [hmap_glue, hzu_apply, hz0]
          · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨g, hg⟩
            exact hex ⟨g, hg⟩
      · simp only [htu, ↓reduceIte, Finsupp.lmapDomain_apply]
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨g, rfl⟩
        exact htu (hglue_tail g)
    · by_contra hgt
      have hval := hbdry_decomp σ
      rw [herr_le σ (by omega), add_zero] at hval
      have hnot_range : σ ∉ Set.range (glue hat) := by
        rintro ⟨g, rfl⟩
        have hrk := hglue_rank g
        omega
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot_range] at hval
      exact (Finsupp.mem_support_iff.mp hσ) hval
  choose yFn hyFn_top hyFn_supp using hper_u
  let y : TSimplex T (p + 2) →₀ ℤ := ∑ u ∈ tails.attach, yFn u.1 u.2
  refine ⟨y, fun σ hσ ↦ ?_⟩
  have hbdry_y : (tBoundary T (p + 1) y) σ =
      ∑ u ∈ tails.attach, (tBoundary T (p + 1) (yFn u.1 u.2)) σ := by
    dsimp only [y]
    rw [map_sum, Finset.sum_apply']
  by_contra hgt
  have hle_M1 : badRank Good σ.1 ≤ M + 1 := by
    have hsub := Finsupp.mem_support_iff.mp hσ
    rw [Finsupp.sub_apply] at hsub
    by_cases hσ_z : σ ∈ z.support
    · exact hsupp σ hσ_z
    · rw [Finsupp.notMem_support_iff.mp hσ_z, zero_sub, neg_ne_zero, hbdry_y] at hsub
      obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsub
      exact hyFn_supp u.1 u.2 σ (Finsupp.mem_support_iff.mpr hu_ne)
  have hrank : badRank Good σ.1 = M + 1 := by omega
  have hsub0 : (z - tBoundary T (p + 1) y) σ = 0 := by
    rw [Finsupp.sub_apply, hbdry_y]
    have hsum_eq : ∑ u ∈ tails.attach, (tBoundary T (p + 1) (yFn u.1 u.2)) σ =
        ∑ u ∈ tails.attach, if tailOf σ = u.1 then z σ else 0 :=
      Finset.sum_congr rfl fun u _ ↦ hyFn_top u.1 u.2 σ hrank
    rw [hsum_eq]
    by_cases hσ_z : σ ∈ z.support
    · have htu_mem : tailOf σ ∈ tails :=
        Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ_z, hrank⟩, rfl⟩
      rw [Finset.sum_eq_single ⟨tailOf σ, htu_mem⟩
        (fun u _ hne ↦ by
          have hne' : tailOf σ ≠ u.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [hne'])
        (fun h ↦ absurd (Finset.mem_attach _ _) h)]
      simp
    · simp [Finsupp.notMem_support_iff.mp hσ_z]
  exact (Finsupp.mem_support_iff.mp hσ) hsub0

/-- **Bad-Vertex Filtration Theorem**: if every left link `leftLink T Good u hu` with `u 0 ∉ Good`
and `t ≤ p` is exact in degree `p - t`, then every `(p + 1)`-cycle `z` in `T` is homologous to a
cycle supported on `Good`-tuples (`\label{thm:hs-tcf-mod-good}`). -/
theorem tExact_mod_good {V : Type u} (T : TupleComplex V) (Good : Set V) {p : ℕ}
    (hlink : ∀ (t : ℕ), t ≤ p → ∀ (u : Fin (t + 1) → V) (hu : T.mem (t + 1) u),
      u 0 ∉ Good → TExact (leftLink T Good u hu) (p - t))
    (z : TSimplex T (p + 1) →₀ ℤ) (hz : tBoundary T p z = 0) :
    ∃ y : TSimplex T (p + 2) →₀ ℤ,
      ∀ σ ∈ (z - tBoundary T (p + 1) y).support, ∀ j : Fin (p + 1), σ.1 j ∈ Good := by
  classical
  have hind : ∀ M : ℕ, ∀ z₀ : TSimplex T (p + 1) →₀ ℤ, tBoundary T p z₀ = 0 →
      (∀ σ ∈ z₀.support, badRank Good σ.1 ≤ M) →
        ∃ y : TSimplex T (p + 2) →₀ ℤ,
          ∀ σ ∈ (z₀ - tBoundary T (p + 1) y).support, badRank Good σ.1 = 0 := by
    intro M
    induction M with
    | zero =>
      intro z₀ _ hsupp
      refine ⟨0, fun σ hσ ↦ ?_⟩
      rw [map_zero, sub_zero] at hσ
      exact Nat.eq_zero_of_le_zero (hsupp σ hσ)
    | succ M ih =>
      intro z₀ hz₀ hsupp
      obtain ⟨y₁, hy₁⟩ := tExact_mod_good_step T Good hlink z₀ hz₀ hsupp
      have hz₁ : tBoundary T p (z₀ - tBoundary T (p + 1) y₁) = 0 := by
        rw [map_sub, hz₀, ← LinearMap.comp_apply, tBoundary_comp_tBoundary, LinearMap.zero_apply,
          sub_self]
      obtain ⟨y₂, hy₂⟩ := ih (z₀ - tBoundary T (p + 1) y₁) hz₁ hy₁
      refine ⟨y₁ + y₂, fun σ hσ ↦ ?_⟩
      have heq : z₀ - tBoundary T (p + 1) (y₁ + y₂) =
          (z₀ - tBoundary T (p + 1) y₁) - tBoundary T (p + 1) y₂ := by
        rw [map_add, sub_sub]
      rw [heq] at hσ
      exact hy₂ σ hσ
  let M : ℕ := z.support.sup fun σ ↦ badRank Good σ.1
  obtain ⟨y, hy⟩ := hind M z hz fun σ hσ ↦ Finset.le_sup (f := fun σ : TSimplex T (p + 1) ↦
    badRank Good σ.1) hσ
  exact ⟨y, fun σ hσ ↦ (badRank_eq_zero_iff Good σ.1).mp (hy σ hσ)⟩

/-- **Good-Cone Exactness Criterion**: if `goodSub T Good` cones to a vertex `v₀ : V` inside `T`
and all left links `leftLink T Good u hu` (`t ≤ p`, `u 0 ∉ Good`) are `(p - t)`-exact, then `T` is
`(p + 1)`-exact (`\label{thm:hs-tcf-cone-exact}`). -/
theorem tExact_of_good_cone {V : Type u} (T : TupleComplex V) (Good : Set V) {p : ℕ}
    (v₀ : V)
    (hcone : ∀ {k : ℕ} {σ : Fin k → V}, (∀ j, σ j ∈ Good) → T.mem k σ →
      T.mem (k + 1) (Fin.cons v₀ σ))
    (hlink : ∀ (t : ℕ), t ≤ p → ∀ (u : Fin (t + 1) → V) (hu : T.mem (t + 1) u),
      u 0 ∉ Good → TExact (leftLink T Good u hu) (p - t)) :
    TExact T (p + 1) := by
  intro z hz
  obtain ⟨y₁, hy₁⟩ := tExact_mod_good T Good hlink z hz
  let z₀ : TSimplex T (p + 1) →₀ ℤ := z - tBoundary T (p + 1) y₁
  have hz₀_cyc : tBoundary T p z₀ = 0 := by
    dsimp only [z₀]
    rw [map_sub, hz, ← LinearMap.comp_apply, tBoundary_comp_tBoundary, LinearMap.zero_apply,
      sub_self]
  let inc : ∀ k, TSimplex (goodSub T Good) k → TSimplex T k := fun _ σ ↦ ⟨σ.1, σ.2.2⟩
  let coneG : ∀ k, TSimplex (goodSub T Good) k → TSimplex T (k + 1) := fun _ σ ↦
    ⟨Fin.cons v₀ σ.1, hcone σ.2.1 σ.2.2⟩
  let C : ∀ k, (TSimplex (goodSub T Good) k →₀ ℤ) →ₗ[ℤ] (TSimplex T (k + 1) →₀ ℤ) := fun k ↦
    Finsupp.lmapDomain ℤ ℤ (coneG k)
  let I : ∀ k, (TSimplex (goodSub T Good) k →₀ ℤ) →ₗ[ℤ] (TSimplex T k →₀ ℤ) := fun k ↦
    Finsupp.lmapDomain ℤ ℤ (inc k)
  have hcontract : (tBoundary T (p + 1)).comp (C (p + 1)) +
      (C p).comp (tBoundary (goodSub T Good) p) = I (p + 1) := by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, C, I, tBoundary_single, map_sum,
      LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    have h0 : tFace T 0 (coneG (p + 1) σ) = inc (p + 1) σ :=
      Subtype.ext (funext fun j ↦ by simp [tFace, coneG, inc])
    have hs : ∀ j : Fin (p + 1), tFace T j.succ (coneG (p + 1) σ) =
        coneG p (tFace (goodSub T Good) j σ) := fun j ↦
      Subtype.ext (funext fun m ↦ by
        refine Fin.cases ?_ (fun m' ↦ ?_) m
        · simp [tFace, coneG]
        · simp [tFace, coneG, Fin.removeNth])
    rw [h0, add_assoc]
    have hcancel : (∑ j : Fin (p + 1),
        (-1 : ℤ) ^ ((j.succ : Fin (p + 2)) : ℕ) •
          Finsupp.single (tFace T j.succ (coneG (p + 1) σ)) c) +
        ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) •
          Finsupp.single (coneG p (tFace (goodSub T Good) j σ)) c = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hs j, Fin.val_succ, pow_succ, ← add_smul]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    rw [hcancel, add_zero]
  classical
  let zG : TSimplex (goodSub T Good) (p + 1) →₀ ℤ :=
    Finsupp.lsum ℤ (fun σ : TSimplex T (p + 1) ↦
      if h : ∀ j : Fin (p + 1), σ.1 j ∈ Good then
        Finsupp.lsingle (R := ℤ) (⟨σ.1, h, σ.2⟩ : TSimplex (goodSub T Good) (p + 1))
      else 0) z₀
  have hIzG : I (p + 1) zG = z₀ := by
    dsimp only [zG]
    conv_rhs => rw [← Finsupp.sum_single z₀]
    rw [Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum]
    refine (map_sum (I (p + 1)) _ _).trans (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    split_ifs with hgood
    · let σG : TSimplex (goodSub T Good) (p + 1) := ⟨σ.1, hgood, σ.2⟩
      exact (Finsupp.lmapDomain_apply ℤ ℤ (inc (p + 1)) (Finsupp.single σG (z₀ σ))).trans
        ((Finsupp.mapDomain_single (f := inc (p + 1)) (a := σG) (b := z₀ σ)).trans rfl)
    · exact absurd (hy₁ σ hσ) hgood
  have hcommI : (I p).comp (tBoundary (goodSub T Good) p) = (tBoundary T p).comp (I (p + 1)) := by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, I, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hI_inj : Function.Injective (I p) :=
    Finsupp.mapDomain_injective (fun a b hab ↦
      Subtype.ext (congrArg (fun x : TSimplex T p ↦ x.1) hab))
  have hzG_cyc : tBoundary (goodSub T Good) p zG = 0 := by
    apply hI_inj
    rw [← LinearMap.comp_apply, hcommI, LinearMap.comp_apply, hIzG, hz₀_cyc, map_zero]
  have hcz₀ : tBoundary T (p + 1) (C (p + 1) zG) = z₀ := by
    have hc := LinearMap.congr_fun hcontract zG
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hc
    rw [hzG_cyc, map_zero, add_zero, hIzG] at hc
    exact hc
  refine ⟨y₁ + C (p + 1) zG, ?_⟩
  rw [map_add, hcz₀]
  dsimp only [z₀]
  abel

/-- **Good-Subcomplex Exactness Criterion**: if `goodSub T Good` is `(p + 1)`-exact and all left
links `leftLink T Good u hu` (`t ≤ p`, `u 0 ∉ Good`) are `(p - t)`-exact, then `T` is
`(p + 1)`-exact (`\label{thm:hs-tcf-cone-exact}`). -/
theorem tExact_of_good_exact {V : Type u} (T : TupleComplex V) (Good : Set V) {p : ℕ}
    (hgood : TExact (goodSub T Good) (p + 1))
    (hlink : ∀ (t : ℕ), t ≤ p → ∀ (u : Fin (t + 1) → V) (hu : T.mem (t + 1) u),
      u 0 ∉ Good → TExact (leftLink T Good u hu) (p - t)) :
    TExact T (p + 1) := by
  intro z hz
  obtain ⟨y₁, hy₁⟩ := tExact_mod_good T Good hlink z hz
  let z₀ : TSimplex T (p + 1) →₀ ℤ := z - tBoundary T (p + 1) y₁
  have hz₀_cyc : tBoundary T p z₀ = 0 := by
    dsimp only [z₀]
    rw [map_sub, hz, ← LinearMap.comp_apply, tBoundary_comp_tBoundary, LinearMap.zero_apply,
      sub_self]
  let inc : ∀ k, TSimplex (goodSub T Good) k → TSimplex T k := fun _ σ ↦ ⟨σ.1, σ.2.2⟩
  let I : ∀ k, (TSimplex (goodSub T Good) k →₀ ℤ) →ₗ[ℤ] (TSimplex T k →₀ ℤ) := fun k ↦
    Finsupp.lmapDomain ℤ ℤ (inc k)
  classical
  let zG : TSimplex (goodSub T Good) (p + 1) →₀ ℤ :=
    Finsupp.lsum ℤ (fun σ : TSimplex T (p + 1) ↦
      if h : ∀ j : Fin (p + 1), σ.1 j ∈ Good then
        Finsupp.lsingle (R := ℤ) (⟨σ.1, h, σ.2⟩ : TSimplex (goodSub T Good) (p + 1))
      else 0) z₀
  have hIzG : I (p + 1) zG = z₀ := by
    dsimp only [zG]
    conv_rhs => rw [← Finsupp.sum_single z₀]
    rw [Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum]
    refine (map_sum (I (p + 1)) _ _).trans (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    split_ifs with hgood
    · let σG : TSimplex (goodSub T Good) (p + 1) := ⟨σ.1, hgood, σ.2⟩
      exact (Finsupp.lmapDomain_apply ℤ ℤ (inc (p + 1)) (Finsupp.single σG (z₀ σ))).trans
        ((Finsupp.mapDomain_single (f := inc (p + 1)) (a := σG) (b := z₀ σ)).trans rfl)
    · exact absurd (hy₁ σ hσ) hgood
  have hcommI : ∀ k, (I k).comp (tBoundary (goodSub T Good) k) =
      (tBoundary T k).comp (I (k + 1)) := fun k ↦ by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, I, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hI_inj : Function.Injective (I p) :=
    Finsupp.mapDomain_injective (fun a b hab ↦
      Subtype.ext (congrArg (fun x : TSimplex T p ↦ x.1) hab))
  have hzG_cyc : tBoundary (goodSub T Good) p zG = 0 := by
    apply hI_inj
    rw [← LinearMap.comp_apply, hcommI, LinearMap.comp_apply, hIzG, hz₀_cyc, map_zero]
  obtain ⟨y₂, hy₂⟩ := hgood zG hzG_cyc
  refine ⟨y₁ + I (p + 2) y₂, ?_⟩
  rw [map_add, ← LinearMap.comp_apply, ← hcommI, LinearMap.comp_apply, hy₂, hIzG]
  dsimp only [z₀]
  abel

/-! ### 3. Concrete Ground Verification -/

/-- Ground verification: the full tuple complex on `Unit` is exact in every degree `k` via the cone
vertex `()`, while the empty-vertex complex on `Empty` fails `TExact` at degree `0`
(`\label{prop:hs-tcf-ground}`). -/
theorem tupleComplex_ground_unit_and_empty :
    (∀ k : ℕ, TExact (V := Unit) ⟨fun _ ↦ Set.univ, Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩ k) ∧
      ¬ TExact (V := Empty) ⟨fun k ↦ { _σ | k = 0 }, rfl, fun _ h ↦ absurd h (Nat.succ_ne_zero _)⟩
        0 := by
  let fullT : TupleComplex Unit := ⟨fun _ ↦ Set.univ, Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩
  refine ⟨fun k ↦ ?_, fun h ↦ ?_⟩
  · cases k with
    | zero => exact tExact_zero_of_nonempty fullT ⟨⟨fun _ ↦ (), Set.mem_univ _⟩⟩
    | succ p =>
      exact tExact_of_good_cone fullT Set.univ () (fun _ _ ↦ Set.mem_univ _)
        (fun _ _ _ _ hu0 ↦ absurd (Set.mem_univ _) hu0)
  · obtain ⟨σ⟩ := tNonempty_of_tExact_zero _ h
    exact Empty.elim (σ.1 0)

end PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration
